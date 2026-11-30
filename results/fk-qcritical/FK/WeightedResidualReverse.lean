import FK.RandomStoppedTail
import FK.PositiveBlockPosterior
import Mathlib.Probability.ConditionalProbability

/-!
# Weighted residual recovery on positive closed stages

This file isolates the measure-theoretic step needed after a stopped-history
posterior calculation.  Conditioning on a selected stage `C` does not by itself
recover the original law: the ordinary mass on `B \ C` remains.  We prove the
exact selected/residual decomposition and the quantitative estimate

` |(μ[|C]).real B - μ.real B| ≤ 2 * μ.real Cᶜ`.

No positivity exception is needed: at a null stage the standard conditional
measure is zero and the same formulas hold.  Consequently, along measurable
stages of mass tending to one, selected posterior masses converge to the
original mass.  The estimate is also proved for two laws with different stage
families, so their selected normalizers need not be identified.

The joint-cylinder and two-source-cylinder theorems below use this convergence
with asymptotic agreement of the selected posteriors as an explicit hypothesis.
They do not derive that agreement from ordered domination, product coupling, or
conditional independence.  Nor do they prove full selected mass; this is the
remaining positive-cofinality input.  The results are finite-parameter measure
identities, not an FK uniqueness phase theorem.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators

noncomputable section

namespace FKLimit.JointStoppedKernel.WeightedResidual

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Real-valued conditional mass as the selected numerator divided by the
selected normalizer.  The formula also holds when the normalizer is zero. -/
theorem cond_real_eq_div (μ : Measure Ω) [IsProbabilityMeasure μ]
    {C B : Set Ω} (hC : MeasurableSet C) :
    (μ[|C]).real B = μ.real (C ∩ B) / μ.real C := by
  simp only [Measure.real, ProbabilityTheory.cond_apply hC,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]

/-- Exact selected/residual decomposition.  The first term contains the actual
selected normalizer and the second term is the ordinary unselected mass. -/
theorem measureReal_cond_add_residual (μ : Measure Ω) [IsProbabilityMeasure μ]
    {C B : Set Ω} (hC : MeasurableSet C) :
    μ.real C * (μ[|C]).real B + μ.real (B \ C) = μ.real B := by
  have hcond : (μ[|C]).real B * μ.real C = μ.real (C ∩ B) := by
    simpa only [Measure.real, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal (ProbabilityTheory.cond_mul_eq_inter hC B μ)
  rw [mul_comm (μ.real C) ((μ[|C]).real B), hcond, Set.inter_comm]
  exact measureReal_inter_add_sdiff hC

/-- The selected-posterior error is exactly the selected-stage mass times the
posterior, minus the ordinary residual mass. -/
theorem cond_real_sub_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    {C B : Set Ω} (hC : MeasurableSet C) :
    (μ[|C]).real B - μ.real B =
      μ.real Cᶜ * (μ[|C]).real B - μ.real (B \ C) := by
  have hsel := measureReal_cond_add_residual μ (B := B) hC
  have hcomp := probReal_add_probReal_compl (μ := μ) hC
  have hcomp' : μ.real Cᶜ = 1 - μ.real C := by linarith
  rw [hcomp']
  calc
    (μ[|C]).real B - μ.real B =
        (μ[|C]).real B - (μ.real C * (μ[|C]).real B + μ.real (B \ C)) := by
      rw [hsel]
    _ = (1 - μ.real C) * (μ[|C]).real B - μ.real (B \ C) := by ring

/-- Quantitative residual bound for a selected posterior.  In particular, a
positive selected fibre cannot be substituted for the original law unless the
complement is controlled; no non-cofinal mass is discarded. -/
theorem abs_cond_real_sub_le_two_residual (μ : Measure Ω) [IsProbabilityMeasure μ]
    {C B : Set Ω} (hC : MeasurableSet C) :
    |(μ[|C]).real B - μ.real B| ≤ 2 * μ.real Cᶜ := by
  have hrem : μ.real (B \ C) ≤ μ.real Cᶜ := by
    exact measureReal_mono (fun _ hω => hω.2) (measure_ne_top μ Cᶜ)
  have hposterior₀ : 0 ≤ (μ[|C]).real B := measureReal_nonneg
  have hposterior₁ : (μ[|C]).real B ≤ 1 := measureReal_le_one
  have hcomp₀ : 0 ≤ μ.real Cᶜ := measureReal_nonneg
  have hrem₀ : 0 ≤ μ.real (B \ C) := measureReal_nonneg
  rw [cond_real_sub_eq μ hC]
  calc
    |μ.real Cᶜ * (μ[|C]).real B - μ.real (B \ C)| =
        |μ.real Cᶜ * (μ[|C]).real B + (-μ.real (B \ C))| := rfl
    _ ≤ |μ.real Cᶜ * (μ[|C]).real B| + |-μ.real (B \ C)| := abs_add_le _ _
    _ = μ.real Cᶜ * (μ[|C]).real B + μ.real (B \ C) := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg hcomp₀ hposterior₀), abs_of_nonneg hrem₀]
    _ ≤ μ.real Cᶜ * 1 + μ.real Cᶜ := by
      exact add_le_add (mul_le_mul_of_nonneg_left hposterior₁ hcomp₀) hrem
    _ = 2 * μ.real Cᶜ := by ring

/-- The unselected ordinary mass tends to zero when the selected normalizers
tend to one.  No monotonicity of the stages is needed. -/
theorem tendsto_residual_real (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ → Set Ω) (hC : ∀ n, MeasurableSet (C n))
    (hmass : Tendsto (fun n => μ.real (C n)) atTop (𝓝 1)) (B : Set Ω) :
    Tendsto (fun n => μ.real (B \ C n)) atTop (𝓝 0) := by
  have hbound : ∀ n, μ.real (B \ C n) ≤ 1 - μ.real (C n) := by
    intro n
    have hcomp := probReal_add_probReal_compl (μ := μ) (hC n)
    have hle : μ.real (B \ C n) ≤ μ.real (C n)ᶜ := by
      exact measureReal_mono (fun _ hω => hω.2) (measure_ne_top μ (C n)ᶜ)
    linarith
  apply squeeze_zero (fun n => measureReal_nonneg) hbound
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa using hconst.sub hmass

/-- **Positive-cofinality recovery.**  If selected stages have mass tending to
one, their real conditional masses converge to the original mass.  This is the
precise residual-tail condition; no tail triviality is assumed. -/
theorem tendsto_cond_real_of_selected_mass_tendsto_one
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ → Set Ω) (hC : ∀ n, MeasurableSet (C n))
    (hmass : Tendsto (fun n => μ.real (C n)) atTop (𝓝 1)) (B : Set Ω) :
    Tendsto (fun n => (μ[|C n]).real B) atTop (𝓝 (μ.real B)) := by
  have hrem := tendsto_residual_real μ C hC hmass B
  have hinter : ∀ n, μ.real (C n ∩ B) = μ.real B - μ.real (B \ C n) := by
    intro n
    have hdecomp : μ.real (B ∩ C n) + μ.real (B \ C n) = μ.real B :=
      measureReal_inter_add_sdiff (hC n)
    rw [Set.inter_comm (C n) B]
    linarith
  have hnum : Tendsto (fun n => μ.real (C n ∩ B)) atTop (𝓝 (μ.real B)) := by
    simp_rw [hinter]
    have hconst : Tendsto (fun _ : ℕ => μ.real B) atTop (𝓝 (μ.real B)) :=
      tendsto_const_nhds
    simpa using hconst.sub hrem
  have hform : (fun n => (μ[|C n]).real B) =
      (fun n => μ.real (C n ∩ B) / μ.real (C n)) := by
    funext n
    exact cond_real_eq_div μ (hC n)
  rw [hform]
  have hdiv₀ := hnum.div hmass (by norm_num : (1 : ℝ) ≠ 0)
  have hev :
      ((fun n => μ.real (C n ∩ B)) / (fun n => μ.real (C n))) =ᶠ[atTop]
        (fun n => μ.real (C n ∩ B) / μ.real (C n)) :=
    Filter.Eventually.of_forall (fun _ => rfl)
  simpa only [div_one] using hdiv₀.congr' hev

/-- Two candidate laws may use different selected stages and hence different
normalizers.  Asymptotic agreement of their selected posteriors, together with
full-mass cofinality for each family, identifies the original masses. -/
theorem measureReal_eq_of_two_selectedStage_families
    {Ω₁ : Type u} {Ω₂ : Type v} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) (ν : Measure Ω₂)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (C : ℕ → Set Ω₁) (D : ℕ → Set Ω₂)
    (hC : ∀ n, MeasurableSet (C n)) (hD : ∀ n, MeasurableSet (D n))
    (hmassC : Tendsto (fun n => μ.real (C n)) atTop (𝓝 1))
    (hmassD : Tendsto (fun n => ν.real (D n)) atTop (𝓝 1))
    (A : Set Ω₁) (B : Set Ω₂)
    (hdev : Tendsto (fun n => (μ[|C n]).real A - (ν[|D n]).real B)
      atTop (𝓝 0)) :
    μ.real A = ν.real B := by
  have hμ := tendsto_cond_real_of_selected_mass_tendsto_one μ C hC hmassC A
  have hν := tendsto_cond_real_of_selected_mass_tendsto_one ν D hD hmassD B
  have hlim : Tendsto (fun n => (μ[|C n]).real A - (ν[|D n]).real B)
      atTop (𝓝 (μ.real A - ν.real B)) := hμ.sub hν
  have hzero : μ.real A - ν.real B = 0 := tendsto_nhds_unique hlim hdev
  exact sub_eq_zero.mp hzero

/-- A positive selected stage defines an actual conditional probability law.
The positive-mass argument is used only to normalize this selected law, never
to identify it with the original law. -/
noncomputable def positiveStageLaw (μ : ProbabilityMeasure Ω) {C : Set Ω}
    (hC : (μ : Measure Ω) C ≠ 0) : ProbabilityMeasure Ω :=
  ⟨(μ : Measure Ω)[|C], ProbabilityTheory.cond_isProbabilityMeasure hC⟩

@[simp] lemma coe_positiveStageLaw (μ : ProbabilityMeasure Ω) {C : Set Ω}
    (hC : (μ : Measure Ω) C ≠ 0) :
    (positiveStageLaw μ hC : Measure Ω) = (μ : Measure Ω)[|C] := rfl

/-- Continuity from below supplies the full-mass condition when an increasing
family exhausts a specified residual event of mass one. -/
theorem tendsto_measureReal_one_of_monotone_union_mass_one
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ → Set Ω) (hmono : Monotone C) (R : Set Ω)
    (hunion : (⋃ n, C n) = R) (hR : μ R = 1) :
    Tendsto (fun n => μ.real (C n)) atTop (𝓝 1) := by
  have henn : Tendsto (μ ∘ C) atTop (𝓝 (μ (⋃ n, C n))) :=
    tendsto_measure_iUnion_atTop hmono
  rw [hunion, hR] at henn
  have hreal := (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞)).comp henn
  have heq : (ENNReal.toReal ∘ (μ : Set Ω → ℝ≥0∞) ∘ C) =ᶠ[atTop]
      (fun n => μ.real (C n)) := Filter.Eventually.of_forall (fun _ => rfl)
  simpa only [ENNReal.toReal_one] using hreal.congr' heq

open FKLimit.JointStoppedKernel

variable {E : Type u}

/-- Joint stopped-cylinder form.  The selected stages need not be cofinal at
finite stage; only their total mass in the limit is required.  Asymptotic
agreement of the two selected joint posteriors remains the model-specific
input. -/
theorem measureReal_jointCylinder_eq_of_selectedStage_deviation
    (γ : ProbabilityMeasure (Triple E))
    (C : ℕ → Set (Triple E)) (hC : ∀ n, MeasurableSet (C n))
    (hmass : Tendsto (fun n => (γ : Measure (Triple E)).real (C n)) atTop (𝓝 1))
    (A : Set (Configuration E))
    (hdev : Tendsto
      (fun n => ((γ : Measure (Triple E))[|C n]).real (firstEvent A) -
        ((γ : Measure (Triple E))[|C n]).real (secondEvent A)) atTop (𝓝 0)) :
    (γ : Measure (Triple E)).real (firstEvent A) =
      (γ : Measure (Triple E)).real (secondEvent A) := by
  exact measureReal_eq_of_two_selectedStage_families
    (γ : Measure (Triple E)) (γ : Measure (Triple E)) C C hC hC hmass hmass
    (firstEvent A) (secondEvent A) hdev

/-- The exact conditional identity at each stage is a sufficient special case
of the deviation formulation. -/
theorem measureReal_jointCylinder_eq_of_selectedStage_agreement
    (γ : ProbabilityMeasure (Triple E))
    (C : ℕ → Set (Triple E)) (hC : ∀ n, MeasurableSet (C n))
    (hmass : Tendsto (fun n => (γ : Measure (Triple E)).real (C n)) atTop (𝓝 1))
    (A : Set (Configuration E))
    (hagree : ∀ n, ((γ : Measure (Triple E))[|C n]).real (firstEvent A) =
      ((γ : Measure (Triple E))[|C n]).real (secondEvent A)) :
    (γ : Measure (Triple E)).real (firstEvent A) =
      (γ : Measure (Triple E)).real (secondEvent A) := by
  apply measureReal_jointCylinder_eq_of_selectedStage_deviation γ C hC hmass A
  simp_rw [hagree]
  simp

/-- Original-source form: with the two exact joint marginals, selected-stage
posterior agreement identifies the two original candidate masses on `A`. -/
theorem measureReal_sourceCylinder_eq_of_selectedStage_deviation
    (γ : ProbabilityMeasure (Triple E))
    (μ₁ μ₂ : ProbabilityMeasure (Configuration E))
    (hm₁ : γ.map (fun z => z.1) = μ₁) (hm₂ : γ.map (fun z => z.2.1) = μ₂)
    (C : ℕ → Set (Triple E)) (hC : ∀ n, MeasurableSet (C n))
    (hmass : Tendsto (fun n => (γ : Measure (Triple E)).real (C n)) atTop (𝓝 1))
    {A : Set (Configuration E)} (hA : MeasurableSet A)
    (hdev : Tendsto
      (fun n => ((γ : Measure (Triple E))[|C n]).real (firstEvent A) -
        ((γ : Measure (Triple E))[|C n]).real (secondEvent A)) atTop (𝓝 0)) :
    (μ₁ : Measure (Configuration E)).real A = (μ₂ : Measure (Configuration E)).real A := by
  have hjoint := measureReal_jointCylinder_eq_of_selectedStage_deviation
    γ C hC hmass A hdev
  have hm₁' : (γ : Measure (Triple E)).map (fun z => z.1) =
      (μ₁ : Measure (Configuration E)) := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg Subtype.val hm₁
  have hm₂' : (γ : Measure (Triple E)).map (fun z => z.2.1) =
      (μ₂ : Measure (Configuration E)) := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg Subtype.val hm₂
  have hmap₁ : (γ : Measure (Triple E)).real (firstEvent A) =
      (μ₁ : Measure (Configuration E)).real A := by
    unfold Measure.real
    rw [← Measure.map_apply measurable_fst hA, hm₁']
  have hmap₂ : (γ : Measure (Triple E)).real (secondEvent A) =
      (μ₂ : Measure (Configuration E)).real A := by
    unfold Measure.real
    rw [← Measure.map_apply measurable_snd.fst hA, hm₂']
  rw [← hmap₁, ← hmap₂]
  exact hjoint

open FKLimit.JointStoppedKernel.SelectiveTail

/-- Full-mass positive cofinality on the identified residual joint tail gives
exactly the normalizer convergence used above. -/
theorem tendsto_measureReal_one_of_monotone_union_jointTail
    (γ : ProbabilityMeasure (Triple E))
    (C : ℕ → Set (Triple E)) (hmono : Monotone C) (R : Set (Triple E))
    (hR : MeasurableSet[jointTailSigma] R) (hunion : (⋃ n, C n) = R)
    (hRfull : ∀ᵐ z ∂(γ : Measure (Triple E)), z ∈ R) :
    Tendsto (fun n => (γ : Measure (Triple E)).real (C n)) atTop (𝓝 1) := by
  have hRambient : MeasurableSet R := jointTailSigma_le R hR
  have hRmeasure : (γ : Measure (Triple E)) R = 1 := by
    have h := (ae_mem_iff_measure_eq hRambient.nullMeasurableSet).1 hRfull
    simpa using h
  exact tendsto_measureReal_one_of_monotone_union_mass_one
    (γ : Measure (Triple E)) C hmono R hunion hRmeasure

/-- An increasing exhaustion of a full-measure joint-tail event reduces the
selected-posterior comparison to its model-specific deviation input. -/
theorem measureReal_jointCylinder_eq_of_jointTail_exhaustedStages
    (γ : ProbabilityMeasure (Triple E))
    (C : ℕ → Set (Triple E)) (hC : ∀ n, MeasurableSet (C n))
    (hmono : Monotone C) (R : Set (Triple E))
    (hR : MeasurableSet[jointTailSigma] R) (hunion : (⋃ n, C n) = R)
    (hRfull : ∀ᵐ z ∂(γ : Measure (Triple E)), z ∈ R)
    (A : Set (Configuration E))
    (hdev : Tendsto
      (fun n => ((γ : Measure (Triple E))[|C n]).real (firstEvent A) -
        ((γ : Measure (Triple E))[|C n]).real (secondEvent A)) atTop (𝓝 0)) :
    (γ : Measure (Triple E)).real (firstEvent A) =
      (γ : Measure (Triple E)).real (secondEvent A) := by
  have hmass := tendsto_measureReal_one_of_monotone_union_jointTail
    γ C hmono R hR hunion hRfull
  exact measureReal_jointCylinder_eq_of_selectedStage_deviation
    γ C hC hmass A hdev

section CountableStopped

variable [Countable E]

/-- On a positive selected stage, the genuine stopped conditional kernels
integrate over all stopped histories, with their selected history weights,
back to the selected law.  Null fibres are not promoted to source laws. -/
theorem positiveStage_stoppedKernel_comp_trim
    (γ : ProbabilityMeasure (Triple E)) {C : Set (Triple E)}
    (hCpos : (γ : Measure (Triple E)) C ≠ 0)
    (T : ℕ → Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n)) (n : ℕ) :
    stoppedKernel (positiveStageLaw γ hCpos) T n ∘ₘ
      (stoppedIndexMeasure (positiveStageLaw γ hCpos) T hT n :
        @Measure (Triple E) (stoppedSigma T n)) =
      (positiveStageLaw γ hCpos : Measure (Triple E)) := by
  exact stoppedKernel_comp_trim (positiveStageLaw γ hCpos) T hT n

/-- **Selected complete-history mixture plus ordinary residual.**  The middle
term is an actual integral over every stopped-history fibre of the positive
selected law.  Multiplying by its selected normalizer and adding the unselected
mass recovers the original joint mass; no history averaging step is omitted. -/
theorem positiveStage_stoppedHistory_add_residual
    (γ : ProbabilityMeasure (Triple E)) {C : Set (Triple E)}
    (hC : MeasurableSet C) (hCpos : (γ : Measure (Triple E)) C ≠ 0)
    (T : ℕ → Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n)) (n : ℕ) (B : Set (Triple E)) :
    (γ : Measure (Triple E)).real C *
        (stoppedKernel (positiveStageLaw γ hCpos) T n ∘ₘ
          (stoppedIndexMeasure (positiveStageLaw γ hCpos) T hT n :
            @Measure (Triple E) (stoppedSigma T n))).real B +
      (γ : Measure (Triple E)).real (B \ C) =
        (γ : Measure (Triple E)).real B := by
  rw [positiveStage_stoppedKernel_comp_trim γ hCpos T hT n, coe_positiveStageLaw]
  exact measureReal_cond_add_residual (γ : Measure (Triple E)) hC

end CountableStopped

end FKLimit.JointStoppedKernel.WeightedResidual

/-! Main declaration types and full axiom audit. -/

#check FKLimit.JointStoppedKernel.WeightedResidual.cond_real_eq_div
#print axioms FKLimit.JointStoppedKernel.WeightedResidual.cond_real_eq_div
#check FKLimit.JointStoppedKernel.WeightedResidual.measureReal_cond_add_residual
#print axioms FKLimit.JointStoppedKernel.WeightedResidual.measureReal_cond_add_residual
#check FKLimit.JointStoppedKernel.WeightedResidual.cond_real_sub_eq
#print axioms FKLimit.JointStoppedKernel.WeightedResidual.cond_real_sub_eq
#check FKLimit.JointStoppedKernel.WeightedResidual.abs_cond_real_sub_le_two_residual
#print axioms FKLimit.JointStoppedKernel.WeightedResidual.abs_cond_real_sub_le_two_residual
#check FKLimit.JointStoppedKernel.WeightedResidual.tendsto_residual_real
#print axioms FKLimit.JointStoppedKernel.WeightedResidual.tendsto_residual_real
#check FKLimit.JointStoppedKernel.WeightedResidual.tendsto_cond_real_of_selected_mass_tendsto_one
#print axioms FKLimit.JointStoppedKernel.WeightedResidual.tendsto_cond_real_of_selected_mass_tendsto_one
#check FKLimit.JointStoppedKernel.WeightedResidual.measureReal_eq_of_two_selectedStage_families
#print axioms FKLimit.JointStoppedKernel.WeightedResidual.measureReal_eq_of_two_selectedStage_families
#check FKLimit.JointStoppedKernel.WeightedResidual.measureReal_jointCylinder_eq_of_selectedStage_deviation
#print axioms FKLimit.JointStoppedKernel.WeightedResidual.measureReal_jointCylinder_eq_of_selectedStage_deviation
#check FKLimit.JointStoppedKernel.WeightedResidual.measureReal_jointCylinder_eq_of_selectedStage_agreement
#print axioms FKLimit.JointStoppedKernel.WeightedResidual.measureReal_jointCylinder_eq_of_selectedStage_agreement
#check FKLimit.JointStoppedKernel.WeightedResidual.positiveStageLaw
#print axioms FKLimit.JointStoppedKernel.WeightedResidual.positiveStageLaw
#check FKLimit.JointStoppedKernel.WeightedResidual.coe_positiveStageLaw
#print axioms FKLimit.JointStoppedKernel.WeightedResidual.coe_positiveStageLaw
#check FKLimit.JointStoppedKernel.WeightedResidual.tendsto_measureReal_one_of_monotone_union_mass_one
#print axioms FKLimit.JointStoppedKernel.WeightedResidual.tendsto_measureReal_one_of_monotone_union_mass_one
#check FKLimit.JointStoppedKernel.WeightedResidual.tendsto_measureReal_one_of_monotone_union_jointTail
#print axioms FKLimit.JointStoppedKernel.WeightedResidual.tendsto_measureReal_one_of_monotone_union_jointTail
#check FKLimit.JointStoppedKernel.WeightedResidual.measureReal_jointCylinder_eq_of_jointTail_exhaustedStages
#print axioms FKLimit.JointStoppedKernel.WeightedResidual.measureReal_jointCylinder_eq_of_jointTail_exhaustedStages
#check FKLimit.JointStoppedKernel.WeightedResidual.positiveStage_stoppedKernel_comp_trim
#print axioms FKLimit.JointStoppedKernel.WeightedResidual.positiveStage_stoppedKernel_comp_trim
#check FKLimit.JointStoppedKernel.WeightedResidual.positiveStage_stoppedHistory_add_residual
#print axioms FKLimit.JointStoppedKernel.WeightedResidual.positiveStage_stoppedHistory_add_residual
#check FKLimit.JointStoppedKernel.WeightedResidual.measureReal_sourceCylinder_eq_of_selectedStage_deviation
#print axioms FKLimit.JointStoppedKernel.WeightedResidual.measureReal_sourceCylinder_eq_of_selectedStage_deviation
