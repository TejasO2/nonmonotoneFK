import FK.DependentStoppedMixture

/-!
# Quantitative stopped interchange and dependent mixtures

Adaptive interchange identifies the two candidate laws on the part of a
cylinder enclosed by the selected region.  This module records the resulting
estimate at a fixed stage: the absolute discrepancy of the two original
cylinder masses is at most the probability that the support is not enclosed.

Consequently, vanishing nonenclosure identifies the two cylinder masses.  No
monotonicity of the regions and no reverse-martingale limit is needed.  For a
shared-latent PMF mixture, componentwise interchange implies the same estimate
for the actual dependent joint law.  This is a quantitative convergence
criterion, not an arbitrary-dominant construction or a proof of Theorem 5.1.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FKLimit.JointStoppedKernel.QuantitativeStopped

open FK FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.StoppedFKAssembly

universe u v

variable {E : Type u} [Countable E]

/-- Configurations for which the finite support `S` is enclosed in the region
read from the dominant coordinate. -/
def supportEnclosure (S : Finset E) (R : Configuration E → Finset E) :
    Set (Triple E) :=
  {z | S ⊆ R z.2.2}

lemma measurableSet_supportEnclosure (S : Finset E)
    (R : Configuration E → Finset E) (hR : Measurable R) :
    MeasurableSet (supportEnclosure S R) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [supportEnclosure]
  | @insert e S he ih =>
      have hmem : MeasurableSet {z : Triple E | e ∈ R z.2.2} :=
        measurableSet_mem_randomRegion (hR.comp measurable_snd.snd) e
      have hdecomp : supportEnclosure (insert e S) R =
          {z : Triple E | e ∈ R z.2.2} ∩ supportEnclosure S R := by
        ext z
        simp only [supportEnclosure, mem_ofPred_eq, mem_inter_iff,
          Finset.insert_subset_iff]
      rw [hdecomp]
      exact hmem.inter ih

omit [Countable E] in
/-- Adaptive interchange preserves the enclosure event and transports the
second cylinder to the first on that event. -/
lemma preimage_second_inter_supportEnclosure
    (R : Configuration E → Finset E) {S : Finset E}
    {A : Set (Configuration E)} (hAS : FKLimit.DependsOnCoordinates A S) :
    adaptiveSwap R ⁻¹' (secondEvent A ∩ supportEnclosure S R) =
      firstEvent A ∩ supportEnclosure S R := by
  ext z
  change (((swapInside (R z.2.2) z).2.1 ∈ A) ∧ S ⊆ R z.2.2) ↔
    (z.1 ∈ A ∧ S ⊆ R z.2.2)
  by_cases hz : S ⊆ R z.2.2
  · have hdep : FKLimit.DependsOnCoordinates A (R z.2.2) := by
      intro ω ξ hωξ
      apply hAS
      intro e he
      exact hωξ e (hz he)
    rw [mem_secondEvent_swapInside_of_dependsOn z hdep]
  · simp [hz]

/-- A fixed-stage estimate even when interchange is not exact.  The second
term is the defect between the original law and its pushforward on the enclosed
second-cylinder event. -/
theorem measureReal_abs_first_sub_second_le_nonenclosed_add_defect
    (γ : ProbabilityMeasure (Triple E)) (R : Configuration E → Finset E)
    (hR : Measurable R) (hσ : Measurable (adaptiveSwap R))
    {S : Finset E} {A : Set (Configuration E)}
    (hAS : FKLimit.DependsOnCoordinates A S) :
    |(γ : Measure (Triple E)).real (firstEvent A) -
        (γ : Measure (Triple E)).real (secondEvent A)| ≤
      (γ : Measure (Triple E)).real (supportEnclosure S R)ᶜ +
        |(γ : Measure (Triple E)).real
            (secondEvent A ∩ supportEnclosure S R) -
          (Measure.map (adaptiveSwap R) (γ : Measure (Triple E))).real
            (secondEvent A ∩ supportEnclosure S R)| := by
  let ν : Measure (Triple E) := γ
  let C : Set (Triple E) := supportEnclosure S R
  let B : Set (Triple E) := secondEvent A ∩ C
  have hA : MeasurableSet A := hAS.measurableSet
  have hsecond : MeasurableSet (secondEvent A) := hA.preimage measurable_snd.fst
  have hC : MeasurableSet C := measurableSet_supportEnclosure S R hR
  have hB : MeasurableSet B := hsecond.inter hC
  have hrel : ν.real (firstEvent A ∩ C) =
      (Measure.map (adaptiveSwap R) ν).real B := by
    unfold Measure.real
    rw [Measure.map_apply hσ hB, preimage_second_inter_supportEnclosure R hAS]
  have hsplit₁ := measureReal_inter_add_sdiff (μ := ν) (s := firstEvent A) hC
  have hsplit₂ := measureReal_inter_add_sdiff (μ := ν) (s := secondEvent A) hC
  have hrem₁₀ : 0 ≤ ν.real (firstEvent A \ C) := measureReal_nonneg
  have hrem₂₀ : 0 ≤ ν.real (secondEvent A \ C) := measureReal_nonneg
  have hrem₁ : ν.real (firstEvent A \ C) ≤ ν.real Cᶜ :=
    measureReal_mono (fun _ h => h.2) (measure_ne_top ν Cᶜ)
  have hrem₂ : ν.real (secondEvent A \ C) ≤ ν.real Cᶜ :=
    measureReal_mono (fun _ h => h.2) (measure_ne_top ν Cᶜ)
  have hrem : |ν.real (firstEvent A \ C) - ν.real (secondEvent A \ C)| ≤
      ν.real Cᶜ := by
    apply abs_le.mpr
    constructor <;> linarith
  change |ν.real (firstEvent A) - ν.real (secondEvent A)| ≤
    ν.real Cᶜ + |ν.real B - (Measure.map (adaptiveSwap R) ν).real B|
  calc
    |ν.real (firstEvent A) - ν.real (secondEvent A)| =
        |((Measure.map (adaptiveSwap R) ν).real B - ν.real B) +
          (ν.real (firstEvent A \ C) - ν.real (secondEvent A \ C))| := by
      congr 1
      linarith
    _ ≤ |(Measure.map (adaptiveSwap R) ν).real B - ν.real B| +
          |ν.real (firstEvent A \ C) - ν.real (secondEvent A \ C)| :=
      abs_add_le _ _
    _ = |ν.real B - (Measure.map (adaptiveSwap R) ν).real B| +
          |ν.real (firstEvent A \ C) - ν.real (secondEvent A \ C)| := by
      rw [abs_sub_comm ((Measure.map (adaptiveSwap R) ν).real B) (ν.real B)]
    _ ≤ |ν.real B - (Measure.map (adaptiveSwap R) ν).real B| + ν.real Cᶜ :=
      add_le_add (le_refl _) hrem
    _ = ν.real Cᶜ + |ν.real B - (Measure.map (adaptiveSwap R) ν).real B| := by
      ring

/-- Uniform total-variation control of the interchange defect turns the
previous identity into a bound with a scalar error term. -/
theorem measureReal_abs_first_sub_second_le_nonenclosed_add_error
    (γ : ProbabilityMeasure (Triple E)) (R : Configuration E → Finset E)
    (hR : Measurable R) (hσ : Measurable (adaptiveSwap R)) (ε : ℝ)
    (hdefect : ∀ B : Set (Triple E), MeasurableSet B →
      |(γ : Measure (Triple E)).real B -
        (Measure.map (adaptiveSwap R) (γ : Measure (Triple E))).real B| ≤ ε)
    {S : Finset E} {A : Set (Configuration E)}
    (hAS : FKLimit.DependsOnCoordinates A S) :
    |(γ : Measure (Triple E)).real (firstEvent A) -
        (γ : Measure (Triple E)).real (secondEvent A)| ≤
      (γ : Measure (Triple E)).real (supportEnclosure S R)ᶜ + ε := by
  have hbound := measureReal_abs_first_sub_second_le_nonenclosed_add_defect
    γ R hR hσ hAS
  have hA : MeasurableSet A := hAS.measurableSet
  have hsecond : MeasurableSet (secondEvent A) := hA.preimage measurable_snd.fst
  have hC : MeasurableSet (supportEnclosure S R) :=
    measurableSet_supportEnclosure S R hR
  exact hbound.trans (add_le_add (le_refl _) (hdefect _ (hsecond.inter hC)))

/-- Vanishing nonenclosure and vanishing total-variation interchange defect
identify a cylinder.  Exact invariance at every stage is the special case
`δ = 0`; monotone regions and pointwise cofinality are not required. -/
theorem measureReal_first_eq_second_of_tendsto_nonenclosed_and_defect
    (γ : ProbabilityMeasure (Triple E))
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (hσ : ∀ n, Measurable (adaptiveSwap (T n))) (δ : ℕ → ℝ)
    (hdefect : ∀ n (B : Set (Triple E)), MeasurableSet B →
      |(γ : Measure (Triple E)).real B -
        (Measure.map (adaptiveSwap (T n)) (γ : Measure (Triple E))).real B| ≤ δ n)
    {S : Finset E} {A : Set (Configuration E)}
    (hAS : FKLimit.DependsOnCoordinates A S)
    (hlim : Tendsto (fun n =>
      (γ : Measure (Triple E)).real (supportEnclosure S (T n))ᶜ)
        atTop (𝓝 0))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    (γ : Measure (Triple E)).real (firstEvent A) =
      (γ : Measure (Triple E)).real (secondEvent A) := by
  have hbound : ∀ n, |(γ : Measure (Triple E)).real (firstEvent A) -
      (γ : Measure (Triple E)).real (secondEvent A)| ≤
        (γ : Measure (Triple E)).real (supportEnclosure S (T n))ᶜ + δ n :=
    fun n => measureReal_abs_first_sub_second_le_nonenclosed_add_error
      γ (T n) (hT n) (hσ n) (δ n) (hdefect n) hAS
  have herrors : Tendsto (fun n =>
      (γ : Measure (Triple E)).real (supportEnclosure S (T n))ᶜ + δ n)
      atTop (𝓝 0) := by
    simpa using hlim.add hδ
  have hzero : Tendsto (fun _ : ℕ =>
      |(γ : Measure (Triple E)).real (firstEvent A) -
        (γ : Measure (Triple E)).real (secondEvent A)|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) hbound herrors
  exact sub_eq_zero.mp (abs_eq_zero.mp
    (tendsto_nhds_unique tendsto_const_nhds hzero))

/-- The good-event identity needed by the residual estimate.  Unlike a
conditional-expectation formulation, this is a direct measure-preservation
argument on the enclosure event itself. -/
theorem measure_first_inter_supportEnclosure_eq_second
    (γ : ProbabilityMeasure (Triple E)) (R : Configuration E → Finset E)
    (hR : Measurable R)
    (hswap : MeasurePreserving (adaptiveSwap R) (γ : Measure (Triple E)) γ)
    {S : Finset E} {A : Set (Configuration E)}
    (hAS : FKLimit.DependsOnCoordinates A S) :
    (γ : Measure (Triple E)) (firstEvent A ∩ supportEnclosure S R) =
      (γ : Measure (Triple E)) (secondEvent A ∩ supportEnclosure S R) := by
  have hA : MeasurableSet A := hAS.measurableSet
  have hsecond : MeasurableSet (secondEvent A) := hA.preimage measurable_snd.fst
  have hC : MeasurableSet (supportEnclosure S R) :=
    measurableSet_supportEnclosure S R hR
  have hmass := hswap.measure_preimage (hsecond.inter hC).nullMeasurableSet
  rw [preimage_second_inter_supportEnclosure R hAS] at hmass
  exact hmass

/-- **Quantitative enclosed-cylinder estimate.**  The two candidate masses
can differ only on the event where the support is not enclosed, with coefficient
one rather than the weaker coefficient two obtained by comparing separate
conditional laws. -/
theorem measureReal_abs_first_sub_second_le_nonenclosed
    (γ : ProbabilityMeasure (Triple E)) (R : Configuration E → Finset E)
    (hR : Measurable R)
    (hswap : MeasurePreserving (adaptiveSwap R) (γ : Measure (Triple E)) γ)
    {S : Finset E} {A : Set (Configuration E)}
    (hAS : FKLimit.DependsOnCoordinates A S) :
    |(γ : Measure (Triple E)).real (firstEvent A) -
        (γ : Measure (Triple E)).real (secondEvent A)| ≤
      (γ : Measure (Triple E)).real (supportEnclosure S R)ᶜ := by
  have hA : MeasurableSet A := hAS.measurableSet
  exact FKModel.measureReal_abs_sub_le_of_inter_eq (γ : Measure (Triple E))
    (hA.preimage measurable_fst) (hA.preimage measurable_snd.fst)
    (measurableSet_supportEnclosure S R hR)
    (measure_first_inter_supportEnclosure_eq_second γ R hR hswap hAS)

/-- If nonenclosure tends to zero, the two candidate masses on a fixed cylinder
are equal.  The sequence of random regions is explicitly not required to be
monotone. -/
theorem measureReal_first_eq_second_of_tendsto_nonenclosed
    (γ : ProbabilityMeasure (Triple E))
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (hswap : ∀ n, MeasurePreserving (adaptiveSwap (T n))
      (γ : Measure (Triple E)) γ)
    {S : Finset E} {A : Set (Configuration E)}
    (hAS : FKLimit.DependsOnCoordinates A S)
    (hlim : Tendsto (fun n =>
      (γ : Measure (Triple E)).real (supportEnclosure S (T n))ᶜ)
        atTop (𝓝 0)) :
    (γ : Measure (Triple E)).real (firstEvent A) =
      (γ : Measure (Triple E)).real (secondEvent A) := by
  have hbound : ∀ n, |(γ : Measure (Triple E)).real (firstEvent A) -
      (γ : Measure (Triple E)).real (secondEvent A)| ≤
        (γ : Measure (Triple E)).real (supportEnclosure S (T n))ᶜ :=
    fun n => measureReal_abs_first_sub_second_le_nonenclosed
      γ (T n) (hT n) (hswap n) hAS
  have hzero : Tendsto (fun _ : ℕ =>
      |(γ : Measure (Triple E)).real (firstEvent A) -
        (γ : Measure (Triple E)).real (secondEvent A)|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) hbound hlim
  exact sub_eq_zero.mp (abs_eq_zero.mp
    (tendsto_nhds_unique tendsto_const_nhds hzero))

/-- Positive-cofinality form: it suffices for the enclosure probabilities to
tend to one.  No nesting of the selected regions is assumed. -/
theorem measureReal_first_eq_second_of_tendsto_enclosure_one
    (γ : ProbabilityMeasure (Triple E))
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (hswap : ∀ n, MeasurePreserving (adaptiveSwap (T n))
      (γ : Measure (Triple E)) γ)
    {S : Finset E} {A : Set (Configuration E)}
    (hAS : FKLimit.DependsOnCoordinates A S)
    (hlim : Tendsto (fun n =>
      (γ : Measure (Triple E)).real (supportEnclosure S (T n)))
        atTop (𝓝 1)) :
    (γ : Measure (Triple E)).real (firstEvent A) =
      (γ : Measure (Triple E)).real (secondEvent A) := by
  apply measureReal_first_eq_second_of_tendsto_nonenclosed γ T hT hswap hAS
  have hcomp : (fun n => (γ : Measure (Triple E)).real
      (supportEnclosure S (T n))ᶜ) = fun n =>
        1 - (γ : Measure (Triple E)).real (supportEnclosure S (T n)) := by
    funext n
    have hsum := probReal_add_probReal_compl
      (μ := (γ : Measure (Triple E)))
      (measurableSet_supportEnclosure S (T n) (hT n))
    linarith
  rw [hcomp]
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa using hconst.sub hlim

/-- Original-marginal form of the enclosed-cylinder estimate. -/
theorem measureReal_sourceCylinder_abs_sub_le_nonenclosed
    (γ : ProbabilityMeasure (Triple E))
    (μ₁ μ₂ : ProbabilityMeasure (Configuration E))
    (hm₁ : γ.map (fun z => z.1) = μ₁) (hm₂ : γ.map (fun z => z.2.1) = μ₂)
    (R : Configuration E → Finset E) (hR : Measurable R)
    (hswap : MeasurePreserving (adaptiveSwap R) (γ : Measure (Triple E)) γ)
    {S : Finset E} {A : Set (Configuration E)}
    (hAS : FKLimit.DependsOnCoordinates A S) :
    |(μ₁ : Measure (Configuration E)).real A -
        (μ₂ : Measure (Configuration E)).real A| ≤
      (γ : Measure (Triple E)).real (supportEnclosure S R)ᶜ := by
  have hm₁' : (γ : Measure (Triple E)).map (fun z => z.1) =
      (μ₁ : Measure (Configuration E)) := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg Subtype.val hm₁
  have hm₂' : (γ : Measure (Triple E)).map (fun z => z.2.1) =
      (μ₂ : Measure (Configuration E)) := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg Subtype.val hm₂
  have hA : MeasurableSet A := hAS.measurableSet
  have hmap₁ : (γ : Measure (Triple E)).real (firstEvent A) =
      (μ₁ : Measure (Configuration E)).real A := by
    unfold Measure.real
    rw [← Measure.map_apply measurable_fst hA, hm₁']
  have hmap₂ : (γ : Measure (Triple E)).real (secondEvent A) =
      (μ₂ : Measure (Configuration E)).real A := by
    unfold Measure.real
    rw [← Measure.map_apply measurable_snd.fst hA, hm₂']
  rw [← hmap₁, ← hmap₂]
  exact measureReal_abs_first_sub_second_le_nonenclosed γ R hR hswap hAS

/-- Vanishing nonenclosure identifies the original candidates on a cylinder,
without monotonicity of the selected regions. -/
theorem measureReal_sourceCylinder_eq_of_tendsto_nonenclosed
    (γ : ProbabilityMeasure (Triple E))
    (μ₁ μ₂ : ProbabilityMeasure (Configuration E))
    (hm₁ : γ.map (fun z => z.1) = μ₁) (hm₂ : γ.map (fun z => z.2.1) = μ₂)
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (hswap : ∀ n, MeasurePreserving (adaptiveSwap (T n))
      (γ : Measure (Triple E)) γ)
    {S : Finset E} {A : Set (Configuration E)}
    (hAS : FKLimit.DependsOnCoordinates A S)
    (hlim : Tendsto (fun n =>
      (γ : Measure (Triple E)).real (supportEnclosure S (T n))ᶜ)
        atTop (𝓝 0)) :
    (μ₁ : Measure (Configuration E)).real A =
      (μ₂ : Measure (Configuration E)).real A := by
  have hbound : ∀ n, |(μ₁ : Measure (Configuration E)).real A -
      (μ₂ : Measure (Configuration E)).real A| ≤
        (γ : Measure (Triple E)).real (supportEnclosure S (T n))ᶜ :=
    fun n => measureReal_sourceCylinder_abs_sub_le_nonenclosed
      γ μ₁ μ₂ hm₁ hm₂ (T n) (hT n) (hswap n) hAS
  have hzero : Tendsto (fun _ : ℕ =>
      |(μ₁ : Measure (Configuration E)).real A -
        (μ₂ : Measure (Configuration E)).real A|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) hbound hlim
  exact sub_eq_zero.mp (abs_eq_zero.mp
    (tendsto_nhds_unique tendsto_const_nhds hzero))

/-- Original-marginal form of convergence with approximate interchange. -/
theorem measureReal_sourceCylinder_eq_of_tendsto_nonenclosed_and_defect
    (γ : ProbabilityMeasure (Triple E))
    (μ₁ μ₂ : ProbabilityMeasure (Configuration E))
    (hm₁ : γ.map (fun z => z.1) = μ₁) (hm₂ : γ.map (fun z => z.2.1) = μ₂)
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (hσ : ∀ n, Measurable (adaptiveSwap (T n))) (δ : ℕ → ℝ)
    (hdefect : ∀ n (B : Set (Triple E)), MeasurableSet B →
      |(γ : Measure (Triple E)).real B -
        (Measure.map (adaptiveSwap (T n)) (γ : Measure (Triple E))).real B| ≤ δ n)
    {S : Finset E} {A : Set (Configuration E)}
    (hAS : FKLimit.DependsOnCoordinates A S)
    (hlim : Tendsto (fun n =>
      (γ : Measure (Triple E)).real (supportEnclosure S (T n))ᶜ)
        atTop (𝓝 0))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    (μ₁ : Measure (Configuration E)).real A =
      (μ₂ : Measure (Configuration E)).real A := by
  have hm₁' : (γ : Measure (Triple E)).map (fun z => z.1) =
      (μ₁ : Measure (Configuration E)) := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg Subtype.val hm₁
  have hm₂' : (γ : Measure (Triple E)).map (fun z => z.2.1) =
      (μ₂ : Measure (Configuration E)) := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg Subtype.val hm₂
  have hA : MeasurableSet A := hAS.measurableSet
  have hmap₁ : (γ : Measure (Triple E)).real (firstEvent A) =
      (μ₁ : Measure (Configuration E)).real A := by
    unfold Measure.real
    rw [← Measure.map_apply measurable_fst hA, hm₁']
  have hmap₂ : (γ : Measure (Triple E)).real (secondEvent A) =
      (μ₂ : Measure (Configuration E)).real A := by
    unfold Measure.real
    rw [← Measure.map_apply measurable_snd.fst hA, hm₂']
  rw [← hmap₁, ← hmap₂]
  exact measureReal_first_eq_second_of_tendsto_nonenclosed_and_defect
    γ T hT hσ δ hdefect hAS hlim hδ

/-- **Approximate nonmonotone stopped-interchange uniqueness criterion.**  It
suffices to enclose each finite support asymptotically and to make the regional
interchange defect tend to zero in total variation.  Exact invariance and a
monotone cofinal exhaustion are stronger special cases, not hypotheses. -/
theorem probabilityMeasure_eq_of_tendsto_nonenclosed_and_defect
    (γ : ProbabilityMeasure (Triple E))
    (μ₁ μ₂ : ProbabilityMeasure (Configuration E))
    (hm₁ : γ.map (fun z => z.1) = μ₁) (hm₂ : γ.map (fun z => z.2.1) = μ₂)
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (hσ : ∀ n, Measurable (adaptiveSwap (T n))) (δ : ℕ → ℝ)
    (hdefect : ∀ n (B : Set (Triple E)), MeasurableSet B →
      |(γ : Measure (Triple E)).real B -
        (Measure.map (adaptiveSwap (T n)) (γ : Measure (Triple E))).real B| ≤ δ n)
    (hvanish : ∀ S : Finset E, Tendsto (fun n =>
      (γ : Measure (Triple E)).real (supportEnclosure S (T n))ᶜ)
        atTop (𝓝 0))
    (hδ : Tendsto δ atTop (𝓝 0)) : μ₁ = μ₂ := by
  apply ProbabilityMeasure.toMeasure_injective
  apply FK.InfiniteVolume.measure_eq_of_forall_real_dependsOn
  intro S A hAS
  exact measureReal_sourceCylinder_eq_of_tendsto_nonenclosed_and_defect
    γ μ₁ μ₂ hm₁ hm₂ T hT hσ δ hdefect hAS (hvanish S) hδ

/-- **Nonmonotone stopped-interchange uniqueness criterion.**  If every finite
support has asymptotically full enclosure, then interchangeable candidate
marginals are equal.  This drops both monotonicity and pointwise cofinality in
favour of an explicit vanishing residual for each support. -/
theorem probabilityMeasure_eq_of_tendsto_nonenclosed
    (γ : ProbabilityMeasure (Triple E))
    (μ₁ μ₂ : ProbabilityMeasure (Configuration E))
    (hm₁ : γ.map (fun z => z.1) = μ₁) (hm₂ : γ.map (fun z => z.2.1) = μ₂)
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (hswap : ∀ n, MeasurePreserving (adaptiveSwap (T n))
      (γ : Measure (Triple E)) γ)
    (hvanish : ∀ S : Finset E, Tendsto (fun n =>
      (γ : Measure (Triple E)).real (supportEnclosure S (T n))ᶜ)
        atTop (𝓝 0)) : μ₁ = μ₂ := by
  apply ProbabilityMeasure.toMeasure_injective
  apply FK.InfiniteVolume.measure_eq_of_forall_real_dependsOn
  intro S A hAS
  exact measureReal_sourceCylinder_eq_of_tendsto_nonenclosed
    γ μ₁ μ₂ hm₁ hm₂ T hT hswap hAS (hvanish S)

end FKLimit.JointStoppedKernel.QuantitativeStopped

namespace FKLimit.JointStoppedKernel.QuantitativeStopped.FiniteMixture

open FK FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.StoppedFKAssembly
open FKLimit.JointStoppedKernel.QuantitativeStopped
open FK.Disagreement.StoppedFKAssembly.DependentMixture

universe u v

variable {E : Type u} [Fintype E]

/-- A finite PMF with vanished nonenclosure has equal candidate marginals.
This conversion from the measure theorem uses finiteness only for measurable
selection and the discrete PMF/map identities, not for the residual estimate. -/
theorem pmf_map_first_eq_map_second_of_tendsto_nonenclosed
    (p : PMF (Triple E)) (T : ℕ → Configuration E → Finset E)
    (hswap : ∀ n, MeasurePreserving (adaptiveSwap (T n)) p.toMeasure p.toMeasure)
    (hvanish : ∀ S : Finset E, Tendsto (fun n =>
      p.toMeasure.real (supportEnclosure S (T n))ᶜ) atTop (𝓝 0)) :
    p.map Prod.fst = p.map (fun z => z.2.1) := by
  let γ : ProbabilityMeasure (Triple E) := ⟨p.toMeasure, inferInstance⟩
  let μ₁ : ProbabilityMeasure (Configuration E) :=
    ⟨(p.map Prod.fst).toMeasure, inferInstance⟩
  let μ₂ : ProbabilityMeasure (Configuration E) :=
    ⟨(p.map (fun z => z.2.1)).toMeasure, inferInstance⟩
  have hm₁ : γ.map (fun z => z.1) = μ₁ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact PMF.toMeasure_map Prod.fst p (measurable_of_finite _)
  have hm₂ : γ.map (fun z => z.2.1) = μ₂ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact PMF.toMeasure_map (fun z : Triple E => z.2.1) p (measurable_of_finite _)
  have heq : μ₁ = μ₂ := by
    apply probabilityMeasure_eq_of_tendsto_nonenclosed γ μ₁ μ₂ hm₁ hm₂
      T (fun _ => measurable_of_finite _) hswap
    exact hvanish
  apply PMF.toMeasure_injective
  exact congrArg (fun P : ProbabilityMeasure (Configuration E) =>
    (P : Measure (Configuration E))) heq

/-- **Quantitative dependent-mixture estimate.**  Componentwise interchange
controls the first and second candidates of the shared-latent mixture by the
mixture's own nonenclosure probability.  Independence of the candidates is not
assumed. -/
theorem measureReal_abs_first_sub_second_le_nonenclosed_bind
    {ι : Type v} (τ : PMF ι) (L : ι → PMF (Triple E))
    (R : Configuration E → Finset E)
    (hL : ∀ i, (L i).map (adaptiveSwap R) = L i)
    {S : Finset E} {A : Set (Configuration E)}
    (hAS : FKLimit.DependsOnCoordinates A S) :
    |(τ.bind L).toMeasure.real (firstEvent A) -
        (τ.bind L).toMeasure.real (secondEvent A)| ≤
      (τ.bind L).toMeasure.real (supportEnclosure S R)ᶜ := by
  let γ : ProbabilityMeasure (Triple E) := ⟨(τ.bind L).toMeasure, inferInstance⟩
  exact measureReal_abs_first_sub_second_le_nonenclosed γ R
    (measurable_of_finite _) (measurePreserving_stoppedSwap_bind τ L R hL) hAS

/-- **Dependent-mixture uniqueness without a monotone selection.**  If each
finite support is enclosed with mixed probability tending to one, then the two
mixed candidate marginals coincide.  Componentwise interchange remains the
actual input; no independence, full-source exchangeability, monotonicity or
pointwise cofinal exhaustion is assumed. -/
theorem pmf_map_first_eq_map_second_bind_of_tendsto_nonenclosed
    {ι : Type v} (τ : PMF ι) (L : ι → PMF (Triple E))
    (T : ℕ → Configuration E → Finset E)
    (hL : ∀ i n, (L i).map (adaptiveSwap (T n)) = L i)
    (hvanish : ∀ S : Finset E, Tendsto (fun n =>
      (τ.bind L).toMeasure.real (supportEnclosure S (T n))ᶜ)
        atTop (𝓝 0)) :
    (τ.bind L).map Prod.fst = (τ.bind L).map (fun z => z.2.1) := by
  exact pmf_map_first_eq_map_second_of_tendsto_nonenclosed (τ.bind L) T
    (fun n => measurePreserving_stoppedSwap_bind τ L (T n) (fun i => hL i n))
    hvanish

end FKLimit.JointStoppedKernel.QuantitativeStopped.FiniteMixture

namespace FKLimit.JointStoppedKernel.QuantitativeStopped.Sharpness

open FK FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.StoppedFKAssembly
open FKLimit.JointStoppedKernel.QuantitativeStopped

/-- The one-coordinate event used to test sharpness of the residual bound. -/
def openAtUnit : Set (Configuration Unit) := {ω | ω () = true}

/-- The first candidate is open and the second is closed. -/
def testTriple : Triple Unit := ((fun _ => true), (fun _ => false), (fun _ => false))

/-- The all-closed one-bit point as a probability law. -/
noncomputable def testLaw : ProbabilityMeasure (Triple Unit) :=
  ⟨(PMF.pure testTriple).toMeasure, inferInstance⟩

/-- No coordinate is ever enclosed. -/
def emptySelection : Configuration Unit → Finset Unit := fun _ => ∅

lemma depends_openAtUnit :
    FKLimit.DependsOnCoordinates openAtUnit {()} := by
  intro ω ξ hωξ
  change (ω () = true ↔ ξ () = true)
  rw [hωξ () (by simp)]

lemma adaptiveSwap_emptySelection (z : Triple Unit) :
    adaptiveSwap emptySelection z = z := by
  apply Prod.ext
  · funext e
    simp [adaptiveSwap, swapInside, exchangeInside, emptySelection]
  · apply Prod.ext
    · funext e
      simp [adaptiveSwap, swapInside, exchangeInside, emptySelection]
    · rfl

lemma measurePreserving_testLaw :
    MeasurePreserving (adaptiveSwap emptySelection)
      (testLaw : Measure (Triple Unit)) testLaw := by
  have hfun : adaptiveSwap emptySelection = id := funext adaptiveSwap_emptySelection
  rw [hfun]
  exact MeasurePreserving.id _

lemma testLaw_firstOpen :
    (testLaw : Measure (Triple Unit)).real (firstEvent openAtUnit) = 1 := by
  simp [testLaw, Measure.real, PMF.toMeasure_pure,
    firstEvent, openAtUnit, testTriple]

lemma testLaw_secondOpen :
    (testLaw : Measure (Triple Unit)).real (secondEvent openAtUnit) = 0 := by
  simp [testLaw, Measure.real, PMF.toMeasure_pure, Measure.dirac_apply,
    secondEvent, openAtUnit, testTriple]

lemma testLaw_nonenclosed :
    (testLaw : Measure (Triple Unit)).real
      (supportEnclosure {()} emptySelection)ᶜ = 1 := by
  simp [testLaw, Measure.real, supportEnclosure, emptySelection]

/-- The general residual theorem applies to the sharpness point. -/
theorem testLaw_residual_bound :
    |(testLaw : Measure (Triple Unit)).real (firstEvent openAtUnit) -
        (testLaw : Measure (Triple Unit)).real (secondEvent openAtUnit)| ≤
      (testLaw : Measure (Triple Unit)).real
        (supportEnclosure {()} emptySelection)ᶜ := by
  exact measureReal_abs_first_sub_second_le_nonenclosed
    testLaw emptySelection (measurable_of_finite _)
      measurePreserving_testLaw depends_openAtUnit

/-- **Sharpness of coefficient one.**  On a point mass for which no coordinate
is enclosed, the cylinder discrepancy and the nonenclosure residual are both
exactly one. -/
theorem residual_bound_sharp :
    |(testLaw : Measure (Triple Unit)).real (firstEvent openAtUnit) -
        (testLaw : Measure (Triple Unit)).real (secondEvent openAtUnit)| =
      (testLaw : Measure (Triple Unit)).real
        (supportEnclosure {()} emptySelection)ᶜ := by
  rw [testLaw_firstOpen, testLaw_secondOpen, testLaw_nonenclosed]
  norm_num

end FKLimit.JointStoppedKernel.QuantitativeStopped.Sharpness

/-! ## Axiom audit of the principal exports -/

#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.measure_first_inter_supportEnclosure_eq_second
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.measureReal_abs_first_sub_second_le_nonenclosed_add_defect
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.measureReal_abs_first_sub_second_le_nonenclosed_add_error
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.measureReal_first_eq_second_of_tendsto_nonenclosed_and_defect
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.measureReal_abs_first_sub_second_le_nonenclosed
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.measureReal_first_eq_second_of_tendsto_nonenclosed
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.measureReal_first_eq_second_of_tendsto_enclosure_one
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.measureReal_sourceCylinder_abs_sub_le_nonenclosed
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.probabilityMeasure_eq_of_tendsto_nonenclosed_and_defect
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.probabilityMeasure_eq_of_tendsto_nonenclosed
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.FiniteMixture.pmf_map_first_eq_map_second_of_tendsto_nonenclosed
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.FiniteMixture.measureReal_abs_first_sub_second_le_nonenclosed_bind
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.FiniteMixture.pmf_map_first_eq_map_second_bind_of_tendsto_nonenclosed
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.Sharpness.measurePreserving_testLaw
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.Sharpness.testLaw_residual_bound
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.Sharpness.residual_bound_sharp
