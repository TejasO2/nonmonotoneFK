import FK.ApproximateStoppedMixture

/-!
# Joint sharpness of residual and weighted stopped-interchange defects

The public fair-Dirac example makes only the weighted interchange defect
nonzero, while the empty-selection example makes only the residual nonzero.
Here three normalized Dirac fibres separate the two mechanisms.  For every
latent PMF on `Fin 3`, the first/second-cylinder discrepancy is exactly the sum
of the nonenclosure residual and the weighted interchange-defect certificate.
A concrete `(1/2, 1/3, 1/6)` latent law makes both summands strictly positive.

This is a finite analytic stopped-mixture example, not an FK approximation or
an exterior-uniqueness theorem.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.JointSharpness

open FK FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.StoppedFKAssembly
open FKLimit.JointStoppedKernel.QuantitativeStopped
open FKLimit.JointStoppedKernel.QuantitativeStopped.Sharpness
open FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture
open FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.Finite
open FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.SharpExample

/-- Use the whole one-bit support when the dominant bit is open, and the empty
region when it is closed. -/
def dominantOpenSelection : Configuration Unit → Finset Unit :=
  fun η ↦ if η () = true then Finset.univ else ∅

/-- The defective enclosed point.  Its dominant join is open, unlike the old
`testTriple`, so the dominant-controlled region encloses the tested support. -/
def enclosedBadTriple : Triple Unit :=
  ((fun _ ↦ true), (fun _ ↦ false), (fun _ ↦ true))

@[simp] lemma dominantOpenSelection_good :
    dominantOpenSelection goodTriple.2.2 = fullSelection goodTriple.2.2 := by
  ext e
  simp [dominantOpenSelection, goodTriple, fullSelection]

@[simp] lemma dominantOpenSelection_enclosedBad :
    dominantOpenSelection enclosedBadTriple.2.2 =
      fullSelection enclosedBadTriple.2.2 := by
  ext e
  simp [dominantOpenSelection, enclosedBadTriple, fullSelection]

@[simp] lemma dominantOpenSelection_unenclosedBad :
    dominantOpenSelection testTriple.2.2 = emptySelection testTriple.2.2 := by
  ext e
  simp [dominantOpenSelection, testTriple, emptySelection]

lemma adaptiveSwap_dominantOpen_good :
    adaptiveSwap dominantOpenSelection goodTriple = goodTriple := by
  change swapInside (dominantOpenSelection goodTriple.2.2) goodTriple = goodTriple
  rw [dominantOpenSelection_good]
  exact adaptiveSwap_goodTriple

lemma adaptiveSwap_dominantOpen_enclosedBad :
    adaptiveSwap dominantOpenSelection enclosedBadTriple =
      ((fun _ ↦ false), (fun _ ↦ true), (fun _ ↦ true)) := by
  change swapInside (dominantOpenSelection enclosedBadTriple.2.2)
    enclosedBadTriple = _
  rw [dominantOpenSelection_enclosedBad]
  exact adaptiveSwap_fullSelection enclosedBadTriple

lemma adaptiveSwap_dominantOpen_unenclosedBad :
    adaptiveSwap dominantOpenSelection testTriple = testTriple := by
  change swapInside (dominantOpenSelection testTriple.2.2) testTriple = testTriple
  rw [dominantOpenSelection_unenclosedBad]
  exact adaptiveSwap_emptySelection testTriple

/-- Fibre zero is enclosed and exactly invariant; fibre one is enclosed and
has total interchange defect one; fibre two is nonenclosed and exactly
invariant. -/
def threeFibreLaw : Fin 3 → PMF (Triple Unit)
  | 0 => PMF.pure goodTriple
  | 1 => PMF.pure enclosedBadTriple
  | 2 => PMF.pure testTriple

/-- The sharp component defect certificate: only the enclosed bad fibre needs
unit error. -/
def threeFibreError : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 0

/-- The actual normalized dependent joint law with arbitrary latent weights. -/
noncomputable def threeFibreJointLaw (τ : PMF (Fin 3)) : PMF (Triple Unit) :=
  τ.bind threeFibreLaw

/-- The real latent weights sum to one. -/
lemma threeFibre_toReal_sum (τ : PMF (Fin 3)) :
    (τ 0).toReal + (τ 1).toReal + (τ 2).toReal = 1 := by
  have hfin : (∑ i : Fin 3, τ i) = 1 :=
    (hasSum_fintype (fun i : Fin 3 ↦ τ i)).unique τ.hasSum_coe_one
  have h : (∑ i : Fin 3, (τ i).toReal) = 1 := by
    calc
      (∑ i : Fin 3, (τ i).toReal) = (∑ i : Fin 3, τ i).toReal :=
        (ENNReal.toReal_sum (fun i _ ↦ τ.apply_ne_top i)).symm
      _ = 1 := by rw [hfin]; simp
  simpa only [Fin.sum_univ_three] using h

lemma threeFibreLaw_defect (i : Fin 3) (B : Set (Triple Unit))
    (_hB : MeasurableSet B) :
    |(threeFibreLaw i).toMeasure.real B -
      (Measure.map (adaptiveSwap dominantOpenSelection)
        (threeFibreLaw i).toMeasure).real B| ≤ threeFibreError i := by
  fin_cases i
  · change |(PMF.pure goodTriple).toMeasure.real B -
      (Measure.map (adaptiveSwap dominantOpenSelection)
        (PMF.pure goodTriple).toMeasure).real B| ≤ 0
    rw [PMF.toMeasure_map _ _ (measurable_of_finite _)]
    simp only [PMF.map, PMF.pure_bind, Function.comp_apply,
      adaptiveSwap_dominantOpen_good, sub_self, abs_zero]
    norm_num
  · exact abs_measureReal_sub_map_le_one _ _ (measurable_of_finite _) B
  · change |(PMF.pure testTriple).toMeasure.real B -
      (Measure.map (adaptiveSwap dominantOpenSelection)
        (PMF.pure testTriple).toMeasure).real B| ≤ 0
    rw [PMF.toMeasure_map _ _ (measurable_of_finite _)]
    simp only [PMF.map, PMF.pure_bind, Function.comp_apply,
      adaptiveSwap_dominantOpen_unenclosedBad, sub_self, abs_zero]
    norm_num

lemma goodLaw_dominantOpen_nonenclosed :
    (PMF.pure goodTriple).toMeasure.real
      (supportEnclosure {()} dominantOpenSelection)ᶜ = 0 := by
  simp [Measure.real, PMF.toMeasure_pure, supportEnclosure,
    dominantOpenSelection, goodTriple]

lemma enclosedBadLaw_firstOpen :
    (PMF.pure enclosedBadTriple).toMeasure.real (firstEvent openAtUnit) = 1 := by
  simp [Measure.real, PMF.toMeasure_pure, firstEvent, openAtUnit,
    enclosedBadTriple]

lemma enclosedBadLaw_secondOpen :
    (PMF.pure enclosedBadTriple).toMeasure.real (secondEvent openAtUnit) = 0 := by
  simp [Measure.real, PMF.toMeasure_pure, secondEvent, openAtUnit,
    enclosedBadTriple]

lemma enclosedBadLaw_nonenclosed :
    (PMF.pure enclosedBadTriple).toMeasure.real
      (supportEnclosure {()} dominantOpenSelection)ᶜ = 0 := by
  simp [Measure.real, PMF.toMeasure_pure, supportEnclosure,
    dominantOpenSelection, enclosedBadTriple]

lemma unenclosedBadLaw_firstOpen :
    (PMF.pure testTriple).toMeasure.real (firstEvent openAtUnit) = 1 := by
  exact badLaw_firstOpen

lemma unenclosedBadLaw_secondOpen :
    (PMF.pure testTriple).toMeasure.real (secondEvent openAtUnit) = 0 := by
  exact badLaw_secondOpen

lemma unenclosedBadLaw_nonenclosed :
    (PMF.pure testTriple).toMeasure.real
      (supportEnclosure {()} dominantOpenSelection)ᶜ = 1 := by
  simp [Measure.real, PMF.toMeasure_pure, supportEnclosure,
    dominantOpenSelection, testTriple]

/-- All three fibres have first candidate open, so the mixed first mass is one. -/
theorem threeFibreJointLaw_firstOpen (τ : PMF (Fin 3)) :
    (threeFibreJointLaw τ).toMeasure.real (firstEvent openAtUnit) = 1 := by
  rw [threeFibreJointLaw, measureReal_bind_apply _ _ MeasurableSet.of_discrete,
    tsum_fintype, Fin.sum_univ_three]
  simp only [threeFibreLaw, goodLaw_firstOpen, enclosedBadLaw_firstOpen,
    unenclosedBadLaw_firstOpen, mul_one]
  exact threeFibre_toReal_sum τ

/-- Only the invariant good fibre has second candidate open. -/
theorem threeFibreJointLaw_secondOpen (τ : PMF (Fin 3)) :
    (threeFibreJointLaw τ).toMeasure.real (secondEvent openAtUnit) =
      (τ 0).toReal := by
  rw [threeFibreJointLaw, measureReal_bind_apply _ _ MeasurableSet.of_discrete,
    tsum_fintype, Fin.sum_univ_three]
  simp [threeFibreLaw, goodLaw_secondOpen, enclosedBadLaw_secondOpen,
    unenclosedBadLaw_secondOpen]

/-- Nonenclosure is carried exactly by the third fibre. -/
theorem threeFibreJointLaw_nonenclosed (τ : PMF (Fin 3)) :
    (threeFibreJointLaw τ).toMeasure.real
      (supportEnclosure {()} dominantOpenSelection)ᶜ = (τ 2).toReal := by
  rw [threeFibreJointLaw, measureReal_bind_apply _ _ MeasurableSet.of_discrete,
    tsum_fintype, Fin.sum_univ_three]
  simp [threeFibreLaw, goodLaw_dominantOpen_nonenclosed,
    enclosedBadLaw_nonenclosed, unenclosedBadLaw_nonenclosed]

/-- The latent-weighted defect certificate is exactly the second latent weight. -/
theorem threeFibreJointLaw_weightedError (τ : PMF (Fin 3)) :
    (∑' i, (τ i).toReal * threeFibreError i) = (τ 1).toReal := by
  rw [tsum_fintype, Fin.sum_univ_three]
  simp [threeFibreError]

/-- The enclosed-bad singleton has original mass exactly its latent weight. -/
lemma threeFibreJointLaw_enclosedBad_mass (τ : PMF (Fin 3)) :
    (threeFibreJointLaw τ).toMeasure.real {enclosedBadTriple} = (τ 1).toReal := by
  rw [threeFibreJointLaw, measureReal_bind_apply _ _ MeasurableSet.of_discrete,
    tsum_fintype, Fin.sum_univ_three]
  simp [threeFibreLaw, Measure.real, PMF.toMeasure_pure,
    goodTriple, enclosedBadTriple, testTriple, Prod.ext_iff, funext_iff]

/-- Interchange moves every originally enclosed-bad atom away, and no other
fibre maps to that atom. -/
lemma threeFibreJointLaw_mapped_enclosedBad_mass (τ : PMF (Fin 3)) :
    (Measure.map (adaptiveSwap dominantOpenSelection)
      (threeFibreJointLaw τ).toMeasure).real {enclosedBadTriple} = 0 := by
  rw [threeFibreJointLaw, PMF.toMeasure_map _ _ (measurable_of_finite _),
    PMF.map_bind, measureReal_bind_apply _ _ MeasurableSet.of_discrete,
    tsum_fintype, Fin.sum_univ_three]
  simp only [threeFibreLaw, PMF.map, PMF.pure_bind, Function.comp_apply,
    adaptiveSwap_dominantOpen_good, adaptiveSwap_dominantOpen_enclosedBad,
    adaptiveSwap_dominantOpen_unenclosedBad]
  simp [Measure.real, PMF.toMeasure_pure, goodTriple, enclosedBadTriple,
    testTriple, Prod.ext_iff, funext_iff]

/-- The weighted defect is attained by the actual mixed pushforward defect on
an explicit singleton, so the unit component certificate is not lossy. -/
theorem threeFibreJointLaw_map_defect_attained (τ : PMF (Fin 3)) :
    |(threeFibreJointLaw τ).toMeasure.real {enclosedBadTriple} -
      (Measure.map (adaptiveSwap dominantOpenSelection)
        (threeFibreJointLaw τ).toMeasure).real {enclosedBadTriple}| =
      ∑' i, (τ i).toReal * threeFibreError i := by
  rw [threeFibreJointLaw_enclosedBad_mass,
    threeFibreJointLaw_mapped_enclosedBad_mass,
    threeFibreJointLaw_weightedError]
  simpa only [sub_zero] using
    (abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ (τ 1).toReal))

/-- The general approximate stopped-mixture estimate, with every component
input supplied by the explicit three-fibre construction. -/
theorem threeFibreJointLaw_residual_add_weightedDefect_bound (τ : PMF (Fin 3)) :
    |(threeFibreJointLaw τ).toMeasure.real (firstEvent openAtUnit) -
      (threeFibreJointLaw τ).toMeasure.real (secondEvent openAtUnit)| ≤
    (threeFibreJointLaw τ).toMeasure.real
        (supportEnclosure {()} dominantOpenSelection)ᶜ +
      ∑' i, (τ i).toReal * threeFibreError i := by
  apply measureReal_abs_first_sub_second_le_nonenclosed_add_weightedDefect
    τ threeFibreLaw dominantOpenSelection threeFibreError
      (summable_weighted_error τ threeFibreError
        (by intro i; fin_cases i <;> norm_num [threeFibreError])
        (by intro i; fin_cases i <;> norm_num [threeFibreError]))
  · intro i B hB
    exact threeFibreLaw_defect i B hB
  · exact depends_openAtUnit

/-- **Joint sharpness for arbitrary latent weights.**  Both error mechanisms
can be active at once, and their sum is exactly attained. -/
theorem threeFibreJointLaw_residual_add_weightedDefect_sharp (τ : PMF (Fin 3)) :
    |(threeFibreJointLaw τ).toMeasure.real (firstEvent openAtUnit) -
      (threeFibreJointLaw τ).toMeasure.real (secondEvent openAtUnit)| =
    (threeFibreJointLaw τ).toMeasure.real
        (supportEnclosure {()} dominantOpenSelection)ᶜ +
      ∑' i, (τ i).toReal * threeFibreError i := by
  rw [threeFibreJointLaw_firstOpen, threeFibreJointLaw_secondOpen,
    threeFibreJointLaw_nonenclosed, threeFibreJointLaw_weightedError]
  have hsum := threeFibre_toReal_sum τ
  have heq : 1 - (τ 0).toReal = (τ 1).toReal + (τ 2).toReal := by
    linarith
  rw [heq, abs_of_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  exact add_comm _ _

/-- Concrete latent weights with both defect sources strictly positive. -/
noncomputable def witnessLatent : PMF (Fin 3) :=
  PMF.ofFintype
    (fun i ↦ if i = 0 then ((1 / 2 : NNReal) : ℝ≥0∞)
      else if i = 1 then ((1 / 3 : NNReal) : ℝ≥0∞)
      else ((1 / 6 : NNReal) : ℝ≥0∞))
    (by
      rw [Fin.sum_univ_three]
      have h : (1 / 2 : NNReal) + (1 / 3 : NNReal) + (1 / 6 : NNReal) = 1 := by
        norm_num
      change ((1 / 2 : NNReal) : ℝ≥0∞) + ((1 / 3 : NNReal) : ℝ≥0∞) +
        ((1 / 6 : NNReal) : ℝ≥0∞) = 1
      exact_mod_cast h)

@[simp] lemma witnessLatent_zero : witnessLatent 0 = 1 / 2 := by
  simp [witnessLatent]

@[simp] lemma witnessLatent_one : witnessLatent 1 = 1 / 3 := by
  simp [witnessLatent]

@[simp] lemma witnessLatent_two : witnessLatent 2 = 1 / 6 := by
  simp [witnessLatent]

/-- In the concrete instance the first/second masses are `1` and `1/2`. -/
theorem witness_secondOpen :
    (threeFibreJointLaw witnessLatent).toMeasure.real
      (secondEvent openAtUnit) = 1 / 2 := by
  rw [threeFibreJointLaw_secondOpen, witnessLatent_zero]
  norm_num

/-- The residual is strictly positive and exact. -/
theorem witness_nonenclosed :
    (threeFibreJointLaw witnessLatent).toMeasure.real
      (supportEnclosure {()} dominantOpenSelection)ᶜ = 1 / 6 := by
  rw [threeFibreJointLaw_nonenclosed, witnessLatent_two]
  norm_num

/-- The weighted interchange defect is also strictly positive and exact. -/
theorem witness_weightedError :
    (∑' i, (witnessLatent i).toReal * threeFibreError i) = 1 / 3 := by
  rw [threeFibreJointLaw_weightedError, witnessLatent_one]
  norm_num

/-- Both error sources are genuinely present in the numerical instance. -/
theorem witness_error_sources_positive :
    0 < (threeFibreJointLaw witnessLatent).toMeasure.real
        (supportEnclosure {()} dominantOpenSelection)ᶜ ∧
      0 < ∑' i, (witnessLatent i).toReal * threeFibreError i := by
  rw [witness_nonenclosed, witness_weightedError]
  constructor <;> norm_num

/-- The concrete bound is `1/6 + 1/3 = 1/2`, with both summands nonzero. -/
theorem witness_joint_sharp :
    |(threeFibreJointLaw witnessLatent).toMeasure.real (firstEvent openAtUnit) -
      (threeFibreJointLaw witnessLatent).toMeasure.real (secondEvent openAtUnit)| =
      1 / 2 := by
  rw [threeFibreJointLaw_residual_add_weightedDefect_sharp,
    witness_nonenclosed, witness_weightedError]
  norm_num

end FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.JointSharpness

#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.JointSharpness.threeFibreJointLaw_residual_add_weightedDefect_bound
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.JointSharpness.threeFibreJointLaw_residual_add_weightedDefect_sharp
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.JointSharpness.witness_nonenclosed
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.JointSharpness.witness_weightedError
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.JointSharpness.witness_joint_sharp
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.JointSharpness.threeFibreJointLaw_map_defect_attained
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.JointSharpness.witness_error_sources_positive
