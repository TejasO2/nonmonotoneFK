import FK.RepeatedOpenProjective

/-!
# The projective left law does not determine the exterior convention

This file identifies the two infinite candidate-left laws on the fixed
`RepeatedOpenProjective` space with the actual independent product of the
normalized free one-edge FK law.  It then exchanges only the two exterior
samples.  The resulting probability measure has exactly the same two left
pushforwards, but its exterior all-open mass is different.

The exterior-exchanged measure is not asserted to preserve the ordered finite
stage transports.  It is a counterexample to recovering a joint or exterior
law from the candidate-left law alone, not an infinite-volume FK/DLR model.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction

open FK FK.Finite FK.Finite.LabelledMultigraph
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.DependentMixture
open FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective
open FK.Finite.MarkovFactorization
open FK.InfiniteVolume.Scope

/-- Forget the second sample in every left coordinate. -/
def firstLeft : LeftInfinite → CandidateInfinite := fun x n => (x n).1

/-- Forget the first sample in every left coordinate. -/
def secondLeft : LeftInfinite → CandidateInfinite := fun x n => (x n).2

lemma measurable_firstLeft : Measurable firstLeft := by
  exact Measurable.of_eval fun n => measurable_fst.comp (measurable_pi_apply n)

lemma measurable_secondLeft : Measurable secondLeft := by
  exact Measurable.of_eval fun n => measurable_snd.comp (measurable_pi_apply n)

/-- The first marginal of one independent left pair is the normalized FK law. -/
lemma map_leftPairLaw_first :
    Measure.map Prod.fst leftPairLaw.toMeasure = oneEdgeLaw.toMeasure := by
  unfold leftPairLaw
  rw [independentProd_toMeasure_eq, Measure.map_fst_prod, measure_univ, one_smul]

/-- The second marginal of one independent left pair is the normalized FK law. -/
lemma map_leftPairLaw_second :
    Measure.map Prod.snd leftPairLaw.toMeasure = oneEdgeLaw.toMeasure := by
  unfold leftPairLaw
  rw [independentProd_toMeasure_eq, Measure.map_snd_prod, measure_univ, one_smul]

/-- The first candidate has the explicit infinite independent FK product law. -/
theorem map_infinitePi_firstLeft :
    Measure.map firstLeft (Measure.infinitePi (fun _ : ℕ => leftPairLaw.toMeasure)) =
      Measure.infinitePi (fun _ : ℕ => oneEdgeLaw.toMeasure) := by
  unfold firstLeft
  rw [Measure.infinitePi_map_pi (fun _ : ℕ => leftPairLaw.toMeasure)
    (fun _ : ℕ => measurable_fst)]
  simp only [map_leftPairLaw_first]

/-- The second candidate has the same explicit infinite independent FK product law. -/
theorem map_infinitePi_secondLeft :
    Measure.map secondLeft (Measure.infinitePi (fun _ : ℕ => leftPairLaw.toMeasure)) =
      Measure.infinitePi (fun _ : ℕ => oneEdgeLaw.toMeasure) := by
  unfold secondLeft
  rw [Measure.infinitePi_map_pi (fun _ : ℕ => leftPairLaw.toMeasure)
    (fun _ : ℕ => measurable_snd)]
  simp only [map_leftPairLaw_second]

/-- On the actual common measure, the first infinite left law is an explicit product. -/
theorem map_commonMeasure_firstCandidate_product :
    Measure.map firstCandidate commonMeasure =
      Measure.infinitePi (fun _ : ℕ => oneEdgeLaw.toMeasure) := by
  change Measure.map (firstLeft ∘ Prod.snd) commonMeasure = _
  rw [← Measure.map_map measurable_firstLeft measurable_snd, commonMeasure,
    Measure.map_snd_prod, measure_univ, one_smul, map_infinitePi_firstLeft]

/-- On the actual common measure, the second infinite left law is the same product. -/
theorem map_commonMeasure_secondCandidate_product :
    Measure.map secondCandidate commonMeasure =
      Measure.infinitePi (fun _ : ℕ => oneEdgeLaw.toMeasure) := by
  change Measure.map (secondLeft ∘ Prod.snd) commonMeasure = _
  rw [← Measure.map_map measurable_secondLeft measurable_snd, commonMeasure,
    Measure.map_snd_prod, measure_univ, one_smul, map_infinitePi_secondLeft]

/-- Exchange the two exterior samples, retaining the latent bit and every left coordinate. -/
def exteriorExchange : (Base × LeftInfinite) → (Base × LeftInfinite) :=
  Prod.map (Prod.map id Prod.swap) id

lemma measurable_exteriorExchange : Measurable exteriorExchange := by
  exact (measurable_id.prodMap measurable_swap).prodMap measurable_id

/-- The second probability law; only its exterior conventions have been exchanged. -/
noncomputable def exchangedMeasure : Measure (Base × LeftInfinite) :=
  Measure.map exteriorExchange commonMeasure

/-- The exterior-only exchange leaves the explicit first infinite left law unchanged. -/
theorem map_exchangedMeasure_firstCandidate_product :
    Measure.map firstCandidate exchangedMeasure =
      Measure.infinitePi (fun _ : ℕ => oneEdgeLaw.toMeasure) := by
  unfold exchangedMeasure
  rw [Measure.map_map measurable_firstCandidate measurable_exteriorExchange]
  exact map_commonMeasure_firstCandidate_product

/-- The exterior-only exchange also leaves the second infinite left law unchanged. -/
theorem map_exchangedMeasure_secondCandidate_product :
    Measure.map secondCandidate exchangedMeasure =
      Measure.infinitePi (fun _ : ℕ => oneEdgeLaw.toMeasure) := by
  unfold exchangedMeasure
  rw [Measure.map_map measurable_secondCandidate measurable_exteriorExchange]
  exact map_commonMeasure_secondCandidate_product

end FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction

#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction.map_commonMeasure_firstCandidate_product
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction.map_commonMeasure_secondCandidate_product
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction.map_exchangedMeasure_firstCandidate_product
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction.map_exchangedMeasure_secondCandidate_product


namespace FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction

open FK FK.Finite FK.Finite.LabelledMultigraph
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.DependentMixture
open FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective
open FK.Finite.MarkovFactorization
open FK.InfiniteVolume.Scope

/-- The first sampled exterior configuration. -/
def firstExterior : (Base × LeftInfinite) → latentRightG.Configuration :=
  fun z => z.1.2.1

/-- The second sampled exterior configuration. -/
def secondExterior : (Base × LeftInfinite) → latentRightG.Configuration :=
  fun z => z.1.2.2

lemma measurable_firstExterior : Measurable firstExterior := by
  exact measurable_fst.comp (measurable_snd.comp measurable_fst)

lemma measurable_secondExterior : Measurable secondExterior := by
  exact measurable_snd.comp (measurable_snd.comp measurable_fst)

lemma independentProd_map_first {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] (μ : PMF α) (ν : PMF β) :
    (independentProd μ ν).map Prod.fst = μ := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map Prod.fst (independentProd μ ν) (measurable_of_finite _),
    independentProd_toMeasure_eq, Measure.map_fst_prod, measure_univ, one_smul]

lemma independentProd_map_second {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] (μ : PMF α) (ν : PMF β) :
    (independentProd μ ν).map Prod.snd = ν := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map Prod.snd (independentProd μ ν) (measurable_of_finite _),
    independentProd_toMeasure_eq, Measure.map_snd_prod, measure_univ, one_smul]

/-- The first exterior law averaged over the shared latent boundary bit. -/
noncomputable def mixedFirstExteriorLaw : PMF latentRightG.Configuration :=
  latentLaw.bind rightFirstLaw

/-- The second exterior law averaged over the same shared latent boundary bit. -/
noncomputable def mixedSecondExteriorLaw : PMF latentRightG.Configuration :=
  latentLaw.bind rightSecondLaw

/-- Projection of the latent base law onto its first exterior sample. -/
lemma map_baseLaw_firstExterior :
    baseLaw.map (fun z => z.2.1) = mixedFirstExteriorLaw := by
  unfold baseLaw mixedFirstExteriorLaw
  rw [PMF.map_bind]
  congr 1
  funext b
  rw [PMF.map_comp]
  exact independentProd_map_first (rightFirstLaw b) (rightSecondLaw b)

/-- Projection of the latent base law onto its second exterior sample. -/
lemma map_baseLaw_secondExterior :
    baseLaw.map (fun z => z.2.2) = mixedSecondExteriorLaw := by
  unfold baseLaw mixedSecondExteriorLaw
  rw [PMF.map_bind]
  congr 1
  funext b
  rw [PMF.map_comp]
  exact independentProd_map_second (rightFirstLaw b) (rightSecondLaw b)

/-- Exact first exterior marginal on the fixed common measure. -/
theorem map_commonMeasure_firstExterior :
    Measure.map firstExterior commonMeasure = mixedFirstExteriorLaw.toMeasure := by
  change Measure.map ((fun z : Base => z.2.1) ∘ Prod.fst) commonMeasure = _
  rw [← Measure.map_map (measurable_of_finite _) measurable_fst, commonMeasure,
    Measure.map_fst_prod, measure_univ, one_smul,
    PMF.toMeasure_map _ _ (measurable_of_finite _), map_baseLaw_firstExterior]

/-- Exact second exterior marginal on the fixed common measure. -/
theorem map_commonMeasure_secondExterior :
    Measure.map secondExterior commonMeasure = mixedSecondExteriorLaw.toMeasure := by
  change Measure.map ((fun z : Base => z.2.2) ∘ Prod.fst) commonMeasure = _
  rw [← Measure.map_map (measurable_of_finite _) measurable_fst, commonMeasure,
    Measure.map_fst_prod, measure_univ, one_smul,
    PMF.toMeasure_map _ _ (measurable_of_finite _), map_baseLaw_secondExterior]

/-- After exchanging the exterior samples, the old first exterior has the old second law. -/
theorem map_exchangedMeasure_firstExterior :
    Measure.map firstExterior exchangedMeasure = mixedSecondExteriorLaw.toMeasure := by
  unfold exchangedMeasure
  rw [Measure.map_map measurable_firstExterior measurable_exteriorExchange]
  exact map_commonMeasure_secondExterior

/-- After exchanging the exterior samples, the old second exterior has the old first law. -/
theorem map_exchangedMeasure_secondExterior :
    Measure.map secondExterior exchangedMeasure = mixedFirstExteriorLaw.toMeasure := by
  unfold exchangedMeasure
  rw [Measure.map_map measurable_secondExterior measurable_exteriorExchange]
  exact map_commonMeasure_firstExterior

/-- The wholly open configuration of the two exterior one-edge components. -/
abbrev rightAllOpen : latentRightG.Configuration :=
  joinConfig exteriorG.allOpen exteriorG.allOpen

lemma rightFirstLaw_false_allOpen :
    rightFirstLaw false rightAllOpen = (1 / 3 : NNReal) := by
  change (latentRightG.fkPMF (q := 1 / 2) (p := 1 / 2)
    (by norm_num) (by norm_num)
    (sumBoundary exteriorG.wiredBoundary exteriorG.freeBoundary)) rightAllOpen = _
  rw [fkPMF_disjointSum_join]
  simp only [oneEdge_wired_allOpen_mass_half, oneEdge_free_allOpen_mass_half]
  norm_cast
  norm_num

lemma rightFirstLaw_true_allOpen :
    rightFirstLaw true rightAllOpen = (4 / 9 : NNReal) := by
  change (latentRightG.fkPMF (q := 1 / 2) (p := 1 / 2)
    (by norm_num) (by norm_num)
    (sumBoundary exteriorG.freeBoundary exteriorG.freeBoundary)) rightAllOpen = _
  rw [fkPMF_disjointSum_join]
  simp only [oneEdge_free_allOpen_mass_half]
  norm_cast
  norm_num

lemma rightSecondLaw_false_allOpen :
    rightSecondLaw false rightAllOpen = (1 / 4 : NNReal) := by
  change (latentRightG.fkPMF (q := 1 / 2) (p := 1 / 2)
    (by norm_num) (by norm_num)
    (sumBoundary exteriorG.wiredBoundary exteriorG.wiredBoundary)) rightAllOpen = _
  rw [fkPMF_disjointSum_join]
  simp only [oneEdge_wired_allOpen_mass_half]
  norm_cast
  norm_num

lemma rightSecondLaw_true_allOpen :
    rightSecondLaw true rightAllOpen = (1 / 3 : NNReal) := by
  change (latentRightG.fkPMF (q := 1 / 2) (p := 1 / 2)
    (by norm_num) (by norm_num)
    (sumBoundary exteriorG.freeBoundary exteriorG.wiredBoundary)) rightAllOpen = _
  rw [fkPMF_disjointSum_join]
  simp only [oneEdge_free_allOpen_mass_half, oneEdge_wired_allOpen_mass_half]
  norm_cast
  norm_num

/-- Exact all-open atom of the first latent-averaged exterior law. -/
theorem mixedFirstExteriorLaw_allOpen :
    mixedFirstExteriorLaw rightAllOpen = (7 / 18 : NNReal) := by
  rw [mixedFirstExteriorLaw, PMF.bind_apply, tsum_bool]
  simp only [latentLaw_apply, rightFirstLaw_false_allOpen, rightFirstLaw_true_allOpen]
  norm_cast
  norm_num

/-- Exact all-open atom of the second latent-averaged exterior law. -/
theorem mixedSecondExteriorLaw_allOpen :
    mixedSecondExteriorLaw rightAllOpen = (7 / 24 : NNReal) := by
  rw [mixedSecondExteriorLaw, PMF.bind_apply, tsum_bool]
  simp only [latentLaw_apply, rightSecondLaw_false_allOpen, rightSecondLaw_true_allOpen]
  norm_cast
  norm_num

end FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction

#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction.map_commonMeasure_firstExterior
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction.map_exchangedMeasure_firstExterior
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction.mixedFirstExteriorLaw_allOpen
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction.mixedSecondExteriorLaw_allOpen


namespace FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction

open FK FK.Finite FK.Finite.LabelledMultigraph
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.DependentMixture
open FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective
open FK.Finite.MarkovFactorization

/-- The exterior-exchanged law is a genuine probability measure. -/
instance : IsProbabilityMeasure exchangedMeasure := by
  unfold exchangedMeasure
  infer_instance

/-- The actual common law gives the first exterior all-open cylinder mass `7/18`. -/
theorem commonMeasure_firstExterior_allOpen :
    commonMeasure (firstExterior ⁻¹' {rightAllOpen}) = ((7 / 18 : NNReal) : ℝ≥0∞) := by
  rw [← Measure.map_apply measurable_firstExterior (measurableSet_singleton _),
    map_commonMeasure_firstExterior,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    mixedFirstExteriorLaw_allOpen]

/-- After exterior exchange, that same inverse-image cylinder has mass `7/24`. -/
theorem exchangedMeasure_firstExterior_allOpen :
    exchangedMeasure (firstExterior ⁻¹' {rightAllOpen}) = ((7 / 24 : NNReal) : ℝ≥0∞) := by
  rw [← Measure.map_apply measurable_firstExterior (measurableSet_singleton _),
    map_exchangedMeasure_firstExterior,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    mixedSecondExteriorLaw_allOpen]

/-- The exact positive exterior discrepancy is `7/72`. -/
theorem firstExterior_allOpen_gap :
    commonMeasure (firstExterior ⁻¹' {rightAllOpen}) =
      exchangedMeasure (firstExterior ⁻¹' {rightAllOpen}) + ((7 / 72 : NNReal) : ℝ≥0∞) := by
  rw [commonMeasure_firstExterior_allOpen, exchangedMeasure_firstExterior_allOpen]
  norm_cast
  norm_num

/-- The probability measures are distinct, although their two left laws agree. -/
theorem commonMeasure_ne_exchangedMeasure : commonMeasure ≠ exchangedMeasure := by
  intro h
  have hm : ((7 / 18 : NNReal) : ℝ≥0∞) = ((7 / 24 : NNReal) : ℝ≥0∞) := by
    calc
      _ = commonMeasure (firstExterior ⁻¹' {rightAllOpen}) :=
        commonMeasure_firstExterior_allOpen.symm
      _ = exchangedMeasure (firstExterior ⁻¹' {rightAllOpen}) := by rw [h]
      _ = _ := exchangedMeasure_firstExterior_allOpen
  have hm' : (7 / 18 : NNReal) = 7 / 24 := ENNReal.coe_injective hm
  norm_num at hm'

/-- **Left-product nonidentification.** Both probability measures have both
explicit normalized independent infinite left product laws, yet they differ on
an actual exterior cylinder.  This does not assert that `exchangedMeasure`
preserves the ordered finite-stage triples or is an infinite-volume FK law. -/
theorem same_left_product_different_exterior :
    Measure.map firstCandidate commonMeasure =
        Measure.infinitePi (fun _ : ℕ => oneEdgeLaw.toMeasure) ∧
      Measure.map secondCandidate commonMeasure =
        Measure.infinitePi (fun _ : ℕ => oneEdgeLaw.toMeasure) ∧
      Measure.map firstCandidate exchangedMeasure =
        Measure.infinitePi (fun _ : ℕ => oneEdgeLaw.toMeasure) ∧
      Measure.map secondCandidate exchangedMeasure =
        Measure.infinitePi (fun _ : ℕ => oneEdgeLaw.toMeasure) ∧
      commonMeasure (firstExterior ⁻¹' {rightAllOpen}) = ((7 / 18 : NNReal) : ℝ≥0∞) ∧
      exchangedMeasure (firstExterior ⁻¹' {rightAllOpen}) = ((7 / 24 : NNReal) : ℝ≥0∞) ∧
      commonMeasure ≠ exchangedMeasure := by
  refine ⟨map_commonMeasure_firstCandidate_product,
    map_commonMeasure_secondCandidate_product,
    map_exchangedMeasure_firstCandidate_product,
    map_exchangedMeasure_secondCandidate_product,
    commonMeasure_firstExterior_allOpen, exchangedMeasure_firstExterior_allOpen,
    commonMeasure_ne_exchangedMeasure⟩

end FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction

#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction.commonMeasure_firstExterior_allOpen
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction.exchangedMeasure_firstExterior_allOpen
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction.firstExterior_allOpen_gap
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction.commonMeasure_ne_exchangedMeasure
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction.same_left_product_different_exterior
