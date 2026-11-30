import FK.StoppedFKAssembly

/-!
# Dependent boundary mixtures with exact stopped FK interchange

A probability mixture of invariant finite joint laws need not have independent
candidate marginals. Nevertheless, every mixture component can satisfy the
same dominant-selected regional interchange, and then so does the mixture.
The normalized stopped-history identities therefore extend beyond the
independent product--join coupling.

The concrete instance uses three disconnected one-edge components, always at
`q = p = 1/2`. The selected component is free. A common latent bit switches
the second component between free and wired for both candidates; the remaining
exterior is free for the first candidate and wired for the second. Thus every
component has the established regional interchange, while the mixed candidates
are dependent and the mixed sources are not full-swap exchangeable.

This is a finite, three-component FK-boundary mixture. The mixed laws are not
asserted to be a single FK law with one boundary setoid. It is not an
infinite-volume DLR, source-uniqueness, or arbitrary-coupling theorem.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FK.Disagreement.StoppedFKAssembly.DependentMixture

open FK FK.Finite FK.Finite.LabelledMultigraph
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.StoppedFKAssembly
open FKLimit.JointStoppedRegion

universe u v

variable {E : Type u} [Fintype E]

omit [Fintype E] in
/-- Regional interchange passes through an arbitrary PMF mixture. Conditional
independence is not used: the mixing index is shared by the two candidates. -/
theorem map_stoppedSwap_bind {ι : Type v} (τ : PMF ι)
    (L : ι → PMF (Triple E)) (U : FKLimit.Configuration E → Finset E)
    (hL : ∀ i, (L i).map (adaptiveSwap U) = L i) :
    (τ.bind L).map (adaptiveSwap U) = τ.bind L := by
  rw [PMF.map_bind]
  congr 1
  funext i
  exact hL i

/-- Measure-preserving form of mixture interchange. -/
theorem measurePreserving_stoppedSwap_bind {ι : Type v} (τ : PMF ι)
    (L : ι → PMF (Triple E)) (U : FKLimit.Configuration E → Finset E)
    (hL : ∀ i, (L i).map (adaptiveSwap U) = L i) :
    MeasurePreserving (adaptiveSwap U) (τ.bind L).toMeasure (τ.bind L).toMeasure := by
  refine ⟨measurable_of_finite _, ?_⟩
  rw [PMF.toMeasure_map _ _ (measurable_of_finite _), map_stoppedSwap_bind τ L U hL]

/-- Exact normalized stopped-fibre candidate equality for any invariant
mixture. Null fibres use the standard zero conditional-law convention. -/
theorem historyCond_first_eq_second_bind {ι : Type v} (τ : PMF ι)
    (L : ι → PMF (Triple E)) (T : ℕ → FKLimit.Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n))
    (hL : ∀ i n, (L i).map (adaptiveSwap (T n)) = L i)
    (n : ℕ) (h : Triple E) {S : Finset E} {A : Set (FKLimit.Configuration E)}
    (hAS : FKLimit.DependsOnCoordinates A S) (henclose : S ⊆ T n h.1) :
    historyCond (τ.bind L).toMeasure (history T n) h (firstEvent A) =
      historyCond (τ.bind L).toMeasure (history T n) h (secondEvent A) := by
  exact historyCond_first_eq_second_of_adaptiveSwap (τ.bind L).toMeasure T hT n
    (measurePreserving_stoppedSwap_bind τ L (T n) (fun i => hL i n)) h hAS henclose

/-- The whole normalized stopped conditional law, not only its enclosed
cylinder masses, is interchange invariant for a mixture. -/
theorem map_adaptiveSwap_historyCond_bind {ι : Type v} (τ : PMF ι)
    (L : ι → PMF (Triple E)) (T : ℕ → FKLimit.Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n))
    (hL : ∀ i n, (L i).map (adaptiveSwap (T n)) = L i)
    (n : ℕ) (h : Triple E) :
    Measure.map (adaptiveSwap (T n))
        (historyCond (τ.bind L).toMeasure (history T n) h) =
      historyCond (τ.bind L).toMeasure (history T n) h := by
  exact map_adaptiveSwap_historyCond (τ.bind L).toMeasure T hT n
    (measurePreserving_stoppedSwap_bind τ L (T n) (fun i => hL i n)) h

/-- A sequence of componentwise invariant selections supplies the public
stopped-agreement premise for the mixed probability law. -/
theorem cofinalJointStoppedAgreement_bind {ι : Type v} (τ : PMF ι)
    (L : ι → PMF (Triple E)) (T : ℕ → FKLimit.Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n))
    (hL : ∀ i n, (L i).map (adaptiveSwap (T n)) = L i) :
    CofinalJointStoppedAgreement
      (⟨(τ.bind L).toMeasure, inferInstance⟩ : ProbabilityMeasure (Triple E)) T := by
  exact cofinalJointStoppedAgreement_of_adaptiveSwap (τ.bind L) T hT
    (fun n => measurePreserving_stoppedSwap_bind τ L (T n) (fun i => hL i n))

end FK.Disagreement.StoppedFKAssembly.DependentMixture

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.DependentMixture

open FK FK.Finite FK.Finite.LabelledMultigraph
open FK.Finite.MarkovFactorization FK.RegionSeal
open FK.InfiniteVolume.NoncoherentCounterexample
open FK.InfiniteVolume.Scope
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FKLimit.JointStoppedKernel.StoppedFKAssembly
open FKLimit.JointStoppedRegion
open FK.Disagreement.StoppedFKAssembly
open FK.Disagreement.StoppedFKAssembly.DependentMixture
open FK.Disagreement.FiniteFibre

/-- The two unswitched components, connected in the fixed order
`(latent component, exterior component)`. -/
abbrev latentRightG := disjointSum exteriorG exteriorG

/-- Three disconnected one-edge components. Only the leftmost one is selected
for interchange. -/
abbrev ambientG := disjointSum interiorG latentRightG

/-- Ordered candidates and their exact Boolean join on the three components. -/
abbrev Joint := Triple ambientG.Edge

/-- A fair latent boundary convention, shared by both candidates. -/
noncomputable def latentLaw : PMF Bool :=
  PMF.ofFintype (fun _ => 1 / 2) (by
    simpa only [Fintype.sum_bool, one_div, two_mul] using ENNReal.inv_two_add_inv_two)

/-- The latent component is wired at `false` and free at `true`. -/
abbrev latentBoundary : Bool → exteriorG.BoundaryPartition
  | false => exteriorG.wiredBoundary
  | true => exteriorG.freeBoundary

/-- First candidate: the latent component and a free exterior. -/
abbrev firstRightBoundary (b : Bool) : latentRightG.BoundaryPartition :=
  sumBoundary (latentBoundary b) exteriorG.freeBoundary

/-- Second candidate: the same latent component and a wired exterior. -/
abbrev secondRightBoundary (b : Bool) : latentRightG.BoundaryPartition :=
  sumBoundary (latentBoundary b) exteriorG.wiredBoundary

/-- An actual normalized FK source at the fixed parameters `q = p = 1/2`.
The selected left component is free. -/
noncomputable def firstLaw (b : Bool) : PMF ambientG.Configuration :=
  ambientG.fkPMF (q := 1 / 2) (p := 1 / 2) (by norm_num) (by norm_num)
    (sumBoundary interiorG.freeBoundary (firstRightBoundary b))

/-- The second actual FK source at the same parameters and with the same
latent boundary, but with its exterior wired. -/
noncomputable def secondLaw (b : Bool) : PMF ambientG.Configuration :=
  ambientG.fkPMF (q := 1 / 2) (p := 1 / 2) (by norm_num) (by norm_num)
    (sumBoundary interiorG.freeBoundary (secondRightBoundary b))

/-- The independent product--join law conditional on the latent bit. -/
noncomputable def componentLaw (b : Bool) : PMF Joint :=
  law (firstLaw b) (secondLaw b)

/-- The dependently coupled candidates after averaging the common latent
boundary. The third coordinate is still the exact pointwise Boolean join. -/
noncomputable def mixedLaw : PMF Joint := latentLaw.bind componentLaw

/-- The first mixed candidate marginal. -/
noncomputable def mixedFirst : PMF ambientG.Configuration := latentLaw.bind firstLaw

/-- The second mixed candidate marginal. -/
noncomputable def mixedSecond : PMF ambientG.Configuration := latentLaw.bind secondLaw

/-- The all-open configuration of the three-component graph. -/
abbrev openConfig : ambientG.Configuration :=
  joinConfig interiorG.allOpen (joinConfig exteriorG.allOpen exteriorG.allOpen)

/-- The point whose three coordinates are all open. -/
abbrev openTriple : Joint := (openConfig, openConfig, openConfig)

lemma dominant_openConfig : dominant openConfig openConfig = openConfig := by
  funext e
  cases e with
  | inl e => rfl
  | inr e => cases e <;> rfl

@[simp] lemma latentLaw_apply (b : Bool) :
    latentLaw b = ((1 / 2 : NNReal) : ℝ≥0∞) := by
  have h : latentLaw b = (1 / 2 : ℝ≥0∞) := rfl
  rw [h]
  norm_cast
  norm_num

lemma firstLaw_false_open : firstLaw false openConfig = (2 / 9 : NNReal) := by
  change (ambientG.fkPMF (q := 1 / 2) (p := 1 / 2) (by norm_num) (by norm_num)
    (sumBoundary interiorG.freeBoundary
      (sumBoundary exteriorG.wiredBoundary exteriorG.freeBoundary))) openConfig = _
  rw [fkPMF_disjointSum_join, fkPMF_disjointSum_join]
  simp only [oneEdge_free_allOpen_mass_half, oneEdge_wired_allOpen_mass_half]
  norm_cast
  norm_num

lemma secondLaw_false_open : secondLaw false openConfig = (1 / 6 : NNReal) := by
  change (ambientG.fkPMF (q := 1 / 2) (p := 1 / 2) (by norm_num) (by norm_num)
    (sumBoundary interiorG.freeBoundary
      (sumBoundary exteriorG.wiredBoundary exteriorG.wiredBoundary))) openConfig = _
  rw [fkPMF_disjointSum_join, fkPMF_disjointSum_join]
  simp only [oneEdge_free_allOpen_mass_half, oneEdge_wired_allOpen_mass_half]
  norm_cast
  norm_num

lemma firstLaw_true_open : firstLaw true openConfig = (8 / 27 : NNReal) := by
  change (ambientG.fkPMF (q := 1 / 2) (p := 1 / 2) (by norm_num) (by norm_num)
    (sumBoundary interiorG.freeBoundary
      (sumBoundary exteriorG.freeBoundary exteriorG.freeBoundary))) openConfig = _
  rw [fkPMF_disjointSum_join, fkPMF_disjointSum_join]
  simp only [oneEdge_free_allOpen_mass_half]
  norm_cast
  norm_num

lemma secondLaw_true_open : secondLaw true openConfig = (2 / 9 : NNReal) := by
  change (ambientG.fkPMF (q := 1 / 2) (p := 1 / 2) (by norm_num) (by norm_num)
    (sumBoundary interiorG.freeBoundary
      (sumBoundary exteriorG.freeBoundary exteriorG.wiredBoundary))) openConfig = _
  rw [fkPMF_disjointSum_join, fkPMF_disjointSum_join]
  simp only [oneEdge_free_allOpen_mass_half, oneEdge_wired_allOpen_mass_half]
  norm_cast
  norm_num

/-- Conditional on either latent boundary, the canonical left-component
interchange preserves the actual FK product--join law. -/
lemma componentLaw_map_stoppedSwap (b : Bool) :
    (componentLaw b).map (stoppedSwap (leftSelection interiorG latentRightG)) =
      componentLaw b := by
  unfold componentLaw firstLaw secondLaw
  exact map_stoppedSwap_law (leftSelection interiorG latentRightG)
    (sumBoundary interiorG.freeBoundary (firstRightBoundary b))
    (sumBoundary interiorG.freeBoundary (secondRightBoundary b))
    (by norm_num) (by norm_num) (by norm_num)
    (sealedSelection_leftSelection interiorG latentRightG)
    (freeSelection_sumBoundary_left interiorG.freeBoundary (firstRightBoundary b)
      (fun _ _ h => h))
    (freeSelection_sumBoundary_left interiorG.freeBoundary (secondRightBoundary b)
      (fun _ _ h => h))

/-- **Regional interchange survives dependence induced by the common latent
boundary, at fixed FK parameters.** -/
theorem mixedLaw_map_stoppedSwap :
    mixedLaw.map (stoppedSwap (leftSelection interiorG latentRightG)) = mixedLaw := by
  exact map_stoppedSwap_bind latentLaw componentLaw
    (fun η => regionLabels (G := ambientG) (leftSelection interiorG latentRightG η))
    componentLaw_map_stoppedSwap

@[simp] lemma mixedLaw_map_first : mixedLaw.map Prod.fst = mixedFirst := by
  unfold mixedLaw mixedFirst
  rw [PMF.map_bind]
  congr 1
  funext b
  exact law_map_first _ _

@[simp] lemma mixedLaw_map_second : mixedLaw.map (fun z => z.2.1) = mixedSecond := by
  unfold mixedLaw mixedSecond
  rw [PMF.map_bind]
  congr 1
  funext b
  exact law_map_second _ _

/-- The common deterministic finite selection used by the stopped history. -/
def selection : ℕ → ambientG.Configuration → Finset ambientG.Edge :=
  fun _ η => regionLabels (G := ambientG) (leftSelection interiorG latentRightG η)

lemma measurable_selection (n : ℕ) : Measurable (selection n) := measurable_of_finite _

lemma measurePreserving_mixedLaw (n : ℕ) :
    MeasurePreserving (adaptiveSwap (selection n)) mixedLaw.toMeasure mixedLaw.toMeasure := by
  change MeasurePreserving (stoppedSwap (leftSelection interiorG latentRightG))
    mixedLaw.toMeasure mixedLaw.toMeasure
  refine ⟨measurable_of_finite _, ?_⟩
  rw [PMF.toMeasure_map _ _ (measurable_of_finite _), mixedLaw_map_stoppedSwap]

/-- Complete normalized stopped-history invariance in the dependent model. -/
theorem mixed_map_adaptiveSwap_historyCond (n : ℕ) (h : Joint) :
    Measure.map (adaptiveSwap (selection n))
        (historyCond mixedLaw.toMeasure (history selection n) h) =
      historyCond mixedLaw.toMeasure (history selection n) h := by
  exact map_adaptiveSwap_historyCond mixedLaw.toMeasure selection measurable_selection n
    (measurePreserving_mixedLaw n) h

/-- Exact candidate masses on every cylinder enclosed by the selected region,
on attained and null stopped-history fibres alike. -/
theorem mixed_historyCond_first_eq_second (n : ℕ) (h : Joint)
    {S : Finset ambientG.Edge} {A : Set ambientG.Configuration}
    (hAS : FKLimit.DependsOnCoordinates A S) (henclose : S ⊆ selection n h.1) :
    historyCond mixedLaw.toMeasure (history selection n) h (firstEvent A) =
      historyCond mixedLaw.toMeasure (history selection n) h (secondEvent A) := by
  exact historyCond_first_eq_second_of_adaptiveSwap mixedLaw.toMeasure selection
    measurable_selection n (measurePreserving_mixedLaw n) h hAS henclose

/-- The dependent mixture supplies the actual public stopped-agreement
premise, without conditional independence of its marginals. -/
theorem mixed_cofinalJointStoppedAgreement :
    CofinalJointStoppedAgreement
      (⟨mixedLaw.toMeasure, inferInstance⟩ : ProbabilityMeasure Joint) selection := by
  exact cofinalJointStoppedAgreement_of_adaptiveSwap mixedLaw selection
    measurable_selection measurePreserving_mixedLaw

lemma componentLaw_openTriple (b : Bool) :
    componentLaw b openTriple = firstLaw b openConfig * secondLaw b openConfig := by
  simp [componentLaw, law_apply, dominant_openConfig]

/-- Exact mixed marginal mass at the global all-open configuration. -/
theorem mixedFirst_open : mixedFirst openConfig = (7 / 27 : NNReal) := by
  rw [mixedFirst, PMF.bind_apply, tsum_bool]
  simp only [latentLaw_apply, firstLaw_false_open, firstLaw_true_open]
  norm_cast
  norm_num

/-- The other candidate has a different all-open mass because its exterior is
wired in each latent regime. -/
theorem mixedSecond_open : mixedSecond openConfig = (7 / 36 : NNReal) := by
  rw [mixedSecond, PMF.bind_apply, tsum_bool]
  simp only [latentLaw_apply, secondLaw_false_open, secondLaw_true_open]
  norm_cast
  norm_num

/-- The mixed source laws remain distinct even though both use the same FK
parameters in each component. -/
theorem mixedFirst_ne_mixedSecond : mixedFirst ≠ mixedSecond := by
  intro h
  have hm := congrArg (fun P : PMF ambientG.Configuration => P openConfig) h
  rw [mixedFirst_open, mixedSecond_open] at hm
  have hm' : (7 / 27 : NNReal) = 7 / 36 := ENNReal.coe_injective hm
  norm_num at hm'

/-- Exact joint mass at the all-open ordered triple. -/
theorem mixedLaw_openTriple : mixedLaw openTriple = (25 / 486 : NNReal) := by
  rw [mixedLaw, PMF.bind_apply, tsum_bool]
  simp only [latentLaw_apply, componentLaw_openTriple, firstLaw_false_open,
    firstLaw_true_open, secondLaw_false_open, secondLaw_true_open]
  norm_cast
  norm_num

/-- The independent product--join law with the same two mixed marginals would
assign mass `49/972` to the all-open triple. -/
theorem independentLaw_openTriple :
    law mixedFirst mixedSecond openTriple = (49 / 972 : NNReal) := by
  rw [law_apply]
  simp only [dominant_openConfig, ↓reduceIte, mixedFirst_open, mixedSecond_open]
  norm_cast
  norm_num

/-- The exact positive dependence defect at the all-open atom. -/
theorem openTriple_dependence_defect :
    mixedLaw openTriple = law mixedFirst mixedSecond openTriple + (1 / 972 : NNReal) := by
  rw [mixedLaw_openTriple, independentLaw_openTriple]
  norm_cast
  norm_num

/-- **Candidate dependence certificate.** The actual joint mass `25/486`
exceeds the independent product--join mass `49/972` by exactly `1/972`. Since
the two maps above identify the exact marginals, the mixed joint law is not the
independent product--join of its candidates. -/
theorem mixedLaw_ne_independentProductJoin :
    mixedLaw ≠ law mixedFirst mixedSecond := by
  intro h
  have hm := congrArg (fun P : PMF Joint => P openTriple) h
  rw [mixedLaw_openTriple, independentLaw_openTriple] at hm
  have hm' : (25 / 486 : NNReal) = 49 / 972 := ENNReal.coe_injective hm
  norm_num at hm'

/-- Regional invariance is not full source exchange: exchanging both complete
candidates changes the dependent mixed joint law. -/
theorem mixedLaw_map_fullSwap_ne :
    mixedLaw.map FKLimit.JointStoppedKernel.ExchangeableFinite.swapCandidates ≠
      mixedLaw := by
  intro h
  apply mixedFirst_ne_mixedSecond
  calc
    mixedFirst = mixedLaw.map Prod.fst := mixedLaw_map_first.symm
    _ = (mixedLaw.map FKLimit.JointStoppedKernel.ExchangeableFinite.swapCandidates).map
        Prod.fst := congrArg (fun P : PMF Joint => P.map Prod.fst) h.symm
    _ = mixedLaw.map (fun z => z.2.1) := by rw [PMF.map_comp]; rfl
    _ = mixedSecond := mixedLaw_map_second

end FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.DependentMixture

/-! ## Axiom audit -/

#print axioms FK.Disagreement.StoppedFKAssembly.DependentMixture.map_stoppedSwap_bind
#print axioms FK.Disagreement.StoppedFKAssembly.DependentMixture.historyCond_first_eq_second_bind
#print axioms FK.Disagreement.StoppedFKAssembly.DependentMixture.map_adaptiveSwap_historyCond_bind
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.DependentMixture.mixedLaw_map_stoppedSwap
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.DependentMixture.mixed_map_adaptiveSwap_historyCond
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.DependentMixture.mixed_historyCond_first_eq_second
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.DependentMixture.mixed_cofinalJointStoppedAgreement
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.DependentMixture.mixedLaw_openTriple
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.DependentMixture.independentLaw_openTriple
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.DependentMixture.openTriple_dependence_defect
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.DependentMixture.mixedLaw_ne_independentProductJoin
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.DependentMixture.mixedLaw_map_fullSwap_ne
