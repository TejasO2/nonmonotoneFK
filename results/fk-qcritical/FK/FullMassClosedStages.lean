import FK.WeightedResidualReverse
import FK.NonexchangeableClosedFrontier
import FK.FiniteVolumeDLR

/-!
# A full-mass closed-stage instance from an actual finite FK/DLR law

This module supplies a small nondegenerate instance of the inputs left exposed
by `FK.WeightedResidualReverse`. The source is the free FK law on the one-edge
box at `q = p = 1/2`. Its global closed-exterior extension is an actual
finite-volume DLR law, and the source used below is exactly its interior
marginal.

Two independent copies of that source are coupled exchangeably by recording
both sources and their pointwise Boolean join. The full-mask stages are
measurable and increasing. At stage zero only the all-open dominant is full;
from stage one every dominant is full. Their union is therefore the universal
joint-tail event, and their mass tends to one.

Source exchange preserves the joint law and every full-mask stage. It transports
the actual finite FK likelihood of a first-source cylinder to that of the
corresponding second-source cylinder, including the selected normalizer. Thus
the selected-posterior deviation is exactly zero at every stage.

Scope: this is an exchangeable one-edge finite-box example. It does not assert
uniqueness of distinct source DLR laws, an infinite-volume phase theorem, or a
full-mass exhaustion for the separate nonexchangeable two-edge example with
noncofinal mass `5/6`.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK

open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.ExchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.WeightedResidual
open FK.InfiniteVolume
open FK.InfiniteVolume.NoncoherentCounterexample
open FK.InfiniteVolume.Scope
open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.MarkovFactorization

/-- The unique edge type of the one-edge finite box. -/
abbrev Edge := oneEdgeBox.edges

/-- Configurations of that finite box. -/
abbrev Config := Configuration Edge

/-- Ordered pairs of sources with a common dominant configuration. -/
abbrev Joint := Triple Edge

/-- The genuine free finite FK source at `q = p = 1/2`. -/
noncomputable def source : PMF Config :=
  oneEdgeBox.graph.fkPMF (q := 1 / 2) (p := (1 / 2 : NNReal))
    (by norm_num) (by norm_num) oneEdgeBox.graph.freeBoundary

/-- The source as a probability measure. -/
noncomputable def sourceLaw : ProbabilityMeasure Config :=
  ⟨source.toMeasure, inferInstance⟩

/-- The exchangeable product--join law of two independent copies of `source`. -/
noncomputable def jointLaw : ProbabilityMeasure Joint :=
  probabilityLaw source source

/-- Stage zero is full exactly for the all-open dominant, and every positive
stage selects the whole finite edge set. -/
noncomputable def selection : ℕ → Config → Finset Edge
  | 0, η => if η = (fun _ ↦ true) then Finset.univ else ∅
  | _ + 1, _ => Finset.univ

/-- A closed stage consists of points whose selected region is the whole finite
edge set. On such a stage both stopped masks close every selected edge. -/
def closedStage (n : ℕ) : Set Joint :=
  {z | selection n z.2.2 = Finset.univ}

@[simp] lemma closedStage_succ (n : ℕ) : closedStage (n + 1) = Set.univ := by
  ext z
  simp [closedStage, selection]

@[simp] lemma closedStage_zero :
    closedStage 0 = {z | z.2.2 = (fun _ ↦ true)} := by
  ext z
  simp [closedStage, selection]

lemma measurable_selection (n : ℕ) : Measurable (selection n) :=
  measurable_of_finite _

lemma monotone_selection (η : Config) : Monotone (fun n ↦ selection n η) := by
  intro m n hmn
  cases m with
  | zero =>
      cases n with
      | zero => exact le_rfl
      | succ n =>
          by_cases h : η = (fun _ ↦ true)
          · simp [selection, h]
          · simp [selection, h]
  | succ m =>
      cases n with
      | zero => omega
      | succ n => exact le_rfl

lemma cofinal_selection (η : Config) (K : Finset Edge) :
    ∃ n, K ⊆ selection n η := by
  exact ⟨1, Finset.subset_univ K⟩

/-- The constructed selection is cofinal almost surely for the actual joint FK
law (indeed, pointwise). -/
theorem cofinal_selection_ae :
    ∀ᵐ z ∂(jointLaw : Measure Joint), ∀ K : Finset Edge,
      ∃ n, K ⊆ selection n z.2.2 := by
  filter_upwards [] with z K
  exact cofinal_selection z.2.2 K

/-- The free source is literally the interior marginal of the actual global
closed-exterior finite-volume FK law. -/
theorem freeDLR_interior_marginal :
    Measure.map oneEdgeBox.interiorRestriction
      (freeOneEdgeLimit : Measure (Configuration TwoVertexGraph.edgeSet)) =
      source.toMeasure := by
  simp [source, freeOneEdgeLimit, FiniteBox.finiteVolumeLaw,
    oneEdgeBox.map_interiorRestriction_conditionalLaw, LabelledMultigraph.fkMeasure]

/-- The global law whose interior marginal drives the joint construction is DLR
on its own finite box. This is the actual DLR equation, not a likelihood name. -/
theorem freeDLR_actual :
    oneEdgeBox.IsDLR (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) (fun _ ↦ oneEdgeBox.graph.freeBoundary)
      measurable_const freeOneEdgeLimit :=
  FK.InfiniteVolume.finiteVolumeLaw_isDLR oneEdgeBox
    (by norm_num) (by norm_num) oneEdgeBox.graph.freeBoundary

/-- Nondegeneracy of the actual FK source: its all-open mass is `2/3`. -/
theorem source_allOpen_mass :
    source oneEdgeBox.graph.allOpen = ((2 / 3 : NNReal) : ℝ≥0∞) := by
  exact oneEdge_free_allOpen_mass_half

/-- The other FK point mass: the all-closed source has mass `1/3`. -/
theorem source_allClosed_mass :
    source oneEdgeBox.graph.allClosed = ((1 / 3 : NNReal) : ℝ≥0∞) := by
  exact NonexchangeableFinite.TwoEdgeFK.Numeric.oneEdge_free_allClosed_mass_half

/-- Swap invariance of the equal-source product--join PMF. The proof uses the
exact product of FK point masses. -/
lemma law_self_swap_apply (z : Joint) :
    law source source (swapCandidates z) = law source source z := by
  rw [NonexchangeableFinite.law_apply, NonexchangeableFinite.law_apply]
  have hcomm : dominant z.2.1 z.1 = dominant z.1 z.2.1 := by
    funext e
    simp [dominant, Bool.or_comm]
  by_cases hjoin : z.2.2 = dominant z.1 z.2.1
  · have hswap : (swapCandidates z).2.2 =
        dominant (swapCandidates z).1 (swapCandidates z).2.1 := by
      change z.2.2 = dominant z.2.1 z.1
      rw [hcomm]
      exact hjoin
    rw [if_pos hswap, if_pos hjoin]
    exact mul_comm _ _
  · have hswap : ¬ ((swapCandidates z).2.2 =
        dominant (swapCandidates z).1 (swapCandidates z).2.1) := by
      intro hs
      apply hjoin
      change z.2.2 = dominant z.2.1 z.1 at hs
      rwa [hcomm] at hs
    rw [if_neg hswap, if_neg hjoin]

/-- Source exchange is measure-preserving for the joint finite FK law. -/
theorem measurePreserving_swap :
    MeasurePreserving swapCandidates (jointLaw : Measure Joint) (jointLaw : Measure Joint) := by
  refine ⟨measurable_of_finite _, ?_⟩
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton z)]
  have hpre : swapCandidates ⁻¹' {z} = {swapCandidates z} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      simpa using congrArg swapCandidates h
    · intro h
      subst x
      exact swapCandidates.left_inv z
  rw [hpre]
  change (law source source).toMeasure {swapCandidates z} =
    (law source source).toMeasure {z}
  rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
    PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
  exact law_self_swap_apply z

/-- Every closed stage is measurable in the ambient finite product space. -/
lemma measurable_closedStage (n : ℕ) : MeasurableSet (closedStage n) :=
  MeasurableSet.of_discrete

/-- The full-mask stages increase with the selected regions. -/
lemma monotone_closedStage : Monotone closedStage := by
  intro m n hmn z hz
  change selection n z.2.2 = Finset.univ
  have hsub : (Finset.univ : Finset Edge) ⊆ selection n z.2.2 := by
    rw [← show selection m z.2.2 = Finset.univ from hz]
    exact monotone_selection z.2.2 hmn
  exact Finset.Subset.antisymm (Finset.subset_univ _) hsub

/-- The increasing stages exhaust the universal joint-tail event. -/
lemma iUnion_closedStage : (⋃ n, closedStage n) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  rw [Set.mem_iUnion]
  exact ⟨1, by simp⟩

/-- The exhausted universal event is measurable for the genuine joint tail. -/
lemma measurableSet_univ_jointTail :
    MeasurableSet[FKLimit.JointStoppedKernel.SelectiveTail.jointTailSigma]
      (Set.univ : Set Joint) :=
  MeasurableSet.univ

/-- Full selected mass, proved from the actual increasing exhaustion. -/
theorem tendsto_closedStage_mass_one :
    Tendsto (fun n ↦ (jointLaw : Measure Joint).real (closedStage n))
      atTop (𝓝 1) := by
  exact tendsto_measureReal_one_of_monotone_union_jointTail
    jointLaw closedStage monotone_closedStage Set.univ
    measurableSet_univ_jointTail iUnion_closedStage (by simp)

/-- Source exchange fixes every full-mask stage. -/
lemma preimage_closedStage (n : ℕ) :
    swapCandidates ⁻¹' closedStage n = closedStage n := by
  rfl

/-- Before the join map, the complement of the initial full-mask stage is
exactly the both-closed source pair. -/
lemma fromPair_preimage_closedStage_zero_compl :
    fromPair ⁻¹' (closedStage 0)ᶜ =
      {(oneEdgeBox.graph.allClosed, oneEdgeBox.graph.allClosed)} := by
  have hoc : oneEdgeBox.graph.allOpen ≠ oneEdgeBox.graph.allClosed := by
    intro h
    have he := congrFun h (default : Edge)
    cases he
  have hOO : dominant oneEdgeBox.graph.allOpen oneEdgeBox.graph.allOpen =
      (fun _ ↦ true) := rfl
  have hOC : dominant oneEdgeBox.graph.allOpen oneEdgeBox.graph.allClosed =
      (fun _ ↦ true) := rfl
  have hCO : dominant oneEdgeBox.graph.allClosed oneEdgeBox.graph.allOpen =
      (fun _ ↦ true) := rfl
  have hCC : ¬ dominant oneEdgeBox.graph.allClosed oneEdgeBox.graph.allClosed =
      (fun _ ↦ true) := by
    intro h
    have he := congrFun h (default : Edge)
    cases he
  ext z
  rcases z with ⟨a, b⟩
  simp only [Set.mem_preimage, Set.mem_compl_iff, closedStage_zero,
    Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  change ¬ (dominant a b = (fun _ ↦ true)) ↔
    a = oneEdgeBox.graph.allClosed ∧ b = oneEdgeBox.graph.allClosed
  rcases NonexchangeableFinite.TwoEdgeFK.Numeric.interiorConfig_eq_allOpen_or_allClosed a
    with rfl | rfl <;>
    rcases NonexchangeableFinite.TwoEdgeFK.Numeric.interiorConfig_eq_allOpen_or_allClosed b
      with rfl | rfl <;>
    simp [hOO, hOC, hCO, hCC, hoc]

/-- The product--join law is the pushforward of the actual independent pair of
finite FK sources. -/
lemma jointLaw_eq_map :
    (jointLaw : Measure Joint) =
      Measure.map fromPair (independentProd source source).toMeasure := by
  change (law source source).toMeasure = _
  unfold law
  rw [PMF.toMeasure_map _ _ (measurable_of_finite _)]
  rfl

/-- The initial full-mask complement has exact joint mass `1/9`. -/
theorem closedStage_zero_compl_mass :
    (jointLaw : Measure Joint) (closedStage 0)ᶜ = ((1 / 9 : NNReal) : ℝ≥0∞) := by
  rw [jointLaw_eq_map,
    Measure.map_apply (measurable_of_finite _) (measurable_closedStage 0).compl,
    fromPair_preimage_closedStage_zero_compl,
    PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
    independentProd_apply, source_allClosed_mass]
  exact_mod_cast (show (1 / 3 : NNReal) * (1 / 3 : NNReal) = 1 / 9 by norm_num)

/-- The initial closed stage is genuinely proper and positive: its exact mass
is `8/9`. All remaining mass `1/9` is retained until the next stage. -/
theorem closedStage_zero_measureReal :
    (jointLaw : Measure Joint).real (closedStage 0) = (8 / 9 : ℝ) := by
  have hcomp : (jointLaw : Measure Joint).real (closedStage 0)ᶜ = (1 / 9 : ℝ) := by
    rw [Measure.real, closedStage_zero_compl_mass]
    norm_num
  have hsum := probReal_add_probReal_compl
    (μ := (jointLaw : Measure Joint)) (measurable_closedStage 0)
  rw [hcomp] at hsum
  linarith

/-- Exact selected FK likelihood transport, including the selected normalizer. -/
theorem condReal_first_eq_second (n : ℕ) (A : Set Config) :
    ((jointLaw : Measure Joint)[|closedStage n]).real (firstEvent A) =
      ((jointLaw : Measure Joint)[|closedStage n]).real (secondEvent A) := by
  have hpre : swapCandidates ⁻¹' (closedStage n ∩ secondEvent A) =
      closedStage n ∩ firstEvent A := by
    rfl
  have hraw := measurePreserving_swap.measure_preimage_emb
    swapCandidatesMeasurableEquiv.measurableEmbedding
    (closedStage n ∩ secondEvent A)
  rw [hpre] at hraw
  unfold Measure.real
  rw [ProbabilityTheory.cond_apply (measurable_closedStage n),
    ProbabilityTheory.cond_apply (measurable_closedStage n), hraw]

/-- The selected-posterior deviation is identically zero, hence tends to zero. -/
theorem tendsto_selected_posterior_deviation (A : Set Config) :
    Tendsto
      (fun n ↦ ((jointLaw : Measure Joint)[|closedStage n]).real (firstEvent A) -
        ((jointLaw : Measure Joint)[|closedStage n]).real (secondEvent A))
      atTop (𝓝 0) := by
  have heq : (fun n ↦
      ((jointLaw : Measure Joint)[|closedStage n]).real (firstEvent A) -
        ((jointLaw : Measure Joint)[|closedStage n]).real (secondEvent A)) =
      (fun _ : ℕ ↦ (0 : ℝ)) := by
    funext n
    rw [condReal_first_eq_second]
    exact sub_self _
  rw [heq]
  exact tendsto_const_nhds

/-- The constructed stage and deviation inputs instantiate weighted residual
recovery on the actual finite FK product--join law. -/
theorem jointCylinder_measureReal_eq (A : Set Config) :
    (jointLaw : Measure Joint).real (firstEvent A) =
      (jointLaw : Measure Joint).real (secondEvent A) := by
  exact measureReal_jointCylinder_eq_of_jointTail_exhaustedStages
    jointLaw closedStage measurable_closedStage monotone_closedStage Set.univ
    measurableSet_univ_jointTail iUnion_closedStage (by simp) A
    (tendsto_selected_posterior_deviation A)

/-- On a full-mask stage each edge is closed in the first readout. -/
lemma firstMasked_closedStage {n : ℕ} {z : Joint}
    (hz : z ∈ closedStage n) (e : Edge) :
    firstMasked (selection n) z e = false := by
  apply mask_apply_of_mem
  rw [show selection n z.2.2 = Finset.univ from hz]
  exact Finset.mem_univ e

/-- The companion closed-frontier identity for the second stopped readout. -/
lemma secondMasked_closedStage {n : ℕ} {z : Joint}
    (hz : z ∈ closedStage n) (e : Edge) :
    secondMasked (selection n) z e = false := by
  apply mask_apply_of_mem
  rw [show selection n z.2.2 = Finset.univ from hz]
  exact Finset.mem_univ e

end FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK

/-! Fully qualified type checks and axiom audits for principal declarations. -/

#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.source
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.source
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.sourceLaw
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.sourceLaw
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.jointLaw
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.jointLaw
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.selection
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.selection
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.closedStage
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.closedStage
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.cofinal_selection_ae
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.cofinal_selection_ae
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.freeDLR_interior_marginal
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.freeDLR_interior_marginal
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.freeDLR_actual
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.freeDLR_actual
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.source_allOpen_mass
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.source_allOpen_mass
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.source_allClosed_mass
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.source_allClosed_mass
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.measurePreserving_swap
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.measurePreserving_swap
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.measurable_closedStage
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.measurable_closedStage
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.monotone_closedStage
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.monotone_closedStage
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.iUnion_closedStage
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.iUnion_closedStage
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.tendsto_closedStage_mass_one
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.tendsto_closedStage_mass_one
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.closedStage_zero_compl_mass
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.closedStage_zero_compl_mass
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.closedStage_zero_measureReal
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.closedStage_zero_measureReal
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.condReal_first_eq_second
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.condReal_first_eq_second
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.tendsto_selected_posterior_deviation
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.tendsto_selected_posterior_deviation
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.jointCylinder_measureReal_eq
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.jointCylinder_measureReal_eq
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.firstMasked_closedStage
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.firstMasked_closedStage
#check FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.secondMasked_closedStage
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK.secondMasked_closedStage
