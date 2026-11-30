import FK.WeightedResidualReverse
import FK.QOneLine
import FK.NonexchangeableClosedFrontier

/-!
# Proper infinite residual stages on an actual Bernoulli DLR source

This module constructs an infinite, genuinely non-universal instance of the
selected-stage residual interface.  The source is the constant-rate Bernoulli
product on `ℕ → Bool`, which is an actual `q = 1` FK-DLR law for every
exhaustion and boundary convention.  Two independent sources are coupled with
their pointwise Boolean join.

At stage `n`, a joint configuration is selected if either its dominant is
all-closed or its dominant has an open coordinate below `n`.  Thus every stage
depends only on the retained dominant, is invariant under exchanging the two
sources, and is measurable for the joint selective tail.  Stage `n` omits the
supported configuration whose dominant is open exactly at `n`; that point
enters at stage `n + 1`.  Consequently every stage is proper and every
successor is strict.  The stages nevertheless exhaust the whole joint space,
so their mass tends to one.

Equal-source exchange gives exactly zero selected-posterior deviation for
every source cylinder.  This is only an infinite equal-source residual
instance: it is not a new proof of uniqueness for distinct source laws, nor a
construction of stopped-history agreement for a nonexchangeable FK coupling.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FKLimit.JointStoppedKernel.ProperInfiniteResidual

open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.ExchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.SelectiveTail
open FKLimit.JointStoppedKernel.WeightedResidual
open FK.InfiniteVolume

/-- The countably infinite coordinate space. -/
abbrev Config := Configuration ℕ

/-- The joint space of two sources and their common dominant. -/
abbrev Joint := Triple ℕ

/-- The actual constant-rate Bernoulli source, in its native probability-measure
form. -/
noncomputable def sourceLaw (p : NNReal) (hp : p ≤ 1) : ProbabilityMeasure Config :=
  QOne.bernoulliConst (E := ℕ) p hp

/-- The independent pair of equal sources. -/
noncomputable def pairLaw (p : NNReal) (hp : p ≤ 1) :
    ProbabilityMeasure (Config × Config) :=
  ⟨(sourceLaw p hp : Measure Config).prod (sourceLaw p hp : Measure Config),
    inferInstance⟩

@[simp] lemma pairLaw_toMeasure (p : NNReal) (hp : p ≤ 1) :
    (pairLaw p hp : Measure (Config × Config)) =
      (sourceLaw p hp : Measure Config).prod (sourceLaw p hp : Measure Config) := rfl

/-- Boolean join is measurable on infinitely many coordinates. -/
lemma measurable_dominant :
    Measurable (fun z : Config × Config ↦ dominant z.1 z.2) := by
  apply Measurable.of_eval
  intro e
  have he₁ : Measurable (fun z : Config × Config ↦ z.1 e) :=
    (measurable_pi_apply e).comp measurable_fst
  have he₂ : Measurable (fun z : Config × Config ↦ z.2 e) :=
    (measurable_pi_apply e).comp measurable_snd
  have hor : Measurable (fun b : Bool × Bool ↦ b.1 || b.2) :=
    measurable_of_finite _
  exact hor.comp (he₁.prodMk he₂)

/-- Retaining both sources and adjoining their join is measurable without any
finite-coordinate assumption. -/
lemma measurable_fromPair : Measurable (fromPair (E := ℕ)) := by
  exact measurable_fst.prodMk (measurable_snd.prodMk measurable_dominant)

/-- The independent product--join law on the infinite joint space. -/
noncomputable def jointLaw (p : NNReal) (hp : p ≤ 1) : ProbabilityMeasure Joint :=
  (pairLaw p hp).map fromPair

@[simp] lemma jointLaw_toMeasure (p : NNReal) (hp : p ≤ 1) :
    (jointLaw p hp : Measure Joint) =
      Measure.map fromPair
        ((sourceLaw p hp : Measure Config).prod (sourceLaw p hp : Measure Config)) := rfl

/-- Every supported join dominates both of its sources. -/
lemma ordered_fromPair (z : Config × Config) :
    (fromPair z).1 ≤ (fromPair z).2.2 ∧ (fromPair z).2.1 ≤ (fromPair z).2.2 := by
  constructor
  · intro e
    rw [Bool.le_iff_imp]
    intro h
    change z.1 e = true at h
    change z.1 e || z.2 e = true
    simp [h]
  · intro e
    rw [Bool.le_iff_imp]
    intro h
    change z.2 e = true at h
    change z.1 e || z.2 e = true
    simp [h]

/-- The join coupling is genuinely ordered almost everywhere. -/
theorem ae_ordered (p : NNReal) (hp : p ≤ 1) :
    ∀ᵐ z ∂(jointLaw p hp : Measure Joint),
      z.1 ≤ z.2.2 ∧ z.2.1 ≤ z.2.2 := by
  have hle (f g : Joint → Config) (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun z ↦ f z ≤ g z) := by
    apply Measurable.forall
    intro e
    have hb : Measurable (fun b : Bool × Bool ↦ b.1 ≤ b.2) := measurable_of_finite _
    exact hb.comp ((((measurable_pi_apply e).comp hf).prodMk
      ((measurable_pi_apply e).comp hg)))
  have hm : MeasurableSet {z : Joint | z.1 ≤ z.2.2 ∧ z.2.1 ≤ z.2.2} :=
    (Measurable.and (hle (fun z ↦ z.1) (fun z ↦ z.2.2) measurable_fst measurable_snd.snd)
      (hle (fun z ↦ z.2.1) (fun z ↦ z.2.2) measurable_snd.fst measurable_snd.snd)).setOf
  rw [jointLaw_toMeasure, ae_map_iff measurable_fromPair.aemeasurable hm]
  exact Filter.Eventually.of_forall ordered_fromPair

/-- Exchanging the independent source pair is the same as exchanging the two
retained source coordinates. -/
lemma fromPair_swap (z : Config × Config) :
    fromPair z.swap = swapCandidates (fromPair z) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · funext e
      exact Bool.or_comm _ _

/-- Source exchange is measurable on the infinite product configuration space. -/
lemma measurable_swapCandidates : Measurable (swapCandidates (E := ℕ)) := by
  exact measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)

/-- The infinite source-exchange equivalence, replacing the finite-only library
construction by its direct coordinate proof. -/
noncomputable def swapMeasurableEquiv : Joint ≃ᵐ Joint :=
  MeasurableEquiv.mk swapCandidates measurable_swapCandidates measurable_swapCandidates

/-- Source exchange preserves the infinite equal-source product--join law. -/
theorem measurePreserving_swap (p : NNReal) (hp : p ≤ 1) :
    MeasurePreserving swapCandidates (jointLaw p hp : Measure Joint)
      (jointLaw p hp : Measure Joint) := by
  refine ⟨measurable_swapCandidates, ?_⟩
  rw [jointLaw_toMeasure, Measure.map_map measurable_swapCandidates measurable_fromPair]
  change Measure.map (swapCandidates ∘ fromPair)
      ((sourceLaw p hp : Measure Config).prod (sourceLaw p hp : Measure Config)) = _
  have hcomp : swapCandidates ∘ (fromPair (E := ℕ)) = fromPair ∘ Prod.swap := by
    funext z
    exact (fromPair_swap z).symm
  rw [hcomp, ← Measure.map_map measurable_fromPair measurable_swap, Measure.prod_swap]

/-- Exact first-source marginal. -/
theorem jointLaw_map_first (p : NNReal) (hp : p ≤ 1) :
    (jointLaw p hp).map (fun z : Joint ↦ z.1) = sourceLaw p hp := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, jointLaw_toMeasure,
    Measure.map_map measurable_fst measurable_fromPair]
  exact measurePreserving_fst.map_eq

/-- Exact second-source marginal. -/
theorem jointLaw_map_second (p : NNReal) (hp : p ≤ 1) :
    (jointLaw p hp).map (fun z : Joint ↦ z.2.1) = sourceLaw p hp := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, jointLaw_toMeasure,
    Measure.map_map measurable_snd.fst measurable_fromPair]
  exact measurePreserving_snd.map_eq

/-- A coordinate of the actual Bernoulli source is open with probability `p`. -/
theorem source_coordinate_open_real (p : NNReal) (hp : p ≤ 1) (k : ℕ) :
    (sourceLaw p hp : Measure Config).real {ω | ω k = true} = (p : ℝ) := by
  have hpre := (measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ bernoulliMeasure true false
      (NestedFiniteAssembly.unitOfNN p hp)) k).measure_preimage
      (measurableSet_singleton true).nullMeasurableSet
  change (Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false
      (NestedFiniteAssembly.unitOfNN p hp))) {ω | ω k = true} =
    bernoulliMeasure true false (NestedFiniteAssembly.unitOfNN p hp) {true} at hpre
  change (Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false
      (NestedFiniteAssembly.unitOfNN p hp))).real {ω | ω k = true} = (p : ℝ)
  rw [Measure.real, hpre, CurvatureVariance.Infra.Percolation.bernoulliMeasure_true]
  simp [NestedFiniteAssembly.unitOfNN]

/-- A genuine finite dominant-region selection.  The all-closed residual
branch retains the fixed singleton `{0}`.  Any other dominant selects the
prefix `range n` once an open coordinate below `n` has appeared. -/
def selection (n : ℕ) (η : Config) : Finset ℕ :=
  if (∀ k, η k = false) then {0}
  else if (∃ k, k < n ∧ η k = true) then Finset.range n else ∅

lemma measurable_selection (n : ℕ) : Measurable (selection n) := by
  have hclosed : Measurable (fun η : Config ↦ ∀ k, η k = false) := by
    apply Measurable.forall
    intro k
    have he : Measurable (fun η : Config ↦ η k) := measurable_pi_apply k
    exact he.eq_const false
  have hopen : Measurable (fun η : Config ↦ ∃ k, k < n ∧ η k = true) := by
    apply Measurable.exists
    intro k
    have he : Measurable (fun η : Config ↦ η k) := measurable_pi_apply k
    exact Measurable.and measurable_const (he.eq_const true)
  exact Measurable.ite hclosed.setOf measurable_const
    (Measurable.ite hopen.setOf measurable_const measurable_const)

lemma monotone_selection (η : Config) : Monotone (fun n ↦ selection n η) := by
  intro m n hmn
  by_cases hclosed : ∀ k, η k = false
  · simp [selection, hclosed]
  · by_cases hm : ∃ k, k < m ∧ η k = true
    · have hm' := hm
      obtain ⟨k, hkm, hk⟩ := hm
      have hn : ∃ k, k < n ∧ η k = true := ⟨k, hkm.trans_le hmn, hk⟩
      simpa [selection, hclosed, hm', hn] using Finset.range_mono hmn
    · simp [selection, hclosed, hm]

/-- The all-closed branch is retained at every stage.  Otherwise stage `n`
reveals whether the dominant has an open coordinate before `n`. -/
def closedStage (n : ℕ) : Set Joint :=
  {z | (∀ k, z.2.2 k = false) ∨ ∃ k, k < n ∧ z.2.2 k = true}

/-- Dominant-coordinate evaluation in a joint configuration. -/
lemma measurable_dominant_apply (k : ℕ) : Measurable (fun z : Joint ↦ z.2.2 k) :=
  (measurable_pi_apply k).comp measurable_snd.snd

lemma measurable_closedStage (n : ℕ) : MeasurableSet (closedStage n) := by
  have hclosed : Measurable (fun z : Joint ↦ ∀ k, z.2.2 k = false) :=
    Measurable.forall fun k ↦ (measurable_dominant_apply k).eq_const false
  have hopen (k : ℕ) : Measurable (fun z : Joint ↦ k < n ∧ z.2.2 k = true) :=
    Measurable.and measurable_const ((measurable_dominant_apply k).eq_const true)
  have hsome : Measurable (fun z : Joint ↦ ∃ k, k < n ∧ z.2.2 k = true) :=
    Measurable.exists hopen
  exact (hclosed.or hsome).setOf

/-- The selected stages are exactly the nonempty finite-region readouts. -/
theorem closedStage_eq_selection_ne_empty (n : ℕ) :
    closedStage n = {z | selection n z.2.2 ≠ ∅} := by
  ext z
  change ((∀ k, z.2.2 k = false) ∨ ∃ k, k < n ∧ z.2.2 k = true) ↔
    selection n z.2.2 ≠ ∅
  by_cases hclosed : ∀ k, z.2.2 k = false
  · simp [selection, hclosed]
  · by_cases hopen : ∃ k, k < n ∧ z.2.2 k = true
    · have hn : n ≠ 0 := by
        intro hn
        obtain ⟨k, hk, _⟩ := hopen
        omega
      simp [selection, hclosed, hopen, hn]
    · simp [selection, hclosed, hopen]

/-- Both stopped candidate readouts are closed on every coordinate of the
selected finite region. -/
lemma firstMasked_closed_of_mem {z : Joint} {n : ℕ} {e : ℕ}
    (he : e ∈ selection n z.2.2) : firstMasked (selection n) z e = false := by
  exact mask_apply_of_mem he

lemma secondMasked_closed_of_mem {z : Joint} {n : ℕ} {e : ℕ}
    (he : e ∈ selection n z.2.2) : secondMasked (selection n) z e = false := by
  exact mask_apply_of_mem he

/-- On the all-closed residual branch, the selected finite regions do not grow
beyond `{0}`.  Thus full-mass residual recovery does not require pointwise
cofinality of the region family. -/
theorem selection_allClosed {η : Config} (hη : ∀ k, η k = false) (n : ℕ) :
    selection n η = {0} := by
  simp [selection, hη]

theorem not_cofinal_selection_allClosed {η : Config} (hη : ∀ k, η k = false) :
    ¬ (∀ K : Finset ℕ, ∃ n, K ⊆ selection n η) := by
  intro hcof
  obtain ⟨n, hn⟩ := hcof {1}
  have he : 1 ∈ selection n η := hn (Finset.mem_singleton_self 1)
  rw [selection_allClosed hη] at he
  simp at he

/-- Opening coordinate zero in either source forces the dominant into every
positive stage. -/
lemma first_open_mem_closedStage (z : Config × Config) (hz : z.1 0 = true)
    (n : ℕ) : fromPair z ∈ closedStage (n + 1) := by
  right
  refine ⟨0, Nat.zero_lt_succ n, ?_⟩
  change z.1 0 || z.2 0 = true
  simp [hz]

/-- The selected stages have nondegenerate mass.  The lower bound is measured
on the actual product--join law and is independent of the stage index. -/
theorem sourceRate_le_closedStage_real (p : NNReal) (hp : p ≤ 1) (n : ℕ) :
    (p : ℝ) ≤ (jointLaw p hp : Measure Joint).real (closedStage (n + 1)) := by
  let A : Set Config := {ω | ω 0 = true}
  have hA : MeasurableSet A := measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  have hsub : Prod.fst ⁻¹' A ⊆ fromPair ⁻¹' closedStage (n + 1) := by
    intro z hz
    exact first_open_mem_closedStage z hz n
  have hfst : (((sourceLaw p hp : Measure Config).prod
      (sourceLaw p hp : Measure Config))) (Prod.fst ⁻¹' A) =
      (sourceLaw p hp : Measure Config) A := by
    exact measurePreserving_fst.measure_preimage hA.nullMeasurableSet
  have hlower : (sourceLaw p hp : Measure Config) A ≤
      (((sourceLaw p hp : Measure Config).prod (sourceLaw p hp : Measure Config)))
        (fromPair ⁻¹' closedStage (n + 1)) := by
    rw [← hfst]
    exact measure_mono hsub
  have hmap : (jointLaw p hp : Measure Joint) (closedStage (n + 1)) =
      (((sourceLaw p hp : Measure Config).prod (sourceLaw p hp : Measure Config)))
        (fromPair ⁻¹' closedStage (n + 1)) := by
    rw [jointLaw_toMeasure, Measure.map_apply measurable_fromPair
      (measurable_closedStage (n + 1))]
  have hle : (sourceLaw p hp : Measure Config) A ≤
      (jointLaw p hp : Measure Joint) (closedStage (n + 1)) := by
    rwa [hmap]
  calc
    (p : ℝ) = (sourceLaw p hp : Measure Config).real A := by
      exact (source_coordinate_open_real p hp 0).symm
    _ ≤ (jointLaw p hp : Measure Joint).real (closedStage (n + 1)) :=
      ENNReal.toReal_mono (measure_ne_top _ _) hle

/-- At an interior rate, every positive stage has strictly positive actual
probability. -/
theorem closedStage_real_pos {p : NNReal} (hp : p ≤ 1) (hp₀ : 0 < p) (n : ℕ) :
    0 < (jointLaw p hp : Measure Joint).real (closedStage (n + 1)) := by
  have hp₀' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp₀
  exact hp₀'.trans_le (sourceRate_le_closedStage_real p hp n)

/-- The selected stages use only the dominant, which is retained by every
stopped history. -/
theorem measurable_closedStage_jointTail (n : ℕ) :
    MeasurableSet[jointTailSigma] (closedStage n) := by
  rw [measurableSet_jointTailSigma_iff]
  refine ⟨measurable_closedStage n, ?_⟩
  intro S z z' hdom _ _
  simp only [closedStage, Set.mem_ofPred_eq, hdom]

lemma monotone_closedStage : Monotone closedStage := by
  intro m n hmn z hz
  rcases hz with hclosed | ⟨k, hkm, hk⟩
  · exact Or.inl hclosed
  · exact Or.inr ⟨k, hkm.trans_le hmn, hk⟩

/-- Each stage is fixed by source exchange. -/
lemma preimage_closedStage (n : ℕ) :
    swapCandidates ⁻¹' closedStage n = closedStage n := rfl

/-- The proper stages exhaust the entire joint space, not merely a
full-measure subset. -/
theorem iUnion_closedStage : (⋃ n, closedStage n) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  by_cases hclosed : ∀ k, z.2.2 k = false
  · exact Set.mem_iUnion.mpr ⟨0, Or.inl hclosed⟩
  · push Not at hclosed
    obtain ⟨k, hk⟩ := hclosed
    have hktrue : z.2.2 k = true := Bool.eq_true_of_ne_false hk
    exact Set.mem_iUnion.mpr ⟨k + 1, Or.inr ⟨k, Nat.lt_succ_self k, hktrue⟩⟩

/-- The supported configuration whose first source is open exactly at `n`,
whose second source is all-closed, and whose dominant is their join. -/
def delayedOpen (n : ℕ) : Joint :=
  fromPair ((fun k ↦ decide (k = n)), fun _ ↦ false)

lemma delayedOpen_dominant (n : ℕ) :
    (delayedOpen n).2.2 = (fun k ↦ decide (k = n)) := by
  funext k
  simp [delayedOpen, fromPair, dominant]

lemma not_mem_delayedOpen (n : ℕ) : delayedOpen n ∉ closedStage n := by
  intro hz
  rcases hz with hclosed | ⟨k, hkn, hk⟩
  · have h := hclosed n
    rw [delayedOpen_dominant] at h
    simp at h
  · rw [delayedOpen_dominant] at hk
    have hkeq : k = n := by simpa using hk
    omega

lemma mem_delayedOpen_succ (n : ℕ) : delayedOpen n ∈ closedStage (n + 1) := by
  exact Or.inr ⟨n, Nat.lt_succ_self n, by simp [delayedOpen_dominant]⟩

/-- Every finite stage is proper and every successor adds an explicit supported
joint configuration. -/
theorem strict_proper_step (n : ℕ) :
    delayedOpen n ∈ closedStage (n + 1) ∧ delayedOpen n ∉ closedStage n :=
  ⟨mem_delayedOpen_succ n, not_mem_delayedOpen n⟩

theorem closedStage_ne_univ (n : ℕ) : closedStage n ≠ Set.univ := by
  intro h
  have hz : delayedOpen n ∈ closedStage n := by rw [h]; exact Set.mem_univ _
  exact not_mem_delayedOpen n hz

/-- Full-mass convergence with the residual event taken to be the whole joint
selective tail. -/
theorem tendsto_closedStage_mass_one (p : NNReal) (hp : p ≤ 1) :
    Tendsto (fun n ↦ (jointLaw p hp : Measure Joint).real (closedStage n))
      atTop (𝓝 1) := by
  exact tendsto_measureReal_one_of_monotone_union_jointTail
    (jointLaw p hp) closedStage monotone_closedStage Set.univ
    MeasurableSet.univ iUnion_closedStage (by simp)

/-- Exact posterior transport at every proper selected stage, on every source
cylinder. -/
theorem condReal_first_eq_second (p : NNReal) (hp : p ≤ 1) (n : ℕ)
    (A : Set Config) :
    ((jointLaw p hp : Measure Joint)[|closedStage n]).real (firstEvent A) =
      ((jointLaw p hp : Measure Joint)[|closedStage n]).real (secondEvent A) := by
  have hpre : swapCandidates ⁻¹' (closedStage n ∩ secondEvent A) =
      closedStage n ∩ firstEvent A := rfl
  have hraw := (measurePreserving_swap p hp).measure_preimage_emb
    swapMeasurableEquiv.measurableEmbedding
    (closedStage n ∩ secondEvent A)
  rw [hpre] at hraw
  unfold Measure.real
  rw [ProbabilityTheory.cond_apply (measurable_closedStage n),
    ProbabilityTheory.cond_apply (measurable_closedStage n), hraw]

/-- The selected-posterior deviation is exactly zero, without discarding the
all-closed residual branch. -/
theorem tendsto_selected_posterior_deviation (p : NNReal) (hp : p ≤ 1)
    (A : Set Config) :
    Tendsto
      (fun n ↦ ((jointLaw p hp : Measure Joint)[|closedStage n]).real (firstEvent A) -
        ((jointLaw p hp : Measure Joint)[|closedStage n]).real (secondEvent A))
      atTop (𝓝 0) := by
  have heq : (fun n ↦
      ((jointLaw p hp : Measure Joint)[|closedStage n]).real (firstEvent A) -
        ((jointLaw p hp : Measure Joint)[|closedStage n]).real (secondEvent A)) =
      (fun _ : ℕ ↦ (0 : ℝ)) := by
    funext n
    rw [condReal_first_eq_second]
    exact sub_self _
  rw [heq]
  exact tendsto_const_nhds

/-- The weighted residual theorem is now instantiated on an actually infinite
source with proper, strictly growing stages. -/
theorem jointCylinder_measureReal_eq (p : NNReal) (hp : p ≤ 1) (A : Set Config) :
    (jointLaw p hp : Measure Joint).real (firstEvent A) =
      (jointLaw p hp : Measure Joint).real (secondEvent A) := by
  exact measureReal_jointCylinder_eq_of_jointTail_exhaustedStages
    (jointLaw p hp) closedStage measurable_closedStage monotone_closedStage Set.univ
    MeasurableSet.univ iUnion_closedStage (by simp) A
    (tendsto_selected_posterior_deviation p hp A)

/-- The constructed source is an actual `q = 1` FK-DLR law for every
exhaustion and every measurable boundary convention. -/
theorem source_mem_dlr (p : NNReal) (hp : p ≤ 1)
    (exh : BoxExhaustion ℕ) (Φ : BoundaryAssignment exh.box) :
    sourceLaw p hp ∈ DLRMeasures exh Φ (q := 1) zero_lt_one hp := by
  exact QOne.mem_dlrMeasures_q_one exh Φ hp

end FKLimit.JointStoppedKernel.ProperInfiniteResidual

/-! Fully qualified type checks and axiom audits for the principal declarations. -/

#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.sourceLaw
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.sourceLaw
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.pairLaw
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.pairLaw
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.measurable_dominant
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.measurable_dominant
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.measurable_fromPair
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.measurable_fromPair
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.jointLaw
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.jointLaw
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.ordered_fromPair
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.ordered_fromPair
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.ae_ordered
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.ae_ordered
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.fromPair_swap
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.fromPair_swap
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.measurable_swapCandidates
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.measurable_swapCandidates
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.swapMeasurableEquiv
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.swapMeasurableEquiv
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.measurePreserving_swap
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.measurePreserving_swap
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.jointLaw_map_first
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.jointLaw_map_first
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.jointLaw_map_second
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.jointLaw_map_second
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.source_coordinate_open_real
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.source_coordinate_open_real
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.closedStage
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.closedStage
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.measurable_closedStage
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.measurable_closedStage
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.first_open_mem_closedStage
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.first_open_mem_closedStage
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.sourceRate_le_closedStage_real
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.sourceRate_le_closedStage_real
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.closedStage_real_pos
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.closedStage_real_pos
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.measurable_closedStage_jointTail
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.measurable_closedStage_jointTail
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.monotone_closedStage
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.monotone_closedStage
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.preimage_closedStage
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.preimage_closedStage
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.iUnion_closedStage
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.iUnion_closedStage
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.delayedOpen
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.delayedOpen
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.delayedOpen_dominant
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.delayedOpen_dominant
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.not_mem_delayedOpen
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.not_mem_delayedOpen
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.mem_delayedOpen_succ
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.mem_delayedOpen_succ
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.strict_proper_step
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.strict_proper_step
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.closedStage_ne_univ
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.closedStage_ne_univ
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.tendsto_closedStage_mass_one
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.tendsto_closedStage_mass_one
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.condReal_first_eq_second
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.condReal_first_eq_second
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.tendsto_selected_posterior_deviation
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.tendsto_selected_posterior_deviation
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.jointCylinder_measureReal_eq
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.jointCylinder_measureReal_eq
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.source_mem_dlr
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.source_mem_dlr

#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.selection
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.selection
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.measurable_selection
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.measurable_selection
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.monotone_selection
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.monotone_selection
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.closedStage_eq_selection_ne_empty
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.closedStage_eq_selection_ne_empty
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.firstMasked_closed_of_mem
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.firstMasked_closed_of_mem
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.secondMasked_closed_of_mem
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.secondMasked_closed_of_mem
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.selection_allClosed
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.selection_allClosed
#check FKLimit.JointStoppedKernel.ProperInfiniteResidual.not_cofinal_selection_allClosed
#print axioms FKLimit.JointStoppedKernel.ProperInfiniteResidual.not_cofinal_selection_allClosed
