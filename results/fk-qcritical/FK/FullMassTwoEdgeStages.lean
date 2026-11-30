import FK.WeightedResidualReverse
import FK.GlobalClosedResidual

/-!
# Full-mass full-mask stages for the nonexchangeable two-edge FK cylinder

This module gives a second scoped instance for weighted residual recovery, now
on the actual nonexchangeable two-edge FK coupling with two different sources.
It treats only the observed `interiorOpenEvent` cylinder.

At stage zero, a closed exterior selects the entire finite edge set and every
other dominant selects nothing. From stage one onward every dominant selects
the entire finite edge set. The full-mask stages therefore have exact masses
`1/6`, then `1`. In particular, the noncofinal mass `5/6` is not discarded: it
is retained in every positive stage and in the unconditional marginal identity.

The stage-zero posterior identity is the previously proved closed-stratum FK
likelihood identity. The positive-stage identity reduces to the two original
interior-open marginals, both `2/3`, using their complete closed and
noncofinal contributions. Together these prove exactly zero selected-posterior
deviation and instantiate the full-mass residual wrapper.

Scope: this is a finite FK likelihood example for one source cylinder. It is
not an all-cylinder theorem, a source DLR construction, or source uniqueness.
The separate `PositiveCofinalFiniteFK` module contains the actual finite-volume
DLR witness for the exchangeable all-cylinder instance.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK

open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.WeightedResidual
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum

/-- On a finite edge set, stage zero selects all edges exactly on the closed
exterior. Every positive stage selects all edges for every dominant. -/
noncomputable def selection : ℕ → ambientG.Configuration → Finset ambientG.Edge
  | 0, η => if ExteriorClosed η then Finset.univ else ∅
  | _ + 1, _ => Finset.univ

/-- Full-mask stages: every selected edge is closed in both stopped readouts. -/
def closedStage (n : ℕ) : Set Joint :=
  {z | selection n z.2.2 = Finset.univ}

@[simp] lemma closedStage_succ (n : ℕ) : closedStage (n + 1) = Set.univ := by
  ext z
  simp [closedStage, selection]

@[simp] lemma closedStage_zero : closedStage 0 = closedDominantEvent := by
  have hne : (∅ : Finset ambientG.Edge) ≠ Finset.univ := by
    intro h
    have he : Sum.inl (default : interiorG.Edge) ∈ (∅ : Finset ambientG.Edge) := by
      rw [h]
      exact Finset.mem_univ _
    exact Finset.notMem_empty _ he
  ext z
  change (if ExteriorClosed z.2.2 then Finset.univ else ∅) = Finset.univ ↔
    ExteriorClosed z.2.2
  by_cases h : ExteriorClosed z.2.2
  · simp [h]
  · simp [h, hne]

lemma measurable_selection (n : ℕ) : Measurable (selection n) :=
  measurable_of_finite _

lemma monotone_selection (η : ambientG.Configuration) :
    Monotone (fun n ↦ selection n η) := by
  intro m n hmn
  cases m with
  | zero =>
      cases n with
      | zero => exact le_rfl
      | succ n =>
          by_cases h : ExteriorClosed η
          · simp [selection, h]
          · simp [selection, h]
  | succ m =>
      cases n with
      | zero => omega
      | succ n => exact le_rfl

lemma cofinal_selection (η : ambientG.Configuration) (K : Finset ambientG.Edge) :
    ∃ n, K ⊆ selection n η := by
  exact ⟨1, Finset.subset_univ K⟩

/-- This new full-mask selection is pointwise cofinal, including on the
original model's noncofinal stratum. -/
theorem cofinal_selection_ae :
    ∀ᵐ z ∂jointLaw.toMeasure, ∀ K : Finset ambientG.Edge,
      ∃ n, K ⊆ selection n z.2.2 := by
  filter_upwards [] with z K
  exact cofinal_selection z.2.2 K

lemma measurable_closedStage (n : ℕ) : MeasurableSet (closedStage n) :=
  MeasurableSet.of_discrete

lemma monotone_closedStage : Monotone closedStage := by
  intro m n hmn z hz
  change selection n z.2.2 = Finset.univ
  have hsub : (Finset.univ : Finset ambientG.Edge) ⊆ selection n z.2.2 := by
    rw [← show selection m z.2.2 = Finset.univ from hz]
    exact monotone_selection z.2.2 hmn
  exact Finset.Subset.antisymm (Finset.subset_univ _) hsub

lemma iUnion_closedStage : (⋃ n, closedStage n) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  rw [Set.mem_iUnion]
  exact ⟨1, by simp⟩

lemma measurableSet_univ_jointTail :
    MeasurableSet[FKLimit.JointStoppedKernel.SelectiveTail.jointTailSigma]
      (Set.univ : Set Joint) :=
  MeasurableSet.univ

/-- The actual nonexchangeable two-edge joint probability package. -/
noncomputable def probabilityLaw : ProbabilityMeasure Joint :=
  jointProbability

@[simp] lemma probabilityLaw_toMeasure :
    (probabilityLaw : Measure Joint) = jointLaw.toMeasure := rfl

/-- Stage zero has exactly the original closed-stratum mass `1/6`. -/
theorem closedStage_zero_mass :
    (probabilityLaw : Measure Joint) (closedStage 0) = ((1 / 6 : NNReal) : ℝ≥0∞) := by
  rw [closedStage_zero, probabilityLaw_toMeasure, jointLaw_closedDominant_mass]

/-- The stage-zero complement is exactly the original noncofinal event and has
its full original mass `5/6`; it is not declared null. -/
theorem closedStage_zero_compl_mass :
    (probabilityLaw : Measure Joint) (closedStage 0)ᶜ = ((5 / 6 : NNReal) : ℝ≥0∞) := by
  rw [closedStage_zero, ← noncofinalEvent_eq_closedDominant_compl,
    probabilityLaw_toMeasure, jointLaw_noncofinal_mass]

/-- The full-mass limit follows from the actual increasing exhaustion; the
stage-zero complement is not assigned zero mass. -/
theorem tendsto_closedStage_mass_one :
    Tendsto (fun n ↦ (probabilityLaw : Measure Joint).real (closedStage n))
      atTop (𝓝 1) := by
  exact tendsto_measureReal_one_of_monotone_union_jointTail
    probabilityLaw closedStage monotone_closedStage Set.univ
    measurableSet_univ_jointTail iUnion_closedStage (by simp)

/-- The complete original first/second interior-open masses agree. The proof
uses the source marginal identities and the exact `2/3` FK likelihood values,
which include both closed and noncofinal contributions. -/
theorem global_interiorOpen_mass_eq :
    (probabilityLaw : Measure Joint) (firstEvent interiorOpenEvent) =
      (probabilityLaw : Measure Joint) (secondEvent interiorOpenEvent) := by
  rw [probabilityLaw_toMeasure, GlobalResidual.jointLaw_first_marginal,
    GlobalResidual.jointLaw_second_marginal,
    ClosedStratum.firstSource_interiorOpen_mass,
    ClosedStratum.secondSource_interiorOpen_mass]

/-- Exact selected posterior agreement for the interior-open cylinder at every
full-mask stage. At stage zero this is the actual closed-stratum FK likelihood
identity; at positive stages it uses the complete original marginal identity. -/
theorem condReal_first_eq_second_interiorOpen (n : ℕ) :
    ((probabilityLaw : Measure Joint)[|closedStage n]).real
        (firstEvent interiorOpenEvent) =
      ((probabilityLaw : Measure Joint)[|closedStage n]).real
        (secondEvent interiorOpenEvent) := by
  cases n with
  | zero =>
      rw [closedStage_zero, probabilityLaw_toMeasure]
      exact congrArg ENNReal.toReal closed_selected_posterior_agreement
  | succ n =>
      simp only [closedStage_succ, ProbabilityTheory.cond_univ]
      exact congrArg ENNReal.toReal global_interiorOpen_mass_eq

/-- The selected-posterior deviation is identically zero. The positive-stage
normalizer contains the entire noncofinal `5/6` contribution. -/
theorem tendsto_selected_posterior_deviation_interiorOpen :
    Tendsto
      (fun n ↦ ((probabilityLaw : Measure Joint)[|closedStage n]).real
          (firstEvent interiorOpenEvent) -
        ((probabilityLaw : Measure Joint)[|closedStage n]).real
          (secondEvent interiorOpenEvent))
      atTop (𝓝 0) := by
  have heq : (fun n ↦
      ((probabilityLaw : Measure Joint)[|closedStage n]).real
          (firstEvent interiorOpenEvent) -
        ((probabilityLaw : Measure Joint)[|closedStage n]).real
          (secondEvent interiorOpenEvent)) =
      (fun _ : ℕ ↦ (0 : ℝ)) := by
    funext n
    rw [condReal_first_eq_second_interiorOpen]
    exact sub_self _
  rw [heq]
  exact tendsto_const_nhds

/-- Full-mass residual recovery instantiated on the nonexchangeable two-edge
finite FK law for the proved interior-open cylinder. -/
theorem jointInteriorOpen_measureReal_eq :
    (probabilityLaw : Measure Joint).real (firstEvent interiorOpenEvent) =
      (probabilityLaw : Measure Joint).real (secondEvent interiorOpenEvent) := by
  exact measureReal_jointCylinder_eq_of_jointTail_exhaustedStages
    probabilityLaw closedStage measurable_closedStage monotone_closedStage Set.univ
    measurableSet_univ_jointTail iUnion_closedStage (by simp) interiorOpenEvent
    tendsto_selected_posterior_deviation_interiorOpen

/-- The all-closed first stopped readout on a full-mask stage. -/
lemma firstMasked_closedStage {n : ℕ} {z : Joint}
    (hz : z ∈ closedStage n) (e : ambientG.Edge) :
    firstMasked (selection n) z e = false := by
  apply mask_apply_of_mem
  rw [show selection n z.2.2 = Finset.univ from hz]
  exact Finset.mem_univ e

/-- The all-closed second stopped readout on a full-mask stage. -/
lemma secondMasked_closedStage {n : ℕ} {z : Joint}
    (hz : z ∈ closedStage n) (e : ambientG.Edge) :
    secondMasked (selection n) z e = false := by
  apply mask_apply_of_mem
  rw [show selection n z.2.2 = Finset.univ from hz]
  exact Finset.mem_univ e

end FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK

/-! Fully qualified checks and axiom audits for the principal declarations. -/

#check FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.selection
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.selection
#check FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.closedStage
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.closedStage
#check FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.cofinal_selection_ae
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.cofinal_selection_ae
#check FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.probabilityLaw
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.probabilityLaw
#check FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.closedStage_zero_mass
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.closedStage_zero_mass
#check FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.closedStage_zero_compl_mass
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.closedStage_zero_compl_mass
#check FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.tendsto_closedStage_mass_one
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.tendsto_closedStage_mass_one
#check FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.global_interiorOpen_mass_eq
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.global_interiorOpen_mass_eq
#check FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.condReal_first_eq_second_interiorOpen
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.condReal_first_eq_second_interiorOpen
#check FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.tendsto_selected_posterior_deviation_interiorOpen
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.tendsto_selected_posterior_deviation_interiorOpen
#check FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.jointInteriorOpen_measureReal_eq
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.jointInteriorOpen_measureReal_eq
#check FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.firstMasked_closedStage
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.firstMasked_closedStage
#check FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.secondMasked_closedStage
#print axioms FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK.secondMasked_closedStage
