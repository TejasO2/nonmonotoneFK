import FK.HarrisContactCollision

/-!
# Critical nullity of the full robust alternating-contact event

`HarrisContactCollision` gives a pointwise geometric obstruction after exact-one
primal/dual coexistence has been supplied. This file supplies the probabilistic
step at the self-dual point, without assuming critical percolation or
nonpercolation and without any arm-probability hypothesis.

The event `RobustAlternatingContacts` quantifies over arbitrary integer primal
and dual contact vertices. It requires both contacts on each side to belong to
infinite open clusters, together with all four robust directional arms. At
`p = 1/2`, ordinary Burton--Keane uniqueness and its exact complementary-dual
transport hold almost surely. On their intersection, the event would supply
exact-one coexistence and hence contradict the finite alternating-contact
collision. Consequently the event is almost surely absent and has measure zero.

This is not a proof of Harris nonpercolation. In particular, it proves that the
full event cannot have the positive critical probability requested by a naive
robust-arm route. It says nothing about weaker, bounded, or non-robust arm
events, and it does not construct a replacement positive-probability input.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.CriticalSelfDuality.RobustContactNullity

open FK.Configuration
open FK.ClusterCover
open FK.InfiniteClusterErgodicity
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.ConventionGeometry
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.HarrisContactCollision
open FK.CriticalSelfDuality

noncomputable section

/-- Four robust alternating arms at infinite primal and complementary-dual
contacts. All contact vertices are arbitrary integer vertices; there is no
fixed origin, stationary-law, or exact-one-coexistence assumption in this
predicate. -/
def RobustAlternatingContacts (ω : gridGraph.edgeSet → Bool) : Prop :=
  ∃ u v f g : GridV,
    ExteriorInfiniteCluster gridGraph ω Set.univ u ∧
    ExteriorInfiniteCluster gridGraph ω Set.univ v ∧
    ExteriorInfiniteCluster gridDual (dualConfig gridCrossEquiv ω) Set.univ f ∧
    ExteriorInfiniteCluster gridDual (dualConfig gridCrossEquiv ω) Set.univ g ∧
    RobustLeftArm ω u ∧ RobustRightArm ω v ∧
    RobustBottomArm ω f ∧ RobustTopArm ω g

/-- An infinite contact in the full open graph witnesses the repository's
existence predicate `HasInfiniteCluster`. -/
lemma hasInfiniteCluster_of_exteriorInfiniteCluster
    {V : Type*} (G : SimpleGraph V) {ω : G.edgeSet → Bool} {u : V}
    (hu : ExteriorInfiniteCluster G ω Set.univ u) : HasInfiniteCluster G ω := by
  refine ⟨u, ?_⟩
  rwa [clusterAvoid_empty_eq]

/-- Global primal and dual at-most-one uniqueness turns the infinite contacts
in `RobustAlternatingContacts` into exact-one coexistence. -/
lemma criticalCoexistence_of_robustAlternatingContacts_of_uniqueness
    {ω : gridGraph.edgeSet → Bool}
    (hprimal : GlobalAtMostOne gridGraph ω)
    (hdual : GlobalAtMostOne gridDual (dualConfig gridCrossEquiv ω))
    (h : RobustAlternatingContacts ω) : CriticalCoexistence ω := by
  obtain ⟨u, v, f, g, hu, hv, hf, hg, hl, hr, hb, ht⟩ := h
  refine ⟨⟨hasInfiniteCluster_of_exteriorInfiniteCluster gridGraph hu, hprimal⟩,
    ⟨hasInfiniteCluster_of_exteriorInfiniteCluster gridDual hf, hdual⟩⟩

/-- **Pointwise collision on the uniqueness event.** No configuration with
global primal and dual uniqueness can contain the full robust alternating
contact package. -/
theorem not_robustAlternatingContacts_of_uniqueness
    {ω : gridGraph.edgeSet → Bool}
    (hprimal : GlobalAtMostOne gridGraph ω)
    (hdual : GlobalAtMostOne gridDual (dualConfig gridCrossEquiv ω)) :
    ¬ RobustAlternatingContacts ω := by
  intro h
  obtain ⟨u, v, f, g, hu, hv, hf, hg, hl, hr, hb, ht⟩ := h
  have hcoex : CriticalCoexistence ω :=
    ⟨⟨hasInfiniteCluster_of_exteriorInfiniteCluster gridGraph hu, hprimal⟩,
      ⟨hasInfiniteCluster_of_exteriorInfiniteCluster gridDual hf, hdual⟩⟩
  exact not_criticalCoexistence_of_robustAlternatingArms
    hcoex hu hv hf hg hl hr hb ht

/-- **Almost-sure exclusion at the self-dual parameter.** This uses only the
proved same-sample primal/dual Burton--Keane uniqueness theorems. Neither root
percolation nor its absence is assumed. -/
theorem ae_not_robustAlternatingContacts_half :
    ∀ᵐ ω ∂(percolation gridGraph half), ¬ RobustAlternatingContacts ω := by
  filter_upwards [
    FK.BurtonKeane.CountAssembly.SquareGrid.ae_globalAtMostOne_percolation
      half half_pos half_lt_one,
    ae_dual_globalAtMostOne_half] with ω hprimal hdual
  exact not_robustAlternatingContacts_of_uniqueness hprimal hdual

/-- **Exact critical nullity.** The global full robust alternating-contact event
has critical Bernoulli measure zero. Since a null set is null measurable, this
statement does not need a separate Borel-measurability construction for the arm
quantifiers. -/
theorem measure_robustAlternatingContacts_half :
    percolation gridGraph half {ω | RobustAlternatingContacts ω} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  exact ae_not_robustAlternatingContacts_half

/-- The full event is therefore not a positive-probability route to the Harris
input at `1/2`. -/
theorem measure_robustAlternatingContacts_half_ne_one :
    percolation gridGraph half {ω | RobustAlternatingContacts ω} ≠ 1 := by
  rw [measure_robustAlternatingContacts_half]
  exact zero_ne_one

end

end FK.CriticalSelfDuality.RobustContactNullity

#check @FK.CriticalSelfDuality.RobustContactNullity.RobustAlternatingContacts
#check @FK.CriticalSelfDuality.RobustContactNullity.hasInfiniteCluster_of_exteriorInfiniteCluster
#check @FK.CriticalSelfDuality.RobustContactNullity.criticalCoexistence_of_robustAlternatingContacts_of_uniqueness
#check @FK.CriticalSelfDuality.RobustContactNullity.not_robustAlternatingContacts_of_uniqueness
#check @FK.CriticalSelfDuality.RobustContactNullity.ae_not_robustAlternatingContacts_half
#check @FK.CriticalSelfDuality.RobustContactNullity.measure_robustAlternatingContacts_half
#check @FK.CriticalSelfDuality.RobustContactNullity.measure_robustAlternatingContacts_half_ne_one

#print axioms FK.CriticalSelfDuality.RobustContactNullity.RobustAlternatingContacts
#print axioms FK.CriticalSelfDuality.RobustContactNullity.hasInfiniteCluster_of_exteriorInfiniteCluster
#print axioms FK.CriticalSelfDuality.RobustContactNullity.criticalCoexistence_of_robustAlternatingContacts_of_uniqueness
#print axioms FK.CriticalSelfDuality.RobustContactNullity.not_robustAlternatingContacts_of_uniqueness
#print axioms FK.CriticalSelfDuality.RobustContactNullity.ae_not_robustAlternatingContacts_half
#print axioms FK.CriticalSelfDuality.RobustContactNullity.measure_robustAlternatingContacts_half
#print axioms FK.CriticalSelfDuality.RobustContactNullity.measure_robustAlternatingContacts_half_ne_one
