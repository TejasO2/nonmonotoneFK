import FK.CoarseBondSite
import FK.GridDualIncidence

/-!
# Critical self-duality and the primal/dual coexistence reduction

At the self-dual parameter `1/2`, ordinary Bernoulli bond percolation on the
square lattice has exactly the same law as its complementary face-dual
configuration.  This file transports the proved Burton--Keane and zero--one
results through that identity.

The main consequence is an exact reduction for Harris' critical
nonpercolation bound: the root percolation probability at `1/2` vanishes iff
almost-sure coexistence of a unique primal and a unique dual infinite cluster
fails.  Thus a proof ruling out that coexistence yields `1/2 ≤ criticalProb`.
No such planar exclusion is assumed here, and no `criticalProb = 1/2` claim is
made.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.CriticalSelfDuality

open FK.Configuration
open FK.ClusterCover
open FK.InfiniteClusterErgodicity
open FK.InfiniteVolume.ConventionTransport
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.OrdinaryExactOne

noncomputable section

/-- The self-dual Bernoulli parameter. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

@[simp] lemma coe_half : (half : ℝ) = 1 / 2 := rfl

lemma half_pos : 0 < (half : ℝ) := by norm_num

lemma half_lt_one : (half : ℝ) < 1 := by norm_num

@[simp] lemma symm_half : σ half = half := by
  apply Subtype.ext
  simp only [unitInterval.coe_symm_eq, half]
  norm_num

/-- The dual of a homogeneous Bernoulli law has the complementary parameter. -/
theorem map_dual_percolation (p : unitInterval) :
    Measure.map (dualMeasurableEquiv gridCrossEquiv) (percolation gridGraph p) =
      percolation gridDual (σ p) := by
  exact map_dual_bernoulliProduct gridCrossEquiv (fun _ => p)

/-- **Exact self-duality of the critical Bernoulli grid law.** -/
theorem map_dual_percolation_half :
    Measure.map (dualMeasurableEquiv gridCrossEquiv) (percolation gridGraph half) =
      percolation gridDual half := by
  rw [map_dual_percolation, symm_half]

/-- The event on one primal configuration that both it and its complementary
face-dual configuration have exactly one infinite open cluster. -/
def CriticalCoexistence (ω : gridGraph.edgeSet → Bool) : Prop :=
  GlobalExactlyOne gridGraph ω ∧
    GlobalExactlyOne gridDual (dualConfig gridCrossEquiv ω)

lemma measurableSet_globalExactlyOne {V : Type*} [Countable V] (G : SimpleGraph V) :
    MeasurableSet {ω | GlobalExactlyOne G ω} := by
  exact (FK.ClusterTail.measurableSet_hasInfiniteCluster G).inter
    (measurableSet_globalAtMostOne G)

lemma measurableSet_criticalCoexistence :
    MeasurableSet {ω | CriticalCoexistence ω} := by
  exact (measurableSet_globalExactlyOne gridGraph).inter
    ((measurableSet_globalExactlyOne gridDual).preimage
      (dualMeasurableEquiv gridCrossEquiv).measurable)

/-- Burton--Keane uniqueness also holds for the actual complementary dual
configuration at the self-dual point. -/
theorem ae_dual_globalAtMostOne_half :
    ∀ᵐ ω ∂(percolation gridGraph half),
      GlobalAtMostOne gridDual (dualConfig gridCrossEquiv ω) := by
  have hmapped : ∀ᵐ η ∂(Measure.map (dualMeasurableEquiv gridCrossEquiv)
      (percolation gridGraph half)), GlobalAtMostOne gridDual η := by
    rw [map_dual_percolation_half]
    exact FK.BurtonKeane.CountAssembly.SquareGrid.ae_globalAtMostOne_percolation
      half half_pos half_lt_one
  exact (ae_map_iff (dualMeasurableEquiv gridCrossEquiv).measurable.aemeasurable
    (measurableSet_globalAtMostOne gridDual)).mp hmapped

/-- If the root percolates at `1/2`, the complementary dual configuration has
exactly one infinite cluster almost surely. -/
theorem ae_dual_globalExactlyOne_of_percolationProb_ne_zero
    (hp : percolationProb gridGraph FK.SquareLatticeStar.origin half ≠ 0) :
    ∀ᵐ ω ∂(percolation gridGraph half),
      GlobalExactlyOne gridDual (dualConfig gridCrossEquiv ω) := by
  have hmapped : ∀ᵐ η ∂(Measure.map (dualMeasurableEquiv gridCrossEquiv)
      (percolation gridGraph half)), GlobalExactlyOne gridDual η := by
    rw [map_dual_percolation_half]
    exact ae_globalExactlyOne_of_percolationProb_ne_zero half half_pos half_lt_one hp
  exact (ae_map_iff (dualMeasurableEquiv gridCrossEquiv).measurable.aemeasurable
    (measurableSet_globalExactlyOne gridDual)).mp hmapped

/-- **Critical coexistence reduction, sufficient direction.**  Critical root
percolation would force almost-sure exact-one clusters in both the primal and
the dual configuration on the same sample. -/
theorem ae_criticalCoexistence_of_percolationProb_ne_zero
    (hp : percolationProb gridGraph FK.SquareLatticeStar.origin half ≠ 0) :
    ∀ᵐ ω ∂(percolation gridGraph half), CriticalCoexistence ω := by
  have hprimal := ae_globalExactlyOne_of_percolationProb_ne_zero
    half half_pos half_lt_one hp
  have hdual := ae_dual_globalExactlyOne_of_percolationProb_ne_zero hp
  filter_upwards [hprimal, hdual] with ω hω hωdual
  exact ⟨hω, hωdual⟩

/-- The global existence event is null when the root percolation probability
is zero.  Unlike a strict-subcriticality argument, this also applies at the
root threshold itself. -/
theorem measure_hasInfiniteCluster_eq_zero_of_percolationProb_eq_zero
    {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) (o : V) (p : unitInterval)
    (hp : percolationProb G o p = 0) :
    percolation G p {ω | HasInfiniteCluster G ω} = 0 := by
  rcases FK.ClusterTail.percolation_hasInfiniteCluster_zero_one G p with hzero | hone
  · exact hzero
  · have hp' : percolationProb G o p ≠ 0 :=
      (FK.PercolationRoot.percolating_measure_eq_one_iff_percolationProb_pos
        hG p).mp (by rwa [FK.PercolationRoot.percolating_eq_hasInfiniteCluster])
    exact (hp' hp).elim

/-- Conversely, zero root percolation rules out almost-sure critical
coexistence, because the primal has no infinite cluster almost surely. -/
theorem not_ae_criticalCoexistence_of_percolationProb_eq_zero
    (hp : percolationProb gridGraph FK.SquareLatticeStar.origin half = 0) :
    ¬ ∀ᵐ ω ∂(percolation gridGraph half), CriticalCoexistence ω := by
  have hnull := measure_hasInfiniteCluster_eq_zero_of_percolationProb_eq_zero
    gridGraph FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin half hp
  have hnone : ∀ᵐ ω ∂(percolation gridGraph half), ¬ HasInfiniteCluster gridGraph ω :=
    measure_eq_zero_iff_ae_notMem.mp hnull
  intro hcoex
  obtain ⟨ω, hcoex, hnone⟩ := (hcoex.and hnone).exists
  exact hnone hcoex.1.1

/-- **Exact critical dichotomy.**  Vanishing of the root percolation
probability at `1/2` is equivalent to failure of almost-sure exact-one
primal/dual coexistence. -/
theorem percolationProb_eq_zero_iff_not_ae_criticalCoexistence :
    percolationProb gridGraph FK.SquareLatticeStar.origin half = 0 ↔
      ¬ ∀ᵐ ω ∂(percolation gridGraph half), CriticalCoexistence ω := by
  constructor
  · exact not_ae_criticalCoexistence_of_percolationProb_eq_zero
  · intro hcoex
    by_contra hp
    exact hcoex (ae_criticalCoexistence_of_percolationProb_ne_zero hp)

/-- The coexistence event has full mass precisely in the hypothetical
critical-percolation case. -/
theorem measure_criticalCoexistence_eq_one_iff :
    (percolation gridGraph half) {ω | CriticalCoexistence ω} = 1 ↔
      percolationProb gridGraph FK.SquareLatticeStar.origin half ≠ 0 := by
  constructor
  · intro hone hp
    have hnull := measure_hasInfiniteCluster_eq_zero_of_percolationProb_eq_zero
      gridGraph FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin half hp
    have hzero : (percolation gridGraph half) {ω | CriticalCoexistence ω} = 0 := by
      apply measure_mono_null _ hnull
      intro ω hω
      exact hω.1.1
    rw [hzero] at hone
    exact zero_ne_one hone
  · intro hp
    exact (mem_ae_iff_prob_eq_one measurableSet_criticalCoexistence).mp
      (ae_criticalCoexistence_of_percolationProb_ne_zero hp)

/-- Almost-sure critical coexistence has the same dichotomy as root
percolation. -/
theorem ae_criticalCoexistence_iff :
    (∀ᵐ ω ∂(percolation gridGraph half), CriticalCoexistence ω) ↔
      percolationProb gridGraph FK.SquareLatticeStar.origin half ≠ 0 := by
  constructor
  · intro h
    exact measure_criticalCoexistence_eq_one_iff.mp
      ((mem_ae_iff_prob_eq_one measurableSet_criticalCoexistence).mp h)
  · intro hp
    exact (mem_ae_iff_prob_eq_one measurableSet_criticalCoexistence).mpr
      (measure_criticalCoexistence_eq_one_iff.mpr hp)

/-- Nullity of the coexistence event is exactly critical root
nonpercolation. -/
theorem measure_criticalCoexistence_eq_zero_iff :
    (percolation gridGraph half) {ω | CriticalCoexistence ω} = 0 ↔
      percolationProb gridGraph FK.SquareLatticeStar.origin half = 0 := by
  constructor
  · intro hzero
    by_contra hp
    have hone := measure_criticalCoexistence_eq_one_iff.mpr hp
    rw [hzero] at hone
    exact zero_ne_one hone
  · intro hp
    have hnull := measure_hasInfiniteCluster_eq_zero_of_percolationProb_eq_zero
      gridGraph FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin half hp
    apply measure_mono_null _ hnull
    intro ω hω
    exact hω.1.1

/-- The exact-one primal/dual coexistence event is itself a genuine zero--one
event at the self-dual point, although its indicator involves both open and
closed primal edges. -/
theorem measure_criticalCoexistence_eq_zero_or_one :
    (percolation gridGraph half) {ω | CriticalCoexistence ω} = 0 ∨
      (percolation gridGraph half) {ω | CriticalCoexistence ω} = 1 := by
  by_cases hp : percolationProb gridGraph FK.SquareLatticeStar.origin half = 0
  · exact Or.inl (measure_criticalCoexistence_eq_zero_iff.mpr hp)
  · exact Or.inr (measure_criticalCoexistence_eq_one_iff.mpr hp)

/-- Zero root percolation at a parameter places that parameter below the
repository's actual root threshold. -/
theorem le_criticalProb_of_percolationProb_eq_zero
    {V : Type*} [Countable V] (G : SimpleGraph V) (o : V) {p : unitInterval}
    (hp : percolationProb G o p = 0) : (p : ℝ) ≤ criticalProb G o := by
  exact le_sSup_image_val hp

/-- **Adequacy of the planar coexistence obstruction for Harris' bound.**  If
almost-sure exact-one primal/dual coexistence is ruled out, `1/2` is a lower
bound for the actual root critical probability. -/
theorem half_le_criticalProb_of_not_ae_criticalCoexistence
    (h : ¬ ∀ᵐ ω ∂(percolation gridGraph half), CriticalCoexistence ω) :
    (1 : ℝ) / 2 ≤ criticalProb gridGraph FK.SquareLatticeStar.origin := by
  change (half : ℝ) ≤ criticalProb gridGraph FK.SquareLatticeStar.origin
  exact le_criticalProb_of_percolationProb_eq_zero _ _
    (percolationProb_eq_zero_iff_not_ae_criticalCoexistence.mpr h)

end

end FK.CriticalSelfDuality

#check @FK.CriticalSelfDuality.map_dual_percolation
#check @FK.CriticalSelfDuality.map_dual_percolation_half
#check @FK.CriticalSelfDuality.ae_dual_globalAtMostOne_half
#check @FK.CriticalSelfDuality.ae_criticalCoexistence_of_percolationProb_ne_zero
#check @FK.CriticalSelfDuality.percolationProb_eq_zero_iff_not_ae_criticalCoexistence
#check @FK.CriticalSelfDuality.measure_criticalCoexistence_eq_one_iff
#check @FK.CriticalSelfDuality.ae_criticalCoexistence_iff
#check @FK.CriticalSelfDuality.measure_criticalCoexistence_eq_zero_iff
#check @FK.CriticalSelfDuality.measure_criticalCoexistence_eq_zero_or_one
#check @FK.CriticalSelfDuality.half_le_criticalProb_of_not_ae_criticalCoexistence

#print axioms FK.CriticalSelfDuality.half
#print axioms FK.CriticalSelfDuality.coe_half
#print axioms FK.CriticalSelfDuality.half_pos
#print axioms FK.CriticalSelfDuality.half_lt_one
#print axioms FK.CriticalSelfDuality.symm_half
#print axioms FK.CriticalSelfDuality.map_dual_percolation
#print axioms FK.CriticalSelfDuality.map_dual_percolation_half
#print axioms FK.CriticalSelfDuality.CriticalCoexistence
#print axioms FK.CriticalSelfDuality.measurableSet_globalExactlyOne
#print axioms FK.CriticalSelfDuality.measurableSet_criticalCoexistence
#print axioms FK.CriticalSelfDuality.ae_dual_globalAtMostOne_half
#print axioms FK.CriticalSelfDuality.ae_dual_globalExactlyOne_of_percolationProb_ne_zero
#print axioms FK.CriticalSelfDuality.ae_criticalCoexistence_of_percolationProb_ne_zero
#print axioms FK.CriticalSelfDuality.measure_hasInfiniteCluster_eq_zero_of_percolationProb_eq_zero
#print axioms FK.CriticalSelfDuality.not_ae_criticalCoexistence_of_percolationProb_eq_zero
#print axioms FK.CriticalSelfDuality.percolationProb_eq_zero_iff_not_ae_criticalCoexistence
#print axioms FK.CriticalSelfDuality.measure_criticalCoexistence_eq_one_iff
#print axioms FK.CriticalSelfDuality.ae_criticalCoexistence_iff
#print axioms FK.CriticalSelfDuality.measure_criticalCoexistence_eq_zero_iff
#print axioms FK.CriticalSelfDuality.measure_criticalCoexistence_eq_zero_or_one
#print axioms FK.CriticalSelfDuality.le_criticalProb_of_percolationProb_eq_zero
#print axioms FK.CriticalSelfDuality.half_le_criticalProb_of_not_ae_criticalCoexistence
