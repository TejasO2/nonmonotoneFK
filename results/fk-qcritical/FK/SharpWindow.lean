import FK.HighParameterExactOne
import FK.Literature.HarrisKesten
import FK.SourceTheorem19

/-!
# The exact classical window for one infinite cluster on the square grid, `q < 1`

The public high-parameter phase (`FK.HighParameterExactOne`,
`FK.HighParameterStageUniqueness`) proves that a source FK law on the square
grid has exactly one infinite cluster when the ordinary primal Bernoulli lower
law is supercritical and the *complementary* dual Bernoulli law satisfies the
first-moment bound `4 (1 - p) < 1`.

The first-moment bound is only a sufficient condition for non-percolation of
the complementary law.  This file replaces it by the critical value of the
square lattice, i.e. it proves the paper's window at `δ'' = 0`:

* primal: `p_c (Z^2) < p`,
* dual:   `1 - p < p_c (Z^2)`   (for `q < 1` this is `max (p*, p'*) < p_c (G*)`),

with `p_c` kept as the critical probability of the actual square grid and, in
the `Kesten` corollaries, instantiated with the cited input
`FK.Literature.KestenCriticalProbability` (only `p_c = 1/2`).

Scope: `G = Z^2`, the square-grid dual `gridDual`, `0 < q < 1`, `0 < p < 1`,
every member of the arbitrary-exhaustion source family `SourceFKMeasures`
(weak limits and compatible geometric DLR laws).  No AG/enhancement shift, no
duality of measures and no strong uniqueness is used or claimed.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2

namespace FK.SharpWindow

open FK.InfiniteVolume
open FK.InfiniteVolume.NestedFiniteAssembly
open FK.InfiniteVolume.ConventionTransport
open FK.SourceUniqueness
open FK.Configuration
open FK.ClusterCover
open FK.Planar
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open CurvatureVariance.Infra.Percolation

noncomputable section

universe u

/-- Root form: below the critical probability of the square grid the
complementary Bernoulli law does not percolate at the origin. -/
theorem complement_percolationProb_eq_zero
    {p : NNReal} (hp1 : p < 1)
    (hcomp : 1 - (p : ℝ) < criticalProb gridGraph FK.SquareLatticeStar.origin) :
    percolationProb gridGraph FK.SquareLatticeStar.origin
      (σ (unitOfNN p hp1.le)) = 0 := by
  apply CurvatureVariance.Infra.Percolation.percolationProb_eq_zero_of_lt_criticalProb
    FK.SquareLatticeStar.grid_connected
  change 1 - (p : ℝ) < criticalProb gridGraph FK.SquareLatticeStar.origin
  exact hcomp

/-- **Dual non-percolation in the exact window.**  Under `p_c < p` and
`1 - p < p_c`, the complementary Bernoulli product on the square-grid dual has
no infinite cluster at all. -/
theorem percolation_gridDual_complement_eq_zero
    {p : NNReal} (hp1 : p < 1)
    (hcomp : 1 - (p : ℝ) < criticalProb gridGraph FK.SquareLatticeStar.origin) :
    percolation gridDual (σ (unitOfNN p hp1.le))
      {ω | HasInfiniteCluster gridDual ω} = 0 := by
  apply (FK.ReferenceBaseline.percolation_hasInfiniteCluster_eq_zero_iff_forall
    gridDual (σ (unitOfNN p hp1.le))).2
  intro x
  exact (FK.PercolationRoot.percolationProb_eq_zero_iff_root
    (o := FK.SquareLatticeStar.origin) (x := x)
    FK.SquareLatticeStar.grid_connected (σ (unitOfNN p hp1.le))).1
    (complement_percolationProb_eq_zero hp1 hcomp)

/-- **Reusable engine.**  A law on the square grid which is stochastically
below the uniform Bernoulli product at rate `p` has almost surely exactly one
infinite open cluster, provided the primal product at rate `p` percolates and
the complementary product at rate `1 - p` does not. -/
theorem ae_exactlyOneInfiniteCluster_of_lowerDomination_of_window
    {p : NNReal} (hp1 : p < 1)
    (φ : Measure (Configuration gridGraph.edgeSet)) [IsProbabilityMeasure φ]
    (hlower : StochDom (bernoulliProduct (fun _ : gridGraph.edgeSet =>
      (unitOfNN p hp1.le : unitInterval))) φ)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hcomp : 1 - (p : ℝ) < criticalProb gridGraph FK.SquareLatticeStar.origin) :
    ∀ᵐ ω ∂φ, ExactlyOneInfiniteCluster gridGraph ω := by
  let P : unitInterval := unitOfNN p hp1.le
  have hone : bernoulliProduct (fun _ : gridGraph.edgeSet => P)
      {ω | HasInfiniteCluster gridGraph ω} = 1 := by
    change (FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet => P) : Measure _)
      {ω | HasInfiniteCluster gridGraph ω} = 1
    exact FK.ReferenceBaseline.percolation_hasInfiniteCluster_eq_one_of_criticalProb_lt
      gridGraph FK.SquareLatticeStar.origin
      (show criticalProb gridGraph FK.SquareLatticeStar.origin < (P : ℝ) by
        simpa only [P, unitOfNN] using hpc)
  apply FK.Planar.ae_exactlyOneInfiniteCluster_of_primal_bernoulliProduct_stochDom
    gridGraph gridDual gridCrossEquiv (fun _ => P) φ
    FK.HighParameterExactOne.dualNonpercolationForcesPrimalAtMostOne_grid
    hlower ?_ hone
  change percolation gridDual (σ P) {ω | HasInfiniteCluster gridDual ω} = 0
  exact percolation_gridDual_complement_eq_zero hp1 hcomp

/-- The uniform lower comparison of the source family, in the form of the
engine's hypothesis. -/
theorem sourceFKMeasure_stochDom_bernoulliConst
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    StochDom (bernoulliProduct (fun _ : gridGraph.edgeSet =>
      (unitOfNN p hp1.le : unitInterval)))
      (μ : Measure (Configuration gridGraph.edgeSet)) := by
  let P : unitInterval := unitOfNN p hp1.le
  let e₀ : gridGraph.edgeSet :=
    ⟨s(((0 : ℤ), (0 : ℤ)), ((1 : ℤ), (0 : ℤ))), gridAdj_fst_add 0 0⟩
  have hlowerPM := FK.HighParameterExactOne.bernoulliConst_dominatedBy_sourceFKMeasure_q_lt_one
    hq hp0 hp1 hq1 e₀ hμ
  intro A hA hAupper
  change (FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet => P) : Measure _) A ≤
    (μ : Measure _) A
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact_mod_cast hlowerPM A hA hAupper

/-- **Every source FK law has exactly one infinite cluster throughout the exact
classical window** `p_c (Z^2) < p` and `1 - p < p_c (Z^2)`. -/
theorem ae_exactlyOneInfiniteCluster_of_window
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hcomp : 1 - (p : ℝ) < criticalProb gridGraph FK.SquareLatticeStar.origin)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
      ExactlyOneInfiniteCluster gridGraph ω :=
  ae_exactlyOneInfiniteCluster_of_lowerDomination_of_window hp1
    (μ : Measure (Configuration gridGraph.edgeSet))
    (sourceFKMeasure_stochDom_bernoulliConst hq hq1 hp0 hp1 hμ) hpc hcomp

/-- **The actual face-dual law of every source FK law is non-percolating in the
same window.**  This is the paper's step "`ω*` has a.s. no infinite cluster,
so `ω` has a.s. at most one infinite cluster", with the complementary dual
product at the exact rate `1 - p` and no first-moment bound. -/
theorem ae_dual_noInfiniteCluster_of_window
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hcomp : 1 - (p : ℝ) < criticalProb gridGraph FK.SquareLatticeStar.origin)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    ∀ᵐ ω' ∂(Measure.map (dualMeasurableEquiv gridCrossEquiv)
        (μ : Measure (Configuration gridGraph.edgeSet))),
      NoInfiniteOpenCluster gridDual ω' := by
  let P : unitInterval := unitOfNN p hp1.le
  have hlower := sourceFKMeasure_stochDom_bernoulliConst hq hq1 hp0 hp1 hμ
  have hdom := dual_stochDom_bernoulliProduct gridCrossEquiv
    (fun _ : gridGraph.edgeSet => P) (μ : Measure (Configuration gridGraph.edgeSet))
    hlower
  have hzero : bernoulliProduct (fun f : gridDual.edgeSet => σ P)
      {ω | HasInfiniteCluster gridDual ω} = 0 := by
    change percolation gridDual (σ P) {ω | HasInfiniteCluster gridDual ω} = 0
    exact percolation_gridDual_complement_eq_zero hp1 hcomp
  exact FK.Planar.ae_noInfiniteOpenCluster_of_stochDom gridDual _ _ hdom hzero

/-- **At most one infinite cluster in the same window**, with no primal
supercriticality needed: the sharpened form of
`FK.PlaneTopology.GeneralSourceHighWindow.ae_globalAtMostOne_sourceFKMeasure`. -/
theorem ae_globalAtMostOne_of_window
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hcomp : 1 - (p : ℝ) < criticalProb gridGraph FK.SquareLatticeStar.origin)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
      GlobalAtMostOne gridGraph ω :=
  FK.Planar.ae_globalAtMostOne_of_ae_dual_noInfiniteOpenCluster
    gridGraph gridDual gridCrossEquiv
    (μ : Measure (Configuration gridGraph.edgeSet))
    FK.HighParameterExactOne.dualNonpercolationForcesPrimalAtMostOne_grid
    (ae_dual_noInfiniteCluster_of_window hq hq1 hp0 hp1 hcomp hμ)

/-- **Harris form: at most one infinite cluster up to and including the
critical parameter `p = 1/2`.**  Harris' critical non-percolation at rate
`1/2`, monotonicity of Bernoulli percolation, and the signed square-grid
separation give `GlobalAtMostOne` for every source FK law as soon as
`1/2 ≤ p`; no value of `p_c` is needed and the primal need not percolate. -/
theorem ae_globalAtMostOne_of_half_le
    (hH : FK.Literature.HarrisCriticalNonpercolation)
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hhalf : (1 : ℝ) / 2 ≤ (p : ℝ))
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
      GlobalAtMostOne gridGraph ω := by
  let P : unitInterval := unitOfNN p hp1.le
  let R : unitInterval := σ P
  have hroot : percolationProb gridGraph FK.SquareLatticeStar.origin R = 0 := by
    have hmono : percolationProb gridGraph FK.SquareLatticeStar.origin R ≤
        percolationProb gridGraph FK.SquareLatticeStar.origin
          FK.OrdinarySelfDualCrossing.halfRate := by
      apply percolationProb_mono (G := gridGraph) (o := FK.SquareLatticeStar.origin)
        FK.SquareLatticeStar.grid_connected
      change 1 - (p : ℝ) ≤ 1 / 2
      linarith
    rw [show percolationProb gridGraph FK.SquareLatticeStar.origin
      FK.OrdinarySelfDualCrossing.halfRate = 0 from hH] at hmono
    exact le_antisymm hmono bot_le
  have hzeroR : percolation gridDual R {ω | HasInfiniteCluster gridDual ω} = 0 := by
    apply (FK.ReferenceBaseline.percolation_hasInfiniteCluster_eq_zero_iff_forall
      gridDual R).2
    intro x
    exact (FK.PercolationRoot.percolationProb_eq_zero_iff_root
      (o := FK.SquareLatticeStar.origin) (x := x)
      FK.SquareLatticeStar.grid_connected R).1 hroot
  have hlower := sourceFKMeasure_stochDom_bernoulliConst hq hq1 hp0 hp1 hμ
  have hdom := dual_stochDom_bernoulliProduct gridCrossEquiv
    (fun _ : gridGraph.edgeSet => P) (μ : Measure (Configuration gridGraph.edgeSet))
    hlower
  have hzero : bernoulliProduct (fun f : gridDual.edgeSet => σ P)
      {ω | HasInfiniteCluster gridDual ω} = 0 := by
    change percolation gridDual R {ω | HasInfiniteCluster gridDual ω} = 0
    exact hzeroR
  have hdualAE := FK.Planar.ae_noInfiniteOpenCluster_of_stochDom gridDual _ _ hdom hzero
  exact FK.Planar.ae_globalAtMostOne_of_ae_dual_noInfiniteOpenCluster
    gridGraph gridDual gridCrossEquiv
    (μ : Measure (Configuration gridGraph.edgeSet))
    FK.HighParameterExactOne.dualNonpercolationForcesPrimalAtMostOne_grid hdualAE

/-- **Kesten form.**  On the square grid the exact classical window is
`1/2 < p < 1`; the only cited input is Kesten's critical probability. -/
theorem ae_exactlyOneInfiniteCluster_of_half_lt
    (hK : FK.Literature.KestenCriticalProbability)
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hhalf : (1 : ℝ) / 2 < (p : ℝ))
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
      ExactlyOneInfiniteCluster gridGraph ω := by
  have hcrit : criticalProb gridGraph FK.SquareLatticeStar.origin = 1 / 2 := hK
  refine ae_exactlyOneInfiniteCluster_of_window hq hq1 hp0 hp1 ?_ ?_ hμ
  · rw [hcrit]; linarith
  · rw [hcrit]; linarith

/-- Kesten form of the dual non-percolation statement. -/
theorem ae_dual_noInfiniteCluster_of_half_lt
    (hK : FK.Literature.KestenCriticalProbability)
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hhalf : (1 : ℝ) / 2 < (p : ℝ))
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    ∀ᵐ ω' ∂(Measure.map (dualMeasurableEquiv gridCrossEquiv)
        (μ : Measure (Configuration gridGraph.edgeSet))),
      NoInfiniteOpenCluster gridDual ω' := by
  have hcrit : criticalProb gridGraph FK.SquareLatticeStar.origin = 1 / 2 := hK
  refine ae_dual_noInfiniteCluster_of_window hq hq1 hp0 hp1 ?_ hμ
  rw [hcrit]; linarith

/-- The extended infinite-cluster count form in the same window. -/
theorem ae_infiniteClusterCount_eq_one_of_half_lt
    (hK : FK.Literature.KestenCriticalProbability)
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hhalf : (1 : ℝ) / 2 < (p : ℝ))
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
      FK.InfiniteClusterErgodicity.infiniteClusterCount gridGraph ω = 1 := by
  filter_upwards [ae_exactlyOneInfiniteCluster_of_half_lt hK hq hq1 hp0 hp1 hhalf hμ]
    with ω hω
  exact (FK.OrdinaryExactOne.globalExactlyOne_iff_infiniteClusterCount_eq_one
    gridGraph ω).1 hω

/-- The window is nonempty and the conclusion is not vacuous: an actual source
FK law exists in it for every `0 < q < 1`. -/
theorem exists_sourceFKMeasure_half_lt (hK : FK.Literature.KestenCriticalProbability)
    {q : NNReal} (hq : 0 < q) (hq1 : q < 1) :
    ∃ (p : NNReal) (_hp0 : 0 < p) (hp1 : p < 1),
      (1 : ℝ) / 2 < (p : ℝ) ∧
      ∃ μ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
        μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le ∧
        ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
          ExactlyOneInfiniteCluster gridGraph ω := by
  have hp3 : (3 : NNReal) / 4 < 1 := by norm_num
  have hp0 : (0 : NNReal) < (3 : NNReal) / 4 := by norm_num
  have hhalf : (1 : ℝ) / 2 < ((3 : NNReal) / 4 : ℝ) := by norm_num
  obtain ⟨μ, hweak⟩ := sourceWeakLimits_nonempty (G := gridGraph) hq hp3.le
  have hmem : μ ∈ SourceFKMeasures (G := gridGraph) hq hp3.le :=
    mem_sourceFKMeasures_of_weak hq hp3.le hweak
  exact ⟨(3 : NNReal) / 4, hp0, hp3, hhalf, μ, hmem,
    ae_exactlyOneInfiniteCluster_of_half_lt hK hq hq1 hp0 hp3 hhalf hmem⟩

/-- **Headline.**  Theorem 1.11's cluster conclusion for `G = Z^2` at
`q < 1` throughout the exact classical window, at the critical value itself
included for at-most-one.  Cited inputs: Harris' critical non-percolation and
Kesten's `p_c (Z^2) = 1/2`; nothing else. -/
theorem theorem_1_11_cluster_conclusion_grid
    (hH : FK.Literature.HarrisCriticalNonpercolation)
    (hK : FK.Literature.KestenCriticalProbability)
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hhalf : (1 : ℝ) / 2 ≤ (p : ℝ))
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    (∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
        GlobalAtMostOne gridGraph ω) ∧
      ((1 : ℝ) / 2 < (p : ℝ) →
        ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
          ExactlyOneInfiniteCluster gridGraph ω) :=
  ⟨ae_globalAtMostOne_of_half_le hH hq hq1 hp0 hp1 hhalf hμ,
    fun hlt => ae_exactlyOneInfiniteCluster_of_half_lt hK hq hq1 hp0 hp1 hlt hμ⟩

/-- **The convention has no effect in the window.**  In the exact classical
window (`p ≥ 1/2`, `q < 1`) every source FK law on the square grid satisfies the
all-finite-region DLR equations of *every* coherent geometric source convention,
by the public source-scope Proposition 1.8(2) applied to the at-most-one
statement above.  This is the paper's step "the convention has no effect",
proved here at the critical value itself. -/
theorem mem_sourceDLRMeasures_of_half_le
    (hH : FK.Literature.HarrisCriticalNonpercolation)
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hhalf : (1 : ℝ) / 2 ≤ (p : ℝ))
    (Φ : FK.SourceRegions.SourceConvention gridGraph hq hp1.le)
    (hΦ : FK.SourceRegions.IsSourceGeometry Φ)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    μ ∈ FK.SourceRegions.SourceDLRMeasures Φ :=
  FK.SourceUniqueness.mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_globalAtMostOne
    FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin hq hp1.le Φ hΦ hμ
    (ae_globalAtMostOne_of_half_le hH hq hq1 hp0 hp1 hhalf hμ)

end

end FK.SharpWindow

#print axioms FK.SharpWindow.complement_percolationProb_eq_zero
#print axioms FK.SharpWindow.percolation_gridDual_complement_eq_zero
#print axioms FK.SharpWindow.ae_exactlyOneInfiniteCluster_of_lowerDomination_of_window
#print axioms FK.SharpWindow.sourceFKMeasure_stochDom_bernoulliConst
#print axioms FK.SharpWindow.ae_exactlyOneInfiniteCluster_of_window
#print axioms FK.SharpWindow.ae_dual_noInfiniteCluster_of_window
#print axioms FK.SharpWindow.ae_globalAtMostOne_of_window
#print axioms FK.SharpWindow.ae_globalAtMostOne_of_half_le
#print axioms FK.SharpWindow.ae_exactlyOneInfiniteCluster_of_half_lt
#print axioms FK.SharpWindow.ae_dual_noInfiniteCluster_of_half_lt
#print axioms FK.SharpWindow.ae_infiniteClusterCount_eq_one_of_half_lt
#print axioms FK.SharpWindow.exists_sourceFKMeasure_half_lt
#print axioms FK.SharpWindow.mem_sourceDLRMeasures_of_half_le
#print axioms FK.SharpWindow.theorem_1_11_cluster_conclusion_grid
