import FK.HighParameterExactOne
import FK.HighParameterSourceFamily
import FK.OrdinaryTwoPoint
import FK.SourceFamily

/-!
# Normalized finite-frontier collisions in the high source phase

For an arbitrary actual `SourceFKMeasure` in the supercritical/complementary
first-moment window, the uniform lower Bernoulli comparison and FKG give a
positive common lower bound for every finite joint-infinite frontier event.
The proved exact-one phase then makes the normalized pairwise-connection
probability on that event exactly one.  The normalizer is proved positive
first; no null event is conditioned on.

These are arbitrary-source finite-frontier collision statements. They are not
an exterior-tail identity, a random-region DLR replacement, source uniqueness,
or a proof of Theorem 1.10/1.11.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2 BigOperators

namespace FK.PlaneTopology.HighSourceFrontierCollision

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.NestedFiniteAssembly
open FK.SourceUniqueness
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology
open FK.Planar
open FK.Configuration
open FK.ClusterCover
open CurvatureVariance.Infra.Percolation
open FK.OrdinaryTwoPoint

noncomputable section

variable {q p : NNReal}

/-- The ordinary lower product has positive rooted arm mass at every grid
vertex throughout the stated supercritical window. -/
lemma percolationProb_lower_pos (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (x : GridV) :
    0 < percolationProb gridGraph x (unitOfNN p hp₁.le) := by
  apply pos_iff_ne_zero.mpr
  apply (FK.PercolationRoot.percolationProb_eq_zero_iff_root
    (o := FK.SquareLatticeStar.origin) (x := x)
    FK.SquareLatticeStar.grid_connected (unitOfNN p hp₁.le)).not.mp
  exact FK.ReferenceBaseline.percolationProb_ne_zero_of_criticalProb_lt
    gridGraph FK.SquareLatticeStar.origin (by simpa only [unitOfNN] using hpc)

/-- Uniform product-arm lower bound for the joint-infinite mass of every
actual high source law. -/
theorem prod_percolationProb_le_jointInfinite_source
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le)
    (s : Finset GridV) :
    (∏ x ∈ s, percolationProb gridGraph x (unitOfNN p hp₁.le)) ≤
      (μ : Measure (Configuration gridGraph.edgeSet)) (JointInfinite gridGraph s) := by
  let P : unitInterval := unitOfNN p hp₁.le
  let e₀ : gridGraph.edgeSet :=
    ⟨s(((0 : ℤ), (0 : ℤ)), ((1 : ℤ), (0 : ℤ))), gridAdj_fst_add 0 0⟩
  have hlowerPM := FK.HighParameterExactOne.bernoulliConst_dominatedBy_sourceFKMeasure_q_lt_one
    hq hp₀ hp₁ hq1 e₀ hμ
  have hlower : StochDom (bernoulliProduct (fun _ : gridGraph.edgeSet => P))
      (μ : Measure (Configuration gridGraph.edgeSet)) := by
    intro A hA hAupper
    change (FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet => P) : Measure _) A ≤
      (μ : Measure _) A
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact_mod_cast hlowerPM A hA hAupper
  exact (prod_percolationProb_le_jointInfinite P s).trans
    (hlower (JointInfinite gridGraph s) (measurableSet_jointInfinite gridGraph s)
      (isUpperSet_jointInfinite gridGraph s))

/-- The joint-infinite conditioning event has strictly positive mass. -/
theorem jointInfinite_source_pos
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le)
    (s : Finset GridV) :
    0 < (μ : Measure (Configuration gridGraph.edgeSet)) (JointInfinite gridGraph s) := by
  have hprod : 0 < ∏ x ∈ s, percolationProb gridGraph x (unitOfNN p hp₁.le) := by
    apply pos_iff_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr fun x _ =>
      (percolationProb_lower_pos hp₁ hpc x).ne'
  exact hprod.trans_le (prod_percolationProb_le_jointInfinite_source
    hq hq1 hp₀ hp₁ hμ s)

/-- On the joint-infinite frontier, every pair of roots is connected almost
surely under the actual high source law. -/
theorem ae_pairwiseConnected_of_jointInfinite_source
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le)
    (s : Finset GridV) :
    ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
      ω ∈ JointInfinite gridGraph s → ω ∈ PairwiseConnected gridGraph s := by
  filter_upwards [
    FK.HighParameterExactOne.ae_exactlyOneInfiniteCluster_of_supercritical_complement_first_moment
      hq hq1 hp₀ hp₁ hpc hdual hμ] with ω hω hωs
  intro x hx y hy
  exact hω.2 x y (hωs x hx) (hωs y hy)

/-- The product-arm bound also limits the actual pairwise-connection event,
without conditioning. -/
theorem prod_percolationProb_le_pairwiseConnected_source
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le)
    (s : Finset GridV) :
    (∏ x ∈ s, percolationProb gridGraph x (unitOfNN p hp₁.le)) ≤
      (μ : Measure (Configuration gridGraph.edgeSet)) (PairwiseConnected gridGraph s) := by
  apply (prod_percolationProb_le_jointInfinite_source hq hq1 hp₀ hp₁ hμ s).trans
  exact measure_mono_ae (ae_pairwiseConnected_of_jointInfinite_source
    hq hq1 hp₀ hp₁ hpc hdual hμ s)

/-- Every finite pairwise-connection event is nonnull in the exact-one
window. -/
theorem pairwiseConnected_source_pos
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le)
    (s : Finset GridV) :
    0 < (μ : Measure (Configuration gridGraph.edgeSet)) (PairwiseConnected gridGraph s) := by
  have hprod : 0 < ∏ x ∈ s, percolationProb gridGraph x (unitOfNN p hp₁.le) := by
    apply pos_iff_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr fun x _ =>
      (percolationProb_lower_pos hp₁ hpc x).ne'
  exact hprod.trans_le (prod_percolationProb_le_pairwiseConnected_source
    hq hq1 hp₀ hp₁ hpc hdual hμ s)

/-- Exact raw-mass identity behind the normalized collision law. -/
theorem jointInfinite_inter_pairwiseConnected_source
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le)
    (s : Finset GridV) :
    (μ : Measure (Configuration gridGraph.edgeSet))
      (JointInfinite gridGraph s ∩ PairwiseConnected gridGraph s) =
      (μ : Measure (Configuration gridGraph.edgeSet)) (JointInfinite gridGraph s) := by
  have hsub := ae_pairwiseConnected_of_jointInfinite_source
    hq hq1 hp₀ hp₁ hpc hdual hμ s
  apply measure_congr
  filter_upwards [hsub] with ω hω
  simp only [Set.mem_inter_iff]
  apply propext
  constructor
  · intro h; exact h.1
  · intro hJs
    exact ⟨hJs, hω hJs⟩

/-- The genuine normalized conditional pairwise-connection mass is one. The
probability instance and the value one both use the proved positive
normalizer; no arbitrary convention for a null fibre is used. -/
theorem cond_pairwiseConnected_jointInfinite_source
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le)
    (s : Finset GridV) :
    ((μ : Measure (Configuration gridGraph.edgeSet))[|JointInfinite gridGraph s])
      (PairwiseConnected gridGraph s) = 1 := by
  have hJ := jointInfinite_source_pos hq hq1 hp₀ hp₁ hpc hμ s
  let _ : IsProbabilityMeasure
      ((μ : Measure (Configuration gridGraph.edgeSet))[|JointInfinite gridGraph s]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hJ.ne'
  have hinter := jointInfinite_inter_pairwiseConnected_source
    hq hq1 hp₀ hp₁ hpc hdual hμ s
  rw [ProbabilityTheory.cond_apply (measurableSet_jointInfinite gridGraph s),
    hinter]
  exact ENNReal.inv_mul_cancel hJ.ne' (measure_ne_top _ _)

/-- The same normalized statement in `Measure.real` form. -/
theorem cond_real_pairwiseConnected_jointInfinite_source
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le) (s : Finset GridV) :
    (((μ : Measure (Configuration gridGraph.edgeSet))[|JointInfinite gridGraph s])).real
      (PairwiseConnected gridGraph s) = 1 := by
  rw [Measure.real, cond_pairwiseConnected_jointInfinite_source
    hq hq1 hp₀ hp₁ hpc hdual hμ s]
  exact ENNReal.toReal_one

end

end FK.PlaneTopology.HighSourceFrontierCollision

#print axioms FK.PlaneTopology.HighSourceFrontierCollision.percolationProb_lower_pos
#print axioms FK.PlaneTopology.HighSourceFrontierCollision.prod_percolationProb_le_jointInfinite_source
#print axioms FK.PlaneTopology.HighSourceFrontierCollision.jointInfinite_source_pos
#print axioms FK.PlaneTopology.HighSourceFrontierCollision.ae_pairwiseConnected_of_jointInfinite_source
#print axioms FK.PlaneTopology.HighSourceFrontierCollision.prod_percolationProb_le_pairwiseConnected_source
#print axioms FK.PlaneTopology.HighSourceFrontierCollision.pairwiseConnected_source_pos
#print axioms FK.PlaneTopology.HighSourceFrontierCollision.jointInfinite_inter_pairwiseConnected_source
#print axioms FK.PlaneTopology.HighSourceFrontierCollision.cond_pairwiseConnected_jointInfinite_source
#print axioms FK.PlaneTopology.HighSourceFrontierCollision.cond_real_pairwiseConnected_jointInfinite_source


/-! Exact-one exterior-fibre normalization on every induced source region. -/
namespace FK.PlaneTopology.HighSourceExteriorFibre

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.ConventionGeometry
open FK.SourceUniqueness
open FK.SourceRegions
open FK.RandomRegionKernel
open FK.PlaneTopology.GridFrontier
open CurvatureVariance.Infra.Percolation

noncomputable section

/-- Global exact-one upgrades to almost-sure uniqueness of the exterior open
component containing any two infinite exterior clusters of one induced box. -/
theorem ae_atMostOne_source_exterior_high {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le)
    (s : Finset GridV) :
    ∀ᵐ η ∂((boxOf (G := gridGraph) s).exteriorMeasure μ :
      Measure (boxOf (G := gridGraph) s).Exterior),
      AtMostOneInfiniteCluster (sourceComponents (G := gridGraph) s η)
        (sourceInfinite (G := gridGraph) s η) := by
  have hD : μ ∈ SourceDLRMeasures Φ :=
    FK.HighParameterSourceFamily.mem_sourceDLRMeasures_of_sourceFKMeasure
      hq hq1 hp₀ hp₁ hpc hdual Φ hΦ hμ
  have hglobal : ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
      GlobalAtMostOne gridGraph ω := by
    filter_upwards [
      FK.HighParameterExactOne.ae_exactlyOneInfiniteCluster_of_supercritical_complement_first_moment
        hq hq1 hp₀ hp₁ hpc hdual hμ] with ω hω
    exact hω.2
  have hae := ae_forall_interior_of_ae_glue (boxOf (G := gridGraph) s) hq hp₁.le
    (Φ.partition s) (Φ.measurable_partition s) μ (hD s)
    (fun η ξ => fkMeasure_singleton_pos (boxOf (G := gridGraph) s)
      hq hp₀ hp₁ (Φ.partition s) η ξ)
    (measurableSet_globalAtMostOne gridGraph) hglobal
  filter_upwards [hae] with η hη
  rw [sourceComponents_eq_data_components (G := gridGraph) s η]
  intro x y hx hy
  exact hη (fun _ => false) x.1 y.1
    ((sourceInfinite_eq_data_infinite (G := gridGraph) s η x).1 hx)
    ((sourceInfinite_eq_data_infinite (G := gridGraph) s η y).1 hy)

/-- On almost every exterior fibre, every compatible source convention is
exactly the canonical exterior-component boundary. -/
theorem ae_sourcePartition_eq_components_high {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le)
    (s : Finset GridV) :
    ∀ᵐ η ∂((boxOf (G := gridGraph) s).exteriorMeasure μ :
      Measure (boxOf (G := gridGraph) s).Exterior),
      Φ.partition s η = sourceComponents (G := gridGraph) s η := by
  filter_upwards [ae_atMostOne_source_exterior_high
    hq hq1 hp₀ hp₁ hpc hdual Φ hΦ hμ s] with η hη
  exact eq_openComponents_of_finite_separation
    (sourceComponents (G := gridGraph) s η) (Φ.partition s η)
    (sourceInfinite (G := gridGraph) s η) (hΦ.1 s η) (hΦ.2 s η) hη

/-- The actual normalized source conditional measure has the same canonical
boundary on almost every exterior fibre of every finite induced region. -/
theorem ae_conditionalLaw_eq_components_high {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le)
    (s : Finset GridV) :
    ∀ᵐ η ∂((boxOf (G := gridGraph) s).exteriorMeasure μ :
      Measure (boxOf (G := gridGraph) s).Exterior),
      (boxOf (G := gridGraph) s).conditionalLaw hq hp₁.le (Φ.partition s) η =
        (boxOf (G := gridGraph) s).conditionalLaw hq hp₁.le
          (sourceComponents (G := gridGraph) s) η := by
  filter_upwards [ae_sourcePartition_eq_components_high
    hq hq1 hp₀ hp₁ hpc hdual Φ hΦ hμ s] with η hη
  apply Subtype.ext
  change Measure.map (fun ξ : (boxOf (G := gridGraph) s).Interior =>
      (boxOf (G := gridGraph) s).glue (η, ξ))
      ((boxOf (G := gridGraph) s).graph.fkMeasure hq hp₁.le (Φ.partition s η)) =
    Measure.map (fun ξ : (boxOf (G := gridGraph) s).Interior =>
      (boxOf (G := gridGraph) s).glue (η, ξ))
      ((boxOf (G := gridGraph) s).graph.fkMeasure hq hp₁.le
        (sourceComponents (G := gridGraph) s η))
  rw [hη]

end

end FK.PlaneTopology.HighSourceExteriorFibre

#print axioms FK.PlaneTopology.HighSourceExteriorFibre.ae_atMostOne_source_exterior_high
#print axioms FK.PlaneTopology.HighSourceExteriorFibre.ae_sourcePartition_eq_components_high
#print axioms FK.PlaneTopology.HighSourceExteriorFibre.ae_conditionalLaw_eq_components_high
