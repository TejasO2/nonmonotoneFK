import FK.HighParameterSourceFamily
import FK.HighParameterCountWindow
import FK.ResidualTailDLR

/-!
# All-source at-most-one in the high-primal complementary window

The uniform empty-device comparison of Proposition 4.2 applies to every source
FK law, without assuming primal supercriticality.  Dualizing this comparison
gives a Bernoulli majorant for every source law's dual.  The first-moment
window makes that majorant nonpercolating, and signed-grid planar separation
then gives at most one infinite primal cluster.

Primal supercriticality is needed only for *existence* of an infinite cluster;
it is not used for the at-most-one conclusion.  This module exposes that
separation and removes the old supercritical premise from the source-DLR class
identification.  It does not prove source uniqueness or identify the selected
law's zero/one branch.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2

namespace FK.PlaneTopology.GeneralSourceHighWindow

open FK.InfiniteVolume
open FK.InfiniteVolume.NestedFiniteAssembly
open FK.InfiniteVolume.ConventionTransport
open FK.SourceUniqueness
open FK.SourceRegions
open FK.SourceWindow
open FK.PlaneTopology.GridRectangleDualLimit
open FK.Configuration
open FK.ClusterCover
open FK.Planar
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open CurvatureVariance.Infra.Percolation

noncomputable section

/-- The dual of every source FK law is dominated by the explicit ordinary
Bernoulli product with complementary rate.  No first-moment or primal
supercriticality hypothesis is needed for this comparison. -/
theorem stochDom_dual_bernoulliComplement_sourceFKMeasure {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le) :
    StochDom
      (Measure.map (dualMeasurableEquiv gridCrossEquiv)
        (μ : Measure (Configuration gridGraph.edgeSet)))
      (bernoulliProduct (fun _ : gridDual.edgeSet => σ (unitOfNN p hp₁.le))) := by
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
  have hdom := dual_stochDom_bernoulliProduct gridCrossEquiv
    (fun _ : gridGraph.edgeSet => P) (μ : Measure _) hlower
  simpa only using hdom

/-- Every source FK law has almost surely at most one infinite open cluster in
the complementary first-moment window.  The primal law need not percolate and
its dual need not be identified with the selected crossed-dual law.

The proof uses the actual arbitrary-law lower comparison, order reversal under
planar complementation, and the signed all-rectangle planar implication. -/
theorem ae_globalAtMostOne_sourceFKMeasure {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le) :
    ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
      GlobalAtMostOne gridGraph ω := by
  let R : unitInterval := σ (unitOfNN p hp₁.le)
  have hroot : percolationProb gridGraph FK.SquareLatticeStar.origin R = 0 := by
    apply FK.SquareLatticeStarInterval.ordinary_nonpercolating_of_first_moment
    change (1 - (p : ℝ)) * 4 < 1
    exact hdual
  have hzeroR : percolation gridDual R {ω | HasInfiniteCluster gridDual ω} = 0 := by
    apply (FK.ReferenceBaseline.percolation_hasInfiniteCluster_eq_zero_iff_forall
      gridDual R).2
    intro x
    exact (FK.PercolationRoot.percolationProb_eq_zero_iff_root
      (o := FK.SquareLatticeStar.origin) (x := x)
      FK.SquareLatticeStar.grid_connected R).1 hroot
  have hdomDual : StochDom
      (Measure.map (dualMeasurableEquiv gridCrossEquiv)
        (μ : Measure (Configuration gridGraph.edgeSet)))
      (bernoulliProduct (fun _ : gridDual.edgeSet => R)) :=
    stochDom_dual_bernoulliComplement_sourceFKMeasure hq hq1 hp₀ hp₁ hμ
  apply ae_globalAtMostOne_of_ae_dual_noInfiniteOpenCluster
    gridGraph gridDual gridCrossEquiv
    (μ : Measure (Configuration gridGraph.edgeSet))
    FK.HighParameterExactOne.dualNonpercolationForcesPrimalAtMostOne_grid
  exact ae_noInfiniteOpenCluster_of_stochDom gridDual _ (percolation gridDual R)
    hdomDual hzeroR

/-- The all-source at-most-one theorem is nonvacuous at every interior
parameter pair in its stated window: compactness supplies a genuine source weak
limit, to which the theorem applies. -/
theorem exists_sourceFKMeasure_globalAtMostOne {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) :
    ∃ μ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le ∧
      ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
        GlobalAtMostOne gridGraph ω := by
  obtain ⟨μ, hweak⟩ := sourceWeakLimits_nonempty (G := gridGraph) hq hp₁.le
  have hmem : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le :=
    mem_sourceFKMeasures_of_weak hq hp₁.le hweak
  exact ⟨μ, hmem, ae_globalAtMostOne_sourceFKMeasure hq hq1 hp₀ hp₁ hdual hmem⟩

/-- The whole source FK family lies in every compatible all-region source-DLR
class throughout the complementary window.  Unlike the older high-parameter
family theorem, no `criticalProb < p` premise is required. -/
theorem mem_sourceDLRMeasures_of_sourceFKMeasure {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le) :
    μ ∈ SourceDLRMeasures Φ := by
  exact mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_globalAtMostOne
    FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin
    hq hp₁.le Φ hΦ hμ
    (ae_globalAtMostOne_sourceFKMeasure hq hq1 hp₀ hp₁ hdual hμ)

/-- Every source weak limit has the same all-region DLR property in the
complementary window. -/
theorem mem_sourceDLRMeasures_of_sourceWeakLimit {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceWeakLimits (G := gridGraph) hq hp₁.le) :
    μ ∈ SourceDLRMeasures Φ := by
  exact mem_sourceDLRMeasures_of_sourceFKMeasure hq hq1 hp₀ hp₁ hdual Φ hΦ
    (mem_sourceFKMeasures_of_weak hq hp₁.le hμ)

/-- The total source FK family is exactly each compatible all-region source-DLR
class, with no primal supercriticality assumption. -/
theorem sourceFKMeasures_eq_sourceDLRMeasures {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ) :
    SourceFKMeasures (G := gridGraph) hq hp₁.le = SourceDLRMeasures Φ := by
  ext μ
  constructor
  · exact mem_sourceDLRMeasures_of_sourceFKMeasure hq hq1 hp₀ hp₁ hdual Φ hΦ
  · exact mem_sourceFKMeasures_of_dlr hq hp₁.le hΦ

/-- All compatible all-region source conventions therefore have the same total
class in the complementary window. -/
theorem sourceDLRMeasures_eq_sourceDLRMeasures {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ Ψ : SourceConvention gridGraph hq hp₁.le)
    (hΦ : IsSourceGeometry Φ) (hΨ : IsSourceGeometry Ψ) :
    SourceDLRMeasures Φ = SourceDLRMeasures Ψ := by
  rw [← sourceFKMeasures_eq_sourceDLRMeasures hq hq1 hp₀ hp₁ hdual Φ hΦ,
    sourceFKMeasures_eq_sourceDLRMeasures hq hq1 hp₀ hp₁ hdual Ψ hΨ]

/-- In the enlarged common class, equality with the selected law is exactly
exterior-tail equality.  This is a reduction, not a proof that the tails agree. -/
theorem eq_highPrimalStageLaw_iff_tail_trim {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (E : VertexExhaustion GridV)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le) :
    μ = highPrimalStageLaw hq hq1 hp₀ hp₁ hdual ↔
      (μ : Measure (Configuration gridGraph.edgeSet)).trim FKLimit.tailSigma_le =
        ((highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
          ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
            Measure (Configuration gridGraph.edgeSet)).trim FKLimit.tailSigma_le := by
  let μ₀ := highPrimalStageLaw hq hq1 hp₀ hp₁ hdual
  have hμD : μ ∈ SourceDLRMeasures Φ :=
    mem_sourceDLRMeasures_of_sourceFKMeasure hq hq1 hp₀ hp₁ hdual Φ hΦ hμ
  have h₀D : μ₀ ∈ SourceDLRMeasures Φ :=
    FK.PlaneTopology.HighParameterCountWindow.mem_sourceDLR_highPrimalStageLaw_of_dual_window
      hq hq1 hp₀ hp₁ hdual Φ hΦ
  exact FK.InfiniteVolume.eq_iff_tail_trim_of_dlr
    (E.exhaustion (G := gridGraph)) (assignment E Φ) hq hp₁.le μ μ₀
    ((mem_sourceDLR_iff_mem_dlr_restrict E Φ μ).1 hμD)
    ((mem_sourceDLR_iff_mem_dlr_restrict E Φ μ₀).1 h₀D)

/-- Strong source uniqueness at the selected law, now in the entire
complementary window, is equivalent to agreement of every source law's exterior
-tail trim with the selected law's trim.  The right-hand side remains open. -/
theorem sourceFKMeasures_eq_singleton_high_iff_tail_trim {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (E : VertexExhaustion GridV)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ) :
    SourceFKMeasures (G := gridGraph) hq hp₁.le =
        {highPrimalStageLaw hq hq1 hp₀ hp₁ hdual} ↔
      ∀ μ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
        μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le →
          (μ : Measure (Configuration gridGraph.edgeSet)).trim FKLimit.tailSigma_le =
            ((highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
              ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
                Measure (Configuration gridGraph.edgeSet)).trim FKLimit.tailSigma_le := by
  let μ₀ := highPrimalStageLaw hq hq1 hp₀ hp₁ hdual
  have h₀source : μ₀ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le :=
    FK.PlaneTopology.HighParameterCountWindow.mem_sourceFKMeasures_highPrimalStageLaw_of_dual_window
      hq hq1 hp₀ hp₁ hdual Φ hΦ
  constructor
  · intro hset μ hμ
    have hμ₀ : μ = μ₀ := by
      rw [hset] at hμ
      exact Set.mem_singleton_iff.mp hμ
    subst μ
    rfl
  · intro htail
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨h₀source, ?_⟩
    intro μ hμ
    exact (eq_highPrimalStageLaw_iff_tail_trim
      hq hq1 hp₀ hp₁ hdual E Φ hΦ hμ).2 (htail μ hμ)

end

end FK.PlaneTopology.GeneralSourceHighWindow

#print axioms FK.PlaneTopology.GeneralSourceHighWindow.stochDom_dual_bernoulliComplement_sourceFKMeasure
#print axioms FK.PlaneTopology.GeneralSourceHighWindow.ae_globalAtMostOne_sourceFKMeasure
#print axioms FK.PlaneTopology.GeneralSourceHighWindow.exists_sourceFKMeasure_globalAtMostOne
#print axioms FK.PlaneTopology.GeneralSourceHighWindow.mem_sourceDLRMeasures_of_sourceFKMeasure
#print axioms FK.PlaneTopology.GeneralSourceHighWindow.mem_sourceDLRMeasures_of_sourceWeakLimit
#print axioms FK.PlaneTopology.GeneralSourceHighWindow.sourceFKMeasures_eq_sourceDLRMeasures
#print axioms FK.PlaneTopology.GeneralSourceHighWindow.sourceDLRMeasures_eq_sourceDLRMeasures
#print axioms FK.PlaneTopology.GeneralSourceHighWindow.eq_highPrimalStageLaw_iff_tail_trim
#print axioms FK.PlaneTopology.GeneralSourceHighWindow.sourceFKMeasures_eq_singleton_high_iff_tail_trim
