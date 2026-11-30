import FK.HighParameterErgodicity
import FK.HighParameterSourceDLR
import FK.PlanarGlobalAssembly
import FK.ClassicalBurtonKeane

/-!
# The selected high-primal law has only the zero/one cluster-count phases

The complementary first-moment window gives nonpercolation of the selected
crossed dual.  The signed square-grid planar implication therefore gives
almost-sure at-most-one for the selected primal law without a primal
supercriticality premise.  Translation ergodicity then restricts its almost
sure constant number of infinite open clusters to zero or one.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology

namespace FK.PlaneTopology.HighParameterCountWindow

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.ConventionGeometry
open FK.InfiniteVolume.EdgeRelabel
open FK.FinitePlane
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleDualLimit
open FK.PlaneTopology.GridRectangleCofinal
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.HighParameterErgodicity
open FK.SourceUniqueness
open FK.SourceRegions
open FK.NestedMixture
open FK.NestedFinDLR
open CurvatureVariance.Infra.Percolation

noncomputable section

/-- The selected crossed-dual law is an actual source-FK law on every supplied
vertex exhaustion.  This packages the source-membership step already implicit
in its construction as an extremal crossed DLR law. -/
theorem stageDualCrossLaw_mem_sourceFKMeasures
    (E : VertexExhaustion GridV) {q r : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hs : ∀ x : GridV,
      ((NestedFinDLR.primeUnitInterval hq hr₁ : unitInterval) : ℝ) <
        criticalProb gridDual x) :
    stageDualCrossLaw hq hq1 hr₀ hr₁ hs ∈
      SourceFKMeasures (G := gridDual) hq hr₁.le := by
  let νd := stageDualCrossLaw hq hq1 hr₀ hr₁ hs
  have hcls : DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free
      hq hr₁.le = {νd} := stageDualCrossLaw_spec hq hq1 hr₀ hr₁ hs
  have hmem : νd ∈ DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free
      hq hr₁.le := by
    rw [hcls]
    exact Set.mem_singleton νd
  have htail : FK.ZeroOneOn FKLimit.tailSigma
      (νd : Measure (Configuration gridDual.edgeSet)) :=
    zeroOneOn_tailSigma_stageDualCrossLaw hq hq1 hr₀ hr₁ hs
  have hext : FK.IsExtremalIn
      ((fun η : ProbabilityMeasure (Configuration gridDual.edgeSet) =>
        (η : Measure (Configuration gridDual.edgeSet))) ''
        DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le)
      (νd : Measure (Configuration gridDual.edgeSet)) :=
    isExtremalIn_dlr_of_zeroOneOn_tail stageDualCrossFamily.exh
      stageDualCrossData.free hq hr₁.le νd hmem htail
  exact mem_sourceFKMeasures_of_weak hq hr₁.le
    ⟨E, isSourceFKLimit_of_extremal_crossed E hq hr₀ hr₁ νd hmem hext⟩

/-- Prime-subcriticality makes the selected crossed-dual law nonpercolating.
The proof uses ordinary classical source uniqueness on the dual square grid
and the source membership above; it does not require primal supercriticality. -/
theorem ae_nonPercolating_stageDualCrossLaw
    {q r : NNReal} (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hs : ∀ x : GridV,
      ((NestedFinDLR.primeUnitInterval hq hr₁ : unitInterval) : ℝ) <
        criticalProb gridDual x) :
    ∀ᵐ ω ∂(stageDualCrossLaw hq hq1 hr₀ hr₁ hs :
      Measure (Configuration gridDual.edgeSet)), ω ∈ FK.NonPercolating gridDual := by
  have hs0 : (FK.Exploration.FKCoupling.upperRateNN q r : ℝ) <
      criticalProb gridDual FK.SquareLatticeStar.origin := by
    rw [← coe_primeUnitInterval_eq_upperRateNN hq hq1 hr₀ hr₁]
    exact hs FK.SquareLatticeStar.origin
  obtain ⟨ν₀, hsource, hnp⟩ :=
    FK.ClassicalSubcritical.sourceFKMeasures_singleton_and_nonpercolating_q_lt_one
      (G := gridDual) (o := FK.SquareLatticeStar.origin)
      FK.SquareLatticeStar.grid_connected hq hr₀ hr₁ hq1 hs0
  let E : VertexExhaustion GridV := Classical.choice
    (VertexExhaustion.exists_vertexExhaustion (V := GridV))
  have hmem := stageDualCrossLaw_mem_sourceFKMeasures E hq hq1 hr₀ hr₁ hs
  rw [hsource] at hmem
  have heq : stageDualCrossLaw hq hq1 hr₀ hr₁ hs = ν₀ :=
    Set.mem_singleton_iff.mp hmem
  rw [heq]
  exact hnp

/-- Relabelling by the inverse edge equivalence, complementing, and then
applying planar dualization is the identity on configurations. -/
lemma dual_comp_cfgDual_comp_config_symm
    {E F : Type*} (e : E ≃ F) :
    (FK.Configuration.dualMeasurableEquiv e :
      Configuration E → Configuration F) ∘
        (cfgDual E : Configuration E → Configuration E) ∘
          (config e.symm : Configuration F → Configuration E) = id := by
  funext ω f
  simp only [Function.comp_apply, id_eq]
  change Bool.not (Bool.not ((config e.symm ω) (e.symm f))) = ω f
  rw [FK.TailShift.config_apply]
  simp

/-- The corresponding exact identity for pushed-forward laws. -/
theorem map_dual_cfgDual_config_symm
    {E F : Type*} (e : E ≃ F) (ν : Measure (Configuration F)) :
    Measure.map (FK.Configuration.dualMeasurableEquiv e)
      (Measure.map (cfgDual E) (Measure.map (config e.symm) ν)) = ν := by
  rw [Measure.map_map (FK.Configuration.dualMeasurableEquiv e).measurable
      (cfgDual E).measurable,
    Measure.map_map
      ((FK.Configuration.dualMeasurableEquiv e).measurable.comp (cfgDual E).measurable)
      (config e.symm).measurable]
  simp only [Function.comp_assoc, dual_comp_cfgDual_comp_config_symm,
    Measure.map_id]

/-- Equivalent no-infinite-cluster form used by the planar measure assembly. -/
theorem ae_noInfiniteOpenCluster_stageDualCrossLaw
    {q r : NNReal} (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hs : ∀ x : GridV,
      ((NestedFinDLR.primeUnitInterval hq hr₁ : unitInterval) : ℝ) <
        criticalProb gridDual x) :
    ∀ᵐ ω ∂(stageDualCrossLaw hq hq1 hr₀ hr₁ hs :
      Measure (Configuration gridDual.edgeSet)), FK.Planar.NoInfiniteOpenCluster gridDual ω := by
  exact ae_nonPercolating_stageDualCrossLaw hq hq1 hr₀ hr₁ hs

/-- Dualizing the selected high-primal law recovers its selected crossed-dual
law exactly. -/
theorem map_dualMeasurableEquiv_highPrimalStageLaw
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) :
    let hs : ∀ x : GridV,
        ((NestedFinDLR.primeUnitInterval hq
          (dualParameter_lt_one hq hp₀ hp₁.le) : unitInterval) : ℝ) <
            criticalProb gridDual x := fun x =>
      lt_criticalProb_of_first_moment (by
        rw [coe_primeUnitInterval_dualParameter hq hp₀ hp₁]
        exact hdual) x
    Measure.map (FK.Configuration.dualMeasurableEquiv gridCrossEquiv)
        (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
          Measure (Configuration gridGraph.edgeSet)) =
      (stageDualCrossLaw hq hq1 (dualParameter_pos hq hp₀ hp₁)
        (dualParameter_lt_one hq hp₀ hp₁.le) hs :
          Measure (Configuration gridDual.edgeSet)) := by
  dsimp only
  unfold highPrimalStageLaw
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [FK.PlaneTopology.TranslationDuality.config_symm_eq]
  exact map_dual_cfgDual_config_symm gridCrossEquiv _

/-- The selected high-primal law has at most one infinite open cluster almost
surely throughout its complementary first-moment window.  Unlike the existing
exact-one theorem, this does not assume `criticalProb < p`. -/
theorem ae_globalAtMostOne_highPrimalStageLaw
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) :
    ∀ᵐ ω ∂(highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
      Measure (Configuration gridGraph.edgeSet)), GlobalAtMostOne gridGraph ω := by
  let hs : ∀ x : GridV,
      ((NestedFinDLR.primeUnitInterval hq
        (dualParameter_lt_one hq hp₀ hp₁.le) : unitInterval) : ℝ) <
          criticalProb gridDual x := fun x =>
    lt_criticalProb_of_first_moment (by
      rw [coe_primeUnitInterval_dualParameter hq hp₀ hp₁]
      exact hdual) x
  apply FK.Planar.ae_globalAtMostOne_of_ae_dual_noInfiniteOpenCluster
    gridGraph gridDual gridCrossEquiv
    (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
      Measure (Configuration gridGraph.edgeSet))
    FK.HighParameterExactOne.dualNonpercolationForcesPrimalAtMostOne_grid
  rw [map_dualMeasurableEquiv_highPrimalStageLaw hq hq1 hp₀ hp₁ hdual]
  exact ae_noInfiniteOpenCluster_stageDualCrossLaw hq hq1
    (dualParameter_pos hq hp₀ hp₁) (dualParameter_lt_one hq hp₀ hp₁.le) hs

/-- The selected high-primal law satisfies every compatible source-DLR
specification on every induced vertex exhaustion, using only the
complementary first-moment window.  The old proof's at-most-one input is now
supplied without primal supercriticality. -/
theorem mem_dlr_restrict_highPrimalStageLaw_of_dual_window
    (E : VertexExhaustion GridV) {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ) :
    highPrimalStageLaw hq hq1 hp₀ hp₁ hdual ∈
      DLRMeasures E.exhaustion (assignment E Φ) hq hp₁.le := by
  let μ := highPrimalStageLaw hq hq1 hp₀ hp₁ hdual
  let μs : ℕ → ProbabilityMeasure (Configuration gridGraph.edgeSet) := fun n =>
    (stageBox n).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (stageDim n) (stageDim n)).freeBoundary)
      (stageBox n).closedExterior
  have hμ : Tendsto μs atTop (𝓝 μ) := by
    exact tendsto_stage_free_primal_conditionalLaw_of_complement_first_moment
      hq hq1 hp₀ hp₁ hdual (fun n => (stageBox n).closedExterior)
  have hDLR : ∀ m, ∀ᶠ n in atTop, (E.box (G := gridGraph) m).IsDLR hq hp₁.le
      (E.data.free.partition m) (E.data.measurable_components m) (μs n) := by
    intro m
    exact HighParameterSourceDLR.eventually_isDLR_free_of_stage_closedExterior
      (constantBoxData E.data m) (E.data_vertex_injective m) hq hp₀ hp₁
  have hglobal : ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
      GlobalAtMostOne gridGraph ω := by
    exact ae_globalAtMostOne_highPrimalStageLaw hq hq1 hp₀ hp₁ hdual
  have hunique : AEAtMostOne E.data.geometry μ := by
    intro m
    have hgood := InfiniteVolume.GlobalFiniteEnergy.ae_globalAtMostOne_closeInside_of_tendsto_of_isDLR
      (E.box (G := gridGraph) m) hq hp₀ hp₁
      (E.data.free.partition m) (E.data.measurable_components m)
      hμ (hDLR m) hglobal
    filter_upwards [hgood] with η hη
    intro x y hx hy
    exact hη (E.data.vertex m x) (E.data.vertex m y) hx hy
  have hsource : μ ∈ DLRMeasures E.exhaustion E.data.free hq hp₁.le := by
    apply InfiniteVolume.NoncoherentStabilization.mem_dlrMeasures_of_tendsto_of_locallyStabilizes_of_atMostOne
      E.exhaustion E.data (fun _ : ℕ => E.data.free) E.data.free
      E.data.free_isGeometric hq hp₁.le hμ hDLR _ hunique
    intro m
    filter_upwards with η
    refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    exact Eventually.of_forall (fun _ _ _ => rfl)
  exact ConventionTransport.mem_dlrMeasures_of_atMostOne
    E.exhaustion E.data.geometry E.data.free (assignment E Φ) hq hp₁.le
    E.data.free_isGeometric (isGeometric_assignment E Φ hΦ) hsource hunique

/-- All-region source-DLR membership of the selected law needs no primal
supercriticality hypothesis. -/
theorem mem_sourceDLR_highPrimalStageLaw_of_dual_window {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ) :
    highPrimalStageLaw hq hq1 hp₀ hp₁ hdual ∈ SourceDLRMeasures Φ := by
  let E : VertexExhaustion GridV := Classical.choice
    (VertexExhaustion.exists_vertexExhaustion (V := GridV))
  exact (mem_sourceDLR_iff_mem_dlr_restrict E Φ _).2
    (mem_dlr_restrict_highPrimalStageLaw_of_dual_window
      E hq hq1 hp₀ hp₁ hdual Φ hΦ)

/-- Consequently the selected law belongs to the actual total source-FK
family throughout the complementary first-moment window. -/
theorem mem_sourceFKMeasures_highPrimalStageLaw_of_dual_window {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ) :
    highPrimalStageLaw hq hq1 hp₀ hp₁ hdual ∈
      SourceFKMeasures (G := gridGraph) hq hp₁.le :=
  mem_sourceFKMeasures_of_dlr hq hp₁.le hΦ
    (mem_sourceDLR_highPrimalStageLaw_of_dual_window
      hq hq1 hp₀ hp₁ hdual Φ hΦ)

/-- Tail triviality makes the selected law extremal in every compatible
restricted DLR simplex to which it belongs.  This does not assert extremality
of other source members or uniqueness of the simplex. -/
theorem isExtremalIn_dlr_restrict_highPrimalStageLaw_of_dual_window
    (E : VertexExhaustion GridV) {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ) :
    FK.IsExtremalIn
      ((fun ν : ProbabilityMeasure (Configuration gridGraph.edgeSet) =>
        (ν : Measure (Configuration gridGraph.edgeSet))) ''
        DLRMeasures E.exhaustion (assignment E Φ) hq hp₁.le)
      (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
        Measure (Configuration gridGraph.edgeSet)) := by
  exact isExtremalIn_dlr_of_zeroOneOn_tail E.exhaustion (assignment E Φ) hq hp₁.le
    (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual)
    (mem_dlr_restrict_highPrimalStageLaw_of_dual_window
      E hq hq1 hp₀ hp₁ hdual Φ hΦ)
    (zeroOneOn_tailSigma_highPrimalStageLaw hq hq1 hp₀ hp₁ hdual)

/-- Ergodic constancy and dual nonpercolation leave exactly two possible
cluster-count constants for the selected high-primal law: zero and one. -/
theorem exists_infiniteClusterCount_zero_or_one_highPrimalStageLaw
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) {a : GridV} (ha : a ≠ 0) :
    ∃ κ : ℕ∞, (κ = 0 ∨ κ = 1) ∧
      ∀ᵐ ω ∂(highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
        Measure (Configuration gridGraph.edgeSet)),
        FK.InfiniteClusterErgodicity.infiniteClusterCount gridGraph ω = κ := by
  obtain ⟨κ, hκ⟩ := ae_infiniteClusterCount_const_highPrimalStageLaw
    hq hq1 hp₀ hp₁ hdual ha
  have hle : ∀ᵐ ω ∂(highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
      Measure (Configuration gridGraph.edgeSet)),
      FK.InfiniteClusterErgodicity.infiniteClusterCount gridGraph ω ≤ 1 :=
    (ae_globalAtMostOne_highPrimalStageLaw hq hq1 hp₀ hp₁ hdual).mono fun _ hω =>
      FK.BurtonKeane.CountAssembly.globalAtMostOne_iff_infiniteClusterCount_le_one.mp hω
  have hκle : κ ≤ 1 := by
    obtain ⟨ω, hcount, hle⟩ := (hκ.and hle).exists
    rw [← hcount]
    exact hle
  exact ⟨κ, Order.le_one_iff.mp hκle, hκ⟩

/-- The selected law almost surely has either no infinite open cluster or
exactly one, with no unidentified intermediate or infinite cluster count. -/
theorem ae_infiniteClusterCount_eq_zero_or_eq_one_highPrimalStageLaw
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) {a : GridV} (ha : a ≠ 0) :
    (∀ᵐ ω ∂(highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
      Measure (Configuration gridGraph.edgeSet)),
      FK.InfiniteClusterErgodicity.infiniteClusterCount gridGraph ω = 0) ∨
    (∀ᵐ ω ∂(highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
      Measure (Configuration gridGraph.edgeSet)),
      FK.InfiniteClusterErgodicity.infiniteClusterCount gridGraph ω = 1) := by
  obtain ⟨κ, hκ, hcount⟩ := exists_infiniteClusterCount_zero_or_one_highPrimalStageLaw
    hq hq1 hp₀ hp₁ hdual ha
  rcases hκ with rfl | rfl
  · exact Or.inl hcount
  · exact Or.inr hcount

end
end FK.PlaneTopology.HighParameterCountWindow

#print axioms FK.PlaneTopology.HighParameterCountWindow.stageDualCrossLaw_mem_sourceFKMeasures
#print axioms FK.PlaneTopology.HighParameterCountWindow.ae_nonPercolating_stageDualCrossLaw
#print axioms FK.PlaneTopology.HighParameterCountWindow.dual_comp_cfgDual_comp_config_symm
#print axioms FK.PlaneTopology.HighParameterCountWindow.map_dual_cfgDual_config_symm
#print axioms FK.PlaneTopology.HighParameterCountWindow.ae_noInfiniteOpenCluster_stageDualCrossLaw
#print axioms FK.PlaneTopology.HighParameterCountWindow.map_dualMeasurableEquiv_highPrimalStageLaw
#print axioms FK.PlaneTopology.HighParameterCountWindow.ae_globalAtMostOne_highPrimalStageLaw
#print axioms FK.PlaneTopology.HighParameterCountWindow.mem_dlr_restrict_highPrimalStageLaw_of_dual_window
#print axioms FK.PlaneTopology.HighParameterCountWindow.mem_sourceDLR_highPrimalStageLaw_of_dual_window
#print axioms FK.PlaneTopology.HighParameterCountWindow.mem_sourceFKMeasures_highPrimalStageLaw_of_dual_window
#print axioms FK.PlaneTopology.HighParameterCountWindow.isExtremalIn_dlr_restrict_highPrimalStageLaw_of_dual_window
#print axioms FK.PlaneTopology.HighParameterCountWindow.exists_infiniteClusterCount_zero_or_one_highPrimalStageLaw
#print axioms FK.PlaneTopology.HighParameterCountWindow.ae_infiniteClusterCount_eq_zero_or_eq_one_highPrimalStageLaw
