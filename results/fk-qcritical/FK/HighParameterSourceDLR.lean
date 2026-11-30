import FK.HighParameterStageUniqueness
import FK.Theorem110OneEdgeInstance
import FK.SourceConventionFree

/-!
# All-region source-DLR membership of the selected high-primal law

The fixed square-stage law in `HighParameterStageUniqueness` is not merely a
stage-limit law in the supercritical/first-moment window.  Its closed-exterior
free-stage approximants are eventually DLR on every induced finite vertex
region.  Finite-energy closure and global at-most-one-cluster uniqueness then
put the law in every geometric all-region `SourceDLRMeasures` class.

This file does not assert uniqueness of any source-DLR class, and does not
cover arbitrary source weak limits.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology

namespace FK.HighParameterSourceDLR

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.NestedFiniteAssembly
open FK.NestedMixture
open FK.NestedFinDLR
open FK.SourceUniqueness
open FK.SourceRegions
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleDualLimit
open FK.PlaneTopology.GridRectangleCofinal
open FK.PlaneTopology.GridRectangleCellRepair
open FK.Finite FK.FinitePlane
open FK.Configuration
open CurvatureVariance.Infra.Percolation

noncomputable section

local instance sourceSetoidMeasurableSpace (V : Type*) : MeasurableSpace (Setoid V) := ⊤

local instance sourceFiniteSetoid (V : Type*) [Finite V] : Finite (Setoid V) := by
  classical
  apply Finite.of_injective (fun α : Setoid V => α.r)
  intro α β h
  exact Setoid.eq_iff_rel_eq.mpr h

/-- At a closed exterior, the canonical exterior-component assignment is the
ordinary singleton (free) boundary, provided the global vertex map is injective. -/
theorem free_partition_closedExterior {V : Type*} [Countable V]
    {G : SimpleGraph V} {B : FiniteBox G.edgeSet}
    (data : SimpleGraphBoxData G (fun _ : ℕ => B))
    (hinj : Function.Injective (data.vertex 0)) :
    data.free.partition 0 B.closedExterior = B.graph.freeBoundary := by
  apply Setoid.ext
  intro x y
  change OpenConnected G (closeInside B B.closedExterior) Set.univ
    (data.vertex 0 x) (data.vertex 0 y) ↔ x = y
  have hclosed : closeInside B B.closedExterior = (fun _ => false) := by
    funext e
    simp [closeInside, FiniteBox.glue, FiniteBox.closedExterior]
  rw [hclosed]
  constructor
  · intro h
    apply hinj
    exact openConnected_empty_iff.mp h
  · intro h
    subst y
    exact OpenConnected.refl _ _ _

/-- The stage's exterior-component partition at its closed exterior is exactly
the constant free rectangle boundary used by the stage limit theorem. -/
theorem stagePrimalData_free_closedExterior (k : ℕ) :
    stagePrimalData.free.partition k (stageBox k).closedExterior =
      (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary := by
  exact free_partition_closedExterior
    (B := stageBox k) (constantBoxData stagePrimalData k)
    (stagePrimalData_vertex_injective k)

/-- Every finite labelled grid box embeds eventually into a square stage, up
to edge orientation, with compatible global vertices. -/
theorem eventually_nonempty_weakNestedBox_stagePrimal
    {B : FiniteBox gridGraph.edgeSet}
    (dataB : SimpleGraphBoxData gridGraph (fun _ : ℕ => B))
    (hinjB : Function.Injective (dataB.vertex 0)) :
    ∀ᶠ n in atTop, ∃ N : WeakNestedBox B (stageBox n), ∀ x,
      (constantBoxData stagePrimalData n).vertex 0 (N.vert x) = dataB.vertex 0 x := by
  have hcover : ∀ᶠ n in atTop, ∀ x : B.Vertex,
      dataB.vertex 0 x ∈ Set.range (stagePrimalData.vertex n) := by
    let S : Finset GridV := Finset.univ.image (fun x : B.Vertex => dataB.vertex 0 x)
    have hS : ∀ᶠ n in atTop, ∀ v ∈ S, v ∈ Set.range (stagePrimalData.vertex n) := by
      rw [Finset.eventually_all]
      intro v _hv
      obtain ⟨N, hN⟩ := stageVertex_carrier_cofinal v
      filter_upwards [eventually_ge_atTop N] with n hn
      obtain ⟨c, hc⟩ := hN n hn
      exact ⟨c, hc⟩
    filter_upwards [hS] with n hn x
    exact hn (dataB.vertex 0 x) (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
  filter_upwards [stageExhaustion.eventually_subset B.edges, hcover] with n he hv
  let N := weakNestedBoxOfVertexCover dataB
    (constantBoxData stagePrimalData n) hinjB
    (stagePrimalData_vertex_injective n) he hv
  exact ⟨N, weakNestedBoxOfVertexCover_vertex dataB
    (constantBoxData stagePrimalData n) hinjB
    (stagePrimalData_vertex_injective n) he hv⟩

/-- Closed-exterior constant-free square-stage laws are eventually DLR on
every smaller finite grid box for its canonical exterior-component assignment. -/
theorem eventually_isDLR_free_of_stage_closedExterior
    {B : FiniteBox gridGraph.edgeSet}
    (dataB : SimpleGraphBoxData gridGraph (fun _ : ℕ => B))
    (hinjB : Function.Injective (dataB.vertex 0))
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∀ᶠ n in atTop, B.IsDLR hq hp₁.le (dataB.free.partition 0)
      (dataB.measurable_components 0)
      ((stageBox n).conditionalLaw hq hp₁.le
        (fun _ => (rectanglePrimal (stageDim n) (stageDim n)).freeBoundary)
        (stageBox n).closedExterior) := by
  filter_upwards [eventually_nonempty_weakNestedBox_stagePrimal dataB hinjB] with n hn
  obtain ⟨N, hvert⟩ := hn
  let dataC := constantBoxData stagePrimalData n
  have hlarge : (stageBox n).IsDLR hq hp₁.le
      (dataC.free.partition 0) (dataC.measurable_components 0)
      ((stageBox n).conditionalLaw hq hp₁.le
        (fun _ => dataC.free.partition 0 (stageBox n).closedExterior)
        (stageBox n).closedExterior) :=
    InfiniteVolume.Scope.conditionalLaw_isDLR (stageBox n) hq hp₁.le
      (dataC.free.partition 0) (dataC.measurable_components 0)
      (stageBox n).closedExterior
  have hsmall := N.isDLR_free_of_isDLR_large dataB dataC hvert
    (stagePrimalData_vertex_injective n) hq hp₀ hp₁ _ hlarge
  change B.IsDLR hq hp₁.le (dataB.free.partition 0)
    (dataB.measurable_components 0)
    ((stageBox n).conditionalLaw hq hp₁.le
      (fun _ => stagePrimalData.free.partition n (stageBox n).closedExterior)
      (stageBox n).closedExterior) at hsmall
  rw [stagePrimalData_free_closedExterior n] at hsmall
  exact hsmall

/-- The selected high-primal stage law is DLR on every induced vertex
exhaustion for every geometric source convention. -/
theorem mem_dlr_restrict_highPrimalStageLaw
    (E : VertexExhaustion GridV) {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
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
    exact eventually_isDLR_free_of_stage_closedExterior
      (constantBoxData E.data m) (E.data_vertex_injective m) hq hp₀ hp₁
  have hglobal : ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
      GlobalAtMostOne gridGraph ω := by
    filter_upwards [ae_exactlyOneInfiniteCluster_highPrimalStageLaw
      hq hq1 hp₀ hp₁ hpc hdual] with ω hω
    exact hω.2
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

/-- The selected high-primal stage law belongs to the actual all-finite-region
source-DLR class of every geometric source convention. -/
theorem mem_sourceDLR_highPrimalStageLaw {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ) :
    highPrimalStageLaw hq hq1 hp₀ hp₁ hdual ∈ SourceDLRMeasures Φ := by
  let E : VertexExhaustion GridV := Classical.choice
    (VertexExhaustion.exists_vertexExhaustion (V := GridV))
  exact (mem_sourceDLR_iff_mem_dlr_restrict E Φ _).2
    (mem_dlr_restrict_highPrimalStageLaw E hq hq1 hp₀ hp₁ hpc hdual Φ hΦ)

/-- In particular, the selected law belongs to the full source FK family via
its all-region DLR branch. -/
theorem mem_sourceFKMeasures_highPrimalStageLaw {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ) :
    highPrimalStageLaw hq hq1 hp₀ hp₁ hdual ∈
      SourceFKMeasures (G := gridGraph) hq hp₁.le :=
  mem_sourceFKMeasures_of_dlr hq hp₁.le hΦ
    (mem_sourceDLR_highPrimalStageLaw hq hq1 hp₀ hp₁ hpc hdual Φ hΦ)

/-- The all-region membership theorem is nonvacuous at every `0 < q < 1`: an
actual supercritical parameter in the complementary first-moment window exists. -/
theorem exists_high_primal_sourceDLR_member_q_lt_one (q : NNReal)
    (hq : 0 < q) (hq1 : q < 1) :
    ∃ (p : NNReal) (hp₀ : 0 < p) (hp₁ : p < 1)
      (hdual : (1 - (p : ℝ)) * 4 < 1),
      criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ) ∧
      ∀ (Φ : SourceConvention gridGraph hq hp₁.le), IsSourceGeometry Φ →
        highPrimalStageLaw hq hq1 hp₀ hp₁ hdual ∈ SourceDLRMeasures Φ := by
  obtain ⟨p, hp₀, hp₁, hpc, hdual⟩ :=
    HighParameterExactOne.exists_supercritical_complement_first_moment_rate
  refine ⟨p, hp₀, hp₁, hdual, hpc, ?_⟩
  intro Φ hΦ
  exact mem_sourceDLR_highPrimalStageLaw hq hq1 hp₀ hp₁ hpc hdual Φ hΦ

end
end FK.HighParameterSourceDLR

#check @FK.HighParameterSourceDLR.free_partition_closedExterior
#print axioms FK.HighParameterSourceDLR.free_partition_closedExterior
#check @FK.HighParameterSourceDLR.stagePrimalData_free_closedExterior
#print axioms FK.HighParameterSourceDLR.stagePrimalData_free_closedExterior
#check @FK.HighParameterSourceDLR.eventually_nonempty_weakNestedBox_stagePrimal
#print axioms FK.HighParameterSourceDLR.eventually_nonempty_weakNestedBox_stagePrimal
#check @FK.HighParameterSourceDLR.eventually_isDLR_free_of_stage_closedExterior
#print axioms FK.HighParameterSourceDLR.eventually_isDLR_free_of_stage_closedExterior
#check @FK.HighParameterSourceDLR.mem_dlr_restrict_highPrimalStageLaw
#print axioms FK.HighParameterSourceDLR.mem_dlr_restrict_highPrimalStageLaw
#check @FK.HighParameterSourceDLR.mem_sourceDLR_highPrimalStageLaw
#print axioms FK.HighParameterSourceDLR.mem_sourceDLR_highPrimalStageLaw
#check @FK.HighParameterSourceDLR.mem_sourceFKMeasures_highPrimalStageLaw
#print axioms FK.HighParameterSourceDLR.mem_sourceFKMeasures_highPrimalStageLaw
#check @FK.HighParameterSourceDLR.exists_high_primal_sourceDLR_member_q_lt_one
#print axioms FK.HighParameterSourceDLR.exists_high_primal_sourceDLR_member_q_lt_one
