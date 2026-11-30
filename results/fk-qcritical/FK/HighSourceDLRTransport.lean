import FK.HighSourceDualPreimage
import FK.GeneralSourceHighWindow
import FK.CactusMidpointDefect

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2

namespace FK.PlaneTopology.HighSourceDLRTransport

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.SourceUniqueness
open FK.SourceRegions
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridRectangleDualLimit
open FK.NestedMixture
open FK.NestedFinDLR
open FK.CactusMidpointDefect
open FK.RandomRegionKernel
open FK.RandomClosedBoundary
open FK.Configuration
open FK.FinitePlane
open FK.ClusterCover
open FK.SourceWindow
open FK.Planar

noncomputable section

/-- A crossed free-DLR law is a source-DLR law for the canonical free
exterior-component convention on every finite induced vertex region.
This uses finite-box restriction only; it does not use source uniqueness. -/
theorem mem_sourceDLR_free_of_crossed {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    {μ : ProbabilityMeasure (Configuration gridDual.edgeSet)}
    (hμ : μ ∈ DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hp₁.le) :
    μ ∈ SourceDLRMeasures
      (FreeSourceConvention.convention (G := gridDual) hq hp₀ hp₁) := by
  intro s
  let dataB := FreeSourceConvention.data (G := gridDual) s
  obtain ⟨n, N, hvert⟩ := (eventually_nonempty_weakNestedBox_stageDualCross
    (B := boxOf (G := gridDual) s) dataB
    (FreeSourceConvention.data_vertex_injective (G := gridDual) s)).exists
  have h := N.isDLR_free_of_isDLR_large dataB
    (NestedFinDLR.constantBoxData stageDualCrossData n) hvert
    (stageDualCrossData_vertex_injective n) hq hp₀ hp₁ μ (hμ n)
  apply (boxOf (G := gridDual) s).isDLR_of_ae_partition_eq hq hp₁.le
    (dataB.free.partition 0)
    ((FreeSourceConvention.convention (G := gridDual) hq hp₀ hp₁).partition s)
    (dataB.measurable_components 0)
    ((FreeSourceConvention.convention (G := gridDual) hq hp₀ hp₁).measurable_partition s)
    μ h
  exact Filter.Eventually.of_forall
    (fun η => FreeSourceConvention.data_free_partition (G := gridDual) s η)

/-- In particular, every crossed free-DLR law belongs to the actual total
source-FK family.  This implication is parameter-global in the interior and
contains no singleton, tail-triviality, or extremality hypothesis. -/
theorem mem_sourceFKMeasures_of_crossed {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    {μ : ProbabilityMeasure (Configuration gridDual.edgeSet)}
    (hμ : μ ∈ DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hp₁.le) :
    μ ∈ SourceFKMeasures (G := gridDual) hq hp₁.le := by
  exact mem_sourceFKMeasures_of_dlr hq hp₁.le
    (FreeSourceConvention.convention_isSourceGeometry (G := gridDual) hq hp₀ hp₁)
    (mem_sourceDLR_free_of_crossed hq hp₀ hp₁ hμ)

/-- Conversely, the full free source-DLR property gives the crossed free-DLR
equation at every stage.  The stage is embedded in the induced box on the
finite set of all its represented dual vertices. -/
theorem mem_crossed_of_sourceDLR_free {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    {μ : ProbabilityMeasure (Configuration gridDual.edgeSet)}
    (hμ : μ ∈ SourceDLRMeasures
      (FreeSourceConvention.convention (G := gridDual) hq hp₀ hp₁)) :
    μ ∈ DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hp₁.le := by
  intro n
  let s : Finset GridV := Finset.univ.image (stageDualCrossData.vertex n)
  let dataB := NestedFinDLR.constantBoxData stageDualCrossData n
  let dataC := FreeSourceConvention.data (G := gridDual) s
  have hs (x : (stageDualCrossFamily.box n).Vertex) :
      stageDualCrossData.vertex n x ∈ s := by
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  have hedge : (stageDualCrossFamily.box n).edges ⊆ (boxOf (G := gridDual) s).edges := by
    intro e he
    let f : (stageDualCrossFamily.box n).edges := ⟨e, he⟩
    rw [RandomClosedBoundary.mem_regionBox_edges_iff,
      RandomClosedBoundary.mem_interiorEdgeSet_iff,
      ← stageDualCrossData.endpoint n f, Sym2.forall_mem_pair]
    exact ⟨hs _, hs _⟩
  have hcover : ∀ x, dataB.vertex 0 x ∈ Set.range (dataC.vertex 0) := by
    intro x
    exact ⟨⟨stageDualCrossData.vertex n x, hs x⟩, rfl⟩
  let N := weakNestedBoxOfVertexCover dataB dataC
    (stageDualCrossData_vertex_injective n)
    (FreeSourceConvention.data_vertex_injective (G := gridDual) s) hedge hcover
  have hvert : ∀ x, dataC.vertex 0 (N.vert x) = dataB.vertex 0 x := by
    exact weakNestedBoxOfVertexCover_vertex dataB dataC
      (stageDualCrossData_vertex_injective n)
      (FreeSourceConvention.data_vertex_injective (G := gridDual) s) hedge hcover
  have hlarge' : (boxOf (G := gridDual) s).IsDLR hq hp₁.le
      (dataC.free.partition 0) (dataC.measurable_components 0) μ := by
    apply (boxOf (G := gridDual) s).isDLR_of_ae_partition_eq hq hp₁.le
      ((FreeSourceConvention.convention (G := gridDual) hq hp₀ hp₁).partition s)
      (dataC.free.partition 0)
      ((FreeSourceConvention.convention (G := gridDual) hq hp₀ hp₁).measurable_partition s)
      (dataC.measurable_components 0) μ (hμ s)
    exact Filter.Eventually.of_forall
      (fun η => (FreeSourceConvention.data_free_partition (G := gridDual) s η).symm)
  exact N.isDLR_free_of_isDLR_large dataB dataC hvert
    (FreeSourceConvention.data_vertex_injective (G := gridDual) s)
    hq hp₀ hp₁ μ hlarge'

/-- Exact identification of the canonical all-region free source-DLR simplex
with the crossed rectangular free-DLR simplex. -/
theorem sourceDLR_free_eq_crossed {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    SourceDLRMeasures
        (FreeSourceConvention.convention (G := gridDual) hq hp₀ hp₁) =
      DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hp₁.le := by
  ext μ
  exact ⟨mem_crossed_of_sourceDLR_free hq hp₀ hp₁,
    mem_sourceDLR_free_of_crossed hq hp₀ hp₁⟩

open FK.PlaneTopology.HighSourceDualPreimage
open FK.PlaneTopology.HighParameterCountWindow
open FK.PlaneTopology.GeneralSourceHighWindow
open FK.PlaneTopology.GridFrontier
open FK.Planar
open FK.InfiniteVolume.NestedFiniteAssembly
open CurvatureVariance.Infra.Percolation

/-- The actual face dual of every high source law is nonpercolating in the
complementary first-moment window.  This is a direct consequence of the
arbitrary-law stochastic bound and ordinary Bernoulli nonpercolation, not of
low-primal source uniqueness. -/
theorem ae_noInfiniteOpenCluster_dual_sourceFKMeasure {q r : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1)
    {ν : ProbabilityMeasure (Configuration gridDual.edgeSet)}
    (hν : ν ∈ SourceFKMeasures (G := gridDual) hq hr₁.le) :
    ∀ᵐ ω ∂(Measure.map (dualMeasurableEquiv gridCrossEquiv)
      (ν : Measure (Configuration gridDual.edgeSet))),
      NoInfiniteOpenCluster gridGraph ω := by
  let R : unitInterval := σ (unitOfNN r hr₁.le)
  have hroot : percolationProb gridGraph FK.SquareLatticeStar.origin R = 0 := by
    apply FK.SquareLatticeStarInterval.ordinary_nonpercolating_of_first_moment
    change (1 - (r : ℝ)) * 4 < 1
    exact hdual
  have hzeroR : percolation gridDual R {ω | HasInfiniteCluster gridDual ω} = 0 := by
    apply (FK.ReferenceBaseline.percolation_hasInfiniteCluster_eq_zero_iff_forall
      gridDual R).2
    intro x
    exact (FK.PercolationRoot.percolationProb_eq_zero_iff_root
      (o := FK.SquareLatticeStar.origin) (x := x)
      FK.SquareLatticeStar.grid_connected R).1 hroot
  have hdom : StochDom
      (Measure.map (dualMeasurableEquiv gridCrossEquiv)
        (ν : Measure (Configuration gridDual.edgeSet)))
      (bernoulliProduct (fun _ : gridGraph.edgeSet => R)) := by
    simpa only using stochDom_dual_bernoulliComplement_sourceFKMeasure
      hq hq1 hr₀ hr₁ hν
  exact ae_noInfiniteOpenCluster_of_stochDom gridGraph _
    (percolation gridGraph R) hdom hzeroR

/-- High-source uniqueness is equivalent to putting every actual high-source
face dual in the explicit crossed free-DLR class.  The implication from that
DLR condition to uniqueness uses the new source-membership theorem and the
existing dual-preimage determination; the converse evaluates the selected
law's crossed specification.  The remaining geometric input is therefore a
concrete family of DLR equations, not an assertion proved here. -/
theorem sourceFKMeasures_eq_singleton_high_iff_every_dual_mem_crossed
    {q r : NNReal} (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridDual hq hr₁.le) (hΦ : IsSourceGeometry Φ) :
    SourceFKMeasures (G := gridDual) hq hr₁.le =
        {highPrimalStageLaw hq hq1 hr₀ hr₁ hdual} ↔
      ∀ ν : ProbabilityMeasure (Configuration gridDual.edgeSet),
        ν ∈ SourceFKMeasures (G := gridDual) hq hr₁.le →
          ProbabilityMeasure.map ν (dualMeasurableEquiv gridCrossEquiv) ∈
            DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq
              (dualParameter_le_one hq hr₁.le) := by
  let hp₀ : 0 < dualParameter q r := dualParameter_pos hq hr₀ hr₁
  let hp₁ : dualParameter q r < 1 := dualParameter_lt_one hq hr₀ hr₁.le
  constructor
  · intro hset ν hν
    have hνeq : ν = highPrimalStageLaw hq hq1 hr₀ hr₁ hdual := by
      rw [hset] at hν
      exact Set.mem_singleton_iff.mp hν
    subst ν
    let hs : ∀ x : GridV,
        ((NestedFinDLR.primeUnitInterval hq hp₁ : unitInterval) : ℝ) <
          criticalProb gridDual x := fun x =>
      lt_criticalProb_of_first_moment (by
        rw [coe_primeUnitInterval_dualParameter hq hr₀ hr₁]
        exact hdual) x
    have hcls : DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free
        hq hp₁.le = {stageDualCrossLaw hq hq1 hp₀ hp₁ hs} :=
      stageDualCrossLaw_spec hq hq1 hp₀ hp₁ hs
    have hmem : stageDualCrossLaw hq hq1 hp₀ hp₁ hs ∈
        DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hp₁.le := by
      rw [hcls]
      exact Set.mem_singleton _
    have hmap := map_dualMeasurableEquiv_highPrimalStageLaw
      hq hq1 hr₀ hr₁ hdual
    have hmap' : ProbabilityMeasure.map
        (highPrimalStageLaw hq hq1 hr₀ hr₁ hdual)
        (dualMeasurableEquiv gridCrossEquiv) =
        stageDualCrossLaw hq hq1 hp₀ hp₁ hs :=
      ProbabilityMeasure.toMeasure_injective hmap
    rw [hmap']
    exact hmem
  · intro hcross
    apply (sourceFKMeasures_eq_singleton_high_iff_every_dual_mem_low_source
      hq hq1 hr₀ hr₁ hdual Φ hΦ).2
    intro ν hν
    exact mem_sourceFKMeasures_of_crossed hq hp₀ hp₁ (hcross ν hν)

end
end FK.PlaneTopology.HighSourceDLRTransport

#print axioms FK.PlaneTopology.HighSourceDLRTransport.mem_sourceDLR_free_of_crossed
#print axioms FK.PlaneTopology.HighSourceDLRTransport.mem_sourceFKMeasures_of_crossed
#print axioms FK.PlaneTopology.HighSourceDLRTransport.mem_crossed_of_sourceDLR_free
#print axioms FK.PlaneTopology.HighSourceDLRTransport.sourceDLR_free_eq_crossed
#print axioms FK.PlaneTopology.HighSourceDLRTransport.ae_noInfiniteOpenCluster_dual_sourceFKMeasure
#print axioms FK.PlaneTopology.HighSourceDLRTransport.sourceFKMeasures_eq_singleton_high_iff_every_dual_mem_crossed
