import FK.StageDualStrongUniqueness
import FK.FreeNestedGeometry
import FK.CoherentAllBoxes
import FK.SourceTheorem19
import FK.NestedBoundaryUniqueness

/-!
# Canonical crossed free-DLR uniqueness

The finite-box restriction argument in this file is orientation insensitive.
A finite FK law depends on the unordered endpoints of an edge, not on which
endpoint is called its source.  We use this to embed suitably reoriented
ordinary vertex boxes into the changing-face crossed stages.
-/

open Filter Set MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology

noncomputable section

namespace FK.InfiniteVolume.FiniteBox

open FK.Finite FK.Finite.LabelledMultigraph

universe u

local instance setoidMeasurableSpace (V : Type*) : MeasurableSpace (Setoid V) := ⊤

local instance finiteSetoid (V : Type*) [Finite V] : Finite (Setoid V) := by
  classical
  apply Finite.of_injective (fun α : Setoid V ↦ α.r)
  intro α β h
  exact Setoid.eq_iff_rel_eq.mpr h

variable {E : Type u}

/-- Change only the names of the two endpoint maps of a finite box. -/
@[reducible] def reorient (B : FiniteBox E) (s t : B.edges → B.Vertex) : FiniteBox E where
  Vertex := B.Vertex
  fintypeVertex := B.fintypeVertex
  edges := B.edges
  source := s
  target := t

/-- The reorientation presents exactly the same unordered adjacent pairs. -/
def JoinsPreserved (B : FiniteBox E) (s t : B.edges → B.Vertex) : Prop :=
  ∀ e u v, B.graph.Joins e u v ↔ (B.reorient s t).graph.Joins e u v

lemma connectionGraph_reorient (B : FiniteBox E) (s t : B.edges → B.Vertex)
    (h : JoinsPreserved B s t) (ξ : B.BoundaryPartition) (ω : B.Interior) :
    B.graph.connectionGraph ξ ω = (B.reorient s t).graph.connectionGraph ξ ω := by
  apply SimpleGraph.ext
  funext u v
  apply propext
  constructor
  · rintro ⟨hne, huv | ⟨e, he, hjoin⟩⟩
    · exact ⟨hne, Or.inl huv⟩
    · exact ⟨hne, Or.inr ⟨e, he, (h e u v).mp hjoin⟩⟩
  · rintro ⟨hne, huv | ⟨e, he, hjoin⟩⟩
    · exact ⟨hne, Or.inl huv⟩
    · exact ⟨hne, Or.inr ⟨e, he, (h e u v).mpr hjoin⟩⟩

lemma componentCount_reorient (B : FiniteBox E) (s t : B.edges → B.Vertex)
    (h : JoinsPreserved B s t) (ξ : B.BoundaryPartition) (ω : B.Interior) :
    B.graph.componentCount ξ ω = (B.reorient s t).graph.componentCount ξ ω := by
  unfold LabelledMultigraph.componentCount
  rw [connectionGraph_reorient B s t h]

lemma fkWeight_reorient (B : FiniteBox E) (s t : B.edges → B.Vertex)
    (h : JoinsPreserved B s t) (q p : NNReal) (ξ : B.BoundaryPartition)
    (ω : B.Interior) :
    B.graph.fkWeight q p ξ ω = (B.reorient s t).graph.fkWeight q p ξ ω := by
  unfold LabelledMultigraph.fkWeight
  rw [componentCount_reorient B s t h]
  rfl

lemma partitionFunction_reorient (B : FiniteBox E) (s t : B.edges → B.Vertex)
    (h : JoinsPreserved B s t) (q p : NNReal) (ξ : B.BoundaryPartition) :
    B.graph.partitionFunction q p ξ = (B.reorient s t).graph.partitionFunction q p ξ := by
  apply Finset.sum_congr rfl
  intro ω _
  exact fkWeight_reorient B s t h q p ξ ω

lemma fkPMF_reorient (B : FiniteBox E) (s t : B.edges → B.Vertex)
    (h : JoinsPreserved B s t) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (ξ : B.BoundaryPartition) :
    B.graph.fkPMF hq hp ξ = (B.reorient s t).graph.fkPMF hq hp ξ := by
  apply PMF.ext
  intro ω
  rw [LabelledMultigraph.fkPMF_apply (G := B.graph),
    LabelledMultigraph.fkPMF_apply (G := (B.reorient s t).graph),
    fkWeight_reorient B s t h, partitionFunction_reorient B s t h]

lemma fkMeasure_reorient (B : FiniteBox E) (s t : B.edges → B.Vertex)
    (h : JoinsPreserved B s t) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (ξ : B.BoundaryPartition) :
    B.graph.fkMeasure hq hp ξ = (B.reorient s t).graph.fkMeasure hq hp ξ := by
  unfold LabelledMultigraph.fkMeasure
  rw [fkPMF_reorient B s t h]

lemma splitEquiv_reorient (B : FiniteBox E) (s t : B.edges → B.Vertex) :
    B.splitEquiv = (B.reorient s t).splitEquiv := by
  ext ω <;> rfl

lemma exteriorMeasure_reorient (B : FiniteBox E) (s t : B.edges → B.Vertex)
    (μ : ProbabilityMeasure (Configuration E)) :
    B.exteriorMeasure μ = (B.reorient s t).exteriorMeasure μ := by
  unfold FiniteBox.exteriorMeasure
  rw [← splitEquiv_reorient B s t]

lemma fkKernel_reorient (B : FiniteBox E) (s t : B.edges → B.Vertex)
    (h : JoinsPreserved B s t) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (α : B.Exterior → B.BoundaryPartition) (hα : Measurable α)
    (hα' : Measurable α) :
    B.fkKernel hq hp α hα = (B.reorient s t).fkKernel hq hp α hα' := by
  apply Kernel.ext
  intro η
  simp only [FiniteBox.fkKernel_apply]
  exact fkMeasure_reorient B s t h hq hp (α η)

/-- DLR equations are unchanged by an orientation-only rewriting of a box. -/
lemma isDLR_reorient (B : FiniteBox E) (s t : B.edges → B.Vertex)
    (h : JoinsPreserved B s t) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (α : B.Exterior → B.BoundaryPartition) (hα : Measurable α)
    (hα' : Measurable α)
    (μ : ProbabilityMeasure (Configuration E)) :
    B.IsDLR hq hp α hα μ ↔ (B.reorient s t).IsDLR hq hp α hα' μ := by
  unfold FiniteBox.IsDLR
  rw [splitEquiv_reorient B s t, exteriorMeasure_reorient B s t,
    fkKernel_reorient B s t h hq hp α hα hα']

end FK.InfiniteVolume.FiniteBox

namespace FK.NestedMixture

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.FiniteBox
open FK.Finite FK.Finite.LabelledMultigraph

universe u

variable {V : Type u} [Countable V] {G : SimpleGraph V}
variable {B C : FiniteBox G.edgeSet}

/-- A nested box in which each edge may be embedded with either orientation. -/
structure WeakNestedBox (B C : FiniteBox G.edgeSet) where
  edge_sub : ∀ e : G.edgeSet, e ∈ B.edges → e ∈ C.edges
  vert : B.Vertex → C.Vertex
  vert_inj : Function.Injective vert
  endpoints : ∀ e : B.edges,
    (C.source ⟨e.1, edge_sub e.1 e.2⟩ = vert (B.source e) ∧
      C.target ⟨e.1, edge_sub e.1 e.2⟩ = vert (B.target e)) ∨
    (C.source ⟨e.1, edge_sub e.1 e.2⟩ = vert (B.target e) ∧
      C.target ⟨e.1, edge_sub e.1 e.2⟩ = vert (B.source e))

namespace WeakNestedBox

variable (N : WeakNestedBox B C)

/-- The direct, rather than reversed, orientation of one embedded edge. -/
def Direct (e : B.edges) : Prop :=
  C.source ⟨e.1, N.edge_sub e.1 e.2⟩ = N.vert (B.source e) ∧
    C.target ⟨e.1, N.edge_sub e.1 e.2⟩ = N.vert (B.target e)

/-- Choose the source of the small oriented copy to match the large box. -/
noncomputable def reorientSource (e : B.edges) : B.Vertex :=
  if N.Direct e then B.source e else B.target e

/-- Choose the target of the small oriented copy to match the large box. -/
noncomputable def reorientTarget (e : B.edges) : B.Vertex :=
  if N.Direct e then B.target e else B.source e

/-- The oriented copy of the small box. -/
@[reducible] def orientedBox : FiniteBox G.edgeSet :=
  B.reorient N.reorientSource N.reorientTarget

/-- The oriented copy has a genuine nested-box embedding. -/
noncomputable def orientedNestedBox : NestedBox N.orientedBox C where
  edge_sub := N.edge_sub
  vert := N.vert
  vert_inj := N.vert_inj
  src := by
    intro e
    by_cases h : N.Direct e
    · simpa [orientedBox, FiniteBox.reorient, reorientSource, h] using h.1
    · simpa [orientedBox, FiniteBox.reorient, reorientSource, h] using
        ((N.endpoints e).resolve_left h).1
  tgt := by
    intro e
    by_cases h : N.Direct e
    · simpa [orientedBox, FiniteBox.reorient, reorientTarget, h] using h.2
    · simpa [orientedBox, FiniteBox.reorient, reorientTarget, h] using
        ((N.endpoints e).resolve_left h).2

/-- Reorienting independently at each edge preserves the unordered joins. -/
lemma joinsPreserved : JoinsPreserved B N.reorientSource N.reorientTarget := by
  intro e u v
  by_cases h : N.Direct e
  · simp only [FiniteBox.reorient, reorientSource, reorientTarget, h, if_pos,
      LabelledMultigraph.Joins]
  · simp only [FiniteBox.reorient, reorientSource, reorientTarget, h, if_neg,
      LabelledMultigraph.Joins]
    constructor <;> intro huv
    · rcases huv with huv | huv
      · exact Or.inr ⟨huv.2, huv.1⟩
      · exact Or.inl ⟨huv.2, huv.1⟩
    · rcases huv with huv | huv
      · exact Or.inr ⟨huv.2, huv.1⟩
      · exact Or.inl ⟨huv.2, huv.1⟩

/-- The original global vertex embedding also serves the oriented copy. -/
noncomputable def orientedData
    (dataB : SimpleGraphBoxData G (fun _ : ℕ => B))
    (dataC : SimpleGraphBoxData G (fun _ : ℕ => C))
    (hvert : ∀ x, dataC.vertex 0 (N.vert x) = dataB.vertex 0 x) :
    SimpleGraphBoxData G (fun _ : ℕ => N.orientedBox) where
  vertex _ := dataB.vertex 0
  endpoint _ e := by
    rw [← hvert (N.orientedBox.source e), ← hvert (N.orientedBox.target e)]
    change s(dataC.vertex 0 (N.orientedNestedBox.vert (N.orientedBox.source e)),
      dataC.vertex 0 (N.orientedNestedBox.vert (N.orientedBox.target e))) = e.1.1
    rw [← N.orientedNestedBox.src e, ← N.orientedNestedBox.tgt e]
    exact dataC.endpoint 0 ⟨e.1, N.edge_sub e.1 e.2⟩

/-- A large free-DLR equation restricts to the small box, regardless of the
orientation used by its original endpoint maps. -/
theorem isDLR_free_of_isDLR_large
    (dataB : SimpleGraphBoxData G (fun _ : ℕ => B))
    (dataC : SimpleGraphBoxData G (fun _ : ℕ => C))
    (hvert : ∀ x, dataC.vertex 0 (N.vert x) = dataB.vertex 0 x)
    (hinj : Function.Injective (dataC.vertex 0))
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (μ : ProbabilityMeasure (Configuration G.edgeSet))
    (hμ : C.IsDLR hq hp₁.le (dataC.free.partition 0)
      (dataC.measurable_components 0) μ) :
    B.IsDLR hq hp₁.le (dataB.free.partition 0)
      (dataB.measurable_components 0) μ := by
  let dataB' := N.orientedData dataB dataC hvert
  apply (isDLR_reorient B N.reorientSource N.reorientTarget N.joinsPreserved
    hq hp₁.le (dataB.free.partition 0) (dataB.measurable_components 0)
    (dataB'.measurable_components 0) μ).2
  exact CoherentAllBoxes.isDLR_of_isDLR_of_compatible
    N.orientedBox C hq hp₁.le
    (dataB.free.partition 0) (dataB.measurable_components 0)
    (dataC.free.partition 0) (dataC.measurable_components 0) μ hμ (fun η => by
      exact NestedFinDLR.isDLR_free_conditionalLaw_nested
        N.orientedNestedBox dataB' dataC hvert hinj hq hp₀ hp₁ η)

end WeakNestedBox
end FK.NestedMixture

namespace FK.NestedMixture

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport

universe u

variable {V : Type u} [Countable V] {G : SimpleGraph V}
variable {B C : FiniteBox G.edgeSet}

/-- Any edge inclusion and global vertex cover gives a weak nested box. -/
noncomputable def weakNestedBoxOfVertexCover
    (dataB : SimpleGraphBoxData G (fun _ : ℕ => B))
    (dataC : SimpleGraphBoxData G (fun _ : ℕ => C))
    (hinjB : Function.Injective (dataB.vertex 0))
    (hinjC : Function.Injective (dataC.vertex 0))
    (hedge : B.edges ⊆ C.edges)
    (hcover : ∀ x, dataB.vertex 0 x ∈ Set.range (dataC.vertex 0)) :
    WeakNestedBox B C where
  edge_sub := fun _ he => hedge he
  vert x := Classical.choose (hcover x)
  vert_inj := by
    intro x y hxy
    apply hinjB
    exact (Classical.choose_spec (hcover x)).symm.trans
      ((congrArg (dataC.vertex 0) hxy).trans (Classical.choose_spec (hcover y)))
  endpoints := by
    intro e
    let ce : C.edges := ⟨e.1, hedge e.2⟩
    have hp : s(dataC.vertex 0 (C.source ce), dataC.vertex 0 (C.target ce)) =
        s(dataC.vertex 0 (Classical.choose (hcover (B.source e))),
          dataC.vertex 0 (Classical.choose (hcover (B.target e)))) := by
      calc
        s(dataC.vertex 0 (C.source ce), dataC.vertex 0 (C.target ce)) = e.1.1 :=
          dataC.endpoint 0 ce
        _ = s(dataB.vertex 0 (B.source e), dataB.vertex 0 (B.target e)) :=
          (dataB.endpoint 0 e).symm
        _ = s(dataC.vertex 0 (Classical.choose (hcover (B.source e))),
            dataC.vertex 0 (Classical.choose (hcover (B.target e)))) := by
          rw [Classical.choose_spec (hcover (B.source e)),
            Classical.choose_spec (hcover (B.target e))]
    rcases Sym2.eq_iff.mp hp with h | h
    · exact Or.inl ⟨hinjC h.1, hinjC h.2⟩
    · exact Or.inr ⟨hinjC h.1, hinjC h.2⟩

lemma weakNestedBoxOfVertexCover_vertex
    (dataB : SimpleGraphBoxData G (fun _ : ℕ => B))
    (dataC : SimpleGraphBoxData G (fun _ : ℕ => C))
    (hinjB : Function.Injective (dataB.vertex 0))
    (hinjC : Function.Injective (dataC.vertex 0))
    (hedge : B.edges ⊆ C.edges)
    (hcover : ∀ x, dataB.vertex 0 x ∈ Set.range (dataC.vertex 0)) (x : B.Vertex) :
    dataC.vertex 0 ((weakNestedBoxOfVertexCover dataB dataC hinjB hinjC hedge hcover).vert x) =
      dataB.vertex 0 x := by
  exact Classical.choose_spec (hcover x)

end FK.NestedMixture

namespace FK.PlaneTopology.GridRectangleDualLimit

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.NestedMixture
open FK.PlaneTopology.GridRectangleCofinal
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridFrontier

/-- Every finite graph box embedded in the dual grid embeds eventually in the
actual changing-face crossed stages, up to unordered edge orientation. -/
theorem eventually_nonempty_weakNestedBox_stageDualCross
    {B : FiniteBox gridDual.edgeSet}
    (dataB : SimpleGraphBoxData gridDual (fun _ : ℕ => B))
    (hinjB : Function.Injective (dataB.vertex 0)) :
    ∀ᶠ n in atTop, ∃ N : WeakNestedBox B (stageDualCrossFamily.box n), ∀ x,
      (NestedFinDLR.constantBoxData stageDualCrossData n).vertex 0 (N.vert x) =
        dataB.vertex 0 x := by
  have hcover : ∀ᶠ n in atTop, ∀ x : B.Vertex,
      dataB.vertex 0 x ∈ Set.range (stageDualCrossData.vertex n) := by
    let S : Finset GridV := Finset.univ.image (fun x : B.Vertex => dataB.vertex 0 x)
    have hS : ∀ᶠ n in atTop, ∀ v ∈ S, v ∈ Set.range (stageDualCrossData.vertex n) := by
      change ∀ᶠ n in atTop, ∀ v ∈ S, v ∈ Set.range (stageDualCrossData.vertex n)
      rw [Finset.eventually_all]
      intro v _
      obtain ⟨N, hN⟩ := stageInteriorCentre_carrier_cofinal v
      filter_upwards [eventually_ge_atTop N] with n hn
      obtain ⟨c, hc⟩ := hN n hn
      exact ⟨Sum.inl c, hc⟩
    filter_upwards [hS] with n hn x
    exact hn (dataB.vertex 0 x) (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
  filter_upwards [stageDualCrossFamily.exh.eventually_subset B.edges, hcover] with n he hv
  let N := weakNestedBoxOfVertexCover dataB
    (NestedFinDLR.constantBoxData stageDualCrossData n) hinjB
    (stageDualCrossData_vertex_injective n) he hv
  exact ⟨N, weakNestedBoxOfVertexCover_vertex dataB
    (NestedFinDLR.constantBoxData stageDualCrossData n) hinjB
    (stageDualCrossData_vertex_injective n) he hv⟩

end FK.PlaneTopology.GridRectangleDualLimit

namespace FK.PlaneTopology.GridRectangleDualLimit

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.NestedMixture
open FK.SourceUniqueness
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridFrontier

local instance gridDualLocallyFinite : gridDual.LocallyFinite :=
  fun p => (FK.PlaneTopology.GridDualIncidence.finite_neighborSet p).fintype

/-- Crossed free-DLR laws restrict to the canonical free-DLR class on every
ordinary induced vertex exhaustion of the dual square lattice. -/
theorem mem_dlr_vertexExhaustion_free_of_crossed
    (E : VertexExhaustion GridV) {q r : NNReal}
    (hq : 0 < q) (hr₀ : 0 < r) (hr₁ : r < 1)
    (μ : ProbabilityMeasure (Configuration gridDual.edgeSet))
    (hμ : μ ∈ DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le) :
    μ ∈ DLRMeasures (E.exhaustion (G := gridDual)) (E.data (G := gridDual)).free hq hr₁.le := by
  intro m
  obtain ⟨n, N, hvert⟩ := (eventually_nonempty_weakNestedBox_stageDualCross
    (B := E.box (G := gridDual) m)
    (NestedFinDLR.constantBoxData (E.data (G := gridDual)) m)
    (E.data_vertex_injective (G := gridDual) m)).exists
  exact N.isDLR_free_of_isDLR_large
    (NestedFinDLR.constantBoxData (E.data (G := gridDual)) m)
    (NestedFinDLR.constantBoxData stageDualCrossData n) hvert
    (stageDualCrossData_vertex_injective n) hq hr₀ hr₁ μ (hμ n)

end FK.PlaneTopology.GridRectangleDualLimit

namespace FK.PlaneTopology.GridRectangleDualLimit

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.NestedMixture
open FK.SourceUniqueness
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridFrontier

/-- Extremal crossed free-DLR laws are ordinary source FK weak limits. -/
theorem isSourceFKLimit_of_extremal_crossed
    (E : VertexExhaustion GridV) {q r : NNReal}
    (hq : 0 < q) (hr₀ : 0 < r) (hr₁ : r < 1)
    (μ : ProbabilityMeasure (Configuration gridDual.edgeSet))
    (hμ : μ ∈ DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le)
    (hext : FK.IsExtremalIn
      ((fun η : ProbabilityMeasure (Configuration gridDual.edgeSet) ↦
        (η : Measure (Configuration gridDual.edgeSet))) ''
        DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le)
      (μ : Measure (Configuration gridDual.edgeSet))) :
    IsSourceFKLimit (G := gridDual) hq hr₁.le E μ := by
  have hμE := mem_dlr_vertexExhaustion_free_of_crossed E hq hr₀ hr₁ μ hμ
  have htail := zeroOneOn_tailSigma_of_extremal_dlr
    stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le μ hμ hext
  have hextE := isExtremalIn_dlr_of_zeroOneOn_tail
    (E.exhaustion (G := gridDual)) (E.data (G := gridDual)).free
    hq hr₁.le μ hμE htail
  have hae := tendsto_ae_exteriorConditionalLaw_probabilityMeasure_of_extremal_dlr
    (E.exhaustion (G := gridDual)) (E.data (G := gridDual)).free
    hq hr₁.le μ hμE hextE
  obtain ⟨ω, hω⟩ := hae.exists
  let η : ∀ n, (E.box (G := gridDual) n).Exterior := fun n =>
    FKLimit.exteriorRestriction (E.box (G := gridDual) n).edges ω
  refine ⟨fun n => (E.data (G := gridDual)).free.partition n (η n), ?_, ?_⟩
  · intro n
    exact Prop42Source.sourceConvention_free (E.data (G := gridDual))
      (E.data_vertex_injective (G := gridDual)) n (η n)
  · exact (tendsto_finiteVolumeLaw_iff_tendsto_conditionalLaw
      (E.exhaustion (G := gridDual)) hq hr₁.le
      (E.data (G := gridDual)).free.partition η μ).2 hω

/-- A singleton ordinary source family determines the entire crossed free-DLR
class, including its non-extremal members. -/
theorem forall_eq_crossed_of_sourceFKMeasures_singleton
    {q r : NNReal} (hq : 0 < q) (hr₀ : 0 < r) (hr₁ : r < 1)
    (μ₀ : ProbabilityMeasure (Configuration gridDual.edgeSet))
    (hsource : SourceFKMeasures (G := gridDual) hq hr₁.le = {μ₀}) :
    ∀ μ ∈ DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le,
      ∀ ν ∈ DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le,
      μ = ν := by
  let E : VertexExhaustion GridV := Classical.choice
    (VertexExhaustion.exists_vertexExhaustion (V := GridV))
  have heq : ∀ ξ : ProbabilityMeasure (Configuration gridDual.edgeSet),
      FK.IsExtremalIn
        ((fun η : ProbabilityMeasure (Configuration gridDual.edgeSet) ↦
          (η : Measure (Configuration gridDual.edgeSet))) ''
          DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le)
        (ξ : Measure (Configuration gridDual.edgeSet)) → ξ = μ₀ := by
    intro ξ hext
    have hξ := mem_dlrMeasures_of_extremal_dlr
      stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le ξ hext
    have hweak := isSourceFKLimit_of_extremal_crossed E hq hr₀ hr₁ ξ hξ hext
    have hmem : ξ ∈ SourceFKMeasures (G := gridDual) hq hr₁.le :=
      mem_sourceFKMeasures_of_weak hq hr₁.le ⟨E, hweak⟩
    rw [hsource] at hmem
    exact Set.mem_singleton_iff.mp hmem
  intro μ hμ ν hν
  obtain ⟨ω, hκ, hextκ⟩ := ((ae_mem_dlrMeasures_tailConditionalLaw
    stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le μ hμ).and
    (ae_isExtremalIn_dlr_tailConditionalLaw
      stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le μ hμ)).exists
  let κ : ProbabilityMeasure (Configuration gridDual.edgeSet) := tailConditionalLaw μ ω
  have hκμ : κ = μ₀ := heq κ hextκ
  have hμκ : μ = κ := by
    apply eq_dlr_of_extremal_unique
      stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le μ κ hμ
    intro ξ hextξ
    exact (heq ξ hextξ).trans hκμ.symm
  have hνκ : ν = κ := by
    apply eq_dlr_of_extremal_unique
      stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le ν κ hν
    intro ξ hextξ
    exact (heq ξ hextξ).trans hκμ.symm
  exact hμκ.trans hνκ.symm

end FK.PlaneTopology.GridRectangleDualLimit

namespace FK.NestedMixture

open FK.InfiniteVolume

universe u v

/-- Reindex a growing family by a strictly increasing sequence. -/
noncomputable def GrowingFamily.reindex {E : Type u} (F : GrowingFamily.{u, v} E)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) : GrowingFamily.{u, v} E where
  box n := F.box (φ n)
  edges_mono n m hnm := F.edges_mono (φ n) (φ m) (hφ.monotone hnm)
  covers e := by
    obtain ⟨N, hN⟩ := F.covers e
    obtain ⟨n, hn⟩ := (hφ.tendsto_atTop.eventually (eventually_ge_atTop N)).exists
    exact ⟨n, F.edges_mono N (φ n) hn e hN⟩
  nest n m hnm := F.nest (φ n) (φ m) (hφ.monotone hnm)

end FK.NestedMixture

namespace FK.InfiniteVolume.ConventionTransport

open FK.NestedMixture

universe u

/-- Reindex graph-embedding data together with its growing family. -/
noncomputable def SimpleGraphBoxData.reindex
    {V : Type u} {G : SimpleGraph V} (F : GrowingFamily G.edgeSet)
    (data : SimpleGraphBoxData G F.box) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    SimpleGraphBoxData G (F.reindex φ hφ).box where
  vertex n := data.vertex (φ n)
  endpoint n := data.endpoint (φ n)

end FK.InfiniteVolume.ConventionTransport

namespace FK.PlaneTopology.GridRectangleDualLimit

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.NestedMixture
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridFrontier

/-- The exact crossed free-DLR class is nonempty in the prime-subcritical
window.  Compactness is used only on a subsequence; the original nesting then
restores every omitted stage. -/
theorem nonempty_crossed_dlr_of_subcritical_prime
    {q r : NNReal} (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hs : ∀ x : GridV,
      ((NestedFinDLR.primeUnitInterval hq hr₁ : unitInterval) : ℝ) <
        CurvatureVariance.Infra.Percolation.criticalProb gridDual x) :
    (DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le).Nonempty := by
  let F := stageDualCrossFamily
  let data := stageDualCrossData
  let η : ∀ n, (F.box n).Exterior := fun n => (F.box n).closedExterior
  let laws : ℕ → ProbabilityMeasure (Configuration gridDual.edgeSet) := fun n =>
    NestedFinDLR.externalFreeLawAt data η hq hr₁.le n
  obtain ⟨ν, φ, hφ, hν⟩ := CompactSpace.tendsto_subseq laws
  let F' := F.reindex φ hφ
  let data' := SimpleGraphBoxData.reindex F data φ hφ
  let η' : ∀ n, (F'.box n).Exterior := fun n => η (φ n)
  have hlimcond : Tendsto (fun n => NestedFinDLR.externalFreeLawAt
      data' η' hq hr₁.le n) atTop (𝓝 ν) := by
    change Tendsto ((fun n => NestedFinDLR.externalFreeLawAt data η hq hr₁.le n) ∘ φ)
      atTop (𝓝 ν)
    exact hν
  let α : ∀ n, (F'.box n).BoundaryPartition :=
    fun n => data'.free.partition n (η' n)
  have hlim : IsFKLimit F'.exh hq hr₁.le α ν := by
    apply (tendsto_finiteVolumeLaw_iff_tendsto_conditionalLaw
      F'.exh hq hr₁.le (fun n _ => α n) η' ν).2
    exact hlimcond
  let ρ : ProbabilityMeasure (Configuration gridDual.edgeSet) :=
    FKLimit.bernoulliProduct (fun _ => NestedFinDLR.primeUnitInterval hq hr₁)
  have hdom : ∀ n, FKLimit.StochasticallyDominates ρ
      ((F'.box n).finiteVolumeLaw hq hr₁.le (α n)) := by
    intro n
    exact NestedFinDLR.stochasticallyDominates_bernoulliPrime_finiteVolumeLaw
      (F'.box n) hq hr₀ hr₁ hq1 (α n)
  have hnoPerc : ∀ x : GridV, (ρ : Measure (Configuration gridDual.edgeSet))
      {ω | {z : GridV | CurvatureVariance.Infra.Percolation.OpenConnected
        gridDual ω Set.univ x z}.Infinite} = 0 :=
    NestedFinDLR.bernoulliProduct_prime_noPerc_of_subcritical
      FK.SquareLatticeStar.grid_connected hq hr₁ hs
  have hglobal : ∀ᵐ ω ∂(ν : Measure (Configuration gridDual.edgeSet)),
      GlobalAtMostOne gridDual ω :=
    NestedFinDLR.ae_globalAtMostOne_of_dominated_fkLimit
      FK.SquareLatticeStar.grid_connected F'.exh hq hr₁.le α ν ρ hlim hdom hnoPerc
  have hν' : ν ∈ DLRMeasures F'.exh data'.free hq hr₁.le := by
    apply NestedFinDLR.mem_dlrMeasures_of_tendsto_externalFreeLawAt_of_globalAtMostOne
      F' data' (fun n => stageDualCrossData_vertex_injective (φ n))
      (fun m n hmn x => stageDualCrossData_nest_compat (hφ.monotone hmn) x)
      hq hr₀ hr₁ η' data'.free data'.free_isGeometric hlimcond hglobal
  refine ⟨ν, ?_⟩
  intro m
  obtain ⟨j, hj⟩ := (hφ.tendsto_atTop.eventually (eventually_ge_atTop m)).exists
  exact CoherentAllBoxes.isDLR_of_isDLR_of_compatible
    (F.box m) (F.box (φ j)) hq hr₁.le
    (data.free.partition m) (data.measurable_components m)
    (data.free.partition (φ j)) (data.measurable_components (φ j)) ν (hν' j) (fun ξ => by
      exact NestedFinDLR.isDLR_free_conditionalLaw_nested
        (F.nest m (φ j) hj)
        (NestedFinDLR.constantBoxData data m)
        (NestedFinDLR.constantBoxData data (φ j))
        (stageDualCrossData_nest_compat hj)
        (stageDualCrossData_vertex_injective (φ j)) hq hr₀ hr₁ ξ)

end FK.PlaneTopology.GridRectangleDualLimit

namespace FK.PlaneTopology.GridRectangleDualLimit

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.NestedMixture
open FK.SourceUniqueness
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridFrontier
open FK.Exploration.FKCoupling

/-- At `q < 1` the prime unit-interval rate is the ordinary source upper rate. -/
lemma coe_primeUnitInterval_eq_upperRateNN
    {q r : NNReal} (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1) :
    ((NestedFinDLR.primeUnitInterval hq hr₁ : unitInterval) : ℝ) =
      (upperRateNN q r : ℝ) := by
  change FK.prime (q : ℝ) (r : ℝ) = (upperRateNN q r : ℝ)
  rw [ClassicalSubcritical.upperRateNN_eq_primeNN_of_q_lt_one hq hr₀ hr₁ hq1,
    coe_primeNN q r hq hr₁.le]

/-- **Canonical crossed free-DLR uniqueness in the prime-subcritical window.**
This is the actual singleton on the changing-face exhaustion, not merely DLR
membership of source limits. -/
theorem stageDualCross_dlr_eq_singleton_of_subcritical_prime
    {q r : NNReal} (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hs : ∀ x : GridV,
      ((NestedFinDLR.primeUnitInterval hq hr₁ : unitInterval) : ℝ) <
        CurvatureVariance.Infra.Percolation.criticalProb gridDual x) :
    ∃ ν₀ : ProbabilityMeasure (Configuration gridDual.edgeSet),
      DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le = {ν₀} := by
  have hs0 : (upperRateNN q r : ℝ) <
      CurvatureVariance.Infra.Percolation.criticalProb gridDual
        FK.SquareLatticeStar.origin := by
    rw [← coe_primeUnitInterval_eq_upperRateNN hq hq1 hr₀ hr₁]
    exact hs FK.SquareLatticeStar.origin
  obtain ⟨μ₀, hsource, -, -⟩ :=
    FK.SourceUniqueness.sourceFKMeasures_singleton_and_freeCoherent_of_lt_criticalProb
      (G := gridDual) (o := FK.SquareLatticeStar.origin)
      FK.SquareLatticeStar.grid_connected hq hr₁ hs0
  obtain ⟨ν, hν⟩ := nonempty_crossed_dlr_of_subcritical_prime hq hq1 hr₀ hr₁ hs
  refine ⟨ν, Set.eq_singleton_iff_unique_mem.mpr ⟨hν, ?_⟩⟩
  intro μ hμ
  exact forall_eq_crossed_of_sourceFKMeasures_singleton
    hq hr₀ hr₁ μ₀ hsource μ hμ ν hν

end FK.PlaneTopology.GridRectangleDualLimit

namespace FK.PlaneTopology.GridRectangleDualLimit

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.NestedMixture
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridFrontier
open FK.FinitePlane
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal

/-- The unique crossed free-DLR law selected by the subcritical theorem. -/
noncomputable def stageDualCrossLaw
    {q r : NNReal} (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hs : ∀ x : GridV,
      ((NestedFinDLR.primeUnitInterval hq hr₁ : unitInterval) : ℝ) <
        CurvatureVariance.Infra.Percolation.criticalProb gridDual x) :
    ProbabilityMeasure (Configuration gridDual.edgeSet) :=
  Classical.choose (stageDualCross_dlr_eq_singleton_of_subcritical_prime hq hq1 hr₀ hr₁ hs)

lemma stageDualCrossLaw_spec
    {q r : NNReal} (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hs : ∀ x : GridV,
      ((NestedFinDLR.primeUnitInterval hq hr₁ : unitInterval) : ℝ) <
        CurvatureVariance.Infra.Percolation.criticalProb gridDual x) :
    DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le =
      {stageDualCrossLaw hq hq1 hr₀ hr₁ hs} :=
  Classical.choose_spec (stageDualCross_dlr_eq_singleton_of_subcritical_prime
    hq hq1 hr₀ hr₁ hs)

/-- Arbitrary-exterior free-primal limits are identified at interior
prime-subcritical dual parameters.  The former canonical crossed-DLR premise
has been discharged internally. -/
theorem stage_free_primal_limit_of_subcritical_prime
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hs : ∀ x : GridV,
      ((NestedFinDLR.primeUnitInterval hq
        (dualParameter_lt_one hq hp₀ hp₁.le) : unitInterval) : ℝ) <
        CurvatureVariance.Infra.Percolation.criticalProb gridDual x)
    (η : ∀ k, (stageExhaustion.box k).Exterior)
    (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hμ : Tendsto (fun k => (stageExhaustion.box k).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) (η k))
      atTop (𝓝 μ)) :
    μ = ProbabilityMeasure.map (ProbabilityMeasure.map
      (stageDualCrossLaw hq hq1 (dualParameter_pos hq hp₀ hp₁)
        (dualParameter_lt_one hq hp₀ hp₁.le) hs)
      (FK.InfiniteVolume.EdgeRelabel.config gridCrossEquiv).symm)
      (cfgDual gridGraph.edgeSet) := by
  exact stage_free_primal_limit_of_crossDLR_singleton hq hq1 hp₀ hp₁ hs
    (stageDualCrossLaw hq hq1 (dualParameter_pos hq hp₀ hp₁)
      (dualParameter_lt_one hq hp₀ hp₁.le) hs)
    (stageDualCrossLaw_spec hq hq1 (dualParameter_pos hq hp₀ hp₁)
      (dualParameter_lt_one hq hp₀ hp₁.le) hs) η μ hμ

/-- The first-moment interval is strictly below ordinary critical probability.
The intermediate zero-percolation parameter handles the possible equality at the
critical point itself. -/
theorem lt_criticalProb_of_first_moment {s : unitInterval}
    (hs : (s : ℝ) * 4 < 1) (x : GridV) :
    (s : ℝ) < CurvatureVariance.Infra.Percolation.criticalProb gridDual x := by
  rw [← FK.PercolationRoot.criticalProb_eq_of_connected
    (o := FK.SquareLatticeStar.origin) (x := x) FK.SquareLatticeStar.grid_connected]
  have hs14 : (s : ℝ) < 1 / 4 := by linarith
  let t : unitInterval := ⟨((s : ℝ) + 1 / 4) / 2, by
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    positivity, by
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    norm_num
    linarith⟩
  have ht : (t : ℝ) * 4 < 1 := by
    change (((s : ℝ) + 1 / 4) / 2) * 4 < 1
    linarith
  have hzero : CurvatureVariance.Infra.Percolation.percolationProb
      gridGraph FK.SquareLatticeStar.origin t = 0 :=
    FK.SquareLatticeStarInterval.ordinary_nonpercolating_of_first_moment ht
  have hle : (t : ℝ) ≤ CurvatureVariance.Infra.Percolation.criticalProb
      gridGraph FK.SquareLatticeStar.origin :=
    CurvatureVariance.Infra.Percolation.le_sSup_image_val hzero
  have hst : (s : ℝ) < (t : ℝ) := by
    change (s : ℝ) < ((s : ℝ) + 1 / 4) / 2
    linarith
  exact hst.trans_le hle

/-- Crossed free-DLR uniqueness on the explicit first-moment interval. -/
theorem stageDualCross_dlr_eq_singleton_of_first_moment
    {q r : NNReal} (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hs : ((NestedFinDLR.primeUnitInterval hq hr₁ : unitInterval) : ℝ) * 4 < 1) :
    ∃ ν₀ : ProbabilityMeasure (Configuration gridDual.edgeSet),
      DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le = {ν₀} :=
  stageDualCross_dlr_eq_singleton_of_subcritical_prime hq hq1 hr₀ hr₁
    (fun x => lt_criticalProb_of_first_moment hs x)

/-- Concrete first-moment form of the arbitrary-exterior primal identification. -/
theorem stage_free_primal_limit_of_first_moment
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hs : ((NestedFinDLR.primeUnitInterval hq
      (dualParameter_lt_one hq hp₀ hp₁.le) : unitInterval) : ℝ) * 4 < 1)
    (η : ∀ k, (stageExhaustion.box k).Exterior)
    (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hμ : Tendsto (fun k => (stageExhaustion.box k).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) (η k))
      atTop (𝓝 μ)) :
    μ = ProbabilityMeasure.map (ProbabilityMeasure.map
      (stageDualCrossLaw hq hq1 (dualParameter_pos hq hp₀ hp₁)
        (dualParameter_lt_one hq hp₀ hp₁.le)
        (fun x => lt_criticalProb_of_first_moment hs x))
      (FK.InfiniteVolume.EdgeRelabel.config gridCrossEquiv).symm)
      (cfgDual gridGraph.edgeSet) :=
  stage_free_primal_limit_of_subcritical_prime hq hq1 hp₀ hp₁
    (fun x => lt_criticalProb_of_first_moment hs x) η μ hμ

end FK.PlaneTopology.GridRectangleDualLimit

/-! ## Declaration and axiom audit -/

#check @FK.InfiniteVolume.FiniteBox.isDLR_reorient
#print axioms FK.InfiniteVolume.FiniteBox.isDLR_reorient
#check @FK.NestedMixture.WeakNestedBox.isDLR_free_of_isDLR_large
#print axioms FK.NestedMixture.WeakNestedBox.isDLR_free_of_isDLR_large
#check @FK.NestedMixture.weakNestedBoxOfVertexCover
#print axioms FK.NestedMixture.weakNestedBoxOfVertexCover
#check @FK.PlaneTopology.GridRectangleDualLimit.eventually_nonempty_weakNestedBox_stageDualCross
#print axioms FK.PlaneTopology.GridRectangleDualLimit.eventually_nonempty_weakNestedBox_stageDualCross
#check @FK.PlaneTopology.GridRectangleDualLimit.mem_dlr_vertexExhaustion_free_of_crossed
#print axioms FK.PlaneTopology.GridRectangleDualLimit.mem_dlr_vertexExhaustion_free_of_crossed
#check @FK.PlaneTopology.GridRectangleDualLimit.isSourceFKLimit_of_extremal_crossed
#print axioms FK.PlaneTopology.GridRectangleDualLimit.isSourceFKLimit_of_extremal_crossed
#check @FK.PlaneTopology.GridRectangleDualLimit.forall_eq_crossed_of_sourceFKMeasures_singleton
#print axioms FK.PlaneTopology.GridRectangleDualLimit.forall_eq_crossed_of_sourceFKMeasures_singleton
#check @FK.PlaneTopology.GridRectangleDualLimit.nonempty_crossed_dlr_of_subcritical_prime
#print axioms FK.PlaneTopology.GridRectangleDualLimit.nonempty_crossed_dlr_of_subcritical_prime
#check @FK.PlaneTopology.GridRectangleDualLimit.coe_primeUnitInterval_eq_upperRateNN
#print axioms FK.PlaneTopology.GridRectangleDualLimit.coe_primeUnitInterval_eq_upperRateNN
#check @FK.PlaneTopology.GridRectangleDualLimit.stageDualCross_dlr_eq_singleton_of_subcritical_prime
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageDualCross_dlr_eq_singleton_of_subcritical_prime
#check @FK.PlaneTopology.GridRectangleDualLimit.stageDualCrossLaw
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageDualCrossLaw
#check @FK.PlaneTopology.GridRectangleDualLimit.stageDualCrossLaw_spec
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageDualCrossLaw_spec
#check @FK.PlaneTopology.GridRectangleDualLimit.stage_free_primal_limit_of_subcritical_prime
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stage_free_primal_limit_of_subcritical_prime
#check @FK.PlaneTopology.GridRectangleDualLimit.lt_criticalProb_of_first_moment
#print axioms FK.PlaneTopology.GridRectangleDualLimit.lt_criticalProb_of_first_moment
#check @FK.PlaneTopology.GridRectangleDualLimit.stageDualCross_dlr_eq_singleton_of_first_moment
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageDualCross_dlr_eq_singleton_of_first_moment
#check @FK.PlaneTopology.GridRectangleDualLimit.stage_free_primal_limit_of_first_moment
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stage_free_primal_limit_of_first_moment
