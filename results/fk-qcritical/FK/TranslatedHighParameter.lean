import FK.TranslatedWideGeometry
import FK.ClassicalSubcriticalNonpercolating

/-!
# Translation-identifiable high-parameter free limits

This file develops exact free-box transport, induced-exhaustion transport for
source weak limits, and its application to the high-parameter planar law.
No source-family tail agreement is assumed.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology

namespace FK.InfiniteVolume.FreeBoxTransport

open FK.Finite FK.Finite.LabelledMultigraph FK.Configuration
open FK.InfiniteVolume.EdgeRelabel

universe u v

/-- Free finite-volume laws are equal under a global-edge-preserving vertex
equivalence, stated through unordered endpoint pairs so either orientation of
an edge is allowed. -/
theorem finiteVolumeLaw_free_eq_of_endpointEquiv
    {E : Type u} (C D : FiniteBox E) (hE : C.edges = D.edges)
    (R : C.Vertex ≃ D.Vertex)
    (hpair : ∀ x : C.edges,
      s(R (C.source x), R (C.target x)) =
        s(D.source ⟨x.1, hE ▸ x.2⟩, D.target ⟨x.1, hE ▸ x.2⟩))
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    C.finiteVolumeLaw hq hp₁.le C.graph.freeBoundary =
      D.finiteVolumeLaw hq hp₁.le D.graph.freeBoundary := by
  apply ProbabilityMeasure.toMeasure_injective
  let j : C.edges ≃ D.edges :=
    { toFun := fun x => ⟨x.1, hE ▸ x.2⟩
      invFun := fun x => ⟨x.1, hE.symm ▸ x.2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl }
  have hpair' (x : C.edges) :
      s(R (C.source x), R (C.target x)) =
        s(D.source (j x), D.target (j x)) := hpair x
  let T := D.graph.transport R j
  have hpairT (x : C.edges) :
      s(R (T.source x), R (T.target x)) =
        s(D.source (j x), D.target (j x)) := by
    change s(R (R.symm (D.source (j x))),
      R (R.symm (D.target (j x)))) = _
    exact Sym2.eq_iff.mpr (Or.inl ⟨R.apply_symm_apply _, R.apply_symm_apply _⟩)
  have hst (x : C.edges) :
      s(C.source x, C.target x) = s(T.source x, T.target x) := by
    apply Sym2.map.injective R.injective
    exact (hpair' x).trans (hpairT x).symm
  have hjoin (x : C.edges) (u v : C.Vertex) :
      C.graph.Joins x u v ↔ T.Joins x u v := by
    calc
      C.graph.Joins x u v ↔ s(u, v) = s(C.source x, C.target x) :=
        FK.CyclicLiteralUpper.FiniteTriangle.joins_iff_pair C.graph x u v
      _ ↔ s(u, v) = s(T.source x, T.target x) := by rw [hst]
      _ ↔ T.Joins x u v :=
        (FK.CyclicLiteralUpper.FiniteTriangle.joins_iff_pair T x u v).symm
  have hCT : C.graph.fkMeasure hq hp₁.le C.graph.freeBoundary =
      T.fkMeasure hq hp₁.le T.freeBoundary := by
    apply Measure.ext
    intro A _hA
    exact FK.CyclicLiteralUpper.fkMeasure_free_eq_of_joins
      C.source C.target T.source T.target (fun x u v => hjoin x u v)
      q p hq hp₁.le A
  have htb : Measure.map (D.graph.transportConfig R j)
      (T.fkMeasure hq hp₁.le T.freeBoundary) =
      D.graph.fkMeasure hq hp₁.le D.graph.freeBoundary := by
    exact NestedMixture.map_transport_fkMeasure_free D.graph R j hq hp₀ hp₁
  have hglue : (fun ω : C.Interior => C.glue (C.closedExterior, ω)) =
      (fun ω : D.Interior => D.glue (D.closedExterior, ω)) ∘
        D.graph.transportConfig R j := by
    funext ω
    funext z
    by_cases hz : z ∈ C.edges
    · have hzD : z ∈ D.edges := by rw [← hE]; exact hz
      simp [FiniteBox.glue, Function.comp_def, LabelledMultigraph.transportConfig,
        hz, hzD]
      exact congrArg ω (Subtype.ext rfl)
    · have hzD : z ∉ D.edges := by rw [← hE]; exact hz
      simp [FiniteBox.glue, Function.comp_def, LabelledMultigraph.transportConfig,
        hz, hzD]
      rfl
  change Measure.map (fun ω : C.Interior => C.glue (C.closedExterior, ω))
      (C.graph.fkMeasure hq hp₁.le C.graph.freeBoundary) =
    Measure.map (fun ω : D.Interior => D.glue (D.closedExterior, ω))
      (D.graph.fkMeasure hq hp₁.le D.graph.freeBoundary)
  calc
    Measure.map (fun ω : C.Interior => C.glue (C.closedExterior, ω))
        (C.graph.fkMeasure hq hp₁.le C.graph.freeBoundary) =
      Measure.map (fun ω : C.Interior => C.glue (C.closedExterior, ω))
        (T.fkMeasure hq hp₁.le T.freeBoundary) := congrArg _ hCT
    _ = Measure.map ((fun ω : D.Interior => D.glue (D.closedExterior, ω)) ∘
        D.graph.transportConfig R j) (T.fkMeasure hq hp₁.le T.freeBoundary) := by
      rw [← hglue]
      rfl
    _ = Measure.map (fun ω : D.Interior => D.glue (D.closedExterior, ω))
        (Measure.map (D.graph.transportConfig R j)
          (T.fkMeasure hq hp₁.le T.freeBoundary)) :=
      (Measure.map_map (D.measurable_glue_const_left _)
        (NestedMixture.measurable_transportConfig _ _ _)).symm
    _ = Measure.map (fun ω : D.Interior => D.glue (D.closedExterior, ω))
        (D.graph.fkMeasure hq hp₁.le D.graph.freeBoundary) := by rw [htb]

end FK.InfiniteVolume.FreeBoxTransport

namespace FK.SourceUniqueness.AutomorphismTransport

open FK.InfiniteVolume FK.InfiniteVolume.EdgeRelabel
open FK.RandomRegionKernel FK.RandomClosedBoundary
open FK.InfiniteVolume.FreeBoxTransport
open CurvatureVariance.Infra.Percolation

universe u v

/-- Push an induced vertex exhaustion through a graph isomorphism. -/
noncomputable def mapVertexExhaustion {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (E : VertexExhaustion V)
    (φ : G ≃g H) : VertexExhaustion W where
  region n := (E.region n).map φ.toEquiv.toEmbedding
  monotone m n hmn := by
    intro w hw
    exact Finset.mem_map_equiv.mpr (E.monotone hmn (Finset.mem_map_equiv.mp hw))
  covers w := by
    obtain ⟨n, hn⟩ := E.covers (φ.symm w)
    exact ⟨n, Finset.mem_map_equiv.mpr hn⟩

/-- Global bonds of an induced box after graph-isomorphism transport. -/
theorem edges_relabel_boxOf {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (s : Finset V) (φ : G ≃g H) :
    (EdgeRelabel.box (boxOf (G := G) s) φ.mapEdgeSet).edges =
      (boxOf (G := H) (s.map φ.toEquiv.toEmbedding)).edges := by
  ext f
  rw [show f ∈ (EdgeRelabel.box (boxOf (G := G) s) φ.mapEdgeSet).edges ↔
      φ.mapEdgeSet.symm f ∈ (boxOf (G := G) s).edges by
    exact Finset.mem_map_equiv]
  rw [mem_regionBox_edges_iff, mem_regionBox_edges_iff,
    mem_interiorEdgeSet_iff, mem_interiorEdgeSet_iff]
  obtain ⟨z, hz⟩ := f
  induction z using Sym2.ind with
  | _ a b =>
      simp only [SimpleGraph.Iso.mapEdgeSet_symm_apply,
        SimpleGraph.Hom.mapEdgeSet, Sym2.map_mk,
        Sym2.forall_mem_pair, Finset.coe_map, Set.mem_image]
      constructor
      · intro h
        exact ⟨⟨φ.symm a, h.1, φ.apply_symm_apply a⟩,
          ⟨φ.symm b, h.2, φ.apply_symm_apply b⟩⟩
      · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
        constructor
        · simpa using hx
        · simpa using hy

/-- Vertex equivalence induced between the relabelled original box and the
induced box of the mapped region. -/
noncomputable def relabelBoxOfVertexEquiv {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (s : Finset V) (φ : G ≃g H) :
    (EdgeRelabel.box (boxOf (G := G) s) φ.mapEdgeSet).Vertex ≃
      (boxOf (G := H) (s.map φ.toEquiv.toEmbedding)).Vertex where
  toFun x :=
    let y : (boxOf (G := G) s).Vertex := x
    ⟨φ.toEquiv y.1, Finset.mem_map_equiv.mpr (by
      rw [Equiv.symm_apply_apply]
      exact y.2)⟩
  invFun x :=
    let y : (boxOf (G := H) (s.map φ.toEquiv.toEmbedding)).Vertex := x
    ⟨φ.toEquiv.symm y.1, Finset.mem_map_equiv.mp y.2⟩
  left_inv x := Subtype.ext (φ.toEquiv.symm_apply_apply
    (show V from (show (boxOf (G := G) s).Vertex from x).1))
  right_inv x := Subtype.ext (φ.toEquiv.apply_symm_apply
    (show W from (show (boxOf (G := H)
      (s.map φ.toEquiv.toEmbedding)).Vertex from x).1))

/-- The vertex equivalence preserves the unordered endpoints of every bond. -/
theorem relabel_boxOf_endpoints {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (s : Finset V) (φ : G ≃g H) (x :
      (EdgeRelabel.box (boxOf (G := G) s) φ.mapEdgeSet).edges) :
    let C := EdgeRelabel.box (boxOf (G := G) s) φ.mapEdgeSet
    let D := boxOf (G := H) (s.map φ.toEquiv.toEmbedding)
    let R := relabelBoxOfVertexEquiv s φ
    let hE := edges_relabel_boxOf s φ
    s(R (C.source x), R (C.target x)) =
      s(D.source ⟨x.1, hE ▸ x.2⟩, D.target ⟨x.1, hE ▸ x.2⟩) := by
  dsimp only [relabelBoxOfVertexEquiv, EdgeRelabel.box, boxOf,
    regionBoxOf, regionBox]
  apply Sym2.map.injective (show Function.Injective
    (fun z : (boxOf (G := H) (s.map φ.toEquiv.toEmbedding)).Vertex =>
      (z.1 : W)) from Subtype.val_injective)
  change s(φ.toEquiv (edgeFst (φ.mapEdgeSet.symm x.1)),
    φ.toEquiv (edgeSnd (φ.mapEdgeSet.symm x.1))) = s(edgeFst x.1, edgeSnd x.1)
  calc
    s(φ.toEquiv (edgeFst (φ.mapEdgeSet.symm x.1)),
        φ.toEquiv (edgeSnd (φ.mapEdgeSet.symm x.1))) =
        (s(edgeFst (φ.mapEdgeSet.symm x.1),
          edgeSnd (φ.mapEdgeSet.symm x.1))).map φ.toEquiv := rfl
    _ = ((φ.mapEdgeSet.symm x.1 : G.edgeSet).1 : Sym2 V).map φ.toEquiv := by
      rw [edgeFst_edgeSnd_eq]
    _ = x.1.1 := by
      have hx := congrArg Subtype.val (φ.mapEdgeSet.apply_symm_apply x.1)
      exact hx
    _ = s(edgeFst x.1, edgeSnd x.1) := (edgeFst_edgeSnd_eq x.1).symm

end FK.SourceUniqueness.AutomorphismTransport

namespace FK.SourceUniqueness.AutomorphismTransport

open FK.InfiniteVolume FK.InfiniteVolume.EdgeRelabel
open FK.RandomRegionKernel FK.RandomClosedBoundary
open FK.InfiniteVolume.FreeBoxTransport
open CurvatureVariance.Infra.Percolation

universe u v

/-- Exact transport of a free finite-volume law to the induced box of the
mapped vertex region. -/
theorem map_finiteVolumeLaw_boxOf {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (s : Finset V) (φ : G ≃g H) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    ProbabilityMeasure.map
      ((boxOf (G := G) s).finiteVolumeLaw hq hp₁.le
        (boxOf (G := G) s).graph.freeBoundary)
      (config φ.mapEdgeSet) =
    (boxOf (G := H) (s.map φ.toEquiv.toEmbedding)).finiteVolumeLaw hq hp₁.le
      (boxOf (G := H) (s.map φ.toEquiv.toEmbedding)).graph.freeBoundary := by
  rw [EdgeRelabel.map_finiteVolumeLaw]
  exact finiteVolumeLaw_free_eq_of_endpointEquiv
    (EdgeRelabel.box (boxOf (G := G) s) φ.mapEdgeSet)
    (boxOf (G := H) (s.map φ.toEquiv.toEmbedding))
    (edges_relabel_boxOf s φ) (relabelBoxOfVertexEquiv s φ)
    (relabel_boxOf_endpoints s φ) hq hp₀ hp₁

/-- Interior-rate compactness provides a free-boundary source weak limit. -/
theorem exists_free_sourceWeakLimit {V : Type u} [Countable V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {q p : NNReal}
    (hq : 0 < q) (hp : p ≤ 1) :
    ∃ μ : ProbabilityMeasure (Configuration G.edgeSet),
      ∃ E : VertexExhaustion V,
        IsFKLimit (E.exhaustion (G := G)) hq hp
          (fun n => (E.box (G := G) n).graph.freeBoundary) μ := by
  classical
  let E : VertexExhaustion V :=
    Classical.choice (VertexExhaustion.exists_vertexExhaustion (V := V))
  obtain ⟨μ, φ, hφ, hμ⟩ := CompactSpace.tendsto_subseq
    (fun n => (E.box (G := G) n).finiteVolumeLaw hq hp
      (E.box (G := G) n).graph.freeBoundary)
  let D : VertexExhaustion V := {
    region := fun n => E.region (φ n)
    monotone := E.monotone.comp hφ.monotone
    covers := by
      intro v
      obtain ⟨N, hN⟩ := E.covers v
      obtain ⟨n, hn⟩ := (hφ.tendsto_atTop.eventually
        (eventually_ge_atTop N)).exists
      exact ⟨n, E.monotone hn hN⟩ }
  refine ⟨μ, D, ?_⟩
  simpa only [IsFKLimit, Function.comp_def, D, VertexExhaustion.box,
    VertexExhaustion.exhaustion, VertexExhaustion.growingFamily,
    NestedMixture.GrowingFamily.exh] using hμ

/-- Transport a free-boundary finite-volume limit through the induced mapped
vertex exhaustion. -/
theorem map_isFKLimit_free {V : Type u} {W : Type v}
    [Countable V] [Countable W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (E : VertexExhaustion V) (φ : G ≃g H) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    {μ : ProbabilityMeasure (Configuration G.edgeSet)}
    (hμ : IsFKLimit (E.exhaustion (G := G)) hq hp₁.le
      (fun n => (E.box (G := G) n).graph.freeBoundary) μ) :
    IsFKLimit ((mapVertexExhaustion E φ).exhaustion (G := H)) hq hp₁.le
      (fun n => ((mapVertexExhaustion E φ).box (G := H) n).graph.freeBoundary)
      (ProbabilityMeasure.map μ (config φ.mapEdgeSet)) := by
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ _ hμ (continuous_config φ.mapEdgeSet)
  apply ht.congr'
  filter_upwards with n
  exact map_finiteVolumeLaw_boxOf (E.region n) φ hq hp₀ hp₁

/-- A singleton source family at interior rates is invariant under every graph
isomorphism. No invariance of arbitrary boundary conventions is assumed. -/
theorem map_eq_of_sourceFKMeasures_eq_singleton {V : Type u}
    [Countable V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite]
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (μ₀ : ProbabilityMeasure (Configuration G.edgeSet))
    (hset : SourceFKMeasures (G := G) hq hp₁.le = {μ₀}) (φ : G ≃g G) :
    ProbabilityMeasure.map μ₀ (config φ.mapEdgeSet) = μ₀ := by
  obtain ⟨μ, E, hμ⟩ := exists_free_sourceWeakLimit (G := G) hq hp₁.le
  have hsrc : Prop42Source.SourceBoundaryClasses (E.data (G := G))
      (fun n => (E.box (G := G) n).graph.freeBoundary) := by
    intro n c _hc
    exact (E.box (G := G) n).graph.hasSingletonBoundaryClass_free c
  have hmem : μ ∈ SourceFKMeasures (G := G) hq hp₁.le :=
    mem_sourceFKMeasures_of_weak hq hp₁.le ⟨E, _, hsrc, hμ⟩
  rw [hset] at hmem
  have hμeq : μ = μ₀ := Set.mem_singleton_iff.mp hmem
  let F := mapVertexExhaustion E φ
  have hmaplim := map_isFKLimit_free E φ hq hp₀ hp₁ hμ
  have hsrcF : Prop42Source.SourceBoundaryClasses (F.data (G := G))
      (fun n => (F.box (G := G) n).graph.freeBoundary) := by
    intro n c _hc
    exact (F.box (G := G) n).graph.hasSingletonBoundaryClass_free c
  have hmapmem : ProbabilityMeasure.map μ (config φ.mapEdgeSet) ∈
      SourceFKMeasures (G := G) hq hp₁.le :=
    mem_sourceFKMeasures_of_weak hq hp₁.le ⟨F, _, hsrcF, hmaplim⟩
  have hmapeq : ProbabilityMeasure.map μ (config φ.mapEdgeSet) = μ₀ := by
    rw [hset] at hmapmem
    exact Set.mem_singleton_iff.mp hmapmem
  rw [hμeq] at hmapeq
  exact hmapeq

end FK.SourceUniqueness.AutomorphismTransport
namespace FK.PlaneTopology.TranslationDuality

open FK.PlaneTopology.GridFrontier FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridOpenCuts
open FK.BernoulliShift.SquareGrid

lemma horiz_translate_iff (a p q : GridV) :
    ((a + p).2 = (a + q).2 ∧
      ((a + p).1 = (a + q).1 + 1 ∨ (a + q).1 = (a + p).1 + 1)) ↔
    (p.2 = q.2 ∧ (p.1 = q.1 + 1 ∨ q.1 = p.1 + 1)) := by
  rcases a with ⟨a₁, a₂⟩
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [Prod.add_def]
  omega

lemma vert_translate_iff (a p q : GridV) :
    ((a + p).1 = (a + q).1 ∧
      ((a + p).2 = (a + q).2 + 1 ∨ (a + q).2 = (a + p).2 + 1)) ↔
    (p.1 = q.1 ∧ (p.2 = q.2 + 1 ∨ q.2 = p.2 + 1)) := by
  rcases a with ⟨a₁, a₂⟩
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [Prod.add_def]
  omega

lemma dualLo_translate (a p q : GridV) (hpq : gridAdj p q) :
    dualLo (a + p) (a + q) = a + dualLo p q := by
  by_cases hH : p.2 = q.2 ∧ (p.1 = q.1 + 1 ∨ q.1 = p.1 + 1)
  · have hH' := (horiz_translate_iff a p q).2 hH
    rw [dualLo_horiz hH'.1 hH'.2, dualLo_horiz hH.1 hH.2]
    apply Prod.ext
    · change min (a.1 + p.1) (a.1 + q.1) = a.1 + min p.1 q.1
      exact min_add_add_left _ _ _
    · change a.2 + p.2 - 1 = a.2 + (p.2 - 1)
      omega
  · by_cases hV : p.1 = q.1 ∧ (p.2 = q.2 + 1 ∨ q.2 = p.2 + 1)
    · have hV' := (vert_translate_iff a p q).2 hV
      rw [dualLo_vert hV'.1 hV'.2, dualLo_vert hV.1 hV.2]
      apply Prod.ext
      · change min (a.1 + p.1) (a.1 + q.1) - 1 =
          a.1 + (min p.1 q.1 - 1)
        rw [min_add_add_left]
        omega
      · change min (a.2 + p.2) (a.2 + q.2) = a.2 + min p.2 q.2
        exact min_add_add_left _ _ _
    · have hH' : ¬ ((a + p).2 = (a + q).2 ∧
        ((a + p).1 = (a + q).1 + 1 ∨ (a + q).1 = (a + p).1 + 1)) :=
        fun h => hH ((horiz_translate_iff a p q).1 h)
      have hV' : ¬ ((a + p).1 = (a + q).1 ∧
        ((a + p).2 = (a + q).2 + 1 ∨ (a + q).2 = (a + p).2 + 1)) :=
        fun h => hV ((vert_translate_iff a p q).1 h)
      rcases hpq with ⟨hxx, hy | hy⟩ | ⟨hyy, hx | hx⟩
      · exact (hV ⟨hxx, Or.inl hy⟩).elim
      · exact (hV ⟨hxx, Or.inr hy⟩).elim
      · exact (hH ⟨hyy, Or.inl hx⟩).elim
      · exact (hH ⟨hyy, Or.inr hx⟩).elim

lemma dualHi_translate (a p q : GridV) (hpq : gridAdj p q) :
    dualHi (a + p) (a + q) = a + dualHi p q := by
  by_cases hH : p.2 = q.2 ∧ (p.1 = q.1 + 1 ∨ q.1 = p.1 + 1)
  · have hH' := (horiz_translate_iff a p q).2 hH
    rw [dualHi_horiz hH'.1 hH'.2, dualHi_horiz hH.1 hH.2]
    apply Prod.ext
    · change min (a.1 + p.1) (a.1 + q.1) = a.1 + min p.1 q.1
      exact min_add_add_left _ _ _
    · rfl
  · by_cases hV : p.1 = q.1 ∧ (p.2 = q.2 + 1 ∨ q.2 = p.2 + 1)
    · have hV' := (vert_translate_iff a p q).2 hV
      rw [dualHi_vert hV'.1 hV'.2, dualHi_vert hV.1 hV.2]
      apply Prod.ext
      · change min (a.1 + p.1) (a.1 + q.1) = a.1 + min p.1 q.1
        exact min_add_add_left _ _ _
      · change min (a.2 + p.2) (a.2 + q.2) = a.2 + min p.2 q.2
        exact min_add_add_left _ _ _
    · have hH' : ¬ ((a + p).2 = (a + q).2 ∧
        ((a + p).1 = (a + q).1 + 1 ∨ (a + q).1 = (a + p).1 + 1)) :=
        fun h => hH ((horiz_translate_iff a p q).1 h)
      have hV' : ¬ ((a + p).1 = (a + q).1 ∧
        ((a + p).2 = (a + q).2 + 1 ∨ (a + q).2 = (a + p).2 + 1)) :=
        fun h => hV ((vert_translate_iff a p q).1 h)
      rcases hpq with ⟨hxx, hy | hy⟩ | ⟨hyy, hx | hx⟩
      · exact (hV ⟨hxx, Or.inl hy⟩).elim
      · exact (hV ⟨hxx, Or.inr hy⟩).elim
      · exact (hH ⟨hyy, Or.inl hx⟩).elim
      · exact (hH ⟨hyy, Or.inr hx⟩).elim

lemma crossPair_translate (a p q : GridV) (hpq : gridAdj p q) :
    crossPair (a + p) (a + q) = (crossPair p q).map (fun z => a + z) := by
  rw [crossPair, crossPair, Sym2.map_mk,
    dualLo_translate a p q hpq, dualHi_translate a p q hpq]

lemma cross_edgeTranslation (a : GridV) (e : gridGraph.edgeSet) :
    gridCrossEquiv (edgeTranslation a e) = edgeTranslation a (gridCrossEquiv e) := by
  obtain ⟨p, q, hpq, rfl⟩ : ∃ (p q : GridV) (h : gridAdj p q),
      e = ⟨s(p, q), h⟩ :=
    ⟨edgeFst e, edgeSnd e, edgeFst_adj_edgeSnd e, edge_eq_mk e⟩
  have htrans : edgeTranslation a (⟨s(p, q), hpq⟩ : gridGraph.edgeSet) =
      ⟨s(a + p, a + q), (gridTranslationIso a).toHom.map_adj hpq⟩ := by
    apply Subtype.ext
    simp [edgeTranslation_val]
  change crossEdge (edgeTranslation a (⟨s(p, q), hpq⟩ : gridGraph.edgeSet)) =
    edgeTranslation a (crossEdge (⟨s(p, q), hpq⟩ : gridGraph.edgeSet))
  rw [htrans, crossEdge_apply_mk]
  apply Subtype.ext
  rw [edgeTranslation_val]
  change crossPair (a + p) (a + q) = (crossPair p q).map (fun z => a + z)
  exact crossPair_translate a p q hpq

end FK.PlaneTopology.TranslationDuality

namespace FK.PlaneTopology.HighParameterTranslation

open FK.InfiniteVolume FK.InfiniteVolume.EdgeRelabel FK.SourceUniqueness
open FK.PlaneTopology.GridFrontier FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleDualLimit
open FK.PlaneTopology.TranslationDuality
open FK.SourceUniqueness.AutomorphismTransport
open CurvatureVariance.Infra.Percolation
open FK.BernoulliShift.SquareGrid

/-- Every prime-subcritical selected crossed dual law is invariant under every
actual lattice translation. -/
theorem map_stageDualCrossLaw_translation {q r : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hs : ∀ x : GridV,
      ((NestedFinDLR.primeUnitInterval hq hr₁ : unitInterval) : ℝ) <
        criticalProb gridDual x) (a : GridV) :
    ProbabilityMeasure.map
      (stageDualCrossLaw hq hq1 hr₀ hr₁ hs) (config (edgeTranslation a)) =
      stageDualCrossLaw hq hq1 hr₀ hr₁ hs := by
  have hs0 : (FK.Exploration.FKCoupling.upperRateNN q r : ℝ) <
      criticalProb gridDual FK.SquareLatticeStar.origin := by
    rw [← coe_primeUnitInterval_eq_upperRateNN hq hq1 hr₀ hr₁]
    exact hs FK.SquareLatticeStar.origin
  obtain ⟨ν₀, hsource, -⟩ :=
    FK.ClassicalSubcritical.sourceFKMeasures_singleton_and_nonpercolating_q_lt_one
      (G := gridDual) (o := FK.SquareLatticeStar.origin)
      FK.SquareLatticeStar.grid_connected hq hr₀ hr₁ hq1 hs0
  let νd := stageDualCrossLaw hq hq1 hr₀ hr₁ hs
  have hcls : DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free
      hq hr₁.le = {νd} := stageDualCrossLaw_spec hq hq1 hr₀ hr₁ hs
  have hmem : νd ∈ DLRMeasures stageDualCrossFamily.exh
      stageDualCrossData.free hq hr₁.le := by
    rw [hcls]
    exact Set.mem_singleton νd
  have hext : FK.IsExtremalIn
      ((fun η : ProbabilityMeasure (Configuration gridDual.edgeSet) =>
        (η : Measure (Configuration gridDual.edgeSet))) ''
        DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le)
      (νd : Measure (Configuration gridDual.edgeSet)) := by
    constructor
    · exact ⟨νd, hmem, rfl⟩
    · rintro ξ ⟨ξ', hξ', rfl⟩ ρ hρ c d hc hd hsum hdecomp
      rw [hcls] at hξ'
      have heq : ξ' = νd := Set.mem_singleton_iff.mp hξ'
      exact congrArg (fun κ : ProbabilityMeasure (Configuration gridDual.edgeSet) =>
        (κ : Measure (Configuration gridDual.edgeSet))) heq
  let E : VertexExhaustion GridV := Classical.choice
    (VertexExhaustion.exists_vertexExhaustion (V := GridV))
  have hweak : IsSourceFKLimit (G := gridDual) hq hr₁.le E νd :=
    isSourceFKLimit_of_extremal_crossed E hq hr₀ hr₁ νd hmem hext
  have hsourceν : νd ∈ SourceFKMeasures (G := gridDual) hq hr₁.le :=
    mem_sourceFKMeasures_of_weak hq hr₁.le ⟨E, hweak⟩
  rw [hsource] at hsourceν
  have hνeq : νd = ν₀ := Set.mem_singleton_iff.mp hsourceν
  change ProbabilityMeasure.map νd (config (edgeTranslation a)) = νd
  rw [hνeq]
  exact map_eq_of_sourceFKMeasures_eq_singleton hq hr₀ hr₁ ν₀ hsource
    (gridTranslationIso a)

end FK.PlaneTopology.HighParameterTranslation

namespace FK.PlaneTopology.TranslationDuality

open FK.InfiniteVolume FK.InfiniteVolume.EdgeRelabel
open FK.PlaneTopology.GridFrontier FK.PlaneTopology.GridDualIncidence
open FK.BernoulliShift.SquareGrid

universe u v w

/-- Complementation commutes with every coordinate relabelling. -/
theorem cfgDual_comp_config {E : Type u} (e : E ≃ E) :
    (cfgDual E : FK.InfiniteVolume.Configuration E →
      FK.InfiniteVolume.Configuration E) ∘ config e = config e ∘ cfgDual E := by
  funext ω z
  simp [cfgDual_apply, config,
    MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

/-- Complement pushforward commutes with every coordinate permutation. -/
theorem map_cfgDual_config {E : Type u}
    (μ : ProbabilityMeasure (FK.InfiniteVolume.Configuration E)) (e : E ≃ E) :
    ProbabilityMeasure.map (ProbabilityMeasure.map μ (config e)) (cfgDual E) =
      ProbabilityMeasure.map (ProbabilityMeasure.map μ (cfgDual E)) (config e) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (cfgDual E) (Measure.map (config e)
      (μ : Measure (FK.InfiniteVolume.Configuration E))) =
    Measure.map (config e) (Measure.map (cfgDual E)
      (μ : Measure (FK.InfiniteVolume.Configuration E)))
  rw [Measure.map_map (cfgDual E).measurable (config e).measurable,
    Measure.map_map (config e).measurable (cfgDual E).measurable,
    cfgDual_comp_config]

/-- Iterated global-configuration relabellings compose by `Equiv.trans`. -/
theorem map_map_config {E : Type u} {F : Type v} {G : Type w}
    (μ : ProbabilityMeasure (FK.InfiniteVolume.Configuration E))
    (e : E ≃ F) (f : F ≃ G) :
    ProbabilityMeasure.map (ProbabilityMeasure.map μ (config e)) (config f) =
      ProbabilityMeasure.map μ (config (e.trans f)) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (config f) (Measure.map (config e)
      (μ : Measure (FK.InfiniteVolume.Configuration E))) =
    Measure.map (config (e.trans f))
      (μ : Measure (FK.InfiniteVolume.Configuration E))
  rw [Measure.map_map (config f).measurable (config e).measurable]
  congr 1
  funext ω z
  simp [config,
    MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

/-- The conjugation of an actual translation by the exact face-crossing
edge equivalence is the same translation. -/
theorem crossSymm_trans_translation_trans_cross (a : GridV) :
    (gridCrossEquiv.symm.trans (edgeTranslation a)).trans gridCrossEquiv =
      edgeTranslation a := by
  apply Equiv.ext
  intro e
  change gridCrossEquiv (edgeTranslation a (gridCrossEquiv.symm e)) =
    edgeTranslation a e
  rw [cross_edgeTranslation, Equiv.apply_symm_apply]

end FK.PlaneTopology.TranslationDuality

namespace FK.PlaneTopology.TranslationDuality

open FK.InfiniteVolume FK.InfiniteVolume.EdgeRelabel
open FK.PlaneTopology.GridFrontier FK.PlaneTopology.GridDualIncidence
open FK.BernoulliShift.SquareGrid

/-- `config` commutes with taking the inverse equivalence. -/
theorem config_symm_eq {E : Type*} {F : Type*} (e : E ≃ F) :
    (config e).symm = config e.symm := by
  ext ω z
  simp [config, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

/-- Right-associated form of translation conjugation by `gridCrossEquiv`. -/
theorem crossSymm_trans_translation_transCross (a : GridV) :
    gridCrossEquiv.symm.trans ((edgeTranslation a).trans gridCrossEquiv) =
      edgeTranslation a := by
  apply Equiv.ext
  intro e
  change gridCrossEquiv (edgeTranslation a (gridCrossEquiv.symm e)) =
    edgeTranslation a e
  rw [cross_edgeTranslation, Equiv.apply_symm_apply]

end FK.PlaneTopology.TranslationDuality

namespace FK.PlaneTopology.HighParameterTranslation

open FK.FinitePlane FK.InfiniteVolume FK.InfiniteVolume.EdgeRelabel
open FK.PlaneTopology.GridFrontier FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleDualLimit
open FK.PlaneTopology.TranslationDuality
open CurvatureVariance.Infra.Percolation
open FK.BernoulliShift.SquareGrid

/-- The selected high-parameter primal law is invariant under every actual
square-lattice translation. -/
theorem map_highPrimalStageLaw_translation {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) (a : GridV) :
    ProbabilityMeasure.map (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual)
      (config (edgeTranslation a)) = highPrimalStageLaw hq hq1 hp₀ hp₁ hdual := by
  have hs : ∀ x : GridV,
      ((NestedFinDLR.primeUnitInterval hq
        (dualParameter_lt_one hq hp₀ hp₁.le) : unitInterval) : ℝ) <
        criticalProb gridDual x := by
    intro x
    exact lt_criticalProb_of_first_moment (by
      rw [coe_primeUnitInterval_dualParameter hq hp₀ hp₁]
      exact hdual) x
  let νd := stageDualCrossLaw hq hq1 (dualParameter_pos hq hp₀ hp₁)
    (dualParameter_lt_one hq hp₀ hp₁.le) hs
  have hdualInv : ProbabilityMeasure.map νd (config (edgeTranslation a)) = νd :=
    map_stageDualCrossLaw_translation hq hq1 (dualParameter_pos hq hp₀ hp₁)
      (dualParameter_lt_one hq hp₀ hp₁.le) hs a
  let w : ProbabilityMeasure (Configuration gridGraph.edgeSet) :=
    ProbabilityMeasure.map νd (config gridCrossEquiv.symm)
  have hw : ProbabilityMeasure.map w (config (edgeTranslation a)) = w := by
    apply map_config_injective gridCrossEquiv
    calc
      ProbabilityMeasure.map (ProbabilityMeasure.map w (config (edgeTranslation a)))
          (config gridCrossEquiv) =
        ProbabilityMeasure.map w
          (config ((edgeTranslation a).trans gridCrossEquiv)) :=
        map_map_config w (edgeTranslation a) gridCrossEquiv
      _ = ProbabilityMeasure.map νd
          (config (gridCrossEquiv.symm.trans
            ((edgeTranslation a).trans gridCrossEquiv))) :=
        map_map_config νd gridCrossEquiv.symm
          ((edgeTranslation a).trans gridCrossEquiv)
      _ = ProbabilityMeasure.map νd (config (edgeTranslation a)) := by
        rw [crossSymm_trans_translation_transCross]
      _ = νd := hdualInv
      _ = ProbabilityMeasure.map w (config gridCrossEquiv) := by
        dsimp only [w]
        rw [← config_symm_eq]
        exact (map_config_map_config_symm gridCrossEquiv νd).symm
  unfold highPrimalStageLaw
  rw [config_symm_eq]
  change ProbabilityMeasure.map (ProbabilityMeasure.map w
      (cfgDual gridGraph.edgeSet)) (config (edgeTranslation a)) =
    ProbabilityMeasure.map w (cfgDual gridGraph.edgeSet)
  rw [← map_cfgDual_config, hw]

/-- Consequently every fixed translated wide-arbitrary-exterior free limit is
exactly the original high-primal law, not merely its displayed pushforward. -/
theorem translatedWideFreePrimalLimitMeasures_eq_high_singleton
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) (a : GridV) :
    TranslatedWideGeometry.TranslatedWideFreePrimalLimitMeasures hq hp₁.le a =
      {highPrimalStageLaw hq hq1 hp₀ hp₁ hdual} := by
  rw [TranslatedWideGeometry.translatedWideFreePrimalLimitMeasures_eq_singleton
    hq hq1 hp₀ hp₁ hdual a, map_highPrimalStageLaw_translation
    hq hq1 hp₀ hp₁ hdual a]

end FK.PlaneTopology.HighParameterTranslation

#check @FK.InfiniteVolume.FreeBoxTransport.finiteVolumeLaw_free_eq_of_endpointEquiv
#print axioms FK.InfiniteVolume.FreeBoxTransport.finiteVolumeLaw_free_eq_of_endpointEquiv
#check @FK.SourceUniqueness.AutomorphismTransport.map_finiteVolumeLaw_boxOf
#print axioms FK.SourceUniqueness.AutomorphismTransport.map_finiteVolumeLaw_boxOf
#check @FK.SourceUniqueness.AutomorphismTransport.map_eq_of_sourceFKMeasures_eq_singleton
#print axioms FK.SourceUniqueness.AutomorphismTransport.map_eq_of_sourceFKMeasures_eq_singleton
#check @FK.PlaneTopology.TranslationDuality.cross_edgeTranslation
#print axioms FK.PlaneTopology.TranslationDuality.cross_edgeTranslation
#check @FK.PlaneTopology.HighParameterTranslation.map_stageDualCrossLaw_translation
#print axioms FK.PlaneTopology.HighParameterTranslation.map_stageDualCrossLaw_translation
#check @FK.PlaneTopology.HighParameterTranslation.map_highPrimalStageLaw_translation
#print axioms FK.PlaneTopology.HighParameterTranslation.map_highPrimalStageLaw_translation
#check @FK.PlaneTopology.HighParameterTranslation.translatedWideFreePrimalLimitMeasures_eq_high_singleton
#print axioms FK.PlaneTopology.HighParameterTranslation.translatedWideFreePrimalLimitMeasures_eq_high_singleton
