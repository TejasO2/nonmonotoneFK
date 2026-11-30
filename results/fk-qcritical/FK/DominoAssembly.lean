import FK.PolygonalWindow

/-!
# Two square windows assembled along their common arc

A continuous embedding of the planar domino graph. The seven arcs include
both sides of the two-square assembly and their common vertical arc. Its
actual complementary connected components are the two open squares and the
exterior. This is a finite shared-arc construction, not an infinite atlas.
-/

namespace FK.PlaneTopology.Continuous.Polygonal.Domino

noncomputable section

open Set Metric Function
open scoped Classical Convex unitInterval BigOperators
open FK.Finite FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid.Cellular.Rotation
open FK.PlaneTopology.Continuous
open FK.PlaneTopology.Continuous.OneSegment

/-- Bottom row `(0,0),(1,0),(2,0)`, then top row `(0,1),(1,1),(2,1)`. -/
def point : Fin 6 → Plane :=
  ![(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)]

/-- Bottom left/right, right side, top right/left, left side, shared arc. -/
def vertexSource (e : Fin 7) : Fin 6 := ![0, 1, 2, 5, 4, 3, 1] e
def vertexTarget (e : Fin 7) : Fin 6 := ![1, 2, 5, 4, 3, 0, 4] e

def graph : LabelledMultigraph where
  Vertex := Fin 6
  Edge := Fin 7
  source := vertexSource
  target := vertexTarget

@[simp] lemma graph_source (e : Fin 7) : graph.source e = vertexSource e := rfl
@[simp] lemma graph_target (e : Fin 7) : graph.target e = vertexTarget e := rfl

lemma point_injective : Function.Injective point := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [point, Prod.ext_iff]

lemma point_ne {i j : Fin 6} (hij : i ≠ j) : point i ≠ point j :=
  point_injective.ne hij

lemma endpoint_ne (e : Fin 7) :
    point (graph.source e) ≠ point (graph.target e) := by
  apply point_ne
  fin_cases e <;> simp [graph, vertexSource, vertexTarget]

def sideSet (e : Fin 7) : Set Plane :=
  [point (graph.source e) -[ℝ] point (graph.target e)]

/-- Coordinate descriptions in the same order as the seven arcs. -/
def sideData : Fin 7 → Set Plane := ![
  {z : Plane | z.2 = 0 ∧ z.1 ∈ Set.Icc (0 : ℝ) 1},
  {z : Plane | z.2 = 0 ∧ z.1 ∈ Set.Icc (1 : ℝ) 2},
  {z : Plane | z.1 = 2 ∧ z.2 ∈ Set.Icc (0 : ℝ) 1},
  {z : Plane | z.2 = 1 ∧ z.1 ∈ Set.Icc (1 : ℝ) 2},
  {z : Plane | z.2 = 1 ∧ z.1 ∈ Set.Icc (0 : ℝ) 1},
  {z : Plane | z.1 = 0 ∧ z.2 ∈ Set.Icc (0 : ℝ) 1},
  {z : Plane | z.1 = 1 ∧ z.2 ∈ Set.Icc (0 : ℝ) 1}]

lemma sideSet_eq_data (e : Fin 7) : sideSet e = sideData e := by
  fin_cases e
  · ext z
    change z ∈ [((0 : ℝ), (0 : ℝ)) -[ℝ] ((1 : ℝ), (0 : ℝ))] ↔ _
    rw [segment_eq_image_lineMap]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [sideData, Matrix.cons_val_zero, mem_setOf_eq]
      constructor <;> simp [AffineMap.lineMap_apply] at ht ⊢ <;> exact ht
    · rintro ⟨hy, hx⟩
      refine ⟨z.1, hx, ?_⟩
      apply Prod.ext <;> simp [AffineMap.lineMap_apply, hy]
  · ext z
    change z ∈ [((1 : ℝ), (0 : ℝ)) -[ℝ] ((2 : ℝ), (0 : ℝ))] ↔ _
    rw [segment_eq_image_lineMap]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [sideData, Matrix.cons_val_one, Matrix.vecHead, mem_setOf_eq]
      constructor
      · simp [AffineMap.lineMap_apply]
      · norm_num [AffineMap.lineMap_apply]
        constructor <;> nlinarith [ht.1, ht.2]
    · rintro ⟨hy, hx⟩
      refine ⟨z.1 - 1, ⟨by simpa using sub_nonneg.mpr hx.1,
        by linarith [hx.2]⟩, ?_⟩
      apply Prod.ext <;> simp [AffineMap.lineMap_apply, hy] <;> ring
  · ext z
    change z ∈ [((2 : ℝ), (0 : ℝ)) -[ℝ] ((2 : ℝ), (1 : ℝ))] ↔ _
    rw [segment_eq_image_lineMap]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [sideData, mem_setOf_eq]
      constructor
      · simp [AffineMap.lineMap_apply]
      · simpa [AffineMap.lineMap_apply] using ht
    · rintro ⟨hx, hy⟩
      refine ⟨z.2, hy, ?_⟩
      apply Prod.ext <;> simp [AffineMap.lineMap_apply, hx]
  · ext z
    change z ∈ [((2 : ℝ), (1 : ℝ)) -[ℝ] ((1 : ℝ), (1 : ℝ))] ↔ _
    rw [← segment_symm ℝ ((1 : ℝ), (1 : ℝ)) ((2 : ℝ), (1 : ℝ)),
      segment_eq_image_lineMap]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [sideData, mem_setOf_eq]
      constructor
      · simp [AffineMap.lineMap_apply]
      · norm_num [AffineMap.lineMap_apply]
        constructor <;> nlinarith [ht.1, ht.2]
    · rintro ⟨hy, hx⟩
      refine ⟨z.1 - 1, ⟨by simpa using sub_nonneg.mpr hx.1,
        by linarith [hx.2]⟩, ?_⟩
      apply Prod.ext <;> simp [AffineMap.lineMap_apply, hy] <;> ring
  · ext z
    change z ∈ [((1 : ℝ), (1 : ℝ)) -[ℝ] ((0 : ℝ), (1 : ℝ))] ↔ _
    rw [← segment_symm ℝ ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (1 : ℝ)),
      segment_eq_image_lineMap]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [sideData, mem_setOf_eq]
      constructor <;> simp [AffineMap.lineMap_apply] at ht ⊢ <;> exact ht
    · rintro ⟨hy, hx⟩
      refine ⟨z.1, hx, ?_⟩
      apply Prod.ext <;> simp [AffineMap.lineMap_apply, hy]
  · ext z
    change z ∈ [((0 : ℝ), (1 : ℝ)) -[ℝ] ((0 : ℝ), (0 : ℝ))] ↔ _
    rw [← segment_symm ℝ ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)),
      segment_eq_image_lineMap]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [sideData, mem_setOf_eq]
      constructor
      · simp [AffineMap.lineMap_apply]
      · simpa [AffineMap.lineMap_apply] using ht
    · rintro ⟨hx, hy⟩
      refine ⟨z.2, hy, ?_⟩
      apply Prod.ext <;> simp [AffineMap.lineMap_apply, hx]
  · ext z
    change z ∈ [((1 : ℝ), (0 : ℝ)) -[ℝ] ((1 : ℝ), (1 : ℝ))] ↔ _
    rw [segment_eq_image_lineMap]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [sideData, mem_setOf_eq]
      constructor
      · simp [AffineMap.lineMap_apply]
      · simpa [AffineMap.lineMap_apply] using ht
    · rintro ⟨hx, hy⟩
      refine ⟨z.2, hy, ?_⟩
      apply Prod.ext <;> simp [AffineMap.lineMap_apply, hx]

def arc (e : Fin 7) : JordanArc Plane := straightArc (endpoint_ne e)

@[simp] lemma arc_zero (e : Fin 7) : arc e 0 = point (graph.source e) :=
  straightArc_zero _

@[simp] lemma arc_one (e : Fin 7) : arc e 1 = point (graph.target e) :=
  straightArc_one _

lemma range_arc (e : Fin 7) : Set.range (arc e) = sideSet e :=
  range_straightArc _

lemma arc_mem_sideSet (e : Fin 7) (t : I) : arc e t ∈ sideSet e := by
  rw [← range_arc]
  exact ⟨t, rfl⟩

lemma vertex_mem_sideSet_iff {v : Fin 6} {e : Fin 7} :
    point v ∈ sideSet e ↔ v = graph.source e ∨ v = graph.target e := by
  rw [sideSet_eq_data]
  fin_cases e <;> fin_cases v <;>
    norm_num [sideData, point, vertexSource, vertexTarget, Prod.ext_iff]

lemma arc_eq_vertex_endpoints {e : Fin 7} {v : Fin 6} {t : I}
    (h : arc e t = point v) :
    (t = 0 ∧ graph.source e = v) ∨ (t = 1 ∧ graph.target e = v) := by
  have hv : point v ∈ sideSet e := h ▸ arc_mem_sideSet e t
  rcases vertex_mem_sideSet_iff.1 hv with rfl | rfl
  · left
    exact ⟨(arc e).injective (h.trans (arc_zero e).symm), rfl⟩
  · right
    exact ⟨(arc e).injective (h.trans (arc_one e).symm), rfl⟩

lemma exists_common_vertex_of_sideData_intersection {e f : Fin 7} (hef : e ≠ f)
    {z : Plane} (he : z ∈ sideData e) (hf : z ∈ sideData f) :
    ∃ v : Fin 6, z = point v := by
  fin_cases e <;> fin_cases f <;> simp [sideData] at he hf
  all_goals try exact (hef rfl).elim
  all_goals try (exfalso; linarith)
  · -- arcs 0 and 1 meet at vertex 1
    refine ⟨1, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith
  · -- arcs 0 and 5 meet at vertex 0
    refine ⟨0, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith
  · -- arcs 0 and 6 meet at vertex 1
    refine ⟨1, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith
  · -- arcs 1 and 0 meet at vertex 1
    refine ⟨1, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith
  · -- arcs 1 and 2 meet at vertex 2
    refine ⟨2, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith
  · -- arcs 1 and 6 meet at vertex 1
    refine ⟨1, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith
  · -- arcs 2 and 1 meet at vertex 2
    refine ⟨2, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith
  · -- arcs 2 and 3 meet at vertex 5
    refine ⟨5, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith
  · -- arcs 3 and 2 meet at vertex 5
    refine ⟨5, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith
  · -- arcs 3 and 4 meet at vertex 4
    refine ⟨4, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith
  · -- arcs 3 and 6 meet at vertex 4
    refine ⟨4, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith
  · -- arcs 4 and 3 meet at vertex 4
    refine ⟨4, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith
  · -- arcs 4 and 5 meet at vertex 3
    refine ⟨3, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith
  · -- arcs 4 and 6 meet at vertex 4
    refine ⟨4, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith
  · -- arcs 5 and 0 meet at vertex 0
    refine ⟨0, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith
  · -- arcs 5 and 4 meet at vertex 3
    refine ⟨3, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith
  · -- arcs 6 and 0 meet at vertex 1
    refine ⟨1, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith
  · -- arcs 6 and 1 meet at vertex 1
    refine ⟨1, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith
  · -- arcs 6 and 3 meet at vertex 4
    refine ⟨4, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith
  · -- arcs 6 and 4 meet at vertex 4
    refine ⟨4, ?_⟩
    apply Prod.ext <;> norm_num [point] <;> linarith

/-- The assembled graph is genuinely noncrossing, including at the two
vertices of degree three on the shared arc. -/
def embedding : FiniteArcEmbedding graph where
  point := point
  arc := arc
  point_injective := point_injective
  source := arc_zero
  target := arc_one
  vertex_intersection := by
    intro v e t h
    exact arc_eq_vertex_endpoints h.symm
  intersection := by
    intro e f hef s t h
    change Fin 7 at e f
    have he : arc e s ∈ sideSet e := arc_mem_sideSet e s
    have hf : arc e s ∈ sideSet f := by
      rw [h]
      exact arc_mem_sideSet f t
    rw [sideSet_eq_data] at he hf
    obtain ⟨v, hv⟩ := exists_common_vertex_of_sideData_intersection hef he hf
    exact ⟨v, hv, arc_eq_vertex_endpoints hv,
      arc_eq_vertex_endpoints (h.symm.trans hv)⟩

def boundary : Set Plane := ⋃ e, Set.range (arc e)

lemma vertex_subset_boundary : Set.range point ⊆ boundary := by
  rintro z ⟨v, rfl⟩
  fin_cases v
  · exact Set.mem_iUnion.mpr ⟨0, 0, arc_zero 0⟩
  · exact Set.mem_iUnion.mpr ⟨0, 1, arc_one 0⟩
  · exact Set.mem_iUnion.mpr ⟨1, 1, arc_one 1⟩
  · exact Set.mem_iUnion.mpr ⟨4, 1, arc_one 4⟩
  · exact Set.mem_iUnion.mpr ⟨6, 1, arc_one 6⟩
  · exact Set.mem_iUnion.mpr ⟨2, 1, arc_one 2⟩

theorem carrier_embedding : embedding.carrier = boundary := by
  change Set.range point ∪ (⋃ e, Set.range (arc e)) = boundary
  exact Set.union_eq_right.mpr vertex_subset_boundary

/-- The closed outer rectangle and the two open square chambers. -/
def solid : Set Plane := Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1
def left : Set Plane := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
def right : Set Plane := Set.Ioo (1 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) 1
def outside : Set Plane := (closure solid)ᶜ

lemma convex_solid : Convex ℝ solid := (convex_Icc 0 2).prod (convex_Icc 0 1)
lemma isCompact_solid : IsCompact solid := isCompact_Icc.prod isCompact_Icc
lemma isClosed_solid : IsClosed solid := isCompact_solid.isClosed
lemma closure_solid : closure solid = solid := isClosed_solid.closure_eq

lemma mem_outside_iff {z : Plane} : z ∈ outside ↔ z ∉ solid := by
  rw [outside, closure_solid]
  rfl

lemma sideData_subset_solid {e : Fin 7} {z : Plane} (hz : z ∈ sideData e) :
    z ∈ solid := by
  fin_cases e <;> simp [sideData] at hz
  all_goals change ((0 ≤ z.1 ∧ z.1 ≤ 2) ∧ (0 ≤ z.2 ∧ z.2 ≤ 1))
  all_goals rcases hz with ⟨h, h₁, h₂⟩
  all_goals exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma compl_boundary : boundaryᶜ = (left ∪ right) ∪ outside := by
  have hside : ∀ e, sideSet e = sideData e := sideSet_eq_data
  have hboundary : boundary = ⋃ e, sideSet e := by
    ext z
    simp only [boundary, mem_iUnion]
    exact exists_congr fun e => by rw [range_arc]
  rw [hboundary]
  simp only [compl_iUnion]
  ext z
  simp only [mem_iInter, mem_union]
  constructor
  · intro hz
    have hz' : ∀ e, z ∉ sideData e := by
      intro e hze
      exact (hz e) ((hside e).symm ▸ hze)
    by_cases hs : z ∈ solid
    · have hx := hs.1
      have hy := hs.2
      have hx0 : z.1 ≠ 0 := by
        intro h
        apply hz' 5
        change z.1 = 0 ∧ z.2 ∈ Set.Icc (0 : ℝ) 1
        exact ⟨h, hy⟩
      have hx2 : z.1 ≠ 2 := by
        intro h
        apply hz' 2
        change z.1 = 2 ∧ z.2 ∈ Set.Icc (0 : ℝ) 1
        exact ⟨h, hy⟩
      have hy0 : z.2 ≠ 0 := by
        intro h
        by_cases hx1 : z.1 ≤ 1
        · apply hz' 0
          change z.2 = 0 ∧ z.1 ∈ Set.Icc (0 : ℝ) 1
          exact ⟨h, hx.1, hx1⟩
        · apply hz' 1
          change z.2 = 0 ∧ z.1 ∈ Set.Icc (1 : ℝ) 2
          exact ⟨h, le_of_not_ge hx1, hx.2⟩
      have hy1 : z.2 ≠ 1 := by
        intro h
        by_cases hx1 : z.1 ≤ 1
        · apply hz' 4
          change z.2 = 1 ∧ z.1 ∈ Set.Icc (0 : ℝ) 1
          exact ⟨h, hx.1, hx1⟩
        · apply hz' 3
          change z.2 = 1 ∧ z.1 ∈ Set.Icc (1 : ℝ) 2
          exact ⟨h, le_of_not_ge hx1, hx.2⟩
      have hx1 : z.1 ≠ 1 := by
        intro h
        apply hz' 6
        change z.1 = 1 ∧ z.2 ∈ Set.Icc (0 : ℝ) 1
        exact ⟨h, hy⟩
      have hx0' : 0 < z.1 := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hx2' : z.1 < 2 := lt_of_le_of_ne hx.2 hx2
      have hy0' : 0 < z.2 := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      have hy1' : z.2 < 1 := lt_of_le_of_ne hy.2 hy1
      by_cases hl : z.1 < 1
      · exact Or.inl (Or.inl ⟨⟨hx0', hl⟩, ⟨hy0', hy1'⟩⟩)
      · exact Or.inl (Or.inr ⟨⟨lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm hx1), hx2'⟩,
          ⟨hy0', hy1'⟩⟩)
    · exact Or.inr (mem_outside_iff.mpr hs)
  · intro hz e
    rw [hside e]
    intro he
    have hs := sideData_subset_solid he
    rcases hz with (hl | hr) | ho
    · fin_cases e <;> simp [sideData] at he <;> simp [left] at hl <;> linarith
    · fin_cases e <;> simp [sideData] at he <;> simp [right] at hr <;> linarith
    · exact (mem_outside_iff.mp ho) hs

/-- Labels `0`, `1`, `2` denote the left square, right square and exterior. -/
def region : Fin 3 → Set Plane := ![left, right, outside]
def regionSet (i : Fin 3) : Set embedding.FacePoints := Subtype.val ⁻¹' region i

lemma region_mem_compl {i : Fin 3} {z : Plane} (hz : z ∈ region i) :
    z ∈ boundaryᶜ := by
  rw [compl_boundary]
  fin_cases i
  · exact Or.inl (Or.inl hz)
  · exact Or.inl (Or.inr hz)
  · exact Or.inr hz

lemma image_region (i : Fin 3) : Subtype.val '' regionSet i = region i := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    have hzc : z ∈ embedding.carrierᶜ := by
      rw [carrier_embedding]
      exact region_mem_compl hz
    exact ⟨⟨z, hzc⟩, hz, rfl⟩

lemma isPathConnected_region (i : Fin 3) : IsPathConnected (region i) := by
  fin_cases i
  · apply ((convex_Ioo 0 1).prod (convex_Ioo 0 1)).isPathConnected
    exact ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), by norm_num [region, left]⟩
  · apply ((convex_Ioo 1 2).prod (convex_Ioo 0 1)).isPathConnected
    exact ⟨((3 / 2 : ℝ), (1 / 2 : ℝ)), by norm_num [region, right]⟩
  · exact Triangle.isPathConnected_compl_closure_of_bounded convex_solid
      (show ((1 : ℝ), (1 / 2 : ℝ)) ∈ solid by norm_num [solid])
      isCompact_solid.isBounded Triangle.rank_plane

lemma isPathConnected_regionSet (i : Fin 3) : IsPathConnected (regionSet i) := by
  rw [Topology.IsInducing.subtypeVal.isPathConnected_iff, image_region]
  exact isPathConnected_region i

lemma isOpen_region (i : Fin 3) : IsOpen (region i) := by
  fin_cases i
  · exact isOpen_Ioo.prod isOpen_Ioo
  · exact isOpen_Ioo.prod isOpen_Ioo
  · exact isClosed_closure.isOpen_compl

lemma isOpen_regionSet (i : Fin 3) : IsOpen (regionSet i) :=
  (isOpen_region i).preimage continuous_subtype_val

lemma pairwise_disjoint_regionSet : Pairwise (Disjoint on regionSet) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try exact (hij rfl).elim
  · change Disjoint (Subtype.val ⁻¹' left) (Subtype.val ⁻¹' right)
    rw [Set.disjoint_left]
    intro x hl hr
    linarith [hl.1.2, hr.1.1]
  · change Disjoint (Subtype.val ⁻¹' left) (Subtype.val ⁻¹' outside)
    rw [Set.disjoint_left]
    intro x hl ho
    apply (mem_outside_iff.mp ho)
    exact ⟨⟨hl.1.1.le, hl.1.2.le.trans (by norm_num)⟩, hl.2.1.le, hl.2.2.le⟩
  · change Disjoint (Subtype.val ⁻¹' right) (Subtype.val ⁻¹' left)
    rw [Set.disjoint_left]
    intro x hr hl
    linarith [hl.1.2, hr.1.1]
  · change Disjoint (Subtype.val ⁻¹' right) (Subtype.val ⁻¹' outside)
    rw [Set.disjoint_left]
    intro x hr ho
    apply (mem_outside_iff.mp ho)
    exact ⟨⟨by linarith [hr.1.1], hr.1.2.le⟩, hr.2.1.le, hr.2.2.le⟩
  · change Disjoint (Subtype.val ⁻¹' outside) (Subtype.val ⁻¹' left)
    rw [Set.disjoint_left]
    intro x ho hl
    apply (mem_outside_iff.mp ho)
    exact ⟨⟨hl.1.1.le, hl.1.2.le.trans (by norm_num)⟩, hl.2.1.le, hl.2.2.le⟩
  · change Disjoint (Subtype.val ⁻¹' outside) (Subtype.val ⁻¹' right)
    rw [Set.disjoint_left]
    intro x ho hr
    apply (mem_outside_iff.mp ho)
    exact ⟨⟨by linarith [hr.1.1], hr.1.2.le⟩, hr.2.1.le, hr.2.2.le⟩

lemma iUnion_regionSet : (⋃ i, regionSet i) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  have hx : x.1 ∈ boundaryᶜ := by
    rw [← carrier_embedding]
    exact x.2
  rw [compl_boundary] at hx
  rcases hx with (hl | hr) | ho
  · exact ⟨0, hl⟩
  · exact ⟨1, hr⟩
  · exact ⟨2, ho⟩

lemma isClopen_regionSet (i : Fin 3) : IsClopen (regionSet i) := by
  have hcomp : (regionSet i)ᶜ = ⋃ j : {j : Fin 3 // j ≠ i}, regionSet j.1 := by
    ext x
    constructor
    · intro hxi
      have hx : x ∈ ⋃ j, regionSet j := iUnion_regionSet.symm ▸ Set.mem_univ x
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
      have hji : j ≠ i := by
        intro h
        subst j
        exact hxi hxj
      exact Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hxj⟩
    · intro hx hxi
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
      exact Set.disjoint_left.mp (pairwise_disjoint_regionSet j.2) hxj hxi
  refine ⟨?_, isOpen_regionSet i⟩
  rw [← isOpen_compl_iff, hcomp]
  exact isOpen_iUnion fun j => isOpen_regionSet j.1

/-- The two square windows and their exterior are exactly the three actual
faces of the assembled continuous embedding. -/
noncomputable def faceEquivFin : embedding.Face ≃ Fin 3 :=
  ConnectedComponents.equivOfIsClopenOfIsConnected isClopen_regionSet
    pairwise_disjoint_regionSet iUnion_regionSet
    (fun i => (isPathConnected_regionSet i).isConnected)


/-! ## Compatible spherical rotation -/

def dt (e : Fin 7) (b : Bool) : Dart graph := (e, b)

/-- Counterclockwise local rotation. At vertices `1` and `4` this is a
three-cycle, exactly where the two square windows share an arc endpoint. -/
def dartMap : Dart graph → Dart graph := fun d =>
  cond d.2
    ((![dt 6 false, dt 2 false, dt 3 false, dt 6 true,
      dt 5 false, dt 0 false, dt 4 false] : Fin 7 → Dart graph) d.1)
    ((![dt 5 true, dt 0 true, dt 1 true, dt 2 true,
      dt 3 true, dt 4 true, dt 1 false] : Fin 7 → Dart graph) d.1)

def dartInv : Dart graph → Dart graph := fun d =>
  cond d.2
    ((![dt 1 false, dt 2 false, dt 3 false, dt 4 false,
      dt 5 false, dt 0 false, dt 3 true] : Fin 7 → Dart graph) d.1)
    ((![dt 5 true, dt 6 false, dt 1 true, dt 2 true,
      dt 6 true, dt 4 true, dt 0 true] : Fin 7 → Dart graph) d.1)

lemma dartInv_dartMap (d : Dart graph) : dartInv (dartMap d) = d := by
  rcases d with ⟨e, b⟩
  change Fin 7 at e
  fin_cases e <;> cases b <;> rfl

lemma dartMap_dartInv (d : Dart graph) : dartMap (dartInv d) = d := by
  rcases d with ⟨e, b⟩
  change Fin 7 at e
  fin_cases e <;> cases b <;> rfl

def dartRotation : Equiv.Perm (Dart graph) where
  toFun := dartMap
  invFun := dartInv
  left_inv := dartInv_dartMap
  right_inv := dartMap_dartInv

@[simp] lemma dartRotation_dartMap (d : Dart graph) : dartRotation d = dartMap d := rfl

@[simp] lemma dartRotation_apply (e : Fin 7) (b : Bool) :
    vertex graph (dartRotation (dt e b)) = vertex graph (dt e b) := by
  change vertex graph (dartMap (dt e b)) = vertex graph (dt e b)
  fin_cases e <;> cases b <;> rfl

/-- One nominated dart at every vertex. -/
def localBase : Fin 6 → Dart graph :=
  ![dt 0 false, dt 0 true, dt 1 true, dt 4 true, dt 3 true, dt 2 true]

lemma sameCycle_localBase (d : Dart graph) :
    dartRotation.SameCycle d (localBase (vertex graph d)) := by
  rcases d with ⟨e, b⟩
  change Fin 7 at e
  fin_cases e <;> cases b
  · exact Equiv.Perm.SameCycle.rfl
  · exact Equiv.Perm.SameCycle.rfl
  · exact ⟨1, by change dartMap (dt 1 false) = dt 0 true; rfl⟩
  · exact Equiv.Perm.SameCycle.rfl
  · exact ⟨1, by change dartMap (dt 2 false) = dt 1 true; rfl⟩
  · exact Equiv.Perm.SameCycle.rfl
  · exact ⟨1, by change dartMap (dt 3 false) = dt 2 true; rfl⟩
  · exact Equiv.Perm.SameCycle.rfl
  · exact ⟨1, by change dartMap (dt 4 false) = dt 3 true; rfl⟩
  · exact Equiv.Perm.SameCycle.rfl
  · exact ⟨1, by change dartMap (dt 5 false) = dt 4 true; rfl⟩
  · exact ⟨1, by change dartMap (dt 5 true) = dt 0 false; rfl⟩
  · apply (show dartRotation.SameCycle (dt 6 false) (dt 1 false) from
      ⟨1, by change dartMap (dt 6 false) = dt 1 false; rfl⟩).trans
    exact ⟨1, by change dartMap (dt 1 false) = dt 0 true; rfl⟩
  · apply (show dartRotation.SameCycle (dt 6 true) (dt 4 false) from
      ⟨1, by change dartMap (dt 6 true) = dt 4 false; rfl⟩).trans
    exact ⟨1, by change dartMap (dt 4 false) = dt 3 true; rfl⟩

/-- The exact fourteen-dart rotation system. -/
def rotationSystem : RotationSystem graph where
  rotation := dartRotation
  vertex_rotation := by
    rintro ⟨e, b⟩
    exact dartRotation_apply e b
  sameCycle_rotation := by
    intro d d' hd
    apply (sameCycle_localBase d).trans
    rw [hd]
    exact (sameCycle_localBase d').symm

/-- Face traversal, evaluated on every dart. -/
@[simp] lemma facePerm_dt (e : Fin 7) (b : Bool) :
    rotationSystem.facePerm (dt e b) = cond b
      ((![dt 5 true, dt 0 true, dt 1 true, dt 2 true,
        dt 3 true, dt 4 true, dt 1 false] : Fin 7 → Dart graph) e)
      ((![dt 6 false, dt 2 false, dt 3 false, dt 6 true,
        dt 5 false, dt 0 false, dt 4 false] : Fin 7 → Dart graph) e) := by
  fin_cases e <;> cases b <;>
    simp [RotationSystem.facePerm, rotationSystem, dartRotation, dartMap, dt, reverse]

/-- `0` is the left square, `1` the right square, and `2` the exterior. -/
def faceLabel : Dart graph → Fin 3 := fun d =>
  cond d.2
    ((![2, 2, 2, 2, 2, 2, 1] : Fin 7 → Fin 3) d.1)
    ((![0, 1, 1, 1, 0, 0, 0] : Fin 7 → Fin 3) d.1)

def baseDart : Fin 3 → Dart graph := ![dt 0 false, dt 1 false, dt 0 true]

@[simp] lemma facePerm_faceLabel (d : Dart graph) :
    faceLabel (rotationSystem.facePerm d) = faceLabel d := by
  rcases d with ⟨e, b⟩
  change Fin 7 at e
  change faceLabel (rotationSystem.facePerm (dt e b)) = faceLabel (dt e b)
  rw [facePerm_dt]
  fin_cases e <;> cases b <;> rfl

lemma facePerm_pow_faceLabel (d : Dart graph) (n : ℕ) :
    faceLabel ((rotationSystem.facePerm ^ n) d) = faceLabel d := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, facePerm_faceLabel]
      exact ih


/-- Iterating face traversal on the left (rather than using group powers)
keeps all orbit witnesses computable. -/
def facePath : ℕ → Dart graph → Dart graph
  | 0, d => d
  | n + 1, d => rotationSystem.facePerm (facePath n d)

lemma sameCycle_facePerm_succ (d : Dart graph) :
    rotationSystem.facePerm.SameCycle d (rotationSystem.facePerm d) :=
  ⟨1, by change rotationSystem.facePerm d = rotationSystem.facePerm d; rfl⟩

lemma sameCycle_facePath (d : Dart graph) (n : ℕ) :
    rotationSystem.facePerm.SameCycle d (facePath n d) := by
  induction n with
  | zero => exact Equiv.Perm.SameCycle.rfl
  | succ n ih =>
      exact ih.trans (sameCycle_facePerm_succ (facePath n d))

lemma faceLabel_eq_of_sameCycle {d d' : Dart graph}
    (h : rotationSystem.facePerm.SameCycle d d') : faceLabel d = faceLabel d' := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← facePerm_pow_faceLabel d n, hn]

/-- Each dart reaches the nominated base dart carrying its face label. -/
lemma faceOf_base (e : Fin 7) (b : Bool) :
    rotationSystem.faceOf (dt e b) =
      rotationSystem.faceOf (baseDart (faceLabel (dt e b))) := by
  apply (rotationSystem.faceOf_eq_iff).2
  fin_cases e <;> cases b
  · exact Equiv.Perm.SameCycle.rfl
  · exact Equiv.Perm.SameCycle.rfl
  · exact Equiv.Perm.SameCycle.rfl
  · change rotationSystem.facePerm.SameCycle (dt 1 true) (dt 0 true)
    exact sameCycle_facePath (dt 1 true) 1
  · change rotationSystem.facePerm.SameCycle (dt 2 false) (dt 1 false)
    exact sameCycle_facePath (dt 2 false) 3
  · change rotationSystem.facePerm.SameCycle (dt 2 true) (dt 0 true)
    exact sameCycle_facePath (dt 2 true) 2
  · change rotationSystem.facePerm.SameCycle (dt 3 false) (dt 1 false)
    exact sameCycle_facePath (dt 3 false) 2
  · change rotationSystem.facePerm.SameCycle (dt 3 true) (dt 0 true)
    exact sameCycle_facePath (dt 3 true) 3
  · change rotationSystem.facePerm.SameCycle (dt 4 false) (dt 0 false)
    exact sameCycle_facePath (dt 4 false) 2
  · change rotationSystem.facePerm.SameCycle (dt 4 true) (dt 0 true)
    exact sameCycle_facePath (dt 4 true) 4
  · change rotationSystem.facePerm.SameCycle (dt 5 false) (dt 0 false)
    exact sameCycle_facePath (dt 5 false) 1
  · change rotationSystem.facePerm.SameCycle (dt 5 true) (dt 0 true)
    exact sameCycle_facePath (dt 5 true) 5
  · change rotationSystem.facePerm.SameCycle (dt 6 false) (dt 0 false)
    exact sameCycle_facePath (dt 6 false) 3
  · change rotationSystem.facePerm.SameCycle (dt 6 true) (dt 1 false)
    exact sameCycle_facePath (dt 6 true) 1

/-- The three combinatorial face cycles, not just their cardinality. -/
noncomputable def combFaceEquivFin : rotationSystem.Face ≃ Fin 3 where
  toFun f := Quotient.liftOn f faceLabel (fun _ _ h => faceLabel_eq_of_sameCycle h)
  invFun i := rotationSystem.faceOf (baseDart i)
  left_inv f := by
    refine Quotient.inductionOn f ?_
    rintro ⟨e, b⟩
    change Fin 7 at e
    exact (faceOf_base e b).symm
  right_inv i := by fin_cases i <;> rfl

noncomputable instance fintypeFace : Fintype rotationSystem.Face :=
  rotationSystem.dualPair.fintypeFace

theorem card_face : Fintype.card rotationSystem.Face = 3 := by
  rw [Fintype.card_congr combFaceEquivFin]
  decide

/-- The common arc has the two square interiors on its two sides; its two
oriented darts do not represent the same face. -/
theorem sharedArc_separates_faces :
    rotationSystem.faceOf (dt 6 false) ≠ rotationSystem.faceOf (dt 6 true) := by
  intro h
  have hl := faceLabel_eq_of_sameCycle ((rotationSystem.faceOf_eq_iff).1 h)
  norm_num [faceLabel, dt] at hl

lemma adj_source_target (e : Fin 7) :
    (graph.connectionGraph graph.freeBoundary graph.allOpen).Adj
      (graph.source e) (graph.target e) := by
  refine ⟨?_, Or.inr ⟨e, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
  intro hst
  exact endpoint_ne e (congrArg point hst)

lemma reach_source_target (e : Fin 7) :
    (graph.connectionGraph graph.freeBoundary graph.allOpen).Reachable
      (graph.source e) (graph.target e) :=
  (adj_source_target e).reachable

/-- Every vertex reaches the lower-left vertex. -/
lemma reach_zero (v : Fin 6) :
    (graph.connectionGraph graph.freeBoundary graph.allOpen).Reachable v (0 : Fin 6) := by
  have r10 : (graph.connectionGraph graph.freeBoundary graph.allOpen).Reachable (1 : Fin 6) (0 : Fin 6) := by
    simpa [graph, vertexSource, vertexTarget] using (reach_source_target 0).symm
  have r21 : (graph.connectionGraph graph.freeBoundary graph.allOpen).Reachable (2 : Fin 6) (1 : Fin 6) := by
    simpa [graph, vertexSource, vertexTarget] using (reach_source_target 1).symm
  have r30 : (graph.connectionGraph graph.freeBoundary graph.allOpen).Reachable (3 : Fin 6) (0 : Fin 6) := by
    simpa [graph, vertexSource, vertexTarget] using reach_source_target 5
  have r43 : (graph.connectionGraph graph.freeBoundary graph.allOpen).Reachable (4 : Fin 6) (3 : Fin 6) := by
    simpa [graph, vertexSource, vertexTarget] using reach_source_target 4
  have r54 : (graph.connectionGraph graph.freeBoundary graph.allOpen).Reachable (5 : Fin 6) (4 : Fin 6) := by
    simpa [graph, vertexSource, vertexTarget] using reach_source_target 3
  fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact r10
  · exact r21.trans r10
  · exact r30
  · exact r43.trans r30
  · exact r54.trans (r43.trans r30)

theorem graph_preconnected :
    (graph.connectionGraph graph.freeBoundary graph.allOpen).Preconnected := by
  intro u v
  exact (reach_zero u).trans (reach_zero v).symm

/-- The assembled two-square window has a spherical rotation: `3+6=7+2`. -/
def sphere : RotationSphere graph where
  toRotationSystem := rotationSystem
  nonemptyVertex := ⟨(0 : Fin 6)⟩
  nonemptyDart := ⟨dt 0 false⟩
  primal_preconnected := graph_preconnected
  euler := by
    change Fintype.card rotationSystem.Face + Fintype.card (Fin 6) =
      Fintype.card (Fin 7) + 2
    rw [card_face]
    decide

/-- Geometric/combinatorial face incidence for the shared-arc assembly. -/
noncomputable def faceEquiv : sphere.toRotationSystem.Face ≃ embedding.Face :=
  combFaceEquivFin.trans faceEquivFin.symm

/-- The shared arc also separates the corresponding two actual plane faces;
in particular, the assembly does not identify its two bounded chambers. -/
theorem sharedArc_separates_geometric_faces :
    faceEquiv (rotationSystem.faceOf (dt 6 false)) ≠
      faceEquiv (rotationSystem.faceOf (dt 6 true)) := by
  intro h
  exact sharedArc_separates_faces (faceEquiv.injective h)

end
end FK.PlaneTopology.Continuous.Polygonal.Domino
