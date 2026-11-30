import FK.CyclicLiteralUpper
import FK.CactusSourceDevices
import FK.EmptyCutsetWindow

/-!
# One exact triangle block of the literal cactus upper law

This module computes the interior part of a random-region stratum on the
actual `Ultra.TriangleCactus.graph`, retaining the exterior infinite-product
factor.  It is not a proof of `HasUnitStratumTotals`: larger strata are not
shown to cancel the local free-FK/product discrepancy.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2 BigOperators

namespace FK.CactusTriangleBlock

open FK.InfiniteVolume FK.RandomClosedBoundary FK.ComparableNonpercolating
open FK.ArbitraryFrontierTotal FK.NestedMixture
open FK.Finite FK.Finite.LabelledMultigraph
open FK.CyclicLiteralUpper
open CurvatureVariance.Infra.Percolation
open Ultra V
open Ultra.TriangleCactus

noncomputable section

/-- The left endpoint, right endpoint, and new midpoint of a cactus triangle. -/
def left (e : G.edgeSet) : Vertex := Sum.inl (e : Sym2 V).out.1
def right (e : G.edgeSet) : Vertex := Sum.inl (e : Sym2 V).out.2
def midpoint (e : G.edgeSet) : Vertex := Sum.inr e

/-- The three vertices of the triangle over `e`. -/
def triangleVertices (e : G.edgeSet) : Finset Vertex :=
  {left e, right e, midpoint e}

/-- The two old vertices, used as the finite exploration base. -/
def baseVertices (e : G.edgeSet) : Finset Vertex := {left e, right e}

abbrev triangleSet (e : G.edgeSet) : Set Vertex := (triangleVertices e : Set Vertex)
abbrev baseSet (e : G.edgeSet) : Set Vertex := (baseVertices e : Set Vertex)

lemma triangleSet_finite (e : G.edgeSet) : (triangleSet e).Finite :=
  (triangleVertices e).finite_toSet

lemma baseSet_finite (e : G.edgeSet) : (baseSet e).Finite :=
  (baseVertices e).finite_toSet

lemma left_ne_right (e : G.edgeSet) : left e ≠ right e := by
  exact fun h => out_fst_ne_out_snd e (Sum.inl_injective h)

lemma mem_triangleSet_iff (e : G.edgeSet) (x : Vertex) :
    x ∈ triangleSet e ↔ x = left e ∨ x = right e ∨ x = midpoint e := by
  simp [triangleSet, triangleVertices]

lemma mem_baseSet_iff (e : G.edgeSet) (x : Vertex) :
    x ∈ baseSet e ↔ x = left e ∨ x = right e := by
  simp [baseSet, baseVertices]

lemma base_subset_triangle (e : G.edgeSet) : baseSet e ⊆ triangleSet e := by
  intro x hx
  rw [mem_baseSet_iff] at hx
  rw [mem_triangleSet_iff]
  exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))

abbrev B (e : G.edgeSet) : FiniteBox graph.edgeSet :=
  regionBoxOf (G := graph) (triangleSet e) (triangleSet_finite e)

lemma interior_baseEdge (e : G.edgeSet) : baseEdge e ∈ (B e).edges := by
  rw [mem_regionBox_edges_iff]
  intro x hx
  change x ∈ (baseEdge e : Sym2 Vertex) at hx
  change x ∈ s(left e, right e) at hx
  rw [Sym2.mem_iff] at hx
  rw [mem_triangleSet_iff]
  exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))

lemma interior_leftSpoke (e : G.edgeSet) : leftSpoke e ∈ (B e).edges := by
  rw [mem_regionBox_edges_iff]
  intro x hx
  change x ∈ (leftSpoke e : Sym2 Vertex) at hx
  change x ∈ s(left e, midpoint e) at hx
  rw [Sym2.mem_iff] at hx
  rw [mem_triangleSet_iff]
  exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr h))

lemma interior_rightSpoke (e : G.edgeSet) : rightSpoke e ∈ (B e).edges := by
  rw [mem_regionBox_edges_iff]
  intro x hx
  change x ∈ (rightSpoke e : Sym2 Vertex) at hx
  change x ∈ s(midpoint e, right e) at hx
  rw [Sym2.mem_iff] at hx
  rw [mem_triangleSet_iff]
  exact hx.elim (fun h => Or.inr (Or.inr h)) (fun h => Or.inr (Or.inl h))

/-- The direct edge and two spokes as coordinates of the actual region box. -/
def directIndex (e : G.edgeSet) : (B e).edges := ⟨baseEdge e, interior_baseEdge e⟩
def leftIndex (e : G.edgeSet) : (B e).edges := ⟨leftSpoke e, interior_leftSpoke e⟩
def rightIndex (e : G.edgeSet) : (B e).edges := ⟨rightSpoke e, interior_rightSpoke e⟩

lemma direct_ne_left (e : G.edgeSet) : directIndex e ≠ leftIndex e := by
  intro h
  exact baseEdge_ne_leftSpoke e e (congrArg Subtype.val h)

lemma direct_ne_right (e : G.edgeSet) : directIndex e ≠ rightIndex e := by
  intro h
  exact baseEdge_ne_rightSpoke e e (congrArg Subtype.val h)

lemma left_ne_rightIndex (e : G.edgeSet) : leftIndex e ≠ rightIndex e := by
  intro h
  exact leftSpoke_ne_rightSpoke e e (congrArg Subtype.val h)

/-- Every interior edge of the three-vertex cactus region is one of its three
triangle edges; no additional induced edge or parallel label is discarded. -/
lemma edge_cases (e : G.edgeSet) (i : (B e).edges) :
    i = directIndex e ∨ i = leftIndex e ∨ i = rightIndex e := by
  rcases i with ⟨⟨z, hz⟩, hiB⟩
  have hi : (⟨z, hz⟩ : graph.edgeSet) ∈ interiorEdgeSet graph (triangleSet e) :=
    mem_interiorEdgeSet_of_mem_box (G := graph) (triangleSet e)
      (triangleSet_finite e) hiB
  induction z using Sym2.ind with
  | _ x y =>
    have hx : x ∈ triangleSet e := hi x (by simp)
    have hy : y ∈ triangleSet e := hi y (by simp)
    rw [mem_triangleSet_iff] at hx hy
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        simp [left, right, midpoint] at hx hy
        have he : (⟨s(Sum.inl x, Sum.inl y), hz⟩ : graph.edgeSet) = baseEdge e := by
          apply Subtype.ext
          rw [baseEdge_val]
          rw [← Quot.out_eq (e : Sym2 V)]
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (((SimpleGraph.mem_edgeSet graph).mp hz).ne rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (((SimpleGraph.mem_edgeSet graph).mp hz).ne rfl).elim
        exact Or.inl (Subtype.ext he)
      | inr f =>
        have hf : f = e := by
          simpa [left, right, midpoint] using hy
        subst f
        change x ∈ (e : Sym2 V) at hz
        rw [← Quot.out_eq (e : Sym2 V), Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact Or.inr (Or.inl (Subtype.ext rfl))
        · exact Or.inr (Or.inr (Subtype.ext (Subtype.ext Sym2.eq_swap)))
    | inr f =>
      have hf : f = e := by
        simpa [left, right, midpoint] using hx
      subst f
      cases y with
      | inl y =>
        change y ∈ (e : Sym2 V) at hz
        rw [← Quot.out_eq (e : Sym2 V), Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact Or.inr (Or.inl (Subtype.ext (Subtype.ext Sym2.eq_swap)))
        · exact Or.inr (Or.inr (Subtype.ext rfl))
      | inr g => exact hz.elim

/-- The canonical edge equivalence with the public three-edge triangle. -/
def edgeMap (e : G.edgeSet) : Fin 3 → (B e).edges
  | 0 => directIndex e
  | 1 => leftIndex e
  | 2 => rightIndex e

lemma edgeMap_bijective (e : G.edgeSet) : Function.Bijective (edgeMap e) := by
  constructor
  · intro a b h
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals first
      | exact (direct_ne_left e h).elim
      | exact (direct_ne_left e h.symm).elim
      | exact (direct_ne_right e h).elim
      | exact (direct_ne_right e h.symm).elim
      | exact (left_ne_rightIndex e h).elim
      | exact (left_ne_rightIndex e h.symm).elim
  · intro i
    rcases edge_cases e i with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

noncomputable def edgeEquiv (e : G.edgeSet) : Fin 3 ≃ (B e).edges :=
  Equiv.ofBijective (edgeMap e) (edgeMap_bijective e)

@[simp] lemma edgeEquiv_apply (e : G.edgeSet) (i : Fin 3) :
    edgeEquiv e i = edgeMap e i := rfl

/-- Vertices of the region box, indexed as old-left, old-right, midpoint. -/
def vertexMap (e : G.edgeSet) : Fin 3 → (B e).Vertex
  | 0 => ⟨left e, by simp [triangleSet, triangleVertices]⟩
  | 1 => ⟨right e, by simp [triangleSet, triangleVertices]⟩
  | 2 => ⟨midpoint e, by simp [triangleSet, triangleVertices]⟩

lemma vertex_cases (e : G.edgeSet) (x : (B e).Vertex) :
    x = vertexMap e 0 ∨ x = vertexMap e 1 ∨ x = vertexMap e 2 := by
  have hx : x.1 ∈ triangleSet e := x.2
  rw [mem_triangleSet_iff] at hx
  rcases hx with hx | hx | hx
  · exact Or.inl (Subtype.ext hx)
  · exact Or.inr (Or.inl (Subtype.ext hx))
  · exact Or.inr (Or.inr (Subtype.ext hx))

lemma vertexMap_injective (e : G.edgeSet) : Function.Injective (vertexMap e) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals first
    | exact (left_ne_right e (congrArg Subtype.val h)).elim
    | exact (left_ne_right e (congrArg Subtype.val h).symm).elim
    | exact (Sum.inl_ne_inr (congrArg Subtype.val h)).elim
    | exact (Sum.inl_ne_inr (congrArg Subtype.val h).symm).elim

lemma vertexMap_surjective (e : G.edgeSet) : Function.Surjective (vertexMap e) := by
  intro x
  rcases vertex_cases e x with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

noncomputable def vertexEquiv (e : G.edgeSet) : Fin 3 ≃ (B e).Vertex :=
  Equiv.ofBijective (vertexMap e) ⟨vertexMap_injective e, vertexMap_surjective e⟩

@[simp] lemma vertexEquiv_apply (e : G.edgeSet) (i : Fin 3) :
    vertexEquiv e i = vertexMap e i := rfl

/-- The canonical embedding of the cactus triangle region box. -/
def fullBoxData (e : G.edgeSet) : ConventionTransport.SimpleGraphBoxData graph (fun _ : ℕ => B e) where
  vertex _ x := x.1
  endpoint _ i := by
    change s(edgeFst (i : graph.edgeSet), edgeSnd (i : graph.edgeSet)) = i.1.1
    exact edgeFst_edgeSnd_eq i.1

lemma fullBoxData_injective (e : G.edgeSet) :
    Function.Injective ((fullBoxData e).vertex 0) := by
  intro x y h
  exact Subtype.ext h

/-- Globally open walks in the extension of an interior configuration cannot
use an outside coordinate.  Hence restriction to the region's internal edges
does not change connectivity. -/
lemma openConnected_triangle_restrict_iff (e : G.edgeSet) (i : (B e).Interior)
    (x y : Vertex) :
    OpenConnected graph
        (extendInterior (G := graph) (triangleSet e) (triangleSet_finite e) i)
        (interiorEdgeSet graph (triangleSet e) : Set (Sym2 Vertex)) x y ↔
      OpenConnected graph
        (extendInterior (G := graph) (triangleSet e) (triangleSet_finite e) i)
        Set.univ x y := by
  let ω := extendInterior (G := graph) (triangleSet e) (triangleSet_finite e) i
  change OpenConnected graph ω _ _ _ ↔ _
  constructor
  · intro h
    exact OpenConnected.mono_edges h (Set.subset_univ _)
  · rintro ⟨p, hp⟩
    induction p with
    | nil => exact OpenConnected.refl _ _ _
    | @cons u v w hadj p ih =>
      rw [isOpenIn_cons] at hp
      have heB : (⟨s(u, v), hadj⟩ : graph.edgeSet) ∈ (B e).edges := by
        by_contra hne
        have hclosed : ω ⟨s(u, v), hadj⟩ = false := by
          simp [ω, extendInterior, hne]
        have hopen := hp.1.2
        change ω ⟨s(u, v), hadj⟩ = true at hopen
        rw [hclosed] at hopen
        contradiction
      exact (OpenConnected.of_adj hadj
        (show s(u, v) ∈ (interiorEdgeSet graph (triangleSet e) : Set (Sym2 Vertex)) from
          ⟨⟨s(u, v), hadj⟩,
            (mem_regionBox_edges_iff (G := graph) (triangleSet e)
              (triangleSet_finite e)).mp heB, rfl⟩) hp.1.2).trans (ih hp.2)

/-- Finite connection-graph form of connectivity inside an actual cactus
triangle, including paths that would otherwise be allowed to leave and return. -/
lemma openConnected_triangle_iff (e : G.edgeSet) (i : (B e).Interior) (x y : Fin 3) :
    OpenConnected graph
        (extendInterior (G := graph) (triangleSet e) (triangleSet_finite e) i)
        (interiorEdgeSet graph (triangleSet e) : Set (Sym2 Vertex))
        (vertexEquiv e x).1 (vertexEquiv e y).1 ↔
      ((B e).graph.connectionGraph (B e).graph.freeBoundary i).Reachable
        (vertexEquiv e x) (vertexEquiv e y) := by
  rw [openConnected_triangle_restrict_iff]
  let ω := extendInterior (G := graph) (triangleSet e) (triangleSet_finite e) i
  have hclose : FK.NestedFinDLR.closeOutside (B e) ω = ω := by
    funext f
    by_cases hf : f ∈ (B e).edges <;>
      simp [ω, FK.NestedFinDLR.closeOutside, extendInterior, hf]
  have hconfig : (fun j : (B e).edges => ω j.1) = i := by
    funext j
    exact extendInterior_apply_of_mem (G := graph) (triangleSet e)
      (triangleSet_finite e) (i := i) j.2
  calc
    OpenConnected graph ω Set.univ (vertexEquiv e x).1 (vertexEquiv e y).1 ↔
        (ClusterEscape.wiredGraph graph (⊥ : Setoid Vertex) ω).Reachable
          (vertexEquiv e x).1 (vertexEquiv e y).1 :=
      (FK.NestedFinDLR.reachable_wiredGraph_bot_iff_openConnected ω _ _).symm
    _ ↔ ((B e).graph.connectionGraph (B e).graph.freeBoundary i).Reachable
        (vertexEquiv e x) (vertexEquiv e y) := by
      rw [← hclose]
      have h := FK.NestedFinDLR.reachable_wiredGraph_closeOutside_iff
        (B := B e) (fullBoxData e) (fullBoxData_injective e)
        (⊥ : (B e).BoundaryPartition) ω (vertexEquiv e x) (vertexEquiv e y)
      rw [FK.NestedFinDLR.globalBoundary_bot, hconfig] at h
      have hx : (fullBoxData e).vertex 0 (vertexEquiv e x) = (vertexEquiv e x).1 := rfl
      have hy : (fullBoxData e).vertex 0 (vertexEquiv e y) = (vertexEquiv e y).1 := rfl
      rw [hx, hy] at h
      simpa only [FK.RandomClosedBoundary.freeBoundary_eq_bot] using h

/-- The midpoint attaches to the two-vertex exploration base exactly when it
reaches at least one of the two old vertices in the finite free graph. -/
def boxAttach (e : G.edgeSet) : Set (B e).Interior :=
  {i | ((B e).graph.connectionGraph (B e).graph.freeBoundary i).Reachable
      (vertexEquiv e 2) (vertexEquiv e 0) ∨
    ((B e).graph.connectionGraph (B e).graph.freeBoundary i).Reachable
      (vertexEquiv e 2) (vertexEquiv e 1)}

lemma interiorConnectSet_triangle (e : G.edgeSet) :
    interiorConnectSet (G := graph) (triangleSet e) (triangleSet_finite e) (baseSet e) =
      boxAttach e := by
  ext i
  constructor
  · intro h
    obtain ⟨t, ht, hconn⟩ := h (midpoint e) (by simp [triangleSet, triangleVertices])
    have ht' : t = left e ∨ t = right e := (mem_baseSet_iff e t).mp ht
    rcases ht' with rfl | rfl
    · exact Or.inl ((openConnected_triangle_iff e i 2 0).mp (by
        simpa [vertexMap, left, midpoint] using hconn))
    · exact Or.inr ((openConnected_triangle_iff e i 2 1).mp (by
        simpa [vertexMap, right, midpoint] using hconn))
  · intro h x hx
    rw [mem_triangleSet_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨left e, by simp [baseSet, baseVertices], OpenConnected.refl _ _ _⟩
    · exact ⟨right e, by simp [baseSet, baseVertices], OpenConnected.refl _ _ _⟩
    · rcases h with h | h
      · refine ⟨left e, by simp [baseSet, baseVertices], ?_⟩
        exact (openConnected_triangle_iff e i 2 0).mpr h
      · refine ⟨right e, by simp [baseSet, baseVertices], ?_⟩
        exact (openConnected_triangle_iff e i 2 1).mpr h

/-- The region graph reindexed on the public three-edge triangle's types. -/
noncomputable abbrev regionModel (e : G.edgeSet) : LabelledMultigraph where
  Vertex := Fin 3
  Edge := Fin 3
  source i := (vertexEquiv e).symm ((B e).source (edgeEquiv e i))
  target i := (vertexEquiv e).symm ((B e).target (edgeEquiv e i))

lemma region_endpoints (e : G.edgeSet) (i : Fin 3) :
    s((B e).source (edgeEquiv e i), (B e).target (edgeEquiv e i)) =
      s(vertexEquiv e (tri.source i), vertexEquiv e (tri.target i)) := by
  fin_cases i
  · apply Sym2.map.injective Subtype.val_injective
    change s(edgeFst (baseEdge e), edgeSnd (baseEdge e)) = s(left e, right e)
    exact edgeFst_edgeSnd_eq (baseEdge e)
  · apply Sym2.map.injective Subtype.val_injective
    change s(edgeFst (leftSpoke e), edgeSnd (leftSpoke e)) = s(left e, midpoint e)
    exact edgeFst_edgeSnd_eq (leftSpoke e)
  · apply Sym2.map.injective Subtype.val_injective
    change s(edgeFst (rightSpoke e), edgeSnd (rightSpoke e)) = s(right e, midpoint e)
    exact (edgeFst_edgeSnd_eq (rightSpoke e)).trans Sym2.eq_swap

lemma regionModel_joins (e : G.edgeSet) (i u v : Fin 3) :
    (regionModel e).Joins i u v ↔ tri.Joins i u v := by
  rw [FiniteTriangle.joins_iff_pair (regionModel e), FiniteTriangle.joins_iff_pair tri]
  have hp : s((regionModel e).source i, (regionModel e).target i) =
      s(tri.source i, tri.target i) := by
    apply Sym2.map.injective (vertexEquiv e).injective
    simpa [regionModel] using region_endpoints e i
  rw [hp]

lemma regionModel_connectionGraph (e : G.edgeSet) (ω : Fin 3 → Bool) :
    (regionModel e).connectionGraph (regionModel e).freeBoundary ω =
      tri.connectionGraph tri.freeBoundary ω := by
  ext u v
  change (u ≠ v ∧ (u = v ∨ ∃ j, ω j = true ∧ (regionModel e).Joins j u v)) ↔
    (u ≠ v ∧ (u = v ∨ ∃ j, ω j = true ∧ tri.Joins j u v))
  simp only [regionModel_joins]

lemma regionModel_free_attachTwo_mass (e : G.edgeSet) :
    (regionModel e).fkMeasure (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) (regionModel e).freeBoundary attachTwo = 20 / 23 := by
  exact fkMeasure_free_eq_of_joins tri.source tri.target
    (regionModel e).source (regionModel e).target
    (fun i u v => (regionModel_joins e i u v).symm)
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) attachTwo |>.symm.trans
      tri_free_attachTwo_mass

lemma preimage_boxAttach (e : G.edgeSet) :
    (B e).graph.transportConfig (vertexEquiv e) (edgeEquiv e) ⁻¹' boxAttach e = attachTwo := by
  ext i
  let Φ := (B e).graph.freeConnectionIso (vertexEquiv e) (edgeEquiv e) i
  change ((B e).graph.connectionGraph (B e).graph.freeBoundary
      ((B e).graph.transportConfig (vertexEquiv e) (edgeEquiv e) i)).Reachable
        (vertexEquiv e 2) (vertexEquiv e 0) ∨
    ((B e).graph.connectionGraph (B e).graph.freeBoundary
      ((B e).graph.transportConfig (vertexEquiv e) (edgeEquiv e) i)).Reachable
        (vertexEquiv e 2) (vertexEquiv e 1) ↔
    (tri.connectionGraph tri.freeBoundary i).Reachable 2 0 ∨
      (tri.connectionGraph tri.freeBoundary i).Reachable 2 1
  have h21 := Φ.reachable_iff (u := (2 : Fin 3)) (v := (0 : Fin 3))
  have h22 := Φ.reachable_iff (u := (2 : Fin 3)) (v := (1 : Fin 3))
  change ((B e).graph.connectionGraph (B e).graph.freeBoundary
      ((B e).graph.transportConfig (vertexEquiv e) (edgeEquiv e) i)).Reachable
        (vertexEquiv e 2) (vertexEquiv e 0) ↔
      ((regionModel e).connectionGraph (regionModel e).freeBoundary i).Reachable 2 0 at h21
  change ((B e).graph.connectionGraph (B e).graph.freeBoundary
      ((B e).graph.transportConfig (vertexEquiv e) (edgeEquiv e) i)).Reachable
        (vertexEquiv e 2) (vertexEquiv e 1) ↔
      ((regionModel e).connectionGraph (regionModel e).freeBoundary i).Reachable 2 1 at h22
  apply or_congr
  · exact h21.trans (by
      have hc := regionModel_connectionGraph e (show Fin 3 → Bool from i)
      exact Iff.of_eq (congrArg
        (fun H : SimpleGraph (Fin 3) => H.Reachable 2 0) hc))
  · exact h22.trans (by
      have hc := regionModel_connectionGraph e (show Fin 3 → Bool from i)
      exact Iff.of_eq (congrArg
        (fun H : SimpleGraph (Fin 3) => H.Reachable 2 1) hc))

/-- Exact free-FK mass of midpoint attachment in the actual cactus region. -/
theorem boxAttach_mass (e : G.edgeSet) :
    (B e).graph.fkMeasure (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) (B e).graph.freeBoundary (boxAttach e) = 20 / 23 := by
  calc
    (B e).graph.fkMeasure (q := 1 / 2) (p := (1 / 2 : NNReal))
        (by norm_num) (by norm_num) (B e).graph.freeBoundary (boxAttach e) =
      ((B e).graph.transport (vertexEquiv e) (edgeEquiv e)).fkMeasure
        (q := 1 / 2) (p := (1 / 2 : NNReal)) (by norm_num) (by norm_num)
        ((B e).graph.transport (vertexEquiv e) (edgeEquiv e)).freeBoundary
        ((B e).graph.transportConfig (vertexEquiv e) (edgeEquiv e) ⁻¹' boxAttach e) :=
      FK.NestedMixture.fkMeasure_free_transport_apply (B e).graph
        (vertexEquiv e) (edgeEquiv e) (by norm_num) (by norm_num) (by norm_num)
        MeasurableSet.of_discrete
    _ = (regionModel e).fkMeasure (q := 1 / 2) (p := (1 / 2 : NNReal))
        (by norm_num) (by norm_num) (regionModel e).freeBoundary attachTwo := by
      rw [preimage_boxAttach]
      rfl
    _ = 20 / 23 := regionModel_free_attachTwo_mass e

/-- The literal enhanced upper law on the actual cactus at `q = p = 1/2`. -/
noncomputable def literalUpperLaw : ProbabilityMeasure (Configuration graph.edgeSet) :=
  FK.SourceWindow.upperLaw cactusSourceDevices.Sstar cactusSourceDevices.Scycle
    cactusSourceDevices.Delta cactusSourceDevices.L
    (by norm_num : (0 : NNReal) < 1 / 2) (by norm_num : (1 / 2 : NNReal) ≤ 1)

noncomputable def directRate : unitInterval := ⟨5 / 8, by norm_num⟩
noncomputable def auxiliaryRate : unitInterval := ⟨2 / 3, by norm_num⟩

/-- Direct bonds are decreased; every auxiliary bond stays at the prime rate. -/
noncomputable def halfCactusRates (f : graph.edgeSet) : unitInterval :=
  if f ∈ Set.range baseEdge then directRate else auxiliaryRate

/-- The rate formula is for `cactusSourceDevices.upperLaw` itself, with its
`Scycle = range baseEdge` and `L = 3`; the unknown star family is irrelevant
in this `q < 1` branch. -/
theorem literalUpperLaw_eq_product :
    literalUpperLaw = FKLimit.bernoulliProduct halfCactusRates := by
  unfold literalUpperLaw FK.SourceWindow.upperLaw
  congr 1
  funext f
  apply Subtype.ext
  change FK.Phases.upperWeightsReal cactusSourceDevices.Sstar
    cactusSourceDevices.Scycle (cactusSourceDevices.Delta - 1)
    (cactusSourceDevices.L - 1) (1 / 2 : ℝ) (1 / 2 : ℝ) f = (halfCactusRates f : ℝ)
  rw [FK.Phases.upperWeightsReal_of_le
    (by norm_num [FK.Enhancement.fkPrime] : (1 / 2 : ℝ) ≤
      FK.Enhancement.fkPrime (1 / 2) (1 / 2))]
  rw [cactusSourceDevices_Scycle]
  change FK.Enhancement.fkPrime (1 / 2 : ℝ) (1 / 2 : ℝ) -
    (if f ∈ Set.range baseEdge then
      FK.Enhancement.pathEnhancement (1 / 2 : ℝ) (1 / 2 : ℝ) 2 else 0) = _
  by_cases hf : f ∈ Set.range baseEdge
  · norm_num [halfCactusRates, directRate, hf,
      FK.Enhancement.pathEnhancement, FK.Enhancement.fkPrime]
  · norm_num [halfCactusRates, auxiliaryRate, hf,
      FK.Enhancement.pathEnhancement, FK.Enhancement.fkPrime]

@[simp] lemma halfCactusRates_baseEdge (e : G.edgeSet) :
    halfCactusRates (baseEdge e) = directRate := by
  simp [halfCactusRates]

@[simp] lemma halfCactusRates_leftSpoke (e : G.edgeSet) :
    halfCactusRates (leftSpoke e) = auxiliaryRate := by
  have hn : leftSpoke e ∉ Set.range baseEdge := by
    rintro ⟨f, hf⟩
    exact baseEdge_ne_leftSpoke f e hf
  simp [halfCactusRates, hn]

@[simp] lemma halfCactusRates_rightSpoke (e : G.edgeSet) :
    halfCactusRates (rightSpoke e) = auxiliaryRate := by
  have hn : rightSpoke e ∉ Set.range baseEdge := by
    rintro ⟨f, hf⟩
    exact baseEdge_ne_rightSpoke f e hf
  simp [halfCactusRates, hn]

/-- No exterior coordinate is replaced by an FK factor or assigned mass one. -/
theorem exteriorMeasure_literalUpperLaw (e : G.edgeSet) :
    ((B e).exteriorMeasure literalUpperLaw : Measure (B e).Exterior) =
      Measure.infinitePi (fun f : {f : graph.edgeSet // f ∉ (B e).edges} =>
        bernoulliMeasure true false (halfCactusRates f.1)) := by
  rw [literalUpperLaw_eq_product]
  exact FK.EmptyCutset.exteriorMeasure_bernoulliProduct (B e) halfCactusRates

lemma halfCactusRates_coe_lt_one (f : graph.edgeSet) :
    (halfCactusRates f : ℝ) < 1 := by
  by_cases hf : f ∈ Set.range baseEdge <;>
    norm_num [halfCactusRates, directRate, auxiliaryRate, hf]

/-- The finite set of exterior coordinates incident with the triangle. -/
noncomputable def frontierCoordinates (e : G.edgeSet) :
    Finset {f : graph.edgeSet // f ∉ (B e).edges} :=
  ((NonlocalInterior.finite_clusterSupport (G := graph)
    (triangleSet_finite e)).toFinset.filter (fun f => f ∉ (B e).edges)).attach.map
    ⟨fun f => ⟨f.1, by
      have hf := f.2
      simp only [Finset.mem_filter] at hf
      exact hf.2⟩, by
      intro a b h
      apply Subtype.ext
      exact congrArg (fun j : {f : graph.edgeSet // f ∉ (B e).edges} => j.1) h⟩

/-- The all-closed finite cylinder on the incident exterior coordinates. -/
def frontierClosedCylinder (e : G.edgeSet) : Set (B e).Exterior :=
  (frontierCoordinates e : Set {f : graph.edgeSet // f ∉ (B e).edges}).pi
    (fun _ => {false})

lemma frontierClosedCylinder_subset (e : G.edgeSet) :
    frontierClosedCylinder e ⊆
      frontierExterior (G := graph) (triangleSet e) (triangleSet_finite e) := by
  intro η hη f hin hout
  have hnB : f ∉ (B e).edges :=
    not_mem_regionBox_edges_of_crossing (G := graph) (triangleSet e)
      (triangleSet_finite e) hout
  rw [extendExterior_apply_of_notMem (G := graph) (triangleSet e)
    (triangleSet_finite e) hnB]
  have hCf : f ∈ (NonlocalInterior.finite_clusterSupport (G := graph)
      (triangleSet_finite e)).toFinset.filter (fun g => g ∉ (B e).edges) := by
    obtain ⟨x, hx, hxR⟩ := hin
    rw [Finset.mem_filter]
    exact ⟨(NonlocalInterior.finite_clusterSupport (G := graph)
      (triangleSet_finite e)).mem_toFinset.mpr ⟨x, hxR, hx⟩, hnB⟩
  have hj : (⟨f, hnB⟩ : {g : graph.edgeSet // g ∉ (B e).edges}) ∈
      frontierCoordinates e := by
    unfold frontierCoordinates
    apply Finset.mem_map.mpr
    refine ⟨⟨f, hCf⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    rfl
  exact hη ⟨f, hnB⟩ hj

/-- The exterior closed-frontier event has strictly positive mass: it contains
an explicit finite closed cylinder, and each closed rate is positive. -/
theorem exterior_frontier_mass_pos (e : G.edgeSet) :
    0 < (((B e).exteriorMeasure literalUpperLaw : Measure (B e).Exterior)
      (frontierExterior (G := graph) (triangleSet e) (triangleSet_finite e))) := by
  have hpos : 0 < (Measure.infinitePi (fun f : {f : graph.edgeSet // f ∉ (B e).edges} =>
      bernoulliMeasure true false (halfCactusRates f.1))) (frontierClosedCylinder e) := by
    unfold frontierClosedCylinder
    rw [Measure.infinitePi_pi
      (fun f : {f : graph.edgeSet // f ∉ (B e).edges} =>
        bernoulliMeasure true false (halfCactusRates f.1))
      (fun _ _ => measurableSet_singleton false)]
    apply Finset.prod_induction _ (fun x : ℝ≥0∞ => 0 < x)
      (fun _ _ ha hb => ENNReal.mul_pos ha.ne' hb.ne') zero_lt_one
    intro j hj
    rw [bernoulliMeasure_false, ENNReal.ofReal_pos]
    exact sub_pos.mpr (halfCactusRates_coe_lt_one j.1)
  rw [exteriorMeasure_literalUpperLaw]
  exact hpos.trans_le (measure_mono (frontierClosedCylinder_subset e))

/-- Exact full-triangle summand of the arbitrary-frontier construction.  The
first factor is the actual cactus exterior law displayed above. -/
theorem stratumTerm_triangle (e : G.edgeSet) :
    stratumTerm (G := graph) (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) literalUpperLaw (baseSet e) (triangleVertices e) =
    (((B e).exteriorMeasure literalUpperLaw : Measure (B e).Exterior)
      (frontierExterior (G := graph) (triangleSet e) (triangleSet_finite e))) *
      (20 / 23 : ℝ≥0∞) := by
  simp only [stratumTerm, base_subset_triangle e, ↓reduceDIte]
  change (((B e).exteriorMeasure literalUpperLaw : Measure (B e).Exterior)
      (frontierExterior (G := graph) (triangleSet e) (triangleSet_finite e))) *
    ((B e).graph.fkMeasure (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) (B e).graph.freeBoundary
      (interiorConnectSet (G := graph) (triangleSet e) (triangleSet_finite e)
        (baseSet e))) = _
  rw [interiorConnectSet_triangle, boxAttach_mass]

/-- Rates transported to the public triangle coordinates. -/
noncomputable def triProductRates : Fin 3 → unitInterval
  | 0 => directRate
  | 1 => auxiliaryRate
  | 2 => auxiliaryRate

/-- The independent interior law, kept separate from the free FK law. -/
noncomputable def interiorProductLaw (e : G.edgeSet) : Measure (B e).Interior :=
  Measure.pi (fun j : (B e).edges => bernoulliMeasure true false (halfCactusRates j.1))

lemma halfCactusRates_edgeEquiv (e : G.edgeSet) (i : Fin 3) :
    halfCactusRates ((edgeEquiv e i).1) = triProductRates i := by
  fin_cases i
  · change halfCactusRates (baseEdge e) = directRate
    exact halfCactusRates_baseEdge e
  · change halfCactusRates (leftSpoke e) = auxiliaryRate
    exact halfCactusRates_leftSpoke e
  · change halfCactusRates (rightSpoke e) = auxiliaryRate
    exact halfCactusRates_rightSpoke e

noncomputable def triangleReindex (e : G.edgeSet) :
    (Fin 3 → Bool) ≃ᵐ (B e).Interior :=
  MeasurableEquiv.piCongrLeft (fun _ : (B e).edges => Bool) (edgeEquiv e)

lemma triangleReindex_apply (e : G.edgeSet) (ω : Fin 3 → Bool) (i : Fin 3) :
    triangleReindex e ω (edgeEquiv e i) = ω i :=
  MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : (B e).edges => Bool) (edgeEquiv e) ω i

lemma triangleReindex_eq_transportConfig (e : G.edgeSet) :
    (triangleReindex e : (Fin 3 → Bool) → (B e).Interior) =
      (B e).graph.transportConfig (vertexEquiv e) (edgeEquiv e) := by
  funext ω j
  obtain ⟨i, rfl⟩ := (edgeEquiv e).surjective j
  change triangleReindex e ω (edgeEquiv e i) =
    ω ((edgeEquiv e).symm (edgeEquiv e i))
  rw [triangleReindex_apply, Equiv.symm_apply_apply]

lemma map_interiorProductLaw (e : G.edgeSet) :
    Measure.map (triangleReindex e)
      (Measure.pi (fun i : Fin 3 => bernoulliMeasure true false (triProductRates i))) =
        interiorProductLaw e := by
  unfold interiorProductLaw triangleReindex
  have hr (i : Fin 3) : triProductRates i = halfCactusRates ((edgeEquiv e i).1) :=
    (halfCactusRates_edgeEquiv e i).symm
  simp_rw [hr]
  exact Measure.pi_map_piCongrLeft (edgeEquiv e)
    (fun j : (B e).edges => bernoulliMeasure true false (halfCactusRates j.1))

lemma mem_attachTwo_coordinates (ω : Fin 3 → Bool) :
    ω ∈ attachTwo ↔ ω 1 = true ∨ ω 2 = true := by
  have hω : cfg (ω 0) (ω 1) (ω 2) = ω := by
    funext i
    fin_cases i <;> rfl
  simpa only [hω] using mem_attachTwo_cfg (ω 0) (ω 1) (ω 2)

lemma attachTwo_eq_compl_closed :
    attachTwo = {ω : Fin 3 → Bool | ω 1 = false ∧ ω 2 = false}ᶜ := by
  ext ω
  rw [mem_attachTwo_coordinates]
  cases h1 : ω 1 <;> cases h2 : ω 2 <;> simp_all

lemma triProduct_closedAuxiliary_mass :
    (Measure.pi (fun i : Fin 3 => bernoulliMeasure true false (triProductRates i)))
      {ω : Fin 3 → Bool | ω 1 = false ∧ ω 2 = false} = 1 / 9 := by
  have hset : {ω : Fin 3 → Bool | ω 1 = false ∧ ω 2 = false} =
      (({1, 2} : Finset (Fin 3)) : Set (Fin 3)).pi (fun _ => {false}) := by
    ext ω
    simp
  rw [hset, Measure.pi_pi_finset]
  have hfin : (∏ i ∈ ({1, 2} : Finset (Fin 3)),
      bernoulliMeasure true false (triProductRates i) ({false} : Set Bool)) ≠ ∞ := by
    exact (ENNReal.prod_lt_top (fun i _ => measure_lt_top _ _)).ne
  apply (ENNReal.toReal_eq_toReal_iff' hfin (by norm_num)).mp
  norm_num [triProductRates, auxiliaryRate, bernoulliMeasure_false,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div]

/-- Under the literal independent product, attachment has mass `8/9`, not
`20/23`. -/
theorem triProduct_attachTwo_mass :
    (Measure.pi (fun i : Fin 3 => bernoulliMeasure true false (triProductRates i)))
      attachTwo = 8 / 9 := by
  rw [attachTwo_eq_compl_closed,
    measure_compl MeasurableSet.of_discrete (measure_ne_top _ _),
    triProduct_closedAuxiliary_mass, measure_univ]
  have hle : (1 / 9 : ℝ≥0∞) ≤ 1 := by norm_num
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_sub_of_le hle (by finiteness)]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]

/-- The corresponding attachment mass on the actual cactus region interior. -/
theorem interiorProduct_boxAttach_mass (e : G.edgeSet) :
    interiorProductLaw e (boxAttach e) = 8 / 9 := by
  rw [← map_interiorProductLaw e,
    Measure.map_apply (triangleReindex e).measurable MeasurableSet.of_discrete]
  rw [show (triangleReindex e) ⁻¹' boxAttach e = attachTwo from by
    rw [triangleReindex_eq_transportConfig]
    exact preimage_boxAttach e]
  exact triProduct_attachTwo_mass

/-- The actual enhanced-product probability of the full triangle random-region
stratum, including every exterior frontier coordinate. -/
theorem literalUpperLaw_region_triangle (e : G.edgeSet) :
    (literalUpperLaw : Measure (Configuration graph.edgeSet))
      {ω | region graph ω (baseSet e) = triangleSet e} =
    (((B e).exteriorMeasure literalUpperLaw : Measure (B e).Exterior)
      (frontierExterior (G := graph) (triangleSet e) (triangleSet_finite e))) *
      (8 / 9 : ℝ≥0∞) := by
  have hpre : {ω : Configuration graph.edgeSet | region graph ω (baseSet e) = triangleSet e} =
      (B e).splitEquiv ⁻¹'
        (frontierExterior (G := graph) (triangleSet e) (triangleSet_finite e) ×ˢ
          interiorConnectSet (G := graph) (triangleSet e) (triangleSet_finite e)
            (baseSet e)) := by
    ext ω
    change (region graph ω (baseSet e) = triangleSet e) ↔
      frontierSet (G := graph) (triangleSet e) (triangleSet_finite e)
          ((B e).splitEquiv ω).1 ∧
        interiorConnects (G := graph) (triangleSet e) (triangleSet_finite e)
          (baseSet e) ((B e).splitEquiv ω).2
    have hreg := FK.RandomClosedBoundary.region_eq_iff (G := graph)
      ((B e).splitEquiv ω) (base_subset_triangle e)
    rw [(B e).splitEquiv_apply, (B e).glue_split] at hreg
    exact hreg
  have hm : MeasurableSet
      (frontierExterior (G := graph) (triangleSet e) (triangleSet_finite e) ×ˢ
        interiorConnectSet (G := graph) (triangleSet e) (triangleSet_finite e)
          (baseSet e)) :=
    (measurableSet_frontierSet (G := graph) (triangleSet e)
      (triangleSet_finite e)).prod MeasurableSet.of_discrete
  rw [literalUpperLaw_eq_product, hpre,
    ← Measure.map_apply (B e).splitEquiv.measurable hm,
    (B e).map_splitEquiv_bernoulliProduct, Measure.prod_prod]
  rw [FK.EmptyCutset.exteriorMeasure_bernoulliProduct, interiorConnectSet_triangle]
  change _ * interiorProductLaw e (boxAttach e) = _ * (8 / 9 : ℝ≥0∞)
  rw [interiorProduct_boxAttach_mass]

/-- Exact one-block defect restoration.  Adding `4/207` times the genuine
exterior frontier mass to the free-FK stratum term gives the actual enhanced
product mass of that random-region stratum.  No statement is made about the
sum of defects on larger strata. -/
theorem triangle_stratum_defect (e : G.edgeSet) :
    stratumTerm (G := graph) (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) literalUpperLaw (baseSet e) (triangleVertices e) +
    (((B e).exteriorMeasure literalUpperLaw : Measure (B e).Exterior)
      (frontierExterior (G := graph) (triangleSet e) (triangleSet_finite e))) *
      (4 / 207 : ℝ≥0∞) =
    (literalUpperLaw : Measure (Configuration graph.edgeSet))
      {ω | region graph ω (baseSet e) = triangleSet e} := by
  rw [stratumTerm_triangle, literalUpperLaw_region_triangle, ← mul_add]
  congr 1
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]

/-- The one-block defect is strictly positive, not a vacuous identity at an
exterior-null frontier configuration. -/
theorem stratumTerm_lt_region_mass (e : G.edgeSet) :
    stratumTerm (G := graph) (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) literalUpperLaw (baseSet e) (triangleVertices e) <
    (literalUpperLaw : Measure (Configuration graph.edgeSet))
      {ω | region graph ω (baseSet e) = triangleSet e} := by
  let S := stratumTerm (G := graph) (q := 1 / 2) (p := (1 / 2 : NNReal))
    (by norm_num) (by norm_num) literalUpperLaw (baseSet e) (triangleVertices e)
  let D := (((B e).exteriorMeasure literalUpperLaw : Measure (B e).Exterior)
      (frontierExterior (G := graph) (triangleSet e) (triangleSet_finite e))) *
      (4 / 207 : ℝ≥0∞)
  have hD : 0 < D := by
    exact ENNReal.mul_pos (ne_of_gt (exterior_frontier_mass_pos e)) (by norm_num)
  have hS : S ≠ ∞ := by
    unfold S
    rw [stratumTerm_triangle]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (by finiteness)
  have hlt : S < S + D := by
    simpa only [add_zero] using ENNReal.add_lt_add_left hS hD
  exact hlt.trans_eq (triangle_stratum_defect e)

end

end FK.CactusTriangleBlock

#check @FK.CactusTriangleBlock.edge_cases
#print axioms FK.CactusTriangleBlock.edge_cases
#check @FK.CactusTriangleBlock.openConnected_triangle_iff
#print axioms FK.CactusTriangleBlock.openConnected_triangle_iff
#check @FK.CactusTriangleBlock.interiorConnectSet_triangle
#print axioms FK.CactusTriangleBlock.interiorConnectSet_triangle
#check @FK.CactusTriangleBlock.boxAttach_mass
#print axioms FK.CactusTriangleBlock.boxAttach_mass
#check @FK.CactusTriangleBlock.literalUpperLaw_eq_product
#print axioms FK.CactusTriangleBlock.literalUpperLaw_eq_product
#check @FK.CactusTriangleBlock.exteriorMeasure_literalUpperLaw
#print axioms FK.CactusTriangleBlock.exteriorMeasure_literalUpperLaw
#check @FK.CactusTriangleBlock.exterior_frontier_mass_pos
#print axioms FK.CactusTriangleBlock.exterior_frontier_mass_pos
#check @FK.CactusTriangleBlock.stratumTerm_triangle
#print axioms FK.CactusTriangleBlock.stratumTerm_triangle
#check @FK.CactusTriangleBlock.interiorProduct_boxAttach_mass
#print axioms FK.CactusTriangleBlock.interiorProduct_boxAttach_mass
#check @FK.CactusTriangleBlock.literalUpperLaw_region_triangle
#print axioms FK.CactusTriangleBlock.literalUpperLaw_region_triangle
#check @FK.CactusTriangleBlock.triangle_stratum_defect
#print axioms FK.CactusTriangleBlock.triangle_stratum_defect
#check @FK.CactusTriangleBlock.stratumTerm_lt_region_mass
#print axioms FK.CactusTriangleBlock.stratumTerm_lt_region_mass
