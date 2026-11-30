import FK.ExteriorSeparatedTrifurcation
import FK.FolnerSquareGrid

/-!
# Explicit comb encounter forests in centred square windows

A deterministic finite model exercising the non-isolated-forest, nominated-leaf,
and simultaneous-centre hypotheses of the marked-count theorem.  No probability
or percolation assertion is made here.
-/

open scoped Classical BigOperators ENNReal Topology
open Finset MeasureTheory Set Filter

namespace FK.BurtonKeane.CombEncounter

open FK.BurtonKeane.Folner
open FK.BurtonKeane.Folner.SquareGrid
open FK.BurtonKeane.ExteriorSeparatedTrifurcation

/-- Vertices of the explicit finite comb are precisely the points of a square. -/
abbrev Vertex (n : ℕ) := ↥(squareWindow n)

def vx {n : ℕ} (v : Vertex n) : ℤ := v.1.1
def vy {n : ℕ} (v : Vertex n) : ℤ := v.1.2

private lemma vx_bounds {n : ℕ} (v : Vertex n) :
    -(n : ℤ) ≤ vx v ∧ vx v ≤ (n : ℤ) := by
  have h := v.property
  simp only [squareWindow, mem_product] at h
  simpa only [coordWindow, Finset.mem_Icc, vx] using h.1

private lemma vy_bounds {n : ℕ} (v : Vertex n) :
    -(n : ℤ) ≤ vy v ∧ vy v ≤ (n : ℤ) := by
  have h := v.property
  simp only [squareWindow, mem_product] at h
  simpa only [coordWindow, Finset.mem_Icc, vy] using h.2

private def pt (n : ℕ) (x y : ℤ)
    (hx : -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ))
    (hy : -(n : ℤ) ≤ y ∧ y ≤ (n : ℤ)) : Vertex n :=
  ⟨(x, y), by simp only [squareWindow, coordWindow, mem_product, Finset.mem_Icc]; exact ⟨hx, hy⟩⟩

private def Vertical {n : ℕ} (v w : Vertex n) : Prop :=
  vx v = vx w ∧ (vy v + 1 = vy w ∨ vy w + 1 = vy v)

private def AxisEdge {n : ℕ} (v w : Vertex n) : Prop :=
  vy v = 0 ∧ vy w = 0 ∧ (vx v + 1 = vx w ∨ vx w + 1 = vx v)

/-- Vertical paths in all columns, joined by the horizontal path on the axis. -/
def comb (n : ℕ) : SimpleGraph (Vertex n) where
  Adj v w := Vertical v w ∨ AxisEdge v w
  symm := ⟨by
    rintro v w (h | h)
    · exact Or.inl ⟨h.1.symm, h.2.symm⟩
    · exact Or.inr ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨by
    rintro v (h | h)
    · rcases h with ⟨-, h | h⟩ <;> omega
    · rcases h with ⟨-, -, h | h⟩ <;> omega⟩

@[simp] theorem comb_adj {n : ℕ} {v w : Vertex n} :
    (comb n).Adj v w ↔ Vertical v w ∨ AxisEdge v w := Iff.rfl

/-- A walk crossing a set cut uses every edge which is the unique possible
 crossing edge. -/
theorem mem_edges_of_cut_walk {V : Type*} {G : SimpleGraph V}
    (S : Set V) (e : Sym2 V)
    (hcross : ∀ {a b : V}, G.Adj a b → a ∈ S → b ∉ S → s(a,b) = e) :
    ∀ {u v : V} (p : G.Walk u v), u ∈ S → v ∉ S → e ∈ p.edges := by
  intro u v p
  induction p with
  | nil => intro hu hv; exact (hv hu).elim
  | @cons a b c hab p ih =>
      intro hu hv
      by_cases hb : b ∈ S
      · exact List.mem_cons_of_mem _ (ih hb hv)
      · have he := hcross hab hu hb
        simp only [SimpleGraph.Walk.edges_cons, he, List.mem_cons, true_or]

/-- If `S` has only the edge `s(u,v)` crossing from `S` to its complement,
that edge is a bridge. -/
theorem isBridge_of_cut {V : Type*} {G : SimpleGraph V} {u v : V}
    (S : Set V) (hu : u ∈ S) (hv : v ∉ S)
    (hcross : ∀ {a b : V}, G.Adj a b → a ∈ S → b ∉ S → s(a,b) = s(u,v)) :
    G.IsBridge s(u,v) := by
  rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
  intro p
  exact mem_edges_of_cut_walk S s(u,v) hcross p hu hv

private lemma vertex_ext {n : ℕ} {v w : Vertex n}
    (hx : vx v = vx w) (hy : vy v = vy w) : v = w := by
  apply Subtype.ext
  exact Prod.ext hx hy

private lemma upper_vertical_bridge {n : ℕ} {v w : Vertex n}
    (hx : vx v = vx w) (hy : vy v + 1 = vy w) (h0 : 0 ≤ vy v) :
    (comb n).IsBridge s(v,w) := by
  have hb : (comb n).IsBridge s(w,v) := by
    apply isBridge_of_cut {a | vx a = vx v ∧ vy w ≤ vy a}
    · exact ⟨hx.symm, by omega⟩
    · simp only [Set.mem_ofPred_eq, not_and, not_le]
      intro _
      omega
    · intro a b hab ha hb
      simp only [Set.mem_ofPred_eq] at ha hb
      rcases hab with h | h
      · have hax : vx a = vx b := h.1
        have hbx : vx b = vx v := by rw [← hax, ha.1]
        have hby : vy b < vy w := by
          by_contra hn
          exact hb ⟨hbx, by omega⟩
        have hay : vy a = vy w := by rcases h.2 with h | h <;> omega
        have hvy : vy b = vy v := by rcases h.2 with h | h <;> omega
        have hae : a = w := vertex_ext (by rw [ha.1, hx]) hay
        have hbe : b = v := vertex_ext hbx hvy
        rw [hae, hbe]
      · exfalso
        rcases h with ⟨hay, -, -⟩
        omega
  simpa only [Sym2.eq_swap] using hb

private lemma lower_vertical_bridge {n : ℕ} {v w : Vertex n}
    (hx : vx v = vx w) (hy : vy v + 1 = vy w) (h0 : vy v < 0) :
    (comb n).IsBridge s(v,w) := by
  apply isBridge_of_cut {a | vx a = vx v ∧ vy a ≤ vy v}
  · exact ⟨rfl, le_rfl⟩
  · simp only [Set.mem_ofPred_eq, not_and, not_le]
    intro _
    omega
  · intro a b hab ha hb
    simp only [Set.mem_ofPred_eq] at ha hb
    rcases hab with h | h
    · have hax : vx a = vx b := h.1
      have hbx : vx b = vx v := by rw [← hax, ha.1]
      have hby : vy v < vy b := by
        by_contra hn
        exact hb ⟨hbx, by omega⟩
      have hay : vy a = vy v := by rcases h.2 with h | h <;> omega
      have hvy : vy b = vy w := by rcases h.2 with h | h <;> omega
      have hae : a = v := vertex_ext ha.1 hay
      have hbe : b = w := vertex_ext (by rw [hbx, hx]) hvy
      rw [hae, hbe]
    · exfalso
      rcases h with ⟨hay, -, -⟩
      omega

private lemma vertical_bridge_up {n : ℕ} {v w : Vertex n}
    (hx : vx v = vx w) (hy : vy v + 1 = vy w) :
    (comb n).IsBridge s(v,w) := by
  by_cases h0 : 0 ≤ vy v
  · exact upper_vertical_bridge hx hy h0
  · exact lower_vertical_bridge hx hy (by omega)

private lemma axis_bridge_right {n : ℕ} {v w : Vertex n}
    (hyv : vy v = 0) (hyw : vy w = 0) (hx : vx v + 1 = vx w) :
    (comb n).IsBridge s(v,w) := by
  have hb : (comb n).IsBridge s(w,v) := by
    apply isBridge_of_cut {a | vx w ≤ vx a}
    · change vx w ≤ vx w
      exact le_rfl
    · simp only [Set.mem_ofPred_eq, not_le]
      omega
    · intro a b hab ha hb
      simp only [Set.mem_ofPred_eq, not_le] at ha hb
      rcases hab with h | h
      · exfalso
        rw [h.1] at ha
        exact (by omega : False)
      · rcases h with ⟨hay, hby, hxab⟩
        have hax : vx a = vx w := by omega
        have hbx : vx b = vx v := by omega
        have hae : a = w := vertex_ext hax (hay.trans hyw.symm)
        have hbe : b = v := vertex_ext hbx (hby.trans hyv.symm)
        rw [hae, hbe]
  simpa only [Sym2.eq_swap] using hb

/-- Every comb edge is genuinely an ambient bridge. -/
theorem isBridge_comb {n : ℕ} {v w : Vertex n} (h : (comb n).Adj v w) :
    (comb n).IsBridge s(v,w) := by
  rcases h with h | h
  · rcases h with ⟨hx, hy | hy⟩
    · exact vertical_bridge_up hx hy
    · simpa only [Sym2.eq_swap] using vertical_bridge_up hx.symm hy
  · rcases h with ⟨hyv, hyw, hx | hx⟩
    · exact axis_bridge_right hyv hyw hx
    · simpa only [Sym2.eq_swap] using axis_bridge_right hyw hyv hx

/-- The explicit comb is acyclic. -/
theorem isAcyclic_comb (n : ℕ) : (comb n).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  exact fun _ _ h => isBridge_comb h

private def up {n : ℕ} (v : Vertex n) (h : vy v < (n : ℤ)) : Vertex n :=
  pt n (vx v) (vy v + 1) (vx_bounds v) ⟨by have := vy_bounds v; omega, h⟩

private def down {n : ℕ} (v : Vertex n) (h : -(n : ℤ) < vy v) : Vertex n :=
  pt n (vx v) (vy v - 1) (vx_bounds v) ⟨by have := vy_bounds v; omega, by have := vy_bounds v; omega⟩

private def right {n : ℕ} (v : Vertex n) (h : vx v < (n : ℤ)) : Vertex n :=
  pt n (vx v + 1) (vy v) ⟨by have := vx_bounds v; omega, by have := vx_bounds v; omega⟩ (vy_bounds v)

private def left {n : ℕ} (v : Vertex n) (h : -(n : ℤ) < vx v) : Vertex n :=
  pt n (vx v - 1) (vy v) ⟨by have := vx_bounds v; omega, by have := vx_bounds v; omega⟩ (vy_bounds v)

@[simp] private lemma vx_pt (n : ℕ) (x y : ℤ) (hx hy) : vx (pt n x y hx hy) = x := rfl
@[simp] private lemma vy_pt (n : ℕ) (x y : ℤ) (hx hy) : vy (pt n x y hx hy) = y := rfl

private lemma adj_up {n : ℕ} (v : Vertex n) (h : vy v < (n : ℤ)) :
    (comb n).Adj v (up v h) := Or.inl ⟨rfl, Or.inl rfl⟩

private lemma adj_down {n : ℕ} (v : Vertex n) (h : -(n : ℤ) < vy v) :
    (comb n).Adj v (down v h) := Or.inl ⟨rfl, Or.inr (by change vy v - 1 + 1 = vy v; omega)⟩

private lemma adj_right {n : ℕ} (v : Vertex n) (h : vx v < (n : ℤ)) (hy : vy v = 0) :
    (comb n).Adj v (right v h) := Or.inr ⟨hy, by change vy v = 0; exact hy, Or.inl rfl⟩

private lemma adj_left {n : ℕ} (v : Vertex n) (h : -(n : ℤ) < vx v) (hy : vy v = 0) :
    (comb n).Adj v (left v h) := Or.inr ⟨hy, by change vy v = 0; exact hy, Or.inr (by change vx v - 1 + 1 = vx v; omega)⟩

private lemma three_le_degree_of_distinct_adj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (v a b c : V)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ G.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · rw [SimpleGraph.mem_neighborFinset]; exact hva
    · rw [SimpleGraph.mem_neighborFinset]; exact hvb
    · rw [SimpleGraph.mem_neighborFinset]; exact hvc
  have hcard := Finset.card_le_card hsub
  simpa [hab, hac, hbc] using hcard

private lemma two_le_degree_of_interior_y {n : ℕ} (v : Vertex n)
    (hlo : -(n : ℤ) < vy v) (hhi : vy v < (n : ℤ)) : 2 ≤ (comb n).degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : ({up v hhi, down v hlo} : Finset (Vertex n)) ⊆
      (comb n).neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [SimpleGraph.mem_neighborFinset]; exact adj_up v hhi
    · rw [SimpleGraph.mem_neighborFinset]; exact adj_down v hlo
  have hne : up v hhi ≠ down v hlo := by
    intro h
    have hc := congrArg vy h
    simp only [up, down, vy_pt] at hc
    omega
  have hcard := Finset.card_le_card hsub
  simpa [hne] using hcard

/-- No vertex is isolated when the square is nontrivial. -/
theorem degree_pos_comb {n : ℕ} (hn : 1 ≤ n) (v : Vertex n) :
    0 < (comb n).degree v := by
  by_cases hhi : vy v < (n : ℤ)
  · exact (adj_up v hhi).degree_pos_left
  · have hb := vy_bounds v
    have hnZ : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have hlo : -(n : ℤ) < vy v := by omega
    exact (adj_down v hlo).degree_pos_left

/-- Every axis vertex has at least three comb neighbours. -/
theorem three_le_degree_comb_of_axis {n : ℕ} (hn : 1 ≤ n) (v : Vertex n)
    (hy : vy v = 0) : 3 ≤ (comb n).degree v := by
  have hnZ : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hyhi : vy v < (n : ℤ) := by omega
  have hylo : -(n : ℤ) < vy v := by omega
  by_cases hxhi : vx v < (n : ℤ)
  · apply three_le_degree_of_distinct_adj (comb n) v (up v hyhi) (down v hylo)
      (right v hxhi) (adj_up v hyhi) (adj_down v hylo) (adj_right v hxhi hy)
    · intro h; have hc := congrArg vy h; simp only [up, down, vy_pt] at hc; omega
    · intro h; have hc := congrArg vx h; simp only [up, right, vx_pt] at hc; omega
    · intro h; have hc := congrArg vx h; simp only [down, right, vx_pt] at hc; omega
  · have hxlo : -(n : ℤ) < vx v := by have hb := vx_bounds v; omega
    apply three_le_degree_of_distinct_adj (comb n) v (up v hyhi) (down v hylo)
      (left v hxlo) (adj_up v hyhi) (adj_down v hylo) (adj_left v hxlo hy)
    · intro h; have hc := congrArg vy h; simp only [up, down, vy_pt] at hc; omega
    · intro h; have hc := congrArg vx h; simp only [up, left, vx_pt] at hc; omega
    · intro h; have hc := congrArg vx h; simp only [down, left, vx_pt] at hc; omega

/-- The nominated leaf boundary, as a finset of the square subtype. -/
def boundaryVertices (n : ℕ) : Finset (Vertex n) :=
  (squareWindow n).attach.filter (fun v => v.1 ∈ squareBoundary n)

instance nonemptyVertex (n : ℕ) : Nonempty (Vertex n) :=
  ⟨⟨(0, 0), by simp [squareWindow, coordWindow]⟩⟩

private lemma leaves_on_top_or_bottom {n : ℕ} (hn : 1 ≤ n) (v : Vertex n)
    (hdeg : (comb n).degree v = 1) : v.1 ∈ squareBoundary n := by
  by_cases hy : vy v ∈ sideCoordinates n
  · rw [squareBoundary]
    apply Finset.mem_union_right
    exact Finset.mem_product.mpr
      ⟨by simpa only [coordWindow, Finset.mem_Icc, vx] using vx_bounds v, hy⟩
  · exfalso
    have hb := vy_bounds v
    have hy' : ¬(vy v = -(n : ℤ) ∨ vy v = (n : ℤ)) := by
      simpa only [sideCoordinates, Finset.mem_insert, Finset.mem_singleton] using hy
    have hlo : -(n : ℤ) < vy v := by
      have hne := fun h => hy' (Or.inl h)
      omega
    have hhi : vy v < (n : ℤ) := by
      have hne := fun h => hy' (Or.inr h)
      omega
    have htwo := two_le_degree_of_interior_y v hlo hhi
    omega

/-- All comb leaves are contained in the actual four-side square boundary. -/
theorem leaves_mem_boundaryVertices {n : ℕ} (hn : 1 ≤ n) (v : Vertex n)
    (hdeg : (comb n).degree v = 1) : v ∈ boundaryVertices n := by
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_attach _ _, leaves_on_top_or_bottom hn v hdeg⟩

@[simp] theorem card_boundaryVertices (n : ℕ) :
    (boundaryVertices n).card = (squareBoundary n).card := by
  classical
  apply Finset.card_bij (fun v _ => v.1)
  · intro v hv
    exact (Finset.mem_filter.mp hv).2
  · intro v _ w _ h
    exact Subtype.ext h
  · intro z hz
    have hzw : z ∈ squareWindow n := squareBoundary_subset_squareWindow n hz
    refine ⟨⟨z, hzw⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hz⟩

/-- The existing multi-centre forest theorem, fully instantiated by the comb. -/
theorem markedCount_comb {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 1 ≤ n)
    (A : Vertex n → Set Ω)
    (haxis : ∀ ω v, ω ∈ A v → vy v = 0) (ω : Ω) :
    markedCount A Finset.univ ω ≤ (boundaryVertices n).card := by
  classical
  exact TreeCounting.markedCount_le_of_encounterForest A (fun _ => comb n)
    (fun _ => isAcyclic_comb n) (fun _ => degree_pos_comb hn)
    Finset.univ (boundaryVertices n) (fun _ => leaves_mem_boundaryVertices hn)
    (fun _η v _hF hmark => three_le_degree_comb_of_axis hn v (haxis _η v hmark)) ω

/-- Restriction of global events to the square subtype. -/
def restrictEvents {Ω : Type*} (A : (ℤ × ℤ) → Set Ω) (n : ℕ) : Vertex n → Set Ω :=
  fun v => A v.1

private lemma markedCount_restrictEvents {Ω : Type*} [MeasurableSpace Ω]
    (A : (ℤ × ℤ) → Set Ω) (n : ℕ) (ω : Ω) :
    markedCount (restrictEvents A n) Finset.univ ω =
      markedCount A (squareWindow n) ω := by
  classical
  unfold markedCount
  apply Finset.card_bij (fun v _ => v.1)
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨-, hv⟩
    apply Finset.mem_filter.mpr
    refine ⟨v.property, ?_⟩
    exact hv
  · intro v _ w _ h
    exact Subtype.ext h
  · intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzw, hz⟩
    refine ⟨⟨z, hzw⟩, ?_, rfl⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, hz⟩

/-- Global form: axis-supported marked events have the true square-perimeter bound. -/
theorem markedCount_le_squareBoundary {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 1 ≤ n) (A : (ℤ × ℤ) → Set Ω)
    (haxis : ∀ ω v, ω ∈ A v → v.2 = 0) (ω : Ω) :
    markedCount A (squareWindow n) ω ≤ (squareBoundary n).card := by
  rw [← markedCount_restrictEvents A n ω, ← card_boundaryVertices n]
  apply markedCount_comb hn (restrictEvents A n)
  intro η v h
  exact haxis η v.1 h

/-- Affine form needed by the public square Følner theorem. -/
theorem markedCount_le_eight_mul_add_four {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 1 ≤ n) (A : (ℤ × ℤ) → Set Ω)
    (haxis : ∀ ω v, ω ∈ A v → v.2 = 0) (ω : Ω) :
    markedCount A (squareWindow n) ω ≤ 8 * n + 4 :=
  (markedCount_le_squareBoundary hn A haxis ω).trans (card_squareBoundary_le n)

private lemma markedCount_zero_window_le {Ω : Type*} [MeasurableSpace Ω]
    (A : (ℤ × ℤ) → Set Ω) (ω : Ω) :
    markedCount A (squareWindow 0) ω ≤ 4 := by
  unfold markedCount
  have h := card_filter_le (squareWindow 0) (fun v => ω ∈ A v)
  simpa using h.trans (by decide : (squareWindow 0).card ≤ 4)

/-- All windows, including the degenerate one-point window, have the affine bound. -/
theorem markedCount_axis_le_all_windows {Ω : Type*} [MeasurableSpace Ω]
    (A : (ℤ × ℤ) → Set Ω) (haxis : ∀ ω v, ω ∈ A v → v.2 = 0)
    (n : ℕ) (ω : Ω) : markedCount A (squareWindow n) ω ≤ 8 * n + 4 := by
  by_cases hn : n = 0
  · subst n
    exact markedCount_zero_window_le A ω
  · exact markedCount_le_eight_mul_add_four (Nat.one_le_iff_ne_zero.mpr hn) A haxis ω

/-- The public square-Følner zero-density theorem instantiated by the new forest. -/
theorem homogeneous_axis_event_root_mass_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {root : ℤ × ℤ}
    (E : HomogeneousEvents Ω (ℤ × ℤ) μ root)
    (haxis : ∀ ω v, ω ∈ E.event v → v.2 = 0) : μ (E.event root) = 0 := by
  apply HomogeneousEvents.measure_root_eq_zero_of_square_perimeter_bound E
  intro n ω
  exact markedCount_axis_le_all_windows E.event haxis n ω

/-- The comb is exactly the canonical forest of its ambient bridges. -/
theorem bridgeSubgraph_comb (n : ℕ) : bridgeSubgraph (comb n) = comb n := by
  ext v w
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, isBridge_comb h⟩

/-- Every axis centre has three explicitly nominated, genuinely separated arms. -/
def threeBridgeArms_comb_of_axis {n : ℕ} (hn : 1 ≤ n) (v : Vertex n)
    (hy : vy v = 0) : ThreeBridgeArms (comb n) v := by
  have hnZ : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hyhi : vy v < (n : ℤ) := by omega
  have hylo : -(n : ℤ) < vy v := by omega
  by_cases hxhi : vx v < (n : ℤ)
  · apply ThreeBridgeArms.of_isAcyclic (isAcyclic_comb n)
      (adj_up v hyhi) (adj_down v hylo) (adj_right v hxhi hy)
    · intro h; have hc := congrArg vy h; simp only [up, down, vy_pt] at hc; omega
    · intro h; have hc := congrArg vx h; simp only [up, right, vx_pt] at hc; omega
    · intro h; have hc := congrArg vx h; simp only [down, right, vx_pt] at hc; omega
  · have hxlo : -(n : ℤ) < vx v := by have hb := vx_bounds v; omega
    apply ThreeBridgeArms.of_isAcyclic (isAcyclic_comb n)
      (adj_up v hyhi) (adj_down v hylo) (adj_left v hxlo hy)
    · intro h; have hc := congrArg vy h; simp only [up, down, vy_pt] at hc; omega
    · intro h; have hc := congrArg vx h; simp only [up, left, vx_pt] at hc; omega
    · intro h; have hc := congrArg vx h; simp only [down, left, vx_pt] at hc; omega

end FK.BurtonKeane.CombEncounter
