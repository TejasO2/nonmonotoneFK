import FK.GridSquareCellRepair
import FK.OrdinaryNestedGluing

/-!
# Exterior-wired cell duals of all positive rectangular grid patches

A rectangle indexed by `m,n` has `m+1` by `n+1` interior cells.  The primal
patch contains every grid vertex and every horizontal or vertical grid edge
in that rectangle.  Its spherical face type has one vertex for every interior
cell together with one exterior vertex.  A later construction splits the
exterior vertex into distinct cells indexed by the boundary edges and wires
exactly those cells.
-/

attribute [local instance] Classical.propDecidable

namespace FK.PlaneTopology.GridRectangleCellRepair

open Set
open scoped Classical BigOperators
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid
open FK.Finite.PlaneMatroid.Cellular
open FK.FinitePlane
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence

/-- Primal vertices of the `(m+1) × (n+1)` cell rectangle. -/
abbrev Vertex (m n : ℕ) := Fin (m+2) × Fin (n+2)

/-- Interior cells of the rectangle. -/
abbrev Cell (m n : ℕ) := Fin (m+1) × Fin (n+1)

/-- Horizontal and vertical primal grid edges. -/
abbrev Edge (m n : ℕ) :=
  (Fin (m+1) × Fin (n+2)) ⊕ (Fin (m+2) × Fin (n+1))

/-- Interior cells together with one spherical exterior face. -/
abbrev Face (m n : ℕ) := Option (Cell m n)

/-- The face below a horizontal edge, or the exterior face on the bottom. -/
def horizontalLower {m n : ℕ} (i : Fin (m+1)) (j : Fin (n+2)) : Face m n :=
  if h : j.val = 0 then none else some (i, ⟨j.val - 1, by omega⟩)

/-- The face above a horizontal edge, or the exterior face on the top. -/
def horizontalUpper {m n : ℕ} (i : Fin (m+1)) (j : Fin (n+2)) : Face m n :=
  if h : j.val = n+1 then none else some (i, ⟨j.val, by omega⟩)

/-- The face left of a vertical edge, or the exterior face on the left. -/
def verticalLeft {m n : ℕ} (i : Fin (m+2)) (j : Fin (n+1)) : Face m n :=
  if h : i.val = 0 then none else some (⟨i.val - 1, by omega⟩, j)

/-- The face right of a vertical edge, or the exterior face on the right. -/
def verticalRight {m n : ℕ} (i : Fin (m+2)) (j : Fin (n+1)) : Face m n :=
  if h : i.val = m+1 then none else some (⟨i.val, by omega⟩, j)

/-- The actual spherical cell pair of a finite rectangular grid patch. -/
def rectanglePair (m n : ℕ) : LabelledDualPair where
  Vertex := Vertex m n
  Face := Face m n
  Edge := Edge m n
  source
    | Sum.inl (i,j) => (i.castSucc, j)
    | Sum.inr (i,j) => (i, j.castSucc)
  target
    | Sum.inl (i,j) => (i.succ, j)
    | Sum.inr (i,j) => (i, j.succ)
  dualSource
    | Sum.inl (i,j) => horizontalLower i j
    | Sum.inr (i,j) => verticalLeft i j
  dualTarget
    | Sum.inl (i,j) => horizontalUpper i j
    | Sum.inr (i,j) => verticalRight i j

/-- Transparent form of the primal graph, useful for dependent rewrites. -/
abbrev rectanglePrimal (m n : ℕ) : LabelledMultigraph where
  Vertex := Vertex m n
  Edge := Edge m n
  source
    | Sum.inl (i,j) => (i.castSucc, j)
    | Sum.inr (i,j) => (i, j.castSucc)
  target
    | Sum.inl (i,j) => (i.succ, j)
    | Sum.inr (i,j) => (i, j.succ)

/-- Transparent form of the face-dual graph, useful for dependent rewrites. -/
abbrev rectangleDual (m n : ℕ) : LabelledMultigraph where
  Vertex := Face m n
  Edge := Edge m n
  source
    | Sum.inl (i,j) => horizontalLower i j
    | Sum.inr (i,j) => verticalLeft i j
  target
    | Sum.inl (i,j) => horizontalUpper i j
    | Sum.inr (i,j) => verticalRight i j

/-- A horizontal edge gives an open adjacency in the primal patch. -/
lemma primal_adj_horizontal {m n : ℕ} (i : Fin (m+1)) (j : Fin (n+2)) :
    ((rectanglePair m n).primal.connectionGraph
      (rectanglePair m n).primal.freeBoundary
      (rectanglePair m n).primal.allOpen).Adj
      (i.castSucc, j) (i.succ, j) := by
  refine ⟨?_, Or.inr ⟨Sum.inl (i,j), rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
  intro h
  have hv := congrArg (fun v : Vertex m n => v.1.val) h
  simp at hv

/-- A vertical edge gives an open adjacency in the primal patch. -/
lemma primal_adj_vertical {m n : ℕ} (i : Fin (m+2)) (j : Fin (n+1)) :
    ((rectanglePair m n).primal.connectionGraph
      (rectanglePair m n).primal.freeBoundary
      (rectanglePair m n).primal.allOpen).Adj
      (i, j.castSucc) (i, j.succ) := by
  refine ⟨?_, Or.inr ⟨Sum.inr (i,j), rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
  intro h
  have hv := congrArg (fun v : Vertex m n => v.2.val) h
  simp at hv

/-- Horizontal primal paths from the left side. -/
lemma primal_reachable_horizontal {m n : ℕ} (j : Fin (n+2)) :
    ∀ i : Fin (m+2),
      ((rectanglePair m n).primal.connectionGraph
        (rectanglePair m n).primal.freeBoundary
        (rectanglePair m n).primal.allOpen).Reachable (0,j) (i,j) := by
  intro i
  induction i using Fin.induction with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ i ih => exact ih.trans (primal_adj_horizontal i j).reachable

/-- Vertical primal paths from the bottom side. -/
lemma primal_reachable_vertical {m n : ℕ} (i : Fin (m+2)) :
    ∀ j : Fin (n+2),
      ((rectanglePair m n).primal.connectionGraph
        (rectanglePair m n).primal.freeBoundary
        (rectanglePair m n).primal.allOpen).Reachable (i,0) (i,j) := by
  intro j
  induction j using Fin.induction with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ j ih => exact ih.trans (primal_adj_vertical i j).reachable

/-- The full rectangular primal grid is connected. -/
theorem primal_preconnected (m n : ℕ) :
    ((rectanglePair m n).primal.connectionGraph
      (rectanglePair m n).primal.freeBoundary
      (rectanglePair m n).primal.allOpen).Preconnected := by
  intro u v
  have hu : ((rectanglePair m n).primal.connectionGraph
      (rectanglePair m n).primal.freeBoundary
      (rectanglePair m n).primal.allOpen).Reachable (0,0) u :=
    (primal_reachable_horizontal (m := m) (n := n) 0 u.1).trans
      (primal_reachable_vertical u.1 u.2)
  have hv : ((rectanglePair m n).primal.connectionGraph
      (rectanglePair m n).primal.freeBoundary
      (rectanglePair m n).primal.allOpen).Reachable (0,0) v :=
    (primal_reachable_horizontal (m := m) (n := n) 0 v.1).trans
      (primal_reachable_vertical v.1 v.2)
  exact hu.symm.trans hv

/-- An internal vertical grid edge joins horizontally adjacent cells. -/
lemma dual_adj_horizontal_cells {m n : ℕ} (i : Fin m) (j : Fin (n+1)) :
    ((rectanglePair m n).faceDual.connectionGraph
      (rectanglePair m n).faceDual.freeBoundary
      (rectanglePair m n).faceDual.allOpen).Adj
      (some (i.castSucc, j)) (some (i.succ, j)) := by
  refine ⟨?_, Or.inr ⟨Sum.inr (i.succ.castSucc, j), rfl, Or.inl ⟨?_, ?_⟩⟩⟩
  · intro h
    have hi : i.castSucc = i.succ := congrArg Prod.fst (Option.some.inj h)
    have hv := congrArg Fin.val hi
    simp at hv
  · change verticalLeft i.succ.castSucc j = some (i.castSucc, j)
    rw [verticalLeft, dif_neg (by change i.val + 1 ≠ 0; omega)]
    congr 2
  · change verticalRight i.succ.castSucc j = some (i.succ, j)
    rw [verticalRight, dif_neg (by change i.val + 1 ≠ m + 1; omega)]
    congr 2

/-- An internal horizontal grid edge joins vertically adjacent cells. -/
lemma dual_adj_vertical_cells {m n : ℕ} (i : Fin (m+1)) (j : Fin n) :
    ((rectanglePair m n).faceDual.connectionGraph
      (rectanglePair m n).faceDual.freeBoundary
      (rectanglePair m n).faceDual.allOpen).Adj
      (some (i, j.castSucc)) (some (i, j.succ)) := by
  refine ⟨?_, Or.inr ⟨Sum.inl (i, j.succ.castSucc), rfl, Or.inl ⟨?_, ?_⟩⟩⟩
  · intro h
    have hj : j.castSucc = j.succ := congrArg Prod.snd (Option.some.inj h)
    have hv := congrArg Fin.val hj
    simp at hv
  · change horizontalLower i j.succ.castSucc = some (i, j.castSucc)
    rw [horizontalLower, dif_neg (by change j.val + 1 ≠ 0; omega)]
    congr 2
  · change horizontalUpper i j.succ.castSucc = some (i, j.succ)
    rw [horizontalUpper, dif_neg (by change j.val + 1 ≠ n + 1; omega)]
    congr 2

/-- A bottom edge joins the exterior face to any bottom-row cell. -/
lemma dual_adj_exterior_bottom {m n : ℕ} (i : Fin (m+1)) :
    ((rectanglePair m n).faceDual.connectionGraph
      (rectanglePair m n).faceDual.freeBoundary
      (rectanglePair m n).faceDual.allOpen).Adj
      (none : Face m n) (some (i,0)) := by
  refine ⟨?_, Or.inr ⟨Sum.inl (i,0), rfl, Or.inl ⟨?_, ?_⟩⟩⟩
  · change (none : Face m n) ≠ some (i,0)
    simp
  · change horizontalLower i 0 = none
    simp [horizontalLower]
  · change horizontalUpper i 0 = some (i,0)
    simp [horizontalUpper]

/-- Horizontal paths in the interior cell grid. -/
lemma dual_reachable_horizontal {m n : ℕ} (j : Fin (n+1)) :
    ∀ i : Fin (m+1),
      ((rectanglePair m n).faceDual.connectionGraph
        (rectanglePair m n).faceDual.freeBoundary
        (rectanglePair m n).faceDual.allOpen).Reachable
        (some (0,j)) (some (i,j)) := by
  intro i
  induction i using Fin.induction with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ i ih => exact ih.trans (dual_adj_horizontal_cells i j).reachable

/-- Vertical paths in the interior cell grid. -/
lemma dual_reachable_vertical {m n : ℕ} (i : Fin (m+1)) :
    ∀ j : Fin (n+1),
      ((rectanglePair m n).faceDual.connectionGraph
        (rectanglePair m n).faceDual.freeBoundary
        (rectanglePair m n).faceDual.allOpen).Reachable
        (some (i,0)) (some (i,j)) := by
  intro j
  induction j using Fin.induction with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ j ih => exact ih.trans (dual_adj_vertical_cells i j).reachable

/-- The spherical face dual is connected, including its exterior face. -/
theorem dual_preconnected (m n : ℕ) :
    ((rectanglePair m n).faceDual.connectionGraph
      (rectanglePair m n).faceDual.freeBoundary
      (rectanglePair m n).faceDual.allOpen).Preconnected := by
  let G := (rectanglePair m n).faceDual.connectionGraph
    (rectanglePair m n).faceDual.freeBoundary (rectanglePair m n).faceDual.allOpen
  have toOrigin (u : Face m n) : G.Reachable u (some (0,0)) := by
    cases u with
    | none => exact (dual_adj_exterior_bottom (m := m) (n := n) 0).reachable
    | some c =>
        exact ((dual_reachable_horizontal (m := m) (n := n) 0 c.1).trans
          (dual_reachable_vertical c.1 c.2)).symm
  intro u v
  exact (toOrigin u).trans (toOrigin v).symm

/-- Euler's count for the actual rectangular cell complex. -/
theorem card_faces_add_vertices (m n : ℕ) :
    Fintype.card (Face m n) + Fintype.card (Vertex m n) =
      Fintype.card (Edge m n) + 2 := by
  simp only [Face, Vertex, Cell, Edge, Fintype.card_option, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_fin]
  ring

end FK.PlaneTopology.GridRectangleCellRepair

namespace FK.PlaneTopology.GridRectangleCellRepair

open Set
open scoped Classical BigOperators
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid
open FK.Finite.PlaneMatroid.Cellular
open FK.FinitePlane

/-- The bottom side of an interior cell. -/
def bottomSide {m n : ℕ} (c : Cell m n) : Edge m n :=
  Sum.inl (c.1, c.2.castSucc)

/-- The top side of an interior cell. -/
def topSide {m n : ℕ} (c : Cell m n) : Edge m n :=
  Sum.inl (c.1, c.2.succ)

/-- The left side of an interior cell. -/
def leftSide {m n : ℕ} (c : Cell m n) : Edge m n :=
  Sum.inr (c.1.castSucc, c.2)

/-- The right side of an interior cell. -/
def rightSide {m n : ℕ} (c : Cell m n) : Edge m n :=
  Sum.inr (c.1.succ, c.2)

lemma horizontalLower_eq_some_iff {m n : ℕ} {i : Fin (m+1)} {j : Fin (n+2)}
    {c : Cell m n} :
    horizontalLower i j = some c ↔ i = c.1 ∧ j.val = c.2.val + 1 := by
  unfold horizontalLower
  by_cases h : j.val = 0
  · rw [dif_pos h]
    constructor
    · intro heq
      contradiction
    · rintro ⟨-, hj⟩
      omega
  · rw [dif_neg h]
    constructor
    · intro heq
      have hc := Option.some.inj heq
      have hi : i = c.1 := congrArg Prod.fst hc
      have hj := congrArg (fun x : Cell m n => x.2.val) hc
      exact ⟨hi, by change j.val - 1 = c.2.val at hj; omega⟩
    · rintro ⟨hi, hj⟩
      subst i
      apply congrArg some
      apply Prod.ext (y := c)
      · rfl
      · apply Fin.ext
        change j.val - 1 = c.2.val
        omega

lemma horizontalUpper_eq_some_iff {m n : ℕ} {i : Fin (m+1)} {j : Fin (n+2)}
    {c : Cell m n} :
    horizontalUpper i j = some c ↔ i = c.1 ∧ j.val = c.2.val := by
  unfold horizontalUpper
  by_cases h : j.val = n+1
  · rw [dif_pos h]
    constructor
    · intro heq
      contradiction
    · rintro ⟨-, hj⟩
      have hc := c.2.isLt
      omega
  · rw [dif_neg h]
    constructor
    · intro heq
      have hc := Option.some.inj heq
      have hi : i = c.1 := congrArg Prod.fst hc
      have hj := congrArg (fun x : Cell m n => x.2.val) hc
      exact ⟨hi, hj⟩
    · rintro ⟨hi, hj⟩
      subst i
      apply congrArg some
      apply Prod.ext (y := c)
      · rfl
      · apply Fin.ext
        exact hj

lemma verticalLeft_eq_some_iff {m n : ℕ} {i : Fin (m+2)} {j : Fin (n+1)}
    {c : Cell m n} :
    verticalLeft i j = some c ↔ i.val = c.1.val + 1 ∧ j = c.2 := by
  unfold verticalLeft
  by_cases h : i.val = 0
  · rw [dif_pos h]
    constructor
    · intro heq
      contradiction
    · rintro ⟨hi, -⟩
      omega
  · rw [dif_neg h]
    constructor
    · intro heq
      have hc := Option.some.inj heq
      have hi := congrArg (fun x : Cell m n => x.1.val) hc
      have hj : j = c.2 := congrArg Prod.snd hc
      exact ⟨by change i.val - 1 = c.1.val at hi; omega, hj⟩
    · rintro ⟨hi, hj⟩
      subst j
      apply congrArg some
      apply Prod.ext (y := c)
      · apply Fin.ext
        change i.val - 1 = c.1.val
        omega
      · rfl

lemma verticalRight_eq_some_iff {m n : ℕ} {i : Fin (m+2)} {j : Fin (n+1)}
    {c : Cell m n} :
    verticalRight i j = some c ↔ i.val = c.1.val ∧ j = c.2 := by
  unfold verticalRight
  by_cases h : i.val = m+1
  · rw [dif_pos h]
    constructor
    · intro heq
      contradiction
    · rintro ⟨hi, -⟩
      have hc := c.1.isLt
      omega
  · rw [dif_neg h]
    constructor
    · intro heq
      have hc := Option.some.inj heq
      have hi := congrArg (fun x : Cell m n => x.1.val) hc
      have hj : j = c.2 := congrArg Prod.snd hc
      exact ⟨hi, hj⟩
    · rintro ⟨hi, hj⟩
      subst j
      apply congrArg some
      apply Prod.ext (y := c)
      · apply Fin.ext
        exact hi
      · rfl

/-- The mod-two sum of the four side edges of an interior cell. -/
def cellBoundaryChain {m n : ℕ} (c : Cell m n) : Edge m n → F2 :=
  Pi.single (bottomSide c) 1 + Pi.single (topSide c) 1 +
    Pi.single (leftSide c) 1 + Pi.single (rightSide c) 1

/-- The face coboundary of one interior cell is exactly its four-side chain. -/
lemma coboundary_single_some {m n : ℕ} (c : Cell m n) :
    coboundary (rectangleDual m n) (Pi.single (some c) 1) =
      cellBoundaryChain c := by
  funext e
  cases e with
  | inl e =>
      rcases e with ⟨i,j⟩
      rw [coboundary_apply]
      simp only [Pi.single_apply]
      change (if horizontalLower i j = some c then (1 : F2) else 0) +
        (if horizontalUpper i j = some c then (1 : F2) else 0) = _
      simp only [horizontalLower_eq_some_iff, horizontalUpper_eq_some_iff]
      by_cases hi : i = c.1 <;>
        by_cases hb : j.val = c.2.val <;>
        by_cases ht : j.val = c.2.val + 1 <;>
        simp [cellBoundaryChain, bottomSide, topSide, leftSide, rightSide,
          Pi.single_apply, Fin.ext_iff, hi, hb, ht] at *
  | inr e =>
      rcases e with ⟨i,j⟩
      rw [coboundary_apply]
      simp only [Pi.single_apply]
      change (if verticalLeft i j = some c then (1 : F2) else 0) +
        (if verticalRight i j = some c then (1 : F2) else 0) = _
      simp only [verticalLeft_eq_some_iff, verticalRight_eq_some_iff]
      by_cases hj : j = c.2 <;>
        by_cases hl : i.val = c.1.val + 1 <;>
        by_cases hr : i.val = c.1.val <;>
        simp [cellBoundaryChain, bottomSide, topSide, leftSide, rightSide,
          Pi.single_apply, Fin.ext_iff, hj, hl, hr] at *

end FK.PlaneTopology.GridRectangleCellRepair

namespace FK.PlaneTopology.GridRectangleCellRepair

open scoped Classical BigOperators
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid.Cellular

/-- The boundary of one singleton chain, proved directly for the rectangle's
concrete edge type (and hence with its actual decidable-equality instance). -/
lemma rectangle_boundary_single {m n : ℕ} (e : Edge m n) :
    boundary (rectanglePrimal m n) (Pi.single e 1) =
      Pi.single ((rectanglePrimal m n).source e) 1 +
        Pi.single ((rectanglePrimal m n).target e) 1 := by
  funext v
  rw [boundary_apply]
  rw [Finset.sum_eq_single e]
  · simp [Pi.single_apply]
  · intro a _ ha
    simp [Pi.single_apply, ha]
  · simp

/-- The four-side boundary chain of an interior cell is a cycle. -/
theorem boundary_cellBoundaryChain {m n : ℕ} (c : Cell m n) :
    boundary (rectanglePrimal m n) (cellBoundaryChain c) = 0 := by
  have hb := rectangle_boundary_single (bottomSide c)
  have ht := rectangle_boundary_single (topSide c)
  have hl := rectangle_boundary_single (leftSide c)
  have hr := rectangle_boundary_single (rightSide c)
  simp only [cellBoundaryChain, map_add]
  rw [hb, ht, hl, hr]
  funext v
  simp only [rectanglePrimal, bottomSide, topSide, leftSide, rightSide,
    Pi.add_apply, Pi.single_apply, Pi.zero_apply]
  ring_nf
  have htwo : (2 : F2) = 0 := by decide
  simp only [htwo, mul_zero, add_zero]

/-- One interior cell has zero boundary after taking its face coboundary. -/
theorem boundary_coboundary_single_some {m n : ℕ} (c : Cell m n) :
    boundary (rectanglePrimal m n)
      (coboundary (rectangleDual m n) (Pi.single (some c) 1)) = 0 := by
  rw [coboundary_single_some]
  exact boundary_cellBoundaryChain c

/-- The constant face potential has zero coboundary. -/
lemma coboundary_const (m n : ℕ) (a : F2) :
    coboundary (rectangleDual m n) (fun _ => a) = 0 := by
  funext e
  rw [coboundary_apply]
  exact CharTwo.add_self_eq_zero a

/--
The cellular boundary condition for every rectangular patch.  Subtracting the
value at the exterior face lets us replace an arbitrary potential by one
supported on interior cells, because a constant potential has zero
coboundary.  The supported potential is a sum of interior-cell singleton
potentials, each of which has the four-side cycle just proved.
-/
theorem boundary_boundary (m n : ℕ) (q : Face m n → F2) :
    boundary (rectanglePrimal m n) (coboundary (rectangleDual m n) q) = 0 := by
  let q' : Face m n → F2 := fun u =>
    match u with
    | none => 0
    | some c => q (some c) + q none
  have hq : q = q' + (fun _ => q none) := by
    funext u
    cases u with
    | none => simp [q']
    | some c =>
        simp only [q', Pi.add_apply]
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hq' : q' = ∑ c : Cell m n, q' (some c) • Pi.single (some c) 1 := by
    funext u
    cases u with
    | none => simp [q']
    | some c =>
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
          Option.some.injEq, smul_eq_mul]
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [Fintype.sum_ite_eq c]
  rw [hq, hq']
  simp only [map_add, map_sum, LinearMap.map_smul]
  rw [coboundary_const, map_zero, add_zero]
  apply Finset.sum_eq_zero
  intro c _
  rw [boundary_coboundary_single_some]
  exact smul_zero _

end FK.PlaneTopology.GridRectangleCellRepair

namespace FK.PlaneTopology.GridRectangleCellRepair

open scoped Classical
open FK.Configuration
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid
open FK.Finite.PlaneMatroid.Cellular
open FK.FinitePlane

/-- The actual rectangular grid patch is a finite cellular sphere with all
interior unit-square faces and one exterior face. -/
theorem rectangleCellularSphere (m n : ℕ) : CellularSphere (rectanglePair m n) where
  nonemptyVertex := ⟨(0,0)⟩
  nonemptyFace := ⟨none⟩
  primal_preconnected := primal_preconnected m n
  dual_preconnected := dual_preconnected m n
  euler := card_faces_add_vertices m n
  boundary_boundary := boundary_boundary m n

/-- Graphic matroid duality, derived from the cellular rectangle rather than
assumed as a component-count premise. -/
theorem rectangleGraphicDualCertificate (m n : ℕ) :
    (rectanglePair m n).GraphicDualCertificate :=
  LabelledDualPair.graphicDualCertificate_of_cellularSphere
    (rectanglePair m n) (rectangleCellularSphere m n)

/-- The configurationwise Euler/component identity for every Boolean primal
configuration on the full rectangular grid. -/
theorem componentCount_rectangle (m n : ℕ) (ω : Edge m n → Bool) :
    (rectanglePair m n).faceDual.componentCount
        (rectanglePair m n).faceDual.freeBoundary
        (dualConfig (Equiv.refl (Edge m n)) ω) +
      Fintype.card (Vertex m n) =
    (rectanglePair m n).primal.componentCount
        (rectanglePair m n).primal.freeBoundary ω + 1 + openCard ω :=
  (rectanglePair m n).componentCount_dual_add_card_vertices
    (rectangleGraphicDualCertificate m n) ω

/-- Exact normalized FK duality on every full rectangular grid patch. -/
theorem fkPMF_rectangle_duality (m n : ℕ) (q p : NNReal)
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    PMF.map (dualEquiv (Equiv.refl (Edge m n)))
        ((rectanglePair m n).primal.fkPMF hq hp₁.le
          (rectanglePair m n).primal.freeBoundary) =
      (rectanglePair m n).faceDual.fkPMF hq (dualParameter_le_one hq hp₁.le)
        (rectanglePair m n).faceDual.freeBoundary :=
  LabelledDualPair.actual_fkPMF_duality_of_cellularSphere
    (rectanglePair m n) (rectangleCellularSphere m n) q p hq hp₀ hp₁

end FK.PlaneTopology.GridRectangleCellRepair

namespace FK.PlaneTopology.GridRectangleCellRepair

open scoped Classical
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid

/-- Distinct exterior cells along the four sides of the rectangle. -/
inductive ExteriorCell (m n : ℕ) where
  | bottom (i : Fin (m+1))
  | top (i : Fin (m+1))
  | left (j : Fin (n+1))
  | right (j : Fin (n+1))
  deriving Fintype, DecidableEq

/-- Interior cells and all incident exterior cells, without identifications. -/
abbrev RepairedFace (m n : ℕ) := Cell m n ⊕ ExteriorCell m n

/-- Repaired lower face of a horizontal edge. -/
def splitHorizontalLower {m n : ℕ} (i : Fin (m+1)) (j : Fin (n+2)) :
    RepairedFace m n :=
  if h : j.val = 0 then Sum.inr (ExteriorCell.bottom i)
  else Sum.inl (i, ⟨j.val - 1, by omega⟩)

/-- Repaired upper face of a horizontal edge. -/
def splitHorizontalUpper {m n : ℕ} (i : Fin (m+1)) (j : Fin (n+2)) :
    RepairedFace m n :=
  if h : j.val = n+1 then Sum.inr (ExteriorCell.top i)
  else Sum.inl (i, ⟨j.val, by omega⟩)

/-- Repaired left face of a vertical edge. -/
def splitVerticalLeft {m n : ℕ} (i : Fin (m+2)) (j : Fin (n+1)) :
    RepairedFace m n :=
  if h : i.val = 0 then Sum.inr (ExteriorCell.left j)
  else Sum.inl (⟨i.val - 1, by omega⟩, j)

/-- Repaired right face of a vertical edge. -/
def splitVerticalRight {m n : ℕ} (i : Fin (m+2)) (j : Fin (n+1)) :
    RepairedFace m n :=
  if h : i.val = m+1 then Sum.inr (ExteriorCell.right j)
  else Sum.inl (⟨i.val, by omega⟩, j)

/-- The cell pair with one distinct exterior cell for each boundary side. -/
def repairedPair (m n : ℕ) : LabelledDualPair where
  Vertex := Vertex m n
  Face := RepairedFace m n
  Edge := Edge m n
  source := (rectanglePrimal m n).source
  target := (rectanglePrimal m n).target
  dualSource
    | Sum.inl (i,j) => splitHorizontalLower i j
    | Sum.inr (i,j) => splitVerticalLeft i j
  dualTarget
    | Sum.inl (i,j) => splitHorizontalUpper i j
    | Sum.inr (i,j) => splitVerticalRight i j

/-- Collapse all exterior cells to the single spherical exterior face. -/
def collapseFace {m n : ℕ} : RepairedFace m n → Face m n
  | Sum.inl c => some c
  | Sum.inr _ => none

/-- Exterior wiring is exactly the inverse image of spherical free boundary. -/
abbrev exteriorBoundary (m n : ℕ) : (repairedPair m n).faceDual.BoundaryPartition :=
  Setoid.comap collapseFace (rectangleDual m n).freeBoundary

lemma collapse_dualSource {m n : ℕ} (e : Edge m n) :
    collapseFace ((repairedPair m n).dualSource e) =
      (rectanglePair m n).dualSource e := by
  cases e with
  | inl e =>
      rcases e with ⟨i,j⟩
      by_cases h : j.val = 0 <;>
        simp [repairedPair, rectanglePair, collapseFace, splitHorizontalLower,
          horizontalLower, h]
  | inr e =>
      rcases e with ⟨i,j⟩
      by_cases h : i.val = 0 <;>
        simp [repairedPair, rectanglePair, collapseFace, splitVerticalLeft,
          verticalLeft, h]

lemma collapse_dualTarget {m n : ℕ} (e : Edge m n) :
    collapseFace ((repairedPair m n).dualTarget e) =
      (rectanglePair m n).dualTarget e := by
  cases e with
  | inl e =>
      rcases e with ⟨i,j⟩
      by_cases h : j.val = n+1 <;>
        simp [repairedPair, rectanglePair, collapseFace, splitHorizontalUpper,
          horizontalUpper, h]
  | inr e =>
      rcases e with ⟨i,j⟩
      by_cases h : i.val = m+1 <;>
        simp [repairedPair, rectanglePair, collapseFace, splitVerticalRight,
          verticalRight, h]

/-- Every spherical face is represented after splitting the exterior. -/
theorem collapseFace_surjective {m n : ℕ} : Function.Surjective (@collapseFace m n) := by
  intro f
  cases f with
  | none => exact ⟨Sum.inr (ExteriorCell.bottom 0), rfl⟩
  | some c => exact ⟨Sum.inl c, rfl⟩

lemma exterior_gluedConfig {m n : ℕ} (ω : Edge m n → Bool) :
    VertexGluing.gluedConfig (G := (repairedPair m n).faceDual)
      (H := rectangleDual m n) (Equiv.refl (Edge m n)) ω = ω := by
  funext e
  rfl

/-- **Exact dual component count for every rectangular grid patch.**  The
left side uses genuine exterior wiring on all distinct side cells; the right
side is the spherical dual whose graphic-dual certificate was proved above. -/
theorem repaired_componentCount {m n : ℕ} (ω : Edge m n → Bool) :
    (repairedPair m n).faceDual.componentCount (exteriorBoundary m n) ω =
      (rectangleDual m n).componentCount (rectangleDual m n).freeBoundary ω := by
  have h := VertexGluing.componentCount_gluing
    (G := (repairedPair m n).faceDual) (H := rectangleDual m n)
    (@collapseFace m n) (Equiv.refl (Edge m n)) collapse_dualSource collapse_dualTarget
    (rectangleDual m n).freeBoundary ω collapseFace_surjective
  rw [exterior_gluedConfig] at h
  exact h

/-- **Normalized FK transport for every rectangular patch**, at arbitrary
`0 < q` and `0 < p < 1`.  The configuration map is the identity on the common
edge labels, written explicitly through the generic gluing API. -/
theorem repaired_fkPMF_map {m n : ℕ} {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    PMF.map (VertexGluing.gluedConfig (Equiv.refl (Edge m n)))
        ((repairedPair m n).faceDual.fkPMF hq hp₁.le (exteriorBoundary m n)) =
      (rectangleDual m n).fkPMF hq hp₁.le (rectangleDual m n).freeBoundary :=
  VertexGluing.map_gluedConfig_fkPMF
    (G := (repairedPair m n).faceDual) (H := rectangleDual m n)
    (@collapseFace m n) (Equiv.refl (Edge m n)) collapse_dualSource collapse_dualTarget
    (rectangleDual m n).freeBoundary hq hp₀ hp₁ collapseFace_surjective

end FK.PlaneTopology.GridRectangleCellRepair

namespace FK.PlaneTopology.GridRectangleCellRepair

open Set
open scoped Classical
open FK.Finite.LabelledMultigraph
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence

/-- Actual integer-grid coordinates of a rectangular primal vertex. -/
def gridVertex {m n : ℕ} (v : Vertex m n) : GridV :=
  ((v.1.val : ℤ), (v.2.val : ℤ))

/-- The actual global bond carried by each local horizontal or vertical label. -/
def gridPrimalLabel {m n : ℕ} : Edge m n → gridGraph.edgeSet
  | Sum.inl (i,j) => GridCellularRectangles.bottomEdge i.val j.val
  | Sum.inr (i,j) => GridCellularRectangles.leftEdge i.val j.val

/-- The full rectangular primal patch is embedded in the whole square grid. -/
def gridPrimalEmbedding {m n : ℕ} :
    LabelledSimpleGraphEmbedding (repairedPair m n).primal gridGraph where
  vertex := gridVertex
  label := gridPrimalLabel
  endpoint e := by
    cases e with
    | inl e =>
        rcases e with ⟨i,j⟩
        change s(gridVertex ((rectanglePrimal m n).source (Sum.inl (i,j))),
          gridVertex ((rectanglePrimal m n).target (Sum.inl (i,j)))) = _
        simp only [rectanglePrimal, gridVertex, gridPrimalLabel,
          GridCellularRectangles.bottomEdge, Fin.val_succ, Fin.val_castSucc,
          Nat.cast_add, Nat.cast_one]
    | inr e =>
        rcases e with ⟨i,j⟩
        change s(gridVertex ((rectanglePrimal m n).source (Sum.inr (i,j))),
          gridVertex ((rectanglePrimal m n).target (Sum.inr (i,j)))) = _
        simp only [rectanglePrimal, gridVertex, gridPrimalLabel,
          GridCellularRectangles.leftEdge, Fin.val_succ, Fin.val_castSucc,
          Nat.cast_add, Nat.cast_one]

/-- Coordinates of an interior dual cell. -/
def interiorCentre {m n : ℕ} (c : Cell m n) : GridV :=
  ((c.1.val : ℤ), (c.2.val : ℤ))

/-- Actual global centres of all represented cells.  Side cells remain
separate even at corners; their coordinates are all distinct. -/
def cellCentre {m n : ℕ} : RepairedFace m n → GridV
  | Sum.inl c => interiorCentre c
  | Sum.inr (ExteriorCell.bottom i) => ((i.val : ℤ), -1)
  | Sum.inr (ExteriorCell.top i) => ((i.val : ℤ), (n+1 : ℕ))
  | Sum.inr (ExteriorCell.left j) => (-1, (j.val : ℤ))
  | Sum.inr (ExteriorCell.right j) => ((m+1 : ℕ), (j.val : ℤ))

/-- The lower/left global face centre of a local primal bond. -/
def globalLo {m n : ℕ} : Edge m n → GridV
  | Sum.inl (i,j) => ((i.val : ℤ), (j.val : ℤ) - 1)
  | Sum.inr (i,j) => ((i.val : ℤ) - 1, (j.val : ℤ))

/-- The upper/right global face centre of a local primal bond. -/
def globalHi {m n : ℕ} : Edge m n → GridV
  | Sum.inl (i,j) => ((i.val : ℤ), (j.val : ℤ))
  | Sum.inr (i,j) => ((i.val : ℤ), (j.val : ℤ))

lemma cellCentre_dualSource {m n : ℕ} (e : Edge m n) :
    cellCentre ((repairedPair m n).dualSource e) = globalLo e := by
  cases e with
  | inl e =>
      rcases e with ⟨i,j⟩
      by_cases h : j.val = 0
      · simp [repairedPair, splitHorizontalLower, cellCentre, globalLo, h]
      · simp only [repairedPair, splitHorizontalLower, h, dite_false,
          cellCentre, interiorCentre, globalLo]
        congr 1 <;> omega
  | inr e =>
      rcases e with ⟨i,j⟩
      by_cases h : i.val = 0
      · simp [repairedPair, splitVerticalLeft, cellCentre, globalLo, h]
      · simp only [repairedPair, splitVerticalLeft, h, dite_false,
          cellCentre, interiorCentre, globalLo]
        congr 1 <;> omega

lemma cellCentre_dualTarget {m n : ℕ} (e : Edge m n) :
    cellCentre ((repairedPair m n).dualTarget e) = globalHi e := by
  cases e with
  | inl e =>
      rcases e with ⟨i,j⟩
      by_cases h : j.val = n+1 <;>
        simp [repairedPair, splitHorizontalUpper, cellCentre, interiorCentre, globalHi, h]
  | inr e =>
      rcases e with ⟨i,j⟩
      by_cases h : i.val = m+1 <;>
        simp [repairedPair, splitVerticalRight, cellCentre, interiorCentre, globalHi, h]

/-- The endpoint-preserving embedding of the distinct-cell dual in the actual
whole-grid cell dual. -/
noncomputable def gridDualEmbedding {m n : ℕ} :
    LabelledSimpleGraphEmbedding (repairedPair m n).faceDual gridDual where
  vertex := cellCentre
  label e := gridCrossEquiv (gridPrimalLabel e)
  endpoint e := by
    change s(cellCentre ((repairedPair m n).dualSource e),
      cellCentre ((repairedPair m n).dualTarget e)) = _
    rw [cellCentre_dualSource e, cellCentre_dualTarget e]
    cases e with
    | inl e =>
        rcases e with ⟨i,j⟩
        simpa only [gridPrimalLabel, globalLo, globalHi] using
          (GridCellularRectangles.gridCrossEquiv_bottom_val i.val j.val).symm
    | inr e =>
        rcases e with ⟨i,j⟩
        simpa only [gridPrimalLabel, globalLo, globalHi] using
          (GridCellularRectangles.gridCrossEquiv_left_val i.val j.val).symm

/-- The actual compatible global conversion of every repaired rectangular
pair: primal and dual labels cross under the prescribed whole-grid equivalence. -/
noncomputable def globalEmbedding {m n : ℕ} :
    LabelledDualPairEmbedding (repairedPair m n) gridGraph gridDual gridCrossEquiv where
  primal := gridPrimalEmbedding
  dual := gridDualEmbedding
  label_comm _ := rfl

end FK.PlaneTopology.GridRectangleCellRepair

namespace FK.PlaneTopology.GridRectangleCellRepair

open scoped Classical
open FK.PlaneTopology.GridFrontier

/-- No exterior centre coincides with an interior-cell centre. -/
lemma interiorCentre_ne_exterior {m n : ℕ} (c : Cell m n) (e : ExteriorCell m n) :
    interiorCentre c ≠ cellCentre (Sum.inr e) := by
  intro h
  have hc₁ := c.1.isLt
  have hc₂ := c.2.isLt
  cases e with
  | bottom i =>
      simp [interiorCentre, cellCentre] at h
  | top i =>
      simp [interiorCentre, cellCentre] at h
      omega
  | left j =>
      simp [interiorCentre, cellCentre] at h
  | right j =>
      simp [interiorCentre, cellCentre] at h
      omega

/-- All four exterior-side families embed injectively and with pairwise
disjoint ranges in the actual whole-grid cell centres. -/
lemma exteriorCentre_injective {m n : ℕ} :
    Function.Injective (fun e : ExteriorCell m n => cellCentre (Sum.inr e)) := by
  intro e f h
  cases e with
  | bottom i =>
      have hi := i.isLt
      cases f <;> simp [cellCentre, Fin.ext_iff] at h ⊢ <;> omega
  | top i =>
      have hi := i.isLt
      cases f <;> simp [cellCentre, Fin.ext_iff] at h ⊢ <;> omega
  | left i =>
      have hi := i.isLt
      cases f <;> simp [cellCentre, Fin.ext_iff] at h ⊢ <;> omega
  | right i =>
      have hi := i.isLt
      cases f <;> simp [cellCentre, Fin.ext_iff] at h ⊢ <;> omega

/-- Every represented global cell centre is distinct, including all incident
exterior side cells and all interior cells. -/
theorem cellCentre_injective {m n : ℕ} :
    Function.Injective (@cellCentre m n) := by
  intro u v h
  cases u with
  | inl cu =>
      cases v with
      | inl cv =>
          apply congrArg Sum.inl
          apply Prod.ext
          · apply Fin.ext
            have hx := congrArg (fun z : GridV => z.1) h
            change (cu.1.val : ℤ) = (cv.1.val : ℤ) at hx
            exact_mod_cast hx
          · apply Fin.ext
            have hy := congrArg (fun z : GridV => z.2) h
            change (cu.2.val : ℤ) = (cv.2.val : ℤ) at hy
            exact_mod_cast hy
      | inr ev => exact (interiorCentre_ne_exterior cu ev h).elim
  | inr eu =>
      cases v with
      | inl cv => exact (interiorCentre_ne_exterior cv eu h.symm).elim
      | inr ev =>
          apply congrArg Sum.inr
          exact exteriorCentre_injective h

/-- The dual vertex map of the compatible global embedding is injective. -/
theorem globalEmbedding_dual_vertex_injective {m n : ℕ} :
    Function.Injective (@globalEmbedding m n).dual.vertex :=
  cellCentre_injective

end FK.PlaneTopology.GridRectangleCellRepair

namespace FK.PlaneTopology.GridRectangleCellRepair

open scoped Classical BigOperators
open FK.Finite.LabelledMultigraph
open FK.FinitePlane
open FK.PlaneTopology.GridFrontier

/-- Unnormalized exterior-wired weights agree with the spherical rectangle,
without any positivity or interior-parameter restriction. -/
theorem repaired_fkWeight {m n : ℕ} (q p : NNReal) (ω : Edge m n → Bool) :
    (repairedPair m n).faceDual.fkWeight q p (exteriorBoundary m n) ω =
      (rectangleDual m n).fkWeight q p (rectangleDual m n).freeBoundary ω := by
  have h := VertexGluing.fkWeight_gluing
    (G := (repairedPair m n).faceDual) (H := rectangleDual m n)
    (@collapseFace m n) (Equiv.refl (Edge m n)) collapse_dualSource collapse_dualTarget
    (rectangleDual m n).freeBoundary q p ω collapseFace_surjective
  rw [exterior_gluedConfig] at h
  exact h.symm

/-- The corresponding FK partition functions agree exactly. -/
theorem repaired_partitionFunction {m n : ℕ} (q p : NNReal) :
    (repairedPair m n).faceDual.partitionFunction q p (exteriorBoundary m n) =
      (rectangleDual m n).partitionFunction q p (rectangleDual m n).freeBoundary := by
  unfold FK.Finite.LabelledMultigraph.partitionFunction
  apply Finset.sum_congr rfl
  intro ω _
  exact repaired_fkWeight q p ω

/-- Pointwise normalized FK masses agree, including the endpoint cases `p=0`
and `p=1`; only the usual `q>0` and `p≤1` hypotheses are needed. -/
theorem repaired_fkPMF_apply {m n : ℕ} {q p : NNReal}
    (hq : 0 < q) (hp : p ≤ 1) (ω : Edge m n → Bool) :
    (repairedPair m n).faceDual.fkPMF hq hp (exteriorBoundary m n)
        (show (repairedPair m n).faceDual.Configuration from ω) =
      (rectangleDual m n).fkPMF hq hp (rectangleDual m n).freeBoundary
        (show (rectangleDual m n).Configuration from ω) := by
  rw [FK.Finite.LabelledMultigraph.fkPMF_apply
      (G := (repairedPair m n).faceDual),
    FK.Finite.LabelledMultigraph.fkPMF_apply (G := rectangleDual m n),
    repaired_fkWeight, repaired_partitionFunction]

/-- Ambient component-count form: restrict a genuine whole-grid primal
configuration, complement its local labels, and apply exterior wiring. -/
theorem global_dualRestriction_componentCount {m n : ℕ}
    (ω : gridGraph.edgeSet → Bool) :
    (repairedPair m n).faceDual.componentCount (exteriorBoundary m n)
        (globalEmbedding.dualRestriction ω) =
      (rectanglePair m n).faceDual.componentCount
        (rectanglePair m n).faceDual.freeBoundary
        (FK.Configuration.dualConfig (Equiv.refl (Edge m n))
          (gridPrimalEmbedding.restriction ω)) := by
  exact repaired_componentCount (globalEmbedding.dualRestriction ω)

end FK.PlaneTopology.GridRectangleCellRepair

/-! ## Numbered axiom audit of the principal declarations -/

/- 1. Spherical cellular certificate for every rectangular grid patch. -/
#print axioms FK.PlaneTopology.GridRectangleCellRepair.rectangleCellularSphere
/- 2. Graphic matroid duality derived from that certificate. -/
#print axioms FK.PlaneTopology.GridRectangleCellRepair.rectangleGraphicDualCertificate
/- 3. Configurationwise component/Euler identity. -/
#print axioms FK.PlaneTopology.GridRectangleCellRepair.componentCount_rectangle
/- 4. Normalized finite FK duality at the actual dual parameter. -/
#print axioms FK.PlaneTopology.GridRectangleCellRepair.fkPMF_rectangle_duality
/- 5. Exterior-wired/spherical dual component transport. -/
#print axioms FK.PlaneTopology.GridRectangleCellRepair.repaired_componentCount
/- 6. Normalized exterior-wired/spherical PMF transport. -/
#print axioms FK.PlaneTopology.GridRectangleCellRepair.repaired_fkPMF_map
/- 7. Actual global primal embedding. -/
#print axioms FK.PlaneTopology.GridRectangleCellRepair.gridPrimalEmbedding
/- 8. Actual global dual embedding with side cells kept distinct. -/
#print axioms FK.PlaneTopology.GridRectangleCellRepair.gridDualEmbedding
/- 9. Compatible whole-grid labelled-pair embedding. -/
#print axioms FK.PlaneTopology.GridRectangleCellRepair.globalEmbedding
/- 10. Injectivity of all represented global cell centres. -/
#print axioms FK.PlaneTopology.GridRectangleCellRepair.cellCentre_injective
/- 11. Injectivity of the embedding's dual vertex map. -/
#print axioms FK.PlaneTopology.GridRectangleCellRepair.globalEmbedding_dual_vertex_injective
/- 12. Exact unnormalized exterior-wired/spherical weights. -/
#print axioms FK.PlaneTopology.GridRectangleCellRepair.repaired_fkWeight
/- 13. Exact partition functions. -/
#print axioms FK.PlaneTopology.GridRectangleCellRepair.repaired_partitionFunction
/- 14. Exact normalized masses, including endpoint probabilities. -/
#print axioms FK.PlaneTopology.GridRectangleCellRepair.repaired_fkPMF_apply
/- 15. Ambient whole-grid restriction/complementation component formula. -/
#print axioms FK.PlaneTopology.GridRectangleCellRepair.global_dualRestriction_componentCount
