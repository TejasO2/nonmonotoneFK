import FK.CellularSealedCuts
import FK.GridDualIncidence
import FK.PolygonalWindow

/-!
# The exterior-face obstruction for finite spherical square-grid windows

A finite plane rectangular grid has one exterior face, incident to every side
of its boundary. The face dual used in `CellularSealedCuts`, however, is the
*cell* dual of the whole square lattice: across two adjacent boundary sides it
has two different exterior vertices. A `LabelledDualPairEmbedding` preserves
both endpoints of each crossed edge. Consequently it cannot embed the usual
finite spherical rectangle into the whole square-lattice dual.

The main theorem isolates the precise two-side condition. We then instantiate
it with the existing exact four-edge spherical rotation and an explicit unit
square in `gridGraph`. No use is made of the continuous reparametrization or
own-graph coverage results for that square.
-/

namespace FK.PlaneTopology.GridCellularRectangles

open Set
open scoped Classical
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid.Cellular.Rotation
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence

/-- The bottom unit bond with lower-left corner `(a,b)`. -/
def bottomEdge (a b : ℤ) : gridGraph.edgeSet :=
  ⟨s(((a, b) : GridV), ((a + 1, b) : GridV)), by
    change gridAdj ((a, b) : GridV) ((a + 1, b) : GridV)
    exact Or.inr ⟨rfl, Or.inr (by omega)⟩⟩

/-- The left unit bond with lower-left corner `(a,b)`. -/
def leftEdge (a b : ℤ) : gridGraph.edgeSet :=
  ⟨s(((a, b) : GridV), ((a, b + 1) : GridV)), by
    change gridAdj ((a, b) : GridV) ((a, b + 1) : GridV)
    exact Or.inl ⟨rfl, Or.inr (by omega)⟩⟩

/-- Crossing the bottom bond gives the inside cell `(a,b)` and the distinct
exterior cell `(a,b-1)`. -/
theorem gridCrossEquiv_bottom_val (a b : ℤ) :
    ((gridCrossEquiv (bottomEdge a b) : gridDual.edgeSet) : Sym2 GridV) =
      s(((a, b - 1) : GridV), ((a, b) : GridV)) := by
  change crossVal s(((a, b) : GridV), ((a + 1, b) : GridV)) = _
  rw [crossVal_mk]
  unfold crossPair
  rw [dualLo_horiz (p := (a, b)) (q := (a + 1, b)) rfl (Or.inr (by omega)),
    dualHi_horiz (p := (a, b)) (q := (a + 1, b)) rfl (Or.inr (by omega))]
  norm_num [min_eq_left (show a ≤ a + 1 by omega)]

/-- Crossing the left bond gives the same inside cell `(a,b)` but the
different exterior cell `(a-1,b)`. -/
theorem gridCrossEquiv_left_val (a b : ℤ) :
    ((gridCrossEquiv (leftEdge a b) : gridDual.edgeSet) : Sym2 GridV) =
      s(((a - 1, b) : GridV), ((a, b) : GridV)) := by
  change crossVal s(((a, b) : GridV), ((a, b + 1) : GridV)) = _
  rw [crossVal_mk]
  unfold crossPair
  rw [dualLo_vert (p := (a, b)) (q := (a, b + 1)) rfl (Or.inr (by omega)),
    dualHi_vert (p := (a, b)) (q := (a, b + 1)) rfl (Or.inr (by omega))]
  norm_num [min_eq_left (show b ≤ b + 1 by omega)]

/-- **Adjacent-side spherical-window obstruction.** Suppose two local primal
labels are the bottom and left bonds and their unordered pair of oriented
face endpoints is the same, as happens for the inside/outside pair at the
lower-left corner of a finite spherical rectangle. Then no endpoint-preserving embedding into the
whole square-lattice cell dual exists.

The hypothesis is deliberately expressed using the actual rotation-system
`faceOf` maps, not a Boolean or geometric surrogate for the face type. -/
theorem no_dualPairEmbedding_of_adjacent_sides
    {L : LabelledMultigraph} (R : RotationSystem L)
    (B : LabelledDualPairEmbedding R.dualPair gridGraph gridDual gridCrossEquiv)
    {e₀ e₁ : L.Edge} {a b : ℤ}
    (h₀ : B.primal.label e₀ = bottomEdge a b)
    (h₁ : B.primal.label e₁ = leftEdge a b)
    (hpair : s(R.faceOf (e₀, false), R.faceOf (e₀, true)) =
      s(R.faceOf (e₁, false), R.faceOf (e₁, true))) : False := by
  have hend :
      s(B.dual.vertex (R.faceOf (e₀, false)),
          B.dual.vertex (R.faceOf (e₀, true))) =
        s(B.dual.vertex (R.faceOf (e₁, false)),
          B.dual.vertex (R.faceOf (e₁, true))) := by
    rw [Sym2.eq_iff] at hpair
    rcases hpair with ⟨hf, ht⟩ | ⟨hf, ht⟩
    · rw [hf, ht]
    · rw [hf, ht]
      exact Sym2.eq_swap
  have hcross :
      ((gridCrossEquiv (bottomEdge a b) : gridDual.edgeSet) : Sym2 GridV) =
        ((gridCrossEquiv (leftEdge a b) : gridDual.edgeSet) : Sym2 GridV) := by
    calc
      ((gridCrossEquiv (bottomEdge a b) : gridDual.edgeSet) : Sym2 GridV) =
          ((gridCrossEquiv (B.primal.label e₀) : gridDual.edgeSet) : Sym2 GridV) := by
            rw [h₀]
      _ = (B.dual.label e₀ : Sym2 GridV) :=
            congrArg Subtype.val (B.label_comm e₀).symm
      _ = s(B.dual.vertex (R.faceOf (e₀, false)),
          B.dual.vertex (R.faceOf (e₀, true))) := (B.dual.endpoint e₀).symm
      _ = s(B.dual.vertex (R.faceOf (e₁, false)),
          B.dual.vertex (R.faceOf (e₁, true))) := hend
      _ = (B.dual.label e₁ : Sym2 GridV) := B.dual.endpoint e₁
      _ = ((gridCrossEquiv (B.primal.label e₁) : gridDual.edgeSet) : Sym2 GridV) :=
            congrArg Subtype.val (B.label_comm e₁)
      _ = ((gridCrossEquiv (leftEdge a b) : gridDual.edgeSet) : Sym2 GridV) := by
            rw [h₁]
  rw [gridCrossEquiv_bottom_val, gridCrossEquiv_left_val, Sym2.eq_iff] at hcross
  rcases hcross with h | h <;> rcases h with ⟨h, h'⟩ <;>
    simp only [Prod.mk.injEq] at h h' <;> omega

namespace Square

open FK.PlaneTopology.Continuous.Polygonal.Square

/-- The four corners of the literal unit square in `ℤ × ℤ`. -/
def gridVertex : Fin 4 → GridV := ![(0, 0), (1, 0), (1, 1), (0, 1)]

/-- The existing four-edge graph, realized on the actual square grid rather
than on its own induced simple graph. -/
def gridPrimalEmbedding : LabelledSimpleGraphEmbedding graph gridGraph where
  vertex := gridVertex
  label e := ⟨s(gridVertex (graph.source e), gridVertex (graph.target e)), by
    fin_cases e <;>
      simp [gridVertex, graph, vertexSource, vertexTarget, gridGraph, gridAdj]⟩
  endpoint _ := rfl

/-- The standard spherical four-cycle cannot be coupled to the whole
square-lattice cell dual by an endpoint-preserving `LabelledDualPairEmbedding`.
The two local faces are genuine rotation-quotient faces; their equality on all
four sides is exactly `faceOf_eq_iff_snd`. -/
theorem no_dualPairEmbedding
    (B : LabelledDualPairEmbedding rotationSystem.dualPair
      gridGraph gridDual gridCrossEquiv)
    (hprimal : B.primal = gridPrimalEmbedding) : False := by
  apply no_dualPairEmbedding_of_adjacent_sides rotationSystem B
    (e₀ := (0 : Fin 4)) (e₁ := (3 : Fin 4)) (a := 0) (b := 0)
  · calc
      B.primal.label (0 : Fin 4) = gridPrimalEmbedding.label (0 : Fin 4) := by
        exact congrArg (fun K : LabelledSimpleGraphEmbedding graph gridGraph =>
          K.label (0 : Fin 4)) hprimal
      _ = bottomEdge 0 0 := by
        apply Subtype.ext
        rfl
  · calc
      B.primal.label (3 : Fin 4) = gridPrimalEmbedding.label (3 : Fin 4) := by
        exact congrArg (fun K : LabelledSimpleGraphEmbedding graph gridGraph =>
          K.label (3 : Fin 4)) hprimal
      _ = leftEdge 0 0 := by
        apply Subtype.ext
        exact Sym2.eq_swap
  · have hfalse : rotationSystem.faceOf ((0 : Fin 4), false) =
        rotationSystem.faceOf ((3 : Fin 4), false) := faceOf_eq_iff_snd.mpr rfl
    have htrue : rotationSystem.faceOf ((0 : Fin 4), true) =
        rotationSystem.faceOf ((3 : Fin 4), true) := faceOf_eq_iff_snd.mpr rfl
    rw [hfalse, htrue]

/-- In particular none of these square embeddings supplies a
`DualRegionWindow`, for any choice of represented dual region. -/
theorem no_dualRegionWindow
    (B : LabelledDualPairEmbedding rotationSystem.dualPair
      gridGraph gridDual gridCrossEquiv)
    (hprimal : B.primal = gridPrimalEmbedding)
    {D : Set rotationSystem.Face} {U : Set GridV}
    (_W : FK.PlaneTopology.CellularSealed.LabelledDualPairEmbedding.DualRegionWindow
      B D U) : False := by
  exact no_dualPairEmbedding B hprimal

end Square
end FK.PlaneTopology.GridCellularRectangles

#print axioms FK.PlaneTopology.GridCellularRectangles.no_dualPairEmbedding_of_adjacent_sides
#print axioms FK.PlaneTopology.GridCellularRectangles.Square.no_dualPairEmbedding
#print axioms FK.PlaneTopology.GridCellularRectangles.Square.no_dualRegionWindow
