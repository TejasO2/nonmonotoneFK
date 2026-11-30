import FK.GridDualExteriorAssembly

/-!
# An orientation obstruction for the rectangular rotation interface

The face-endpoint conventions of `rectanglePair` are not the two sides
induced by the source/target orientation of `rectanglePrimal`.  At the
lower-left corner this is visible without any Euler or genus calculation.
-/

namespace FK.PlaneTopology.GridDualExteriorAssembly.RectangleRotationObstruction

open Set
open scoped Classical
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid.Cellular.Rotation
open FK.PlaneTopology
open FK.PlaneTopology.GridRectangleCellRepair

/-- The horizontal bond leaving the lower-left corner. -/
def lowerHorizontal (m n : ℕ) : Edge m n :=
  Sum.inl (0, 0)

/-- The vertical bond leaving the lower-left corner. -/
def lowerVertical (m n : ℕ) : Edge m n :=
  Sum.inr (0, 0)

/-- Only two darts are based at the lower-left corner. -/
lemma dart_eq_horizontal_or_vertical_of_vertex_lowerLeft {m n : ℕ}
    (d : Dart (rectanglePrimal m n))
    (hd : vertex (rectanglePrimal m n) d = ((0, 0) : Vertex m n)) :
    d = (lowerHorizontal m n, false) ∨ d = (lowerVertical m n, false) := by
  rcases d with ⟨e, b⟩
  cases e with
  | inl e =>
      rcases e with ⟨i, j⟩
      cases b
      · left
        have hi := congrArg (fun v : Vertex m n => v.1.val) hd
        have hj := congrArg (fun v : Vertex m n => v.2.val) hd
        change i.val = 0 at hi
        change j.val = 0 at hj
        have hi0 : i = 0 := Fin.ext hi
        have hj0 : j = 0 := Fin.ext hj
        subst i
        subst j
        rfl
      · have hi := congrArg (fun v : Vertex m n => v.1.val) hd
        change i.val + 1 = 0 at hi
        omega
  | inr e =>
      rcases e with ⟨i, j⟩
      cases b
      · right
        have hi := congrArg (fun v : Vertex m n => v.1.val) hd
        have hj := congrArg (fun v : Vertex m n => v.2.val) hd
        change i.val = 0 at hi
        change j.val = 0 at hj
        have hi0 : i = 0 := Fin.ext hi
        have hj0 : j = 0 := Fin.ext hj
        subst i
        subst j
        rfl
      · have hj := congrArg (fun v : Vertex m n => v.2.val) hd
        change j.val + 1 = 0 at hj
        omega

/-- The local rotation sends the horizontal lower-left dart to the vertical
one.  This is forced by the single-local-cycle axiom, not chosen geometrically. -/
lemma rotation_lowerHorizontal {m n : ℕ}
    (R : RotationSystem (rectanglePrimal m n)) :
    R.rotation (lowerHorizontal m n, false) = (lowerVertical m n, false) := by
  let G := rectanglePrimal m n
  let h : Dart G := (lowerHorizontal m n, false)
  let v : Dart G := (lowerVertical m n, false)
  have hvertex : vertex G h = vertex G v := by
    simp [h, v, vertex, lowerHorizontal, lowerVertical, G, rectanglePrimal]
  have hcases := dart_eq_horizontal_or_vertical_of_vertex_lowerLeft
    (R.rotation h) (R.vertex_rotation h)
  change R.rotation h = h ∨ R.rotation h = v at hcases
  rcases hcases with hh | hv
  · exfalso
    have hcycle := R.sameCycle_rotation h v hvertex
    have heq : h = v := hcycle.eq_of_left (show Function.IsFixedPt R.rotation h from hh)
    have hedge := congrArg Prod.fst heq
    simp [h, v, lowerHorizontal, lowerVertical] at hedge
  · exact hv

/-- The bottom bond's upper face and the left bond's exterior face therefore
coincide in every rotation system. -/
lemma faceOf_lowerHorizontal_true_eq_faceOf_lowerVertical_false {m n : ℕ}
    (R : RotationSystem (rectanglePrimal m n)) :
    R.faceOf (lowerHorizontal m n, true) =
      R.faceOf (lowerVertical m n, false) := by
  calc
    R.faceOf (lowerHorizontal m n, true) =
        R.faceOf (reverse (rectanglePrimal m n) (lowerHorizontal m n, false)) := rfl
    _ = R.faceOf (R.rotation (lowerHorizontal m n, false)) :=
      R.faceOf_reverse_eq_faceOf_rotation (lowerHorizontal m n, false)
    _ = R.faceOf (lowerVertical m n, false) := by rw [rotation_lowerHorizontal R]

/-- **No rotation system has the face-edge incidence prescribed by
`rectanglePair`.**  The obstruction holds for every rectangle and needs only
the two local rotation axioms. -/
theorem no_rotationSystem_faceEquiv_rectanglePair {m n : ℕ}
    (R : RotationSystem (rectanglePrimal m n)) :
    ¬ ∃ (faceEquiv : R.Face ≃ Face m n),
      (∀ e : Edge m n,
        faceEquiv (R.dualPair.faceDual.source e) =
          (rectanglePair m n).faceDual.source e) ∧
      (∀ e : Edge m n,
        faceEquiv (R.dualPair.faceDual.target e) =
          (rectanglePair m n).faceDual.target e) := by
  rintro ⟨faceEquiv, hsource, htarget⟩
  have hface := faceOf_lowerHorizontal_true_eq_faceOf_lowerVertical_false R (m := m) (n := n)
  have hmapped := congrArg faceEquiv hface
  have ht := htarget (lowerHorizontal m n)
  have hs := hsource (lowerVertical m n)
  change faceEquiv (R.faceOf (lowerHorizontal m n, true)) =
    horizontalUpper 0 0 at ht
  change faceEquiv (R.faceOf (lowerVertical m n, false)) =
    verticalLeft 0 0 at hs
  rw [ht, hs] at hmapped
  simp [horizontalUpper, verticalLeft] at hmapped

/-- In particular, the `R`, `faceEquiv`, `hsource`, and `htarget` inputs to the
rectangular assembly theorem cannot be supplied simultaneously. -/
theorem no_rectangularRotation_family_with_exact_incidence :
    ¬ ∃ (R : ∀ m n : ℕ, RotationSphere (rectanglePrimal m n))
      (faceEquiv : ∀ (m n : ℕ), (R m n).toRotationSystem.Face ≃ Face m n),
      (∀ (m n : ℕ) (e : Edge m n),
        faceEquiv m n ((R m n).toRotationSystem.dualPair.faceDual.source e) =
          (rectanglePair m n).faceDual.source e) ∧
      (∀ (m n : ℕ) (e : Edge m n),
        faceEquiv m n ((R m n).toRotationSystem.dualPair.faceDual.target e) =
          (rectanglePair m n).faceDual.target e) := by
  rintro ⟨R, faceEquiv, hsource, htarget⟩
  exact no_rotationSystem_faceEquiv_rectanglePair (R 0 0).toRotationSystem
    ⟨faceEquiv 0 0, hsource 0 0, htarget 0 0⟩

#check @FK.PlaneTopology.GridDualExteriorAssembly.RectangleRotationObstruction.rotation_lowerHorizontal
#check @FK.PlaneTopology.GridDualExteriorAssembly.RectangleRotationObstruction.faceOf_lowerHorizontal_true_eq_faceOf_lowerVertical_false
#check @FK.PlaneTopology.GridDualExteriorAssembly.RectangleRotationObstruction.no_rotationSystem_faceEquiv_rectanglePair
#check @FK.PlaneTopology.GridDualExteriorAssembly.RectangleRotationObstruction.no_rectangularRotation_family_with_exact_incidence

#print axioms FK.PlaneTopology.GridDualExteriorAssembly.RectangleRotationObstruction.rotation_lowerHorizontal
#print axioms FK.PlaneTopology.GridDualExteriorAssembly.RectangleRotationObstruction.faceOf_lowerHorizontal_true_eq_faceOf_lowerVertical_false
#print axioms FK.PlaneTopology.GridDualExteriorAssembly.RectangleRotationObstruction.no_rotationSystem_faceEquiv_rectanglePair
#print axioms FK.PlaneTopology.GridDualExteriorAssembly.RectangleRotationObstruction.no_rectangularRotation_family_with_exact_incidence

end FK.PlaneTopology.GridDualExteriorAssembly.RectangleRotationObstruction
