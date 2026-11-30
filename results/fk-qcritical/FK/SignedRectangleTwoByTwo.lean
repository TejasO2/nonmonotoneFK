import FK.SignedRectangleCoverage

/-!
# An exact signed rotation for the two-by-two-cell rectangle

This file constructs the planar counterclockwise rotation of
`rectanglePrimal 1 1`, proves its five face cycles, and identifies them with
`Face 1 1`.  The signed source and target formulas of
`SignedRectangleCoverage` are then checked on every edge.  This is a genuine
`RotationSphere`, not a relabelling of a labelled-dual-pair certificate.
-/

namespace FK.PlaneTopology.SignedRectangleTwoByTwo

open Set
open scoped Classical
open FK.Configuration
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid.Cellular.Rotation
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal
open FK.PlaneTopology.SignedRectangleCoverage
open FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding

/-- The twelve edges, row-major within horizontal and vertical edges. -/
def edge : Fin 12 → Edge 1 1 := ![
  Sum.inl (0, 0), Sum.inl (1, 0),
  Sum.inl (0, 1), Sum.inl (1, 1),
  Sum.inl (0, 2), Sum.inl (1, 2),
  Sum.inr (0, 0), Sum.inr (1, 0), Sum.inr (2, 0),
  Sum.inr (0, 1), Sum.inr (1, 1), Sum.inr (2, 1)]

def edgeIndex : Edge 1 1 → Fin 12
  | Sum.inl (i, j) => ⟨2 * j.val + i.val, by
      have := i.isLt
      have := j.isLt
      omega⟩
  | Sum.inr (i, j) => ⟨6 + 3 * j.val + i.val, by
      have := i.isLt
      have := j.isLt
      omega⟩

lemma edge_edgeIndex (e : Edge 1 1) : edge (edgeIndex e) = e := by
  rcases e with (⟨i, j⟩ | ⟨i, j⟩) <;>
    fin_cases i <;> fin_cases j <;> rfl

/-- A dart indexed by its position in `edge`. -/
def dt (e : Fin 12) (b : Bool) : Dart (rectanglePrimal 1 1) := (edge e, b)

lemma exists_edge_index (e : Edge 1 1) : ∃ k, e = edge k :=
  ⟨edgeIndex e, (edge_edgeIndex e).symm⟩

/-- Counterclockwise rotation at each vertex. -/
def dartMap : Dart (rectanglePrimal 1 1) → Dart (rectanglePrimal 1 1) := fun d =>
  cond d.2
    ((![dt 1 false, dt 8 false, dt 7 true, dt 8 true,
      dt 10 true, dt 11 true, dt 2 false, dt 3 false,
      dt 11 false, dt 4 false, dt 5 false, dt 5 true] :
      Fin 12 → Dart (rectanglePrimal 1 1)) (edgeIndex d.1))
    ((![dt 6 false, dt 7 false, dt 9 false, dt 10 false,
      dt 9 true, dt 4 true, dt 0 false, dt 0 true,
      dt 1 true, dt 6 true, dt 2 true, dt 3 true] :
      Fin 12 → Dart (rectanglePrimal 1 1)) (edgeIndex d.1))

/-- The inverse clockwise rotation. -/
def dartInv : Dart (rectanglePrimal 1 1) → Dart (rectanglePrimal 1 1) := fun d =>
  cond d.2
    ((![dt 7 false, dt 8 false, dt 10 false, dt 11 false,
      dt 5 false, dt 11 true, dt 9 false, dt 2 true,
      dt 3 true, dt 4 false, dt 4 true, dt 5 true] :
      Fin 12 → Dart (rectanglePrimal 1 1)) (edgeIndex d.1))
    ((![dt 6 false, dt 0 true, dt 6 true, dt 7 true,
      dt 9 true, dt 10 true, dt 0 false, dt 1 false,
      dt 1 true, dt 2 false, dt 3 false, dt 8 true] :
      Fin 12 → Dart (rectanglePrimal 1 1)) (edgeIndex d.1))

lemma dartInv_dartMap (d : Dart (rectanglePrimal 1 1)) :
    dartInv (dartMap d) = d := by
  rcases d with ⟨e, b⟩
  obtain ⟨k, rfl⟩ := exists_edge_index e
  fin_cases k <;> cases b <;> rfl

lemma dartMap_dartInv (d : Dart (rectanglePrimal 1 1)) :
    dartMap (dartInv d) = d := by
  rcases d with ⟨e, b⟩
  obtain ⟨k, rfl⟩ := exists_edge_index e
  fin_cases k <;> cases b <;> rfl

def dartRotation : Equiv.Perm (Dart (rectanglePrimal 1 1)) where
  toFun := dartMap
  invFun := dartInv
  left_inv := dartInv_dartMap
  right_inv := dartMap_dartInv

/-- Iterated local rotation, with natural-number orbit witnesses. -/
def rotationPath : ℕ → Dart (rectanglePrimal 1 1) → Dart (rectanglePrimal 1 1)
  | 0, d => d
  | n + 1, d => dartRotation (rotationPath n d)

lemma sameCycle_rotationPath (d : Dart (rectanglePrimal 1 1)) (n : ℕ) :
    dartRotation.SameCycle d (rotationPath n d) := by
  induction n with
  | zero => exact Equiv.Perm.SameCycle.rfl
  | succ n ih =>
      exact ih.trans ⟨1, by
        change dartRotation (rotationPath n d) = dartRotation (rotationPath n d)
        rfl⟩

def vertexIndex : Vertex 1 1 → Fin 9
  | (i, j) => ⟨3 * j.val + i.val, by
      have := i.isLt
      have := j.isLt
      omega⟩

/-- One nominated dart at each of the nine vertices. -/
def localBaseData : Fin 9 → Dart (rectanglePrimal 1 1) := ![
  dt 0 false, dt 0 true, dt 1 true,
  dt 2 false, dt 2 true, dt 3 true,
  dt 4 false, dt 4 true, dt 5 true]

def localBase (v : Vertex 1 1) : Dart (rectanglePrimal 1 1) :=
  localBaseData (vertexIndex v)

/-- Distance from a dart to its nominated local base. -/
def localSteps : Dart (rectanglePrimal 1 1) → ℕ := fun d =>
  cond d.2
    ((![0, 0, 0, 0, 0, 0, 1, 3, 2, 1, 2, 1] : Fin 12 → ℕ) (edgeIndex d.1))
    ((![0, 2, 0, 2, 0, 1, 1, 1, 1, 2, 1, 1] : Fin 12 → ℕ) (edgeIndex d.1))

lemma rotationPath_localSteps (d : Dart (rectanglePrimal 1 1)) :
    rotationPath (localSteps d) d = localBase (vertex (rectanglePrimal 1 1) d) := by
  rcases d with ⟨e, b⟩
  obtain ⟨k, rfl⟩ := exists_edge_index e
  fin_cases k <;> cases b <;> rfl

lemma sameCycle_localBase (d : Dart (rectanglePrimal 1 1)) :
    dartRotation.SameCycle d (localBase (vertex (rectanglePrimal 1 1) d)) := by
  rw [← rotationPath_localSteps d]
  exact sameCycle_rotationPath d _

/-- The genuine twenty-four-dart rotation system. -/
def rotationSystem : RotationSystem (rectanglePrimal 1 1) where
  rotation := dartRotation
  vertex_rotation := by
    rintro ⟨e, b⟩
    obtain ⟨k, rfl⟩ := exists_edge_index e
    fin_cases k <;> cases b <;> rfl
  sameCycle_rotation := by
    intro d d' hd
    apply (sameCycle_localBase d).trans
    rw [hd]
    exact (sameCycle_localBase d').symm

/-- Face labels are the four bounded cells and the single exterior. -/
def faceLabel : Dart (rectanglePrimal 1 1) → Face 1 1 := fun d =>
  cond d.2
    ((![some (0, 0), some (1, 0), some (0, 1), some (1, 1),
      none, none, none, some (0, 0), some (1, 0),
      none, some (0, 1), some (1, 1)] : Fin 12 → Face 1 1) (edgeIndex d.1))
    ((![none, none, some (0, 0), some (1, 0), some (0, 1), some (1, 1),
      some (0, 0), some (1, 0), none, some (0, 1), some (1, 1), none] :
      Fin 12 → Face 1 1) (edgeIndex d.1))

lemma faceLabel_facePerm (d : Dart (rectanglePrimal 1 1)) :
    faceLabel (rotationSystem.facePerm d) = faceLabel d := by
  rcases d with ⟨e, b⟩
  obtain ⟨k, rfl⟩ := exists_edge_index e
  fin_cases k <;> cases b <;> rfl

lemma facePerm_pow_faceLabel (d : Dart (rectanglePrimal 1 1)) (n : ℕ) :
    faceLabel ((rotationSystem.facePerm ^ n) d) = faceLabel d := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, faceLabel_facePerm]
      exact ih

lemma faceLabel_eq_of_sameCycle {d d' : Dart (rectanglePrimal 1 1)}
    (h : rotationSystem.facePerm.SameCycle d d') : faceLabel d = faceLabel d' := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← facePerm_pow_faceLabel d n, hn]

/-- Iterated face traversal, used to give explicit quotient-cycle proofs. -/
def facePath : ℕ → Dart (rectanglePrimal 1 1) → Dart (rectanglePrimal 1 1)
  | 0, d => d
  | n + 1, d => rotationSystem.facePerm (facePath n d)

lemma sameCycle_facePath (d : Dart (rectanglePrimal 1 1)) (n : ℕ) :
    rotationSystem.facePerm.SameCycle d (facePath n d) := by
  induction n with
  | zero => exact Equiv.Perm.SameCycle.rfl
  | succ n ih =>
      exact ih.trans ⟨1, by
        change rotationSystem.facePerm (facePath n d) =
          rotationSystem.facePerm (facePath n d)
        rfl⟩

def cellIndex : Cell 1 1 → Fin 4
  | (i, j) => ⟨2 * j.val + i.val, by
      have := i.isLt
      have := j.isLt
      omega⟩

/-- First darts in the four bounded face cycles. -/
def cellBaseData : Fin 4 → Dart (rectanglePrimal 1 1) := ![
  dt 0 true, dt 1 true, dt 2 true, dt 3 true]

/-- First darts in the exterior cycle and the four bounded cycles. -/
def baseDart : Face 1 1 → Dart (rectanglePrimal 1 1)
  | none => dt 0 false
  | some c => cellBaseData (cellIndex c)

/-- Distance from each dart to its nominated face-cycle base. -/
def faceSteps : Dart (rectanglePrimal 1 1) → ℕ := fun d =>
  cond d.2
    ((![0, 0, 0, 0, 3, 4, 1, 1, 1, 2, 1, 1] : Fin 12 → ℕ) (edgeIndex d.1))
    ((![0, 7, 2, 2, 2, 2, 3, 3, 6, 3, 3, 5] : Fin 12 → ℕ) (edgeIndex d.1))

lemma facePath_faceSteps (d : Dart (rectanglePrimal 1 1)) :
    facePath (faceSteps d) d = baseDart (faceLabel d) := by
  rcases d with ⟨e, b⟩
  obtain ⟨k, rfl⟩ := exists_edge_index e
  fin_cases k <;> cases b <;> rfl

lemma faceOf_base (d : Dart (rectanglePrimal 1 1)) :
    rotationSystem.faceOf d = rotationSystem.faceOf (baseDart (faceLabel d)) := by
  apply rotationSystem.faceOf_eq_iff.2
  rw [← facePath_faceSteps d]
  exact sameCycle_facePath d _

lemma faceLabel_baseDart (f : Face 1 1) : faceLabel (baseDart f) = f := by
  cases f with
  | none => rfl
  | some c =>
      rcases c with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> rfl

/-- The five quotient face cycles, identified with the actual rectangle faces. -/
noncomputable def combFaceEquiv : rotationSystem.Face ≃ Face 1 1 where
  toFun f := Quotient.liftOn f faceLabel (fun _ _ h => faceLabel_eq_of_sameCycle h)
  invFun f := rotationSystem.faceOf (baseDart f)
  left_inv f := by
    refine Quotient.inductionOn f (fun d => ?_)
    exact (faceOf_base d).symm
  right_inv f := faceLabel_baseDart f

noncomputable instance fintypeFace : Fintype rotationSystem.Face :=
  rotationSystem.dualPair.fintypeFace

theorem card_face : Fintype.card rotationSystem.Face = 5 := by
  rw [Fintype.card_congr combFaceEquiv]
  decide

/-- The exact spherical rotation: `5 + 9 = 12 + 2`. -/
def sphere : RotationSphere (rectanglePrimal 1 1) where
  toRotationSystem := rotationSystem
  nonemptyVertex := ⟨(0, 0)⟩
  nonemptyDart := ⟨dt 0 false⟩
  primal_preconnected := primal_preconnected 1 1
  euler := by
    change Fintype.card rotationSystem.Face + Fintype.card (Vertex 1 1) =
      Fintype.card (Edge 1 1) + 2
    rw [card_face]
    decide

/-- The face equivalence carried by the actual `RotationSphere`. -/
noncomputable def faceEquiv : sphere.toRotationSystem.Face ≃ Face 1 1 :=
  combFaceEquiv

/-- Every lower/left signed source face is the specified actual face. -/
theorem faceEquiv_signedDualSource (e : Edge 1 1) :
    faceEquiv (signedDualSource sphere.toRotationSystem e) =
      (rectanglePair 1 1).faceDual.source e := by
  obtain ⟨k, rfl⟩ := exists_edge_index e
  fin_cases k <;> rfl

/-- Every upper/right signed target face is the specified actual face. -/
theorem faceEquiv_signedDualTarget (e : Edge 1 1) :
    faceEquiv (signedDualTarget sphere.toRotationSystem e) =
      (rectanglePair 1 1).faceDual.target e := by
  obtain ⟨k, rfl⟩ := exists_edge_index e
  fin_cases k <;> rfl

/-- The constructed example has an actual exterior-avoiding local vertex. -/
theorem exists_exteriorAvoiding_vertex :
    ∃ u : Vertex 1 1, ∀ d : Dart (rectanglePrimal 1 1),
      vertex (rectanglePrimal 1 1) d = u →
        sphere.toRotationSystem.faceOf d ≠
          nominatedExterior sphere.toRotationSystem faceEquiv :=
  exists_exteriorAvoiding_vertex_of_one_le (m := 1) (n := 1) le_rfl le_rfl
    sphere.toRotationSystem faceEquiv faceEquiv_signedDualSource
    faceEquiv_signedDualTarget

/-- Whole-grid exterior-avoiding coverage at every integer translation. -/
theorem exteriorAvoidingCoverage (a : GridV) :
    ExteriorAvoidingCoverage (translatedGridPrimalEmbedding a)
      sphere.toRotationSystem
      (nominatedExterior sphere.toRotationSystem faceEquiv) :=
  exteriorAvoidingCoverage_of_signed_faces a sphere.toRotationSystem faceEquiv
    faceEquiv_signedDualSource faceEquiv_signedDualTarget

#check FK.PlaneTopology.SignedRectangleTwoByTwo.sphere
#check FK.PlaneTopology.SignedRectangleTwoByTwo.combFaceEquiv
#check FK.PlaneTopology.SignedRectangleTwoByTwo.faceEquiv_signedDualSource
#check FK.PlaneTopology.SignedRectangleTwoByTwo.faceEquiv_signedDualTarget
#check FK.PlaneTopology.SignedRectangleTwoByTwo.exists_exteriorAvoiding_vertex
#check FK.PlaneTopology.SignedRectangleTwoByTwo.exteriorAvoidingCoverage

#print axioms FK.PlaneTopology.SignedRectangleTwoByTwo.sphere
#print axioms FK.PlaneTopology.SignedRectangleTwoByTwo.combFaceEquiv
#print axioms FK.PlaneTopology.SignedRectangleTwoByTwo.faceEquiv_signedDualSource
#print axioms FK.PlaneTopology.SignedRectangleTwoByTwo.faceEquiv_signedDualTarget
#print axioms FK.PlaneTopology.SignedRectangleTwoByTwo.exists_exteriorAvoiding_vertex
#print axioms FK.PlaneTopology.SignedRectangleTwoByTwo.exteriorAvoidingCoverage

end FK.PlaneTopology.SignedRectangleTwoByTwo
