import FK.SignedRectangleTwoByTwo
import FK.OneSegmentWindow

/-!
# Rotation-level attachment of a quadrilateral cell

A new two-vertex, three-edge path is attached along an oriented old edge.
The old edge must be non-looping and (for the face formula below) its two
incident faces must be distinct.  This is the dart-permutation operation
absent from the matroidal wedge and facial-subdivision modules.
-/

namespace FK.PlaneTopology.SignedCellAttachment

open scoped Classical
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid.Cellular.Rotation
open Equiv.Perm

noncomputable section

variable (G : LabelledMultigraph) (e : G.Edge)

abbrev NewVertex := G.Vertex ⊕ Bool
abbrev NewEdge := G.Edge ⊕ Fin 3

/-- Add the path `target e → y → x → source e`. -/
def attachGraph : LabelledMultigraph where
  Vertex := NewVertex G
  Edge := NewEdge G
  source
    | Sum.inl a => Sum.inl (G.source a)
    | Sum.inr 0 => Sum.inl (G.target e)
    | Sum.inr 1 => Sum.inr true
    | Sum.inr 2 => Sum.inr false
  target
    | Sum.inl a => Sum.inl (G.target a)
    | Sum.inr 0 => Sum.inr true
    | Sum.inr 1 => Sum.inr false
    | Sum.inr 2 => Sum.inl (G.source e)

variable {G : LabelledMultigraph} (e : G.Edge)

abbrev oldD (d : Dart G) : Dart (attachGraph G e) := (Sum.inl d.1, d.2)
abbrev newD (k : Fin 3) (b : Bool) : Dart (attachGraph G e) := (Sum.inr k, b)

abbrev predecessor (R : RotationSystem G) : Dart G := R.rotation.symm (e, true)

@[simp] lemma vertex_oldD (d : Dart G) :
    vertex (attachGraph G e) (oldD e d) = Sum.inl (vertex G d) := by
  rcases d with ⟨a,b⟩; cases b <;> rfl

@[simp] lemma vertex_newD_zero_false :
    vertex (attachGraph G e) (newD e 0 false) = Sum.inl (G.target e) := rfl
@[simp] lemma vertex_newD_zero_true :
    vertex (attachGraph G e) (newD e 0 true) = Sum.inr true := rfl
@[simp] lemma vertex_newD_one_false :
    vertex (attachGraph G e) (newD e 1 false) = Sum.inr true := rfl
@[simp] lemma vertex_newD_one_true :
    vertex (attachGraph G e) (newD e 1 true) = Sum.inr false := rfl
@[simp] lemma vertex_newD_two_false :
    vertex (attachGraph G e) (newD e 2 false) = Sum.inr false := rfl
@[simp] lemma vertex_newD_two_true :
    vertex (attachGraph G e) (newD e 2 true) = Sum.inl (G.source e) := rfl

lemma vertex_predecessor (R : RotationSystem G) :
    vertex G (predecessor e R) = G.target e := by
  have h := R.vertex_rotation (predecessor e R)
  rw [show R.rotation (predecessor e R) = (e, true) by
    exact R.rotation.apply_symm_apply _] at h
  exact h.symm

lemma old_injective : Function.Injective (@oldD G e) := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ h
  cases h
  rfl

lemma false_ne_predecessor (R : RotationSystem G) (hne : G.source e ≠ G.target e) :
    (e, false) ≠ predecessor e R := by
  intro h
  apply hne
  calc
    G.source e = vertex G (e, false) := rfl
    _ = vertex G (predecessor e R) := congrArg (vertex G) h
    _ = G.target e := vertex_predecessor e R

lemma predecessor_ne_false (R : RotationSystem G) (hne : G.source e ≠ G.target e) :
    predecessor e R ≠ (e, false) := (false_ne_predecessor e R hne).symm

/-- Rotation after inserting the six new darts. -/
def rotationMap (R : RotationSystem G) : Dart (attachGraph G e) → Dart (attachGraph G e)
  | (Sum.inl a, b) =>
      if (a,b) = (e, false) then newD e 2 true
      else if (a,b) = predecessor e R then newD e 0 false
      else oldD e (R.rotation (a,b))
  | (Sum.inr 0, false) => oldD e (e, true)
  | (Sum.inr 0, true) => newD e 1 false
  | (Sum.inr 1, false) => newD e 0 true
  | (Sum.inr 1, true) => newD e 2 false
  | (Sum.inr 2, false) => newD e 1 true
  | (Sum.inr 2, true) => oldD e (R.rotation (e, false))

/-- The pointwise inverse of `rotationMap`. -/
def rotationInv (R : RotationSystem G) : Dart (attachGraph G e) → Dart (attachGraph G e)
  | (Sum.inl a, b) =>
      if (a,b) = (e, true) then newD e 0 false
      else if (a,b) = R.rotation (e, false) then newD e 2 true
      else oldD e (R.rotation.symm (a,b))
  | (Sum.inr 0, false) => oldD e (predecessor e R)
  | (Sum.inr 0, true) => newD e 1 false
  | (Sum.inr 1, false) => newD e 0 true
  | (Sum.inr 1, true) => newD e 2 false
  | (Sum.inr 2, false) => newD e 1 true
  | (Sum.inr 2, true) => oldD e (e, false)

lemma rotation_ne_true_of_ne_predecessor (R : RotationSystem G) {d : Dart G}
    (hd : d ≠ predecessor e R) : R.rotation d ≠ (e, true) := by
  intro h
  apply hd
  apply R.rotation.injective
  rw [h]
  exact (R.rotation.apply_symm_apply _).symm

lemma rotation_false_ne_true (R : RotationSystem G) (hne : G.source e ≠ G.target e) :
    R.rotation (e, false) ≠ (e, true) := by
  exact rotation_ne_true_of_ne_predecessor e R (false_ne_predecessor e R hne)

attribute [simp] predecessor_ne_false false_ne_predecessor rotation_false_ne_true

lemma rotationInv_rotationMap (R : RotationSystem G) (hne : G.source e ≠ G.target e) :
    Function.LeftInverse (rotationInv e R) (rotationMap e R) := by
  rintro ⟨a | k, b⟩
  · cases b
    · by_cases ha : a = e
      · subst a
        simp [rotationMap, rotationInv, oldD, newD]
      · by_cases hp : (a,false) = predecessor e R
        · have hrt : R.rotation (a,false) = (e, true) := by
            rw [hp]
            exact R.rotation.apply_symm_apply _
          calc
            rotationInv e R (rotationMap e R (oldD e (a,false))) =
                rotationInv e R (newD e 0 false) := congrArg _ (by
                  simp [rotationMap, ha, hp, hrt, predecessor_ne_false e R hne])
            _ = oldD e (predecessor e R) := rfl
            _ = oldD e (a,false) := congrArg _ hp.symm
        · have hrt : R.rotation (a,false) ≠ (e, true) :=
            rotation_ne_true_of_ne_predecessor e R hp
          have hrf : R.rotation (a,false) ≠ R.rotation (e, false) := by
            intro h
            apply ha
            exact congrArg (fun d : Dart G => d.1) (R.rotation.injective h)
          simp [rotationMap, rotationInv, oldD, newD, ha, hp, hrt, hrf]
    · by_cases hp : (a,true) = predecessor e R
      · have hrt : R.rotation (a,true) = (e, true) := by
          rw [hp]
          exact R.rotation.apply_symm_apply _
        calc
          rotationInv e R (rotationMap e R (oldD e (a,true))) =
              rotationInv e R (newD e 0 false) := congrArg _ (by
                simp [rotationMap, hp, hrt, predecessor_ne_false e R hne])
          _ = oldD e (predecessor e R) := rfl
          _ = oldD e (a,true) := congrArg _ hp.symm
      · have hrt : R.rotation (a,true) ≠ (e, true) :=
          rotation_ne_true_of_ne_predecessor e R hp
        by_cases ha : a = e
        · subst a
          simp [rotationMap, rotationInv, oldD, newD, hp, hrt,
            rotation_false_ne_true e R hne]
        · have hrf : R.rotation (a,true) ≠ R.rotation (e, false) := by
            intro h
            have heq := R.rotation.injective h
            cases heq
          simp [rotationMap, rotationInv, oldD, newD, ha, hp, hrt, hrf]
  · fin_cases k <;> cases b <;>
      simp [rotationMap, rotationInv, oldD, newD,
        false_ne_predecessor e R hne, predecessor_ne_false e R hne,
        rotation_false_ne_true e R hne]

lemma rotationMap_rotationInv (R : RotationSystem G) (hne : G.source e ≠ G.target e) :
    Function.RightInverse (rotationInv e R) (rotationMap e R) := by
  have hi : Function.Injective (rotationMap e R) :=
    (rotationInv_rotationMap e R hne).injective
  have hs : Function.Surjective (rotationMap e R) := Finite.surjective_of_injective hi
  intro d
  obtain ⟨x,rfl⟩ := hs d
  rw [rotationInv_rotationMap e R hne x]

def dartRotation (R : RotationSystem G) (hne : G.source e ≠ G.target e) :
    Equiv.Perm (Dart (attachGraph G e)) where
  toFun := rotationMap e R
  invFun := rotationInv e R
  left_inv := rotationInv_rotationMap e R hne
  right_inv := rotationMap_rotationInv e R hne

lemma sameCycle_of_apply {α : Type*} (f : Equiv.Perm α) {x y : α} (h : f x = y) :
    f.SameCycle x y := ⟨1, by simpa using h⟩

@[simp] lemma dartRotation_false (R : RotationSystem G) (hne : G.source e ≠ G.target e) :
    dartRotation e R hne (oldD e (e, false)) = newD e 2 true := by
  simp [dartRotation, rotationMap]
@[simp] lemma dartRotation_predecessor (R : RotationSystem G) (hne : G.source e ≠ G.target e) :
    dartRotation e R hne (oldD e (predecessor e R)) = newD e 0 false := by
  simp [dartRotation, rotationMap, predecessor_ne_false e R hne]
@[simp] lemma dartRotation_two_true (R : RotationSystem G) (hne : G.source e ≠ G.target e) :
    dartRotation e R hne (newD e 2 true) = oldD e (R.rotation (e, false)) := by
  rfl
@[simp] lemma dartRotation_zero_false (R : RotationSystem G) (hne : G.source e ≠ G.target e) :
    dartRotation e R hne (newD e 0 false) = oldD e (e, true) := rfl
@[simp] lemma dartRotation_zero_true (R : RotationSystem G) (hne : G.source e ≠ G.target e) :
    dartRotation e R hne (newD e 0 true) = newD e 1 false := rfl
@[simp] lemma dartRotation_one_false (R : RotationSystem G) (hne : G.source e ≠ G.target e) :
    dartRotation e R hne (newD e 1 false) = newD e 0 true := rfl
@[simp] lemma dartRotation_one_true (R : RotationSystem G) (hne : G.source e ≠ G.target e) :
    dartRotation e R hne (newD e 1 true) = newD e 2 false := rfl
@[simp] lemma dartRotation_two_false (R : RotationSystem G) (hne : G.source e ≠ G.target e) :
    dartRotation e R hne (newD e 2 false) = newD e 1 true := rfl

lemma vertex_rotationMap (R : RotationSystem G) (hne : G.source e ≠ G.target e)
    (d : Dart (attachGraph G e)) :
    vertex (attachGraph G e) (rotationMap e R d) = vertex (attachGraph G e) d := by
  rcases d with ⟨a | k, b⟩
  · cases b
    · change vertex (attachGraph G e) (rotationMap e R (oldD e (a,false))) =
        Sum.inl (vertex G (a,false))
      by_cases ha : a = e
      · subst a
        simp [rotationMap, vertex, oldD, newD, attachGraph]
      · by_cases hp : (a,false) = predecessor e R
        · rw [show rotationMap e R (oldD e (a,false)) = newD e 0 false by
            simp [rotationMap, ha, hp, predecessor_ne_false e R hne]]
          rw [vertex_newD_zero_false, hp, vertex_predecessor]
        · rw [show rotationMap e R (oldD e (a,false)) =
            oldD e (R.rotation (a,false)) by simp [rotationMap, ha, hp]]
          rw [vertex_oldD, R.vertex_rotation]
    · change vertex (attachGraph G e) (rotationMap e R (oldD e (a,true))) =
        Sum.inl (vertex G (a,true))
      by_cases hp : (a,true) = predecessor e R
      · rw [show rotationMap e R (oldD e (a,true)) = newD e 0 false by
          simp [rotationMap, hp, predecessor_ne_false e R hne]]
        rw [vertex_newD_zero_false, hp, vertex_predecessor]
      · rw [show rotationMap e R (oldD e (a,true)) =
          oldD e (R.rotation (a,true)) by simp [rotationMap, hp]]
        rw [vertex_oldD, R.vertex_rotation]
  · fin_cases k <;> cases b
    all_goals try simp [rotationMap, vertex, oldD, newD, attachGraph]
    change vertex (attachGraph G e) (oldD e (R.rotation (e, false))) =
      Sum.inl (G.source e)
    rw [vertex_oldD, R.vertex_rotation]
    rfl

/-- One old rotation step lifts to one or two attached rotation steps. -/
lemma sameCycle_old_step (R : RotationSystem G) (hne : G.source e ≠ G.target e)
    (d : Dart G) :
    (dartRotation e R hne).SameCycle (oldD e d) (oldD e (R.rotation d)) := by
  by_cases hf : d = (e, false)
  · subst d
    exact (sameCycle_of_apply _ (dartRotation_false e R hne)).trans
      (sameCycle_of_apply _ (dartRotation_two_true e R hne))
  · by_cases hp : d = predecessor e R
    · subst d
      apply (sameCycle_of_apply _ (dartRotation_predecessor e R hne)).trans
      apply sameCycle_of_apply
      simp [dartRotation_zero_false, predecessor]
    · apply sameCycle_of_apply
      rcases d with ⟨a,b⟩
      simp [dartRotation, rotationMap, oldD, hf, hp]

lemma sameCycle_old_pow (R : RotationSystem G) (hne : G.source e ≠ G.target e)
    (d : Dart G) (n : ℕ) :
    (dartRotation e R hne).SameCycle (oldD e d) (oldD e ((R.rotation ^ n) d)) := by
  induction n with
  | zero => exact SameCycle.rfl
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (sameCycle_old_step e R hne _)

lemma sameCycle_old (R : RotationSystem G) (hne : G.source e ≠ G.target e)
    {d d' : Dart G} (h : R.rotation.SameCycle d d') :
    (dartRotation e R hne).SameCycle (oldD e d) (oldD e d') := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← hn]
  exact sameCycle_old_pow e R hne d n

lemma sameCycle_old_new (R : RotationSystem G) (hne : G.source e ≠ G.target e)
    (d : Dart G) (k : Fin 3) (b : Bool)
    (hd : vertex (attachGraph G e) (oldD e d) =
      vertex (attachGraph G e) (newD e k b)) :
    (dartRotation e R hne).SameCycle (oldD e d) (newD e k b) := by
  rcases d with ⟨a,b'⟩
  have hp (b : Bool)
      (h : vertex G (a,b) = G.target e) :
      (dartRotation e R hne).SameCycle (oldD e (a,b)) (newD e 0 false) :=
    (sameCycle_old e R hne (R.sameCycle_rotation (a,b) (predecessor e R) <|
      h.trans (vertex_predecessor e R).symm)).trans
      (sameCycle_of_apply _ (dartRotation_predecessor e R hne))
  have hf (b : Bool)
      (h : vertex G (a,b) = G.source e) :
      (dartRotation e R hne).SameCycle (oldD e (a,b)) (newD e 2 true) :=
    (sameCycle_old e R hne (R.sameCycle_rotation (a,b) (e, false) h)).trans
      (sameCycle_of_apply _ (dartRotation_false e R hne))
  cases b'
  · fin_cases k <;> cases b <;> simp [vertex, oldD, newD, attachGraph] at hd
    · exact hp false hd
    · exact hf false hd
  · fin_cases k <;> cases b <;> simp [vertex, oldD, newD, attachGraph] at hd
    · exact hp true hd
    · exact hf true hd

lemma sameCycle_rotationMap (R : RotationSystem G) (hne : G.source e ≠ G.target e)
    (d d' : Dart (attachGraph G e))
    (hd : vertex (attachGraph G e) d = vertex (attachGraph G e) d') :
    (dartRotation e R hne).SameCycle d d' := by
  rcases d with ⟨a | k, b⟩ <;> rcases d' with ⟨a' | k', b'⟩
  · have hd' : (Sum.inl (vertex G (a,b)) : NewVertex G) = Sum.inl (vertex G (a',b')) := by
      rw [← vertex_oldD, ← vertex_oldD]
      exact hd
    exact sameCycle_old e R hne
      (R.sameCycle_rotation (a,b) (a',b') (Sum.inl.inj hd'))
  · exact sameCycle_old_new e R hne (a,b) k' b' hd
  · exact (sameCycle_old_new e R hne (a',b') k b hd.symm).symm
  · fin_cases k <;> fin_cases k' <;> cases b <;> cases b' <;>
      simp [vertex, newD, attachGraph] at hd
    all_goals first
      | exact SameCycle.rfl
      | exact sameCycle_of_apply _ (dartRotation_zero_true e R hne)
      | exact sameCycle_of_apply _ (dartRotation_one_false e R hne)
      | exact sameCycle_of_apply _ (dartRotation_one_true e R hne)
      | exact sameCycle_of_apply _ (dartRotation_two_false e R hne)
      | exact (sameCycle_of_apply _ (dartRotation_zero_true e R hne)).symm
      | exact (sameCycle_of_apply _ (dartRotation_one_false e R hne)).symm
      | exact (sameCycle_of_apply _ (dartRotation_one_true e R hne)).symm
      | exact (sameCycle_of_apply _ (dartRotation_two_false e R hne)).symm
      | exact (hne hd).elim
      | exact (hne hd.symm).elim

def rotationSystem (R : RotationSystem G) (hne : G.source e ≠ G.target e) :
    RotationSystem (attachGraph G e) where
  rotation := dartRotation e R hne
  vertex_rotation := vertex_rotationMap e R hne
  sameCycle_rotation := sameCycle_rotationMap e R hne

end

namespace FaceAttachment

noncomputable section

variable {G : LabelledMultigraph} (e : G.Edge) (R : RotationSystem G)
  (hne : G.source e ≠ G.target e)

lemma rotation_eq_true_iff (d : Dart G) :
    R.rotation d = (e, true) ↔ d = predecessor e R := by
  constructor
  · intro h
    apply R.rotation.injective
    rw [h]
    exact (R.rotation.apply_symm_apply _).symm
  · rintro rfl
    exact R.rotation.apply_symm_apply _

@[simp] lemma facePerm_old_true :
    (rotationSystem e R hne).facePerm (oldD e (e, true)) = newD e 2 true := by
  simp [RotationSystem.facePerm, rotationSystem, dartRotation, rotationMap, reverse]
@[simp] lemma facePerm_zero_false :
    (rotationSystem e R hne).facePerm (newD e 0 false) = newD e 1 false := rfl
@[simp] lemma facePerm_zero_true :
    (rotationSystem e R hne).facePerm (newD e 0 true) = oldD e (e, true) := rfl
@[simp] lemma facePerm_one_false :
    (rotationSystem e R hne).facePerm (newD e 1 false) = newD e 2 false := rfl
@[simp] lemma facePerm_one_true :
    (rotationSystem e R hne).facePerm (newD e 1 true) = newD e 0 true := rfl
@[simp] lemma facePerm_two_false :
    (rotationSystem e R hne).facePerm (newD e 2 false) =
      oldD e (R.rotation (e, false)) := rfl
@[simp] lemma facePerm_two_true :
    (rotationSystem e R hne).facePerm (newD e 2 true) = newD e 1 true := rfl

lemma facePerm_old_of_ne {d : Dart G}
    (hd : d ≠ (e, true)) (hnext : R.facePerm d ≠ (e, true)) :
    (rotationSystem e R hne).facePerm (oldD e d) = oldD e (R.facePerm d) := by
  rcases d with ⟨a,b⟩
  have hr : (a,!b) ≠ predecessor e R := by
    intro h
    apply hnext
    exact (rotation_eq_true_iff e R (a,!b)).2 h
  cases b
  · have hr' : (a,true) ≠ predecessor e R := by simpa using hr
    simp [RotationSystem.facePerm, rotationSystem, dartRotation,
      rotationMap, oldD, reverse, hr', predecessor_ne_false e R hne]
  · have hr' : (a,false) ≠ predecessor e R := by simpa using hr
    have ha : a ≠ e := by
      intro h
      subst a
      exact hd rfl
    simp [RotationSystem.facePerm, rotationSystem, dartRotation,
      rotationMap, oldD, reverse, ha, hr', predecessor_ne_false e R hne]

lemma facePerm_old_pre {d : Dart G}
    (hd : d ≠ (e, true)) (hnext : R.facePerm d = (e, true)) :
    (rotationSystem e R hne).facePerm (oldD e d) = newD e 0 false := by
  rcases d with ⟨a,b⟩
  have hr : (a,!b) = predecessor e R := (rotation_eq_true_iff e R (a,!b)).1 hnext
  cases b
  · have hr' : (a,true) = predecessor e R := by simpa using hr
    simp [RotationSystem.facePerm, rotationSystem, dartRotation,
      rotationMap, oldD, reverse, hr', predecessor_ne_false e R hne]
  · have hr' : (a,false) = predecessor e R := by simpa using hr
    have ha : a ≠ e := by
      intro h
      subst a
      exact hd rfl
    simp [RotationSystem.facePerm, rotationSystem, dartRotation,
      rotationMap, oldD, reverse, ha, hr', predecessor_ne_false e R hne]

/-- `none` is the new cell and `some` retains the old face labels. -/
def faceLabel : Dart (attachGraph G e) → Option R.Face
  | (Sum.inl a, b) => if (a,b) = (e,true) then none else some (R.faceOf (a,b))
  | (Sum.inr _, b) => if b then none else some (R.faceOf (e,true))

lemma faceOf_step (d : Dart G) : R.faceOf (R.facePerm d) = R.faceOf d :=
  ((R.faceOf_eq_iff).2 (sameCycle_of_apply R.facePerm rfl)).symm

lemma faceLabel_facePerm (d : Dart (attachGraph G e)) :
    faceLabel e R ((rotationSystem e R hne).facePerm d) = faceLabel e R d := by
  rcases d with ⟨a | k, b⟩
  · by_cases hd : (a,b) = (e,true)
    · cases hd
      rw [facePerm_old_true e R hne]
      simp [faceLabel]
    · by_cases hnext : R.facePerm (a,b) = (e,true)
      · have hf : R.faceOf (a,b) = R.faceOf (e,true) := by
          rw [← faceOf_step R (a,b), hnext]
        simp [faceLabel, hd, hnext, facePerm_old_pre e R hne hd hnext, hf]
      · simp [faceLabel, hd, hnext, facePerm_old_of_ne e R hne hd hnext,
          faceOf_step]
  · fin_cases k <;> cases b <;> simp [faceLabel]
    exact ⟨rotation_false_ne_true e R hne,
      (R.faceOf_reverse_eq_faceOf_rotation (e,false)).symm⟩

lemma faceLabel_pow (d : Dart (attachGraph G e)) (n : ℕ) :
    faceLabel e R (((rotationSystem e R hne).facePerm ^ n) d) = faceLabel e R d := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, faceLabel_facePerm]
      exact ih

lemma faceLabel_of_sameCycle {d d' : Dart (attachGraph G e)}
    (h : (rotationSystem e R hne).facePerm.SameCycle d d') :
    faceLabel e R d = faceLabel e R d' := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← faceLabel_pow e R hne d n, hn]


lemma oldPow_ne_of_face_ne {d : Dart G}
    (hf : R.faceOf d ≠ R.faceOf (e,true)) (n : ℕ) :
    (R.facePerm ^ n) d ≠ (e,true) := by
  intro hn
  apply hf
  apply (R.faceOf_eq_iff).2
  rw [← hn]
  exact sameCycle_pow_right.mpr SameCycle.rfl

lemma newPow_old_of_avoid {d : Dart G} {n : ℕ}
    (h : ∀ j ≤ n, (R.facePerm ^ j) d ≠ (e,true)) :
    ((rotationSystem e R hne).facePerm ^ n) (oldD e d) =
      oldD e ((R.facePerm ^ n) d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [pow_succ', Equiv.Perm.mul_apply]
      rw [ih (fun j hj => h j (Nat.le.step hj))]
      apply facePerm_old_of_ne e R hne (h n (Nat.le_succ n))
      simpa only [pow_succ', Equiv.Perm.mul_apply] using h (n+1) le_rfl

lemma newSameCycle_nonattach {d : Dart G}
    (hd : d ≠ (e,true)) (hf : R.faceOf d ≠ R.faceOf (e,true)) :
    (rotationSystem e R hne).facePerm.SameCycle
      (oldD e d) (oldD e (R.faceOf d).out) := by
  have hs : R.facePerm.SameCycle d (R.faceOf d).out :=
    (R.faceOf_eq_iff).1 (Quotient.out_eq (R.faceOf d)).symm
  obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
  have hp := newPow_old_of_avoid e R hne
    (fun j _ => oldPow_ne_of_face_ne e R hf j) (n := n) (d := d)
  rw [← hn, ← hp]
  exact sameCycle_pow_right.mpr SameCycle.rfl

lemma newSameCycle_attach {d : Dart G}
    (hd : d ≠ (e,true)) (hf : R.faceOf d = R.faceOf (e,true)) :
    (rotationSystem e R hne).facePerm.SameCycle (oldD e d) (newD e 0 false) := by
  have hs : R.facePerm.SameCycle d (e,true) := (R.faceOf_eq_iff).1 hf
  let ex := hs.exists_nat_pow_eq
  let N := Nat.find ex
  have hN : (R.facePerm ^ N) d = (e,true) := Nat.find_spec ex
  have hN0 : N ≠ 0 := by
    intro hz
    have h := hN
    rw [hz] at h
    exact hd h
  let k := N - 1
  have hNk : N = k + 1 := by
    dsimp [k]
    omega
  have hav (j : ℕ) (hj : j ≤ k) : (R.facePerm ^ j) d ≠ (e,true) := by
    intro heq
    have hle := Nat.find_min' ex heq
    change N ≤ j at hle
    omega
  have hOld : (R.facePerm ^ (k+1)) d = (e,true) := by
    rw [← hNk]
    exact hN
  have hnext : R.facePerm ((R.facePerm ^ k) d) = (e,true) := by
    simpa only [pow_succ', Equiv.Perm.mul_apply] using hOld
  have hp := newPow_old_of_avoid e R hne hav (n := k) (d := d)
  have hpre := facePerm_old_pre e R hne (hav k le_rfl) hnext
  have heq : ((rotationSystem e R hne).facePerm ^ (k+1)) (oldD e d) =
      newD e 0 false := by
    rw [pow_succ', Equiv.Perm.mul_apply, hp, hpre]
  rw [← heq]
  exact sameCycle_pow_right.mpr SameCycle.rfl

def baseDart : Option R.Face → Dart (attachGraph G e)
  | none => oldD e (e,true)
  | some f => if f = R.faceOf (e,true) then newD e 0 false else oldD e f.out

lemma faceLabel_baseDart (f : Option R.Face) :
    faceLabel e R (baseDart e R f) = f := by
  cases f with
  | none => simp [baseDart, faceLabel]
  | some f =>
      by_cases hf : f = R.faceOf (e,true)
      · simp [baseDart, faceLabel, hf]
      · have hface : R.faceOf f.out = f := Quotient.out_eq f
        have hout : f.out ≠ (e,true) := by
          intro h
          apply hf
          calc
            f = R.faceOf f.out := hface.symm
            _ = R.faceOf (e,true) := congrArg R.faceOf h
        simp [baseDart, faceLabel, hf, hout, hface]

lemma sameCycle_new_true (k : Fin 3) :
    (rotationSystem e R hne).facePerm.SameCycle (newD e k true) (oldD e (e,true)) := by
  fin_cases k
  · exact sameCycle_of_apply _ (facePerm_zero_true e R hne)
  · exact (sameCycle_of_apply _ (facePerm_one_true e R hne)).trans
      (sameCycle_of_apply _ (facePerm_zero_true e R hne))
  · exact ((sameCycle_of_apply _ (facePerm_two_true e R hne)).trans
      (sameCycle_of_apply _ (facePerm_one_true e R hne))).trans
      (sameCycle_of_apply _ (facePerm_zero_true e R hne))

lemma sameCycle_new_false (k : Fin 3) :
    (rotationSystem e R hne).facePerm.SameCycle (newD e k false) (newD e 0 false) := by
  fin_cases k
  · exact SameCycle.rfl
  · exact (sameCycle_of_apply _ (facePerm_zero_false e R hne)).symm
  · exact ((sameCycle_of_apply _ (facePerm_zero_false e R hne)).trans
      (sameCycle_of_apply _ (facePerm_one_false e R hne))).symm

lemma sameCycle_baseDart (d : Dart (attachGraph G e)) :
    (rotationSystem e R hne).facePerm.SameCycle d
      (baseDart e R (faceLabel e R d)) := by
  rcases d with ⟨a | k, b⟩
  · by_cases hd : (a,b) = (e,true)
    · cases hd
      simpa [faceLabel, baseDart] using
        (SameCycle.rfl : (rotationSystem e R hne).facePerm.SameCycle
          (oldD e (e,true)) (oldD e (e,true)))
    · by_cases hf : R.faceOf (a,b) = R.faceOf (e,true)
      · simpa [faceLabel, baseDart, hd, hf] using
          newSameCycle_attach e R hne hd hf
      · simpa [faceLabel, baseDart, hd, hf] using
          newSameCycle_nonattach e R hne hd hf
  · cases b
    · simpa [faceLabel, baseDart] using sameCycle_new_false e R hne k
    · simpa [faceLabel, baseDart] using sameCycle_new_true e R hne k

/-- The attached face cycles are precisely one new cell and the old faces. -/
noncomputable def faceEquiv : (rotationSystem e R hne).Face ≃ Option R.Face where
  toFun f := Quotient.liftOn f (faceLabel e R)
    (fun _ _ h => faceLabel_of_sameCycle e R hne h)
  invFun f := (rotationSystem e R hne).faceOf (baseDart e R f)
  left_inv f := by
    refine Quotient.inductionOn f (fun d => ?_)
    exact ((rotationSystem e R hne).faceOf_eq_iff.2 (sameCycle_baseDart e R hne d)).symm
  right_inv f := faceLabel_baseDart e R f

lemma card_face :
    @Fintype.card (rotationSystem e R hne).Face
      (rotationSystem e R hne).dualPair.fintypeFace =
    @Fintype.card R.Face R.dualPair.fintypeFace + 1 := by
  letI : Fintype R.Face := R.dualPair.fintypeFace
  letI : Fintype (rotationSystem e R hne).Face :=
    (rotationSystem e R hne).dualPair.fintypeFace
  rw [Fintype.card_congr (faceEquiv e R hne)]
  simp


abbrev OldConn := G.connectionGraph G.freeBoundary G.allOpen
abbrev NewConn := (attachGraph G e).connectionGraph
  (attachGraph G e).freeBoundary (attachGraph G e).allOpen

lemma old_adj {u v : G.Vertex} (h : (OldConn (G := G)).Adj u v) :
    (NewConn e).Adj (Sum.inl u) (Sum.inl v) := by
  rcases h with ⟨huv, hw | ⟨a,ha,hj⟩⟩
  · exact (huv hw).elim
  · refine ⟨?_, Or.inr ⟨Sum.inl a, ha, ?_⟩⟩
    · intro heq
      exact huv (Sum.inl.inj heq)
    · simpa [LabelledMultigraph.Joins, attachGraph] using hj

lemma reachable_old {u v : G.Vertex} (h : (OldConn (G := G)).Reachable u v) :
    (NewConn e).Reachable (Sum.inl u) (Sum.inl v) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h w ih => exact (old_adj e h).reachable.trans ih

lemma new_adj_of_joins {a : (attachGraph G e).Edge}
    {u v : (attachGraph G e).Vertex} (huv : u ≠ v)
    (hj : (attachGraph G e).Joins a u v) : (NewConn e).Adj u v :=
  ⟨huv, Or.inr ⟨a, rfl, hj⟩⟩

lemma reachable_right :
    (NewConn e).Reachable (Sum.inl (G.target e)) (Sum.inr true) :=
  (new_adj_of_joins e (u := Sum.inl (G.target e)) (v := Sum.inr true)
    (by intro h; cases h) (a := Sum.inr 0) (Or.inl ⟨rfl,rfl⟩)).reachable

lemma reachable_left :
    (NewConn e).Reachable (Sum.inr false) (Sum.inl (G.source e)) :=
  (new_adj_of_joins e (u := Sum.inr false) (v := Sum.inl (G.source e))
    (by intro h; cases h) (a := Sum.inr 2) (Or.inl ⟨rfl,rfl⟩)).reachable

def oldAnchor : (attachGraph G e).Vertex → G.Vertex
  | Sum.inl u => u
  | Sum.inr false => G.source e
  | Sum.inr true => G.target e

lemma reachable_anchor (x : (attachGraph G e).Vertex) :
    (NewConn e).Reachable x (Sum.inl (oldAnchor e x)) := by
  rcases x with u | b
  · exact SimpleGraph.Reachable.refl _
  · cases b
    · exact reachable_left e
    · exact (reachable_right e).symm

lemma attach_preconnected
    (hc : (OldConn (G := G)).Preconnected) : (NewConn e).Preconnected := by
  intro x y
  exact (reachable_anchor e x).trans
    ((reachable_old e (hc _ _)).trans (reachable_anchor e y).symm)

/-- Attaching one quadrilateral cell preserves sphericality. -/
noncomputable def sphere (S : RotationSphere G) (hne : G.source e ≠ G.target e) :
    RotationSphere (attachGraph G e) where
  toRotationSystem := rotationSystem e S.toRotationSystem hne
  nonemptyVertex := ⟨Sum.inl S.nonemptyVertex.some⟩
  nonemptyDart := ⟨oldD e S.nonemptyDart.some⟩
  primal_preconnected := attach_preconnected e S.primal_preconnected
  euler := by
    change @Fintype.card (rotationSystem e S.toRotationSystem hne).Face
      (rotationSystem e S.toRotationSystem hne).dualPair.fintypeFace +
      Fintype.card (NewVertex G) = Fintype.card (NewEdge G) + 2
    rw [card_face]
    simp only [NewVertex, NewEdge, Fintype.card_sum, Fintype.card_bool,
      Fintype.card_fin]
    have h : @Fintype.card S.toRotationSystem.Face
        S.toRotationSystem.dualPair.fintypeFace + Fintype.card G.Vertex =
        Fintype.card G.Edge + 2 := S.euler
    omega

end
end FaceAttachment
end FK.PlaneTopology.SignedCellAttachment


namespace FK.PlaneTopology.SignedCellAttachment.Reindex

open scoped Classical
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid.Cellular.Rotation
open Equiv.Perm

noncomputable section

variable {G H : LabelledMultigraph}

/-- A graph relabelling which may independently reverse each edge. -/
structure GraphIso (G H : LabelledMultigraph) where
  vertex : G.Vertex ≃ H.Vertex
  edge : G.Edge ≃ H.Edge
  flip : G.Edge → Bool
  source_eq : ∀ a, H.source (edge a) = vertex (if flip a then G.target a else G.source a)
  target_eq : ∀ a, H.target (edge a) = vertex (if flip a then G.source a else G.target a)

variable (I : GraphIso G H)

def dartTo : Dart G → Dart H := fun d =>
  (I.edge d.1, Bool.xor (I.flip d.1) d.2)

def dartInv : Dart H → Dart G := fun d =>
  (I.edge.symm d.1, Bool.xor (I.flip (I.edge.symm d.1)) d.2)

lemma dartInv_dartTo (d : Dart G) : dartInv I (dartTo I d) = d := by
  rcases d with ⟨a,b⟩
  cases hf : I.flip a <;> cases b <;> simp [dartTo, dartInv, hf]

lemma dartTo_dartInv (d : Dart H) : dartTo I (dartInv I d) = d := by
  rcases d with ⟨a,b⟩
  cases hf : I.flip (I.edge.symm a) <;> cases b <;> simp [dartTo, dartInv, hf]

/-- The dart equivalence carried by a flip-compatible graph relabelling. -/
def dart : Dart G ≃ Dart H where
  toFun := dartTo I
  invFun := dartInv I
  left_inv := dartInv_dartTo I
  right_inv := dartTo_dartInv I

lemma dart_def (d : Dart G) : (dart I) d = dartTo I d := rfl

lemma vertex_dart (d : Dart G) : vertex H ((dart I) d) = I.vertex (vertex G d) := by
  rcases d with ⟨a,b⟩
  cases hf : I.flip a <;> cases b <;>
    simp [dart, dartTo, vertex, hf, I.source_eq, I.target_eq]

lemma dart_reverse (d : Dart G) : (dart I) (reverse G d) = reverse H ((dart I) d) := by
  rcases d with ⟨a,b⟩
  cases hf : I.flip a <;> cases b <;> simp [dart, dartTo, hf, reverse]

lemma sameCycle_congr {α β : Type*} [Finite α] [Finite β] (E : α ≃ β) (f : Equiv.Perm α)
    (g : Equiv.Perm β) (hstep : ∀ x, E (f x) = g (E x))
    {x y : α} (h : f.SameCycle x y) : g.SameCycle (E x) (E y) := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have hp (n : ℕ) : (g ^ n) (E x) = E ((f ^ n) x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, ← hstep,
          pow_succ', Equiv.Perm.mul_apply]
  refine ⟨(n : ℤ), ?_⟩
  rw [zpow_natCast, hp, hn]

lemma rotation_dart (R : RotationSystem G) (d : Dart G) :
    (dart I) (R.rotation d) = ((dart I).permCongr R.rotation) ((dart I) d) := by
  simp

/-- Rotation transported by a graph relabelling with controlled edge flips. -/
def rotationSystem (R : RotationSystem G) : RotationSystem H where
  rotation := (dart I).permCongr R.rotation
  vertex_rotation := by
    intro x
    obtain ⟨d,rfl⟩ := (dart I).surjective x
    change vertex H ((dart I) (R.rotation ((dart I).symm ((dart I) d)))) = vertex H ((dart I) d)
    rw [(dart I).symm_apply_apply, vertex_dart, vertex_dart, R.vertex_rotation]
  sameCycle_rotation := by
    intro x y hxy
    obtain ⟨d,rfl⟩ := (dart I).surjective x
    obtain ⟨d',rfl⟩ := (dart I).surjective y
    have hd : vertex G d = vertex G d' := by
      apply I.vertex.injective
      rw [← vertex_dart, ← vertex_dart]
      exact hxy
    apply sameCycle_congr (dart I) R.rotation ((dart I).permCongr R.rotation)
      (rotation_dart I R)
    exact R.sameCycle_rotation d d' hd

lemma facePerm_dart (R : RotationSystem G) (d : Dart G) :
    (dart I) (R.facePerm d) = (rotationSystem I R).facePerm ((dart I) d) := by
  change (dart I) (R.rotation (reverse G d)) =
    ((dart I).permCongr R.rotation) (reverse H ((dart I) d))
  rw [← dart_reverse]
  simp

lemma facePerm_dart_symm (R : RotationSystem G) (x : Dart H) :
    R.facePerm ((dart I).symm x) = (dart I).symm (((rotationSystem I) R).facePerm x) := by
  apply (dart I).injective
  rw [facePerm_dart, (dart I).apply_symm_apply, (dart I).apply_symm_apply]

/-- Exact transport of the face quotient. -/
noncomputable def faceEquiv (R : RotationSystem G) :
    R.Face ≃ ((rotationSystem I) R).Face where
  toFun f := Quotient.liftOn f
    (fun d => ((rotationSystem I) R).faceOf ((dart I) d)) (fun d d' h =>
      ((rotationSystem I) R).faceOf_eq_iff.2 <|
        sameCycle_congr (dart I) R.facePerm ((rotationSystem I) R).facePerm
          (facePerm_dart I R) h)
  invFun f := Quotient.liftOn f
    (fun x => R.faceOf ((dart I).symm x)) (fun x y h =>
      R.faceOf_eq_iff.2 <| by
        apply sameCycle_congr (dart I).symm ((rotationSystem I) R).facePerm R.facePerm
          (fun x => (facePerm_dart_symm I R x).symm) h)
  left_inv f := by
    refine Quotient.inductionOn f (fun d => ?_)
    change R.faceOf ((dart I).symm ((dart I) d)) = R.faceOf d
    rw [(dart I).symm_apply_apply]
  right_inv f := by
    refine Quotient.inductionOn f (fun x => ?_)
    change (rotationSystem I R).faceOf ((dart I) ((dart I).symm x)) =
      (rotationSystem I R).faceOf x
    rw [(dart I).apply_symm_apply]

lemma joins_map {a : G.Edge} {u v : G.Vertex} (h : G.Joins a u v) :
    H.Joins (I.edge a) (I.vertex u) (I.vertex v) := by
  cases hf : I.flip a <;>
    simp [LabelledMultigraph.Joins, I.source_eq, I.target_eq, hf] at h ⊢ <;> tauto

lemma adj_map {u v : G.Vertex}
    (h : (G.connectionGraph G.freeBoundary G.allOpen).Adj u v) :
    (H.connectionGraph H.freeBoundary H.allOpen).Adj (I.vertex u) (I.vertex v) := by
  rcases h with ⟨huv, hw | ⟨a,ha,hj⟩⟩
  · exact (huv hw).elim
  · refine ⟨fun heq => huv (I.vertex.injective heq),
      Or.inr ⟨I.edge a, ha, joins_map I hj⟩⟩

lemma reachable_map {u v : G.Vertex}
    (h : (G.connectionGraph G.freeBoundary G.allOpen).Reachable u v) :
    (H.connectionGraph H.freeBoundary H.allOpen).Reachable (I.vertex u) (I.vertex v) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h w ih => exact (adj_map I h).reachable.trans ih

include I

lemma preconnected
    (hc : (G.connectionGraph G.freeBoundary G.allOpen).Preconnected) :
    (H.connectionGraph H.freeBoundary H.allOpen).Preconnected := by
  intro x y
  rw [← (I.vertex).apply_symm_apply x, ← (I.vertex).apply_symm_apply y]
  exact reachable_map I (hc _ _)

/-- `RotationSphere` transport by the same graph relabelling. -/
noncomputable def sphere (S : RotationSphere G) : RotationSphere H where
  toRotationSystem := rotationSystem I S.toRotationSystem
  nonemptyVertex := ⟨I.vertex S.nonemptyVertex.some⟩
  nonemptyDart := ⟨(dart I) S.nonemptyDart.some⟩
  primal_preconnected := Reindex.preconnected (G := G) (H := H) I S.primal_preconnected
  euler := by
    change @Fintype.card (rotationSystem I S.toRotationSystem).Face
      (rotationSystem I S.toRotationSystem).dualPair.fintypeFace +
      Fintype.card H.Vertex = Fintype.card H.Edge + 2
    letI : Fintype S.toRotationSystem.Face := S.toRotationSystem.dualPair.fintypeFace
    letI : Fintype (rotationSystem I S.toRotationSystem).Face :=
      (rotationSystem I S.toRotationSystem).dualPair.fintypeFace
    rw [← Fintype.card_congr I.vertex, ← Fintype.card_congr I.edge]
    rw [← Fintype.card_congr (faceEquiv I S.toRotationSystem)]
    exact S.euler

end
end FK.PlaneTopology.SignedCellAttachment.Reindex


namespace FK.PlaneTopology.SignedCellAttachment.SignedColumn

open scoped Classical
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid.Cellular.Rotation
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.SignedRectangleCoverage

noncomputable section

/-- The top horizontal edge of a one-cell-wide rectangle. -/
def topEdge (n : ℕ) : Edge 0 n :=
  Sum.inl (0, ⟨n+1, by omega⟩)

lemma topEdge_nonloop (n : ℕ) :
    (rectanglePrimal 0 n).source (topEdge n) ≠
      (rectanglePrimal 0 n).target (topEdge n) := by
  intro h
  have hv := congrArg (fun v : Vertex 0 n => v.1.val) h
  simp [topEdge, rectanglePrimal] at hv

/-- Index of the newly added top row of vertices. -/
def newRow (n : ℕ) : Fin (n+3) := ⟨n+2, by omega⟩

/-- Index of the newly added vertical edges. -/
def newSide (n : ℕ) : Fin (n+2) := ⟨n+1, by omega⟩

abbrev Attach (n : ℕ) := attachGraph (rectanglePrimal 0 n) (topEdge n)

def vertexMap (n : ℕ) : (Attach n).Vertex → Vertex 0 (n+1)
  | Sum.inl (i,j) => (i,j.castSucc)
  | Sum.inr false => (0,newRow n)
  | Sum.inr true => (1,newRow n)

def vertexInv (n : ℕ) : Vertex 0 (n+1) → (Attach n).Vertex
  | (i,j) => if h : j.val = n+2 then
      (if i.val = 0 then Sum.inr false else Sum.inr true)
    else Sum.inl (i,⟨j.val, by omega⟩)

lemma vertexMap_vertexInv (n : ℕ) : Function.RightInverse (vertexInv n) (vertexMap n) := by
  rintro ⟨i,j⟩
  fin_cases i <;> by_cases h : j.val = n+2 <;>
    simp [vertexMap, vertexInv, h, newRow, Fin.ext_iff]

lemma card_vertex (n : ℕ) :
    Fintype.card (Attach n).Vertex = Fintype.card (Vertex 0 (n+1)) := by
  change Fintype.card ((Fin 2 × Fin (n+2)) ⊕ Bool) =
    Fintype.card (Fin 2 × Fin (n+3))
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  omega

/-- Exact coordinates of the enlarged column's vertices. -/
def vertexEquiv (n : ℕ) : (Attach n).Vertex ≃ Vertex 0 (n+1) :=
  Equiv.ofBijective (vertexMap n) ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨(vertexMap_vertexInv n).surjective, card_vertex n⟩)

def edgeMap (n : ℕ) : (Attach n).Edge → Edge 0 (n+1)
  | Sum.inl (Sum.inl (i,j)) => Sum.inl (i,j.castSucc)
  | Sum.inl (Sum.inr (i,j)) => Sum.inr (i,j.castSucc)
  | Sum.inr 0 => Sum.inr (1,newSide n)
  | Sum.inr 1 => Sum.inl (0,newRow n)
  | Sum.inr 2 => Sum.inr (0,newSide n)

def edgeInv (n : ℕ) : Edge 0 (n+1) → (Attach n).Edge
  | Sum.inl (i,j) => if h : j.val = n+2 then Sum.inr 1
      else Sum.inl (Sum.inl (i,⟨j.val, by omega⟩))
  | Sum.inr (i,j) => if h : j.val = n+1 then
      (if i.val = 0 then Sum.inr 2 else Sum.inr 0)
    else Sum.inl (Sum.inr (i,⟨j.val, by omega⟩))

lemma edgeMap_edgeInv (n : ℕ) : Function.RightInverse (edgeInv n) (edgeMap n) := by
  rintro (⟨i,j⟩ | ⟨i,j⟩)
  · fin_cases i <;> by_cases h : j.val = n+2 <;>
      simp [edgeMap, edgeInv, h, newRow, Fin.ext_iff]
  · fin_cases i <;> by_cases h : j.val = n+1 <;>
      simp [edgeMap, edgeInv, h, newSide, Fin.ext_iff]

lemma card_edge (n : ℕ) :
    Fintype.card (Attach n).Edge = Fintype.card (Edge 0 (n+1)) := by
  change Fintype.card ((Fin 1 × Fin (n+2) ⊕ Fin 2 × Fin (n+1)) ⊕ Fin 3) =
    Fintype.card (Fin 1 × Fin (n+3) ⊕ Fin 2 × Fin (n+2))
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Exact coordinates and orientations of the enlarged column's edges. -/
def edgeEquiv (n : ℕ) : (Attach n).Edge ≃ Edge 0 (n+1) :=
  Equiv.ofBijective (edgeMap n) ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨(edgeMap_edgeInv n).surjective, card_edge n⟩)

def flip (n : ℕ) : (Attach n).Edge → Bool
  | Sum.inl _ => false
  | Sum.inr 1 => true
  | Sum.inr 2 => true
  | Sum.inr _ => false

/-- The column extension as a flip-compatible graph isomorphism. -/
def iso (n : ℕ) : Reindex.GraphIso (Attach n) (rectanglePrimal 0 (n+1)) where
  vertex := vertexEquiv n
  edge := edgeEquiv n
  flip := flip n
  source_eq := by
    rintro ((⟨i,j⟩ | ⟨i,j⟩) | k)
    · fin_cases i <;> rfl
    · rfl
    · fin_cases k <;> rfl
  target_eq := by
    rintro ((⟨i,j⟩ | ⟨i,j⟩) | k)
    · fin_cases i <;> rfl
    · rfl
    · fin_cases k <;> rfl

/-- The two new-sided edges are reversed; preserving this is essential to the
exact source and target maps of `rectanglePrimal`. -/
lemma iso_flip_inl (n : ℕ) (a : Edge 0 n) : (iso n).flip (Sum.inl a) = false := rfl
lemma iso_flip_zero (n : ℕ) : (iso n).flip (Sum.inr 0) = false := rfl
lemma iso_flip_one (n : ℕ) : (iso n).flip (Sum.inr 1) = true := rfl
lemma iso_flip_two (n : ℕ) : (iso n).flip (Sum.inr 2) = true := rfl

end
end FK.PlaneTopology.SignedCellAttachment.SignedColumn


namespace FK.PlaneTopology.SignedCellAttachment.SignedColumn

open scoped Classical
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid.Cellular.Rotation
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.SignedRectangleCoverage

noncomputable section

abbrev UnitGraph := FK.PlaneTopology.Continuous.OneSegment.graph
abbrev UnitRotation := FK.PlaneTopology.Continuous.OneSegment.rotation
abbrev BaseAttach := attachGraph UnitGraph ()

def baseVertexMap : BaseAttach.Vertex → Vertex 0 0
  | Sum.inl false => (0,0)
  | Sum.inl true => (1,0)
  | Sum.inr false => (0,1)
  | Sum.inr true => (1,1)

def baseVertexInv : Vertex 0 0 → BaseAttach.Vertex
  | (0,0) => Sum.inl false
  | (0,1) => Sum.inr false
  | (1,0) => Sum.inl true
  | (1,1) => Sum.inr true

def baseVertex : BaseAttach.Vertex ≃ Vertex 0 0 where
  toFun := baseVertexMap
  invFun := baseVertexInv
  left_inv := by
    rintro (b | b) <;> cases b <;> rfl
  right_inv := by
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> rfl

def baseEdgeMap : BaseAttach.Edge → Edge 0 0
  | Sum.inl () => Sum.inl (0,0)
  | Sum.inr 0 => Sum.inr (1,0)
  | Sum.inr 1 => Sum.inl (0,1)
  | Sum.inr 2 => Sum.inr (0,0)

def baseEdgeInv : Edge 0 0 → BaseAttach.Edge
  | Sum.inl (0,0) => Sum.inl ()
  | Sum.inl (0,1) => Sum.inr 1
  | Sum.inr (0,0) => Sum.inr 2
  | Sum.inr (1,0) => Sum.inr 0

@[simp] lemma baseEdgeInv_h0 : baseEdgeInv (Sum.inl (0,0)) = Sum.inl () := rfl
@[simp] lemma baseEdgeInv_h1 : baseEdgeInv (Sum.inl (0,1)) = Sum.inr 1 := rfl
@[simp] lemma baseEdgeInv_v0 : baseEdgeInv (Sum.inr (0,0)) = Sum.inr 2 := rfl
@[simp] lemma baseEdgeInv_v1 : baseEdgeInv (Sum.inr (1,0)) = Sum.inr 0 := rfl

def baseEdge : BaseAttach.Edge ≃ Edge 0 0 where
  toFun := baseEdgeMap
  invFun := baseEdgeInv
  left_inv := by
    rintro (u | k)
    · cases u
      rfl
    · fin_cases k <;> rfl
  right_inv := by
    rintro (⟨i,j⟩ | ⟨i,j⟩) <;> fin_cases i <;> fin_cases j <;> rfl

def baseFlip : BaseAttach.Edge → Bool
  | Sum.inl _ => false
  | Sum.inr 1 => true
  | Sum.inr 2 => true
  | Sum.inr _ => false

def baseIso : Reindex.GraphIso BaseAttach (rectanglePrimal 0 0) where
  vertex := baseVertex
  edge := baseEdge
  flip := baseFlip
  source_eq := by
    rintro (u | k)
    · cases u
      rfl
    · fin_cases k <;> rfl
  target_eq := by
    rintro (u | k)
    · cases u
      rfl
    · fin_cases k <;> rfl

private lemma unit_nonloop : UnitGraph.source () ≠ UnitGraph.target () := by
  intro h
  cases h

/-- The attached square before its exact rectangular relabelling. -/
noncomputable def baseAttachedSphere : RotationSphere BaseAttach :=
  FaceAttachment.sphere () FK.PlaneTopology.Continuous.OneSegment.sphere unit_nonloop

/-- The one-cell spherical rotation on the exact rectangular primal graph. -/
noncomputable def baseSphere : RotationSphere (rectanglePrimal 0 0) :=
  Reindex.sphere baseIso baseAttachedSphere

@[simp] private lemma unit_false_ne_true : (((),false) : Dart UnitGraph) ≠ (((),true) : Dart UnitGraph) := by
  intro h
  cases h

/-- The one-edge rotation has only its one exterior face. -/
private lemma oldFaceUnit_bijective :
    Function.Bijective (fun _ : UnitRotation.Face => ()) := ⟨
  fun f g _ => FK.PlaneTopology.Continuous.OneSegment.face_subsingleton.elim f g,
  fun u => ⟨UnitRotation.faceOf ((),false), rfl⟩⟩

noncomputable def oldFaceUnit : UnitRotation.Face ≃ Unit :=
  Equiv.ofBijective (fun _ => ()) oldFaceUnit_bijective

/-- Swap the exterior and the new cell in `Option Unit` to obtain the two faces
of the one-cell rectangle. -/
def baseFaceLabel : Option Unit ≃ Face 0 0 where
  toFun
    | none => some (0,0)
    | some () => none
  invFun
    | none => some ()
    | some _ => none
  left_inv := by
    intro f
    cases f <;> rfl
  right_inv := by
    intro f
    cases f with
    | none => rfl
    | some c =>
        rcases c with ⟨i,j⟩
        fin_cases i <;> fin_cases j <;> rfl

/-- Faces before rectangular relabelling. -/
noncomputable def baseAttachedFaceEquiv :
    (rotationSystem () UnitRotation unit_nonloop).Face ≃ Option UnitRotation.Face :=
  FaceAttachment.faceEquiv () UnitRotation unit_nonloop

/-- Faces transported to the exact rectangular rotation system. -/
noncomputable def baseTransportFaceEquiv :
    (rotationSystem () UnitRotation unit_nonloop).Face ≃
      baseSphere.toRotationSystem.Face :=
  Reindex.faceEquiv baseIso (rotationSystem () UnitRotation unit_nonloop)

/-- Signed face data on the exact one-cell rectangle. -/
noncomputable def baseFaceEquiv : baseSphere.toRotationSystem.Face ≃ Face 0 0 :=
  baseTransportFaceEquiv.symm.trans <|
    baseAttachedFaceEquiv.trans <|
      (Equiv.optionCongr oldFaceUnit).trans baseFaceLabel

lemma baseTransportFaceEquiv_symm_faceOf (d : Dart (rectanglePrimal 0 0)) :
    baseTransportFaceEquiv.symm (baseSphere.toRotationSystem.faceOf d) =
      (rotationSystem () UnitRotation unit_nonloop).faceOf ((Reindex.dart baseIso).symm d) := rfl

lemma baseAttachedFaceEquiv_faceOf (d : Dart BaseAttach) :
    baseAttachedFaceEquiv
      ((rotationSystem () UnitRotation unit_nonloop).faceOf d) =
      FaceAttachment.faceLabel () UnitRotation d := rfl

/-- Composite face evaluation on a rectangular dart. -/
lemma baseFaceEquiv_faceOf (d : Dart (rectanglePrimal 0 0)) :
    baseFaceEquiv (baseSphere.toRotationSystem.faceOf d) =
      baseFaceLabel (Option.map oldFaceUnit
        (FaceAttachment.faceLabel () UnitRotation ((Reindex.dart baseIso).symm d))) := by
  change baseFaceLabel (Option.map oldFaceUnit
    (baseAttachedFaceEquiv
      (baseTransportFaceEquiv.symm (baseSphere.toRotationSystem.faceOf d)))) = _
  rw [baseTransportFaceEquiv_symm_faceOf, baseAttachedFaceEquiv_faceOf]

lemma baseFaceOf_source (e : Edge 0 0) :
    baseFaceEquiv (signedDualSource baseSphere.toRotationSystem e) =
      (rectanglePair 0 0).faceDual.source e := by
  rcases e with (⟨i,j⟩ | ⟨i,j⟩) <;> fin_cases i <;> fin_cases j <;>
    simp [signedDualSource, dualSide, baseFaceEquiv_faceOf, Reindex.dart,
      Reindex.dartInv, baseIso, baseEdge, baseFlip, baseFaceLabel,
      oldFaceUnit, unit_false_ne_true, FaceAttachment.faceLabel, rectanglePair,
      horizontalLower, verticalLeft, FK.Finite.PlaneMatroid.LabelledDualPair.faceDual]
lemma baseFaceOf_target (e : Edge 0 0) :
    baseFaceEquiv (signedDualTarget baseSphere.toRotationSystem e) =
      (rectanglePair 0 0).faceDual.target e := by
  rcases e with (⟨i,j⟩ | ⟨i,j⟩) <;> fin_cases i <;> fin_cases j <;>
    simp [signedDualTarget, dualSide, baseFaceEquiv_faceOf, Reindex.dart,
      Reindex.dartInv, baseIso, baseEdge, baseFlip, baseFaceLabel,
      oldFaceUnit, unit_false_ne_true, FaceAttachment.faceLabel, rectanglePair,
      horizontalUpper, verticalRight, FK.Finite.PlaneMatroid.LabelledDualPair.faceDual]

end
end FK.PlaneTopology.SignedCellAttachment.SignedColumn


namespace FK.PlaneTopology.SignedCellAttachment.SignedColumn

open scoped Classical
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid.Cellular.Rotation
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.SignedRectangleCoverage

noncomputable section

/-- A spherical rotation with exact signed face data on a rectangular graph. -/
structure SignedData (n : ℕ) where
  sphere : RotationSphere (rectanglePrimal 0 n)
  face : sphere.toRotationSystem.Face ≃ Face 0 n
  source : ∀ e, face (signedDualSource sphere.toRotationSystem e) =
    (rectanglePair 0 n).faceDual.source e
  target : ∀ e, face (signedDualTarget sphere.toRotationSystem e) =
    (rectanglePair 0 n).faceDual.target e

/-- Exact base signed data. -/
noncomputable def baseData : SignedData 0 where
  sphere := baseSphere
  face := baseFaceEquiv
  source := baseFaceOf_source
  target := baseFaceOf_target

def stepFaceMap (n : ℕ) : Option (Face 0 n) → Face 0 (n+1)
  | none => some (0,newSide n)
  | some none => none
  | some (some (i,j)) => some (i,j.castSucc)

def stepFaceInv (n : ℕ) : Face 0 (n+1) → Option (Face 0 n)
  | none => some none
  | some (i,j) => if h : j.val = n+1 then none
    else some (some (i,⟨j.val, by omega⟩))

/-- Face labels after attaching the next cell to a signed column. -/
def stepFaceLabel (n : ℕ) : Option (Face 0 n) ≃ Face 0 (n+1) where
  toFun := stepFaceMap n
  invFun := stepFaceInv n
  left_inv := by
    intro f
    cases f with
    | none => simp [stepFaceMap, stepFaceInv, newSide]
    | some f =>
        cases f with
        | none => rfl
        | some c =>
            rcases c with ⟨i,j⟩
            have hj : j.val ≠ n+1 := by omega
            fin_cases i <;> simp [stepFaceMap, stepFaceInv, hj]
  right_inv := by
    intro f
    cases f with
    | none => rfl
    | some c =>
        rcases c with ⟨i,j⟩
        fin_cases i <;> by_cases hj : j.val = n+1 <;>
          simp [stepFaceMap, stepFaceInv, hj, newSide, Fin.ext_iff]

@[simp] lemma stepFaceLabel_apply (n : ℕ) (f : Option (Face 0 n)) :
    stepFaceLabel n f = stepFaceMap n f := rfl

/-- The attached square before its rectangular relabelling. -/
noncomputable def stepAttachedSphere (D : SignedData n) : RotationSphere (Attach n) :=
  FaceAttachment.sphere (topEdge n) D.sphere (topEdge_nonloop n)

/-- The enlarged exact rectangle. -/
noncomputable def stepSphere (D : SignedData n) : RotationSphere (rectanglePrimal 0 (n+1)) :=
  Reindex.sphere (iso n) (stepAttachedSphere D)

/-- Composition with transparent forward maps and proof-independent cancellation. -/
def directTrans {α β γ : Type*} (e : α ≃ β) (f : β ≃ γ) : α ≃ γ where
  toFun x := f (e x)
  invFun x := e.symm (f.symm x)
  left_inv x := by
    dsimp
    rw [f.symm_apply_apply, e.symm_apply_apply]
  right_inv x := by
    dsimp
    rw [e.apply_symm_apply, f.apply_symm_apply]

/-- The raw attachment faces, before mapping the old concrete faces. -/
noncomputable def stepRawFaceEquiv (D : SignedData n) :
    (stepAttachedSphere D).toRotationSystem.Face ≃
      Option D.sphere.toRotationSystem.Face := by
  rcases D with ⟨S,F,hs,ht⟩
  exact FaceAttachment.faceEquiv (topEdge n) S.toRotationSystem (topEdge_nonloop n)

/-- The face equivalence before rectangular relabelling. -/
noncomputable def stepAttachedFace (D : SignedData n) :
    (stepAttachedSphere D).toRotationSystem.Face ≃
      Face 0 (n+1) :=
  directTrans (stepRawFaceEquiv D)
    (directTrans (Equiv.optionCongr D.face) (stepFaceLabel n))

/-- The face equivalence transported to the exact enlarged rectangle. -/
noncomputable def stepTransportFace (D : SignedData n) :
    (stepAttachedSphere D).toRotationSystem.Face ≃
      (stepSphere D).toRotationSystem.Face :=
  Reindex.faceEquiv (iso n)
    (rotationSystem (topEdge n) D.sphere.toRotationSystem (topEdge_nonloop n))

/-- Signed faces of the enlarged rectangle. -/
noncomputable def stepFace (D : SignedData n) :
    (stepSphere D).toRotationSystem.Face ≃ Face 0 (n+1) :=
  directTrans (stepTransportFace D).symm (stepAttachedFace D)

lemma stepTransportFace_symm_faceOf (D : SignedData n) (d : Dart (rectanglePrimal 0 (n+1))) :
    (stepTransportFace D).symm ((stepSphere D).toRotationSystem.faceOf d) =
      (stepAttachedSphere D).toRotationSystem.faceOf ((Reindex.dart (iso n)).symm d) := rfl

lemma stepRawFaceEquiv_faceOf (D : SignedData n) (d : Dart (Attach n)) :
    stepRawFaceEquiv D ((stepAttachedSphere D).toRotationSystem.faceOf d) =
      FaceAttachment.faceLabel (topEdge n) D.sphere.toRotationSystem d := by
  rcases D with ⟨S,F,hs,ht⟩
  rfl

lemma stepAttachedFace_faceOf (D : SignedData n) (d : Dart (Attach n)) :
    stepAttachedFace D ((stepAttachedSphere D).toRotationSystem.faceOf d) =
      stepFaceLabel n (Option.map D.face
        (FaceAttachment.faceLabel (topEdge n) D.sphere.toRotationSystem d)) := by
  change stepFaceLabel n (Option.map D.face
    (stepRawFaceEquiv D ((stepAttachedSphere D).toRotationSystem.faceOf d))) = _
  rw [stepRawFaceEquiv_faceOf]

lemma stepFace_faceOf (D : SignedData n) (d : Dart (rectanglePrimal 0 (n+1))) :
    stepFace D ((stepSphere D).toRotationSystem.faceOf d) =
      stepFaceLabel n (Option.map D.face
        (FaceAttachment.faceLabel (topEdge n) D.sphere.toRotationSystem
          ((Reindex.dart (iso n)).symm d))) := by
  change stepAttachedFace D
    ((stepTransportFace D).symm ((stepSphere D).toRotationSystem.faceOf d)) = _
  rw [stepTransportFace_symm_faceOf, stepAttachedFace_faceOf]

lemma edgeEquiv_symm (n : ℕ) (a : Edge 0 (n+1)) :
    (iso n).edge.symm a = edgeInv n a :=
  (edgeEquiv n).symm_apply_eq.2 (edgeMap_edgeInv n a).symm

lemma iso_dart_symm (n : ℕ) (a : Edge 0 (n+1)) (b : Bool) :
    (Reindex.dart (iso n)).symm (a,b) =
      (edgeInv n a, Bool.xor (flip n (edgeInv n a)) b) := by
  change Reindex.dartInv (iso n) (a,b) = _
  change ((edgeEquiv n).symm a,
    Bool.xor (flip n ((edgeEquiv n).symm a)) b) = _
  have h := (edgeEquiv n).symm_apply_eq.2 (edgeMap_edgeInv n a).symm
  rw [h]

/-- Evaluation on an old rectangular dart which is not the shared top/true one. -/
lemma stepOldLabel_of_ne (D : SignedData n) (a : Edge 0 n) (b : Bool)
    (h : (a,b) ≠ (topEdge n,true)) :
    stepFaceLabel n (Option.map D.face
      (FaceAttachment.faceLabel (topEdge n) D.sphere.toRotationSystem (oldD (topEdge n) (a,b)))) =
      match D.face (D.sphere.toRotationSystem.faceOf (a,b)) with
      | none => none
      | some (i,j) => some (i,j.castSucc) := by
  simp only [FaceAttachment.faceLabel, h, ↓reduceIte, Option.map_some]
  change stepFaceMap n (some (D.face (D.sphere.toRotationSystem.faceOf (a,b)))) = _
  cases hf : D.face (D.sphere.toRotationSystem.faceOf (a,b)) <;> rfl

lemma stepOldLabel_shared_true (D : SignedData n) :
    stepFaceLabel n (Option.map D.face
      (FaceAttachment.faceLabel (topEdge n) D.sphere.toRotationSystem
        (oldD (topEdge n) (topEdge n,true)))) = some (0,newSide n) := by
  simp [FaceAttachment.faceLabel, stepFaceLabel_apply, stepFaceMap]

lemma stepOldLabel_shared_false (D : SignedData n) :
    stepFaceLabel n (Option.map D.face
      (FaceAttachment.faceLabel (topEdge n) D.sphere.toRotationSystem
        (oldD (topEdge n) (topEdge n,false)))) =
      match D.face (signedDualSource D.sphere.toRotationSystem (topEdge n)) with
      | none => none
      | some (i,j) => some (i,j.castSucc) := by
  have h : (topEdge n,false) ≠ (topEdge n,true) := by
    intro h
    cases h
  exact stepOldLabel_of_ne D (topEdge n) false h

lemma stepOldLabel_new_true (D : SignedData n) (k : Fin 3) :
    stepFaceLabel n (Option.map D.face
      (FaceAttachment.faceLabel (topEdge n) D.sphere.toRotationSystem (newD (topEdge n) k true))) =
      some (0,newSide n) := by
  simp [FaceAttachment.faceLabel, stepFaceLabel_apply, stepFaceMap]

lemma stepOldLabel_new_false (D : SignedData n) (k : Fin 3) :
    stepFaceLabel n (Option.map D.face
      (FaceAttachment.faceLabel (topEdge n) D.sphere.toRotationSystem (newD (topEdge n) k false))) =
      match D.face (signedDualTarget D.sphere.toRotationSystem (topEdge n)) with
      | none => none
      | some (i,j) => some (i,j.castSucc) := by
  simp only [FaceAttachment.faceLabel, ↓reduceIte, Option.map_some]
  change stepFaceMap n (some (D.face (D.sphere.toRotationSystem.faceOf (topEdge n,true)))) =
    match D.face (D.sphere.toRotationSystem.faceOf (topEdge n,true)) with
    | none => none
    | some (i,j) => some (i,j.castSucc)
  cases hf : D.face (D.sphere.toRotationSystem.faceOf (topEdge n,true)) <;> rfl

end
end FK.PlaneTopology.SignedCellAttachment.SignedColumn


namespace FK.PlaneTopology.SignedCellAttachment.SignedColumn

open scoped Classical
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid.Cellular.Rotation
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.SignedRectangleCoverage

noncomputable section

lemma edgeInv_inl_new (n : ℕ) (i : Fin 1) (j : Fin (n+3))
    (h : j.val = n+2) : edgeInv n (Sum.inl (i,j)) = Sum.inr 1 := by
  simp [edgeInv, h] <;> rfl

lemma edgeInv_inl_old (n : ℕ) (i : Fin 1) (j : Fin (n+3))
    (h : j.val ≠ n+2) :
    edgeInv n (Sum.inl (i,j)) = Sum.inl (Sum.inl (i,⟨j.val, by omega⟩)) := by
  simp [edgeInv, h] <;> rfl

lemma edgeInv_inr_left_new (n : ℕ) (i : Fin 2) (j : Fin (n+2))
    (h : j.val = n+1) (hi : i.val = 0) :
    edgeInv n (Sum.inr (i,j)) = Sum.inr 2 := by
  simp [edgeInv, h, hi] <;> rfl

lemma edgeInv_inr_right_new (n : ℕ) (i : Fin 2) (j : Fin (n+2))
    (h : j.val = n+1) (hi : i.val ≠ 0) :
    edgeInv n (Sum.inr (i,j)) = Sum.inr 0 := by
  simp [edgeInv, h, hi] <;> rfl

lemma edgeInv_inr_old (n : ℕ) (i : Fin 2) (j : Fin (n+2))
    (h : j.val ≠ n+1) :
    edgeInv n (Sum.inr (i,j)) = Sum.inl (Sum.inr (i,⟨j.val, by omega⟩)) := by
  simp [edgeInv, h] <;> rfl

lemma stepOldLabel_source (D : SignedData n) (a : Edge 0 n) :
    stepFaceLabel n (Option.map D.face
      (FaceAttachment.faceLabel (topEdge n) D.sphere.toRotationSystem
        (oldD (topEdge n) (a,dualSide a)))) =
      match (rectanglePair 0 n).faceDual.source a with
      | none => none
      | some (i,j) => some (i,j.castSucc) := by
  have h : (a,dualSide a) ≠ (topEdge n,true) := by
    cases a with
    | inl ij => intro h; cases h
    | inr ij => intro h; cases h
  rw [stepOldLabel_of_ne D a (dualSide a) h]
  change (match D.face (signedDualSource D.sphere.toRotationSystem a) with
    | none => none | some (i,j) => some (i,j.castSucc)) = _
  rw [D.source a]
  rfl

lemma stepOldLabel_target_of_ne (D : SignedData n) (a : Edge 0 n)
    (ha : a ≠ topEdge n) :
    stepFaceLabel n (Option.map D.face
      (FaceAttachment.faceLabel (topEdge n) D.sphere.toRotationSystem
        (oldD (topEdge n) (a,!dualSide a)))) =
      match (rectanglePair 0 n).faceDual.target a with
      | none => none
      | some (i,j) => some (i,j.castSucc) := by
  have h : (a,!dualSide a) ≠ (topEdge n,true) := by
    intro heq
    apply ha
    exact Prod.ext_iff.1 heq |>.1
  rw [stepOldLabel_of_ne D a (!dualSide a) h]
  change (match D.face (signedDualTarget D.sphere.toRotationSystem a) with
    | none => none | some (i,j) => some (i,j.castSucc)) = _
  rw [D.target a]
  rfl

lemma stepOldLabel_source_h (D : SignedData n) (i : Fin 1) (j : Fin (n+2)) :
    stepFaceLabel n (Option.map D.face
      (FaceAttachment.faceLabel (topEdge n) D.sphere.toRotationSystem
        (oldD (topEdge n) ((Sum.inl (i,j) : Edge 0 n),false)))) =
      match horizontalLower (m := 0) (n := n) i j with
      | none => none
      | some (i,j) => some (i,j.castSucc) := by
  change stepFaceLabel n (Option.map D.face
    (FaceAttachment.faceLabel (topEdge n) D.sphere.toRotationSystem
      (oldD (topEdge n) ((Sum.inl (i,j) : Edge 0 n),dualSide (Sum.inl (i,j)))))) = _
  rw [stepOldLabel_source]
  rfl

lemma stepOldLabel_source_v (D : SignedData n) (i : Fin 2) (j : Fin (n+1)) :
    stepFaceLabel n (Option.map D.face
      (FaceAttachment.faceLabel (topEdge n) D.sphere.toRotationSystem
        (oldD (topEdge n) ((Sum.inr (i,j) : Edge 0 n),true)))) =
      match verticalLeft (m := 0) (n := n) i j with
      | none => none
      | some (i,j) => some (i,j.castSucc) := by
  change stepFaceLabel n (Option.map D.face
    (FaceAttachment.faceLabel (topEdge n) D.sphere.toRotationSystem
      (oldD (topEdge n) ((Sum.inr (i,j) : Edge 0 n),dualSide (Sum.inr (i,j)))))) = _
  rw [stepOldLabel_source]
  rfl

lemma stepOldLabel_target_h (D : SignedData n) (i : Fin 1) (j : Fin (n+2))
    (ha : (Sum.inl (i,j) : Edge 0 n) ≠ topEdge n) :
    stepFaceLabel n (Option.map D.face
      (FaceAttachment.faceLabel (topEdge n) D.sphere.toRotationSystem
        (oldD (topEdge n) ((Sum.inl (i,j) : Edge 0 n),true)))) =
      match horizontalUpper (m := 0) (n := n) i j with
      | none => none
      | some (i,j) => some (i,j.castSucc) := by
  change stepFaceLabel n (Option.map D.face
    (FaceAttachment.faceLabel (topEdge n) D.sphere.toRotationSystem
      (oldD (topEdge n) ((Sum.inl (i,j) : Edge 0 n),!dualSide (Sum.inl (i,j)))))) = _
  rw [stepOldLabel_target_of_ne D _ ha]
  rfl

lemma stepOldLabel_target_v (D : SignedData n) (i : Fin 2) (j : Fin (n+1))
    (ha : (Sum.inr (i,j) : Edge 0 n) ≠ topEdge n) :
    stepFaceLabel n (Option.map D.face
      (FaceAttachment.faceLabel (topEdge n) D.sphere.toRotationSystem
        (oldD (topEdge n) ((Sum.inr (i,j) : Edge 0 n),false)))) =
      match verticalRight (m := 0) (n := n) i j with
      | none => none
      | some (i,j) => some (i,j.castSucc) := by
  change stepFaceLabel n (Option.map D.face
    (FaceAttachment.faceLabel (topEdge n) D.sphere.toRotationSystem
      (oldD (topEdge n) ((Sum.inr (i,j) : Edge 0 n),!dualSide (Sum.inr (i,j)))))) = _
  rw [stepOldLabel_target_of_ne D _ ha]
  rfl

lemma step_source (D : SignedData n) (e : Edge 0 (n+1)) :
    stepFace D (signedDualSource (stepSphere D).toRotationSystem e) =
      (rectanglePair 0 (n+1)).faceDual.source e := by
  simp only [FK.Finite.PlaneMatroid.LabelledDualPair.faceDual, rectanglePair]
  change stepFace D ((stepSphere D).toRotationSystem.faceOf (e,dualSide e)) = _
  rw [stepFace_faceOf, iso_dart_symm]
  rcases e with (⟨i,j⟩ | ⟨i,j⟩)
  · by_cases hj : j.val = n+2
    · simp only [edgeInv_inl_new n i j hj]
      change stepFaceLabel n (Option.map D.face (FaceAttachment.faceLabel
        (topEdge n) D.sphere.toRotationSystem (newD (topEdge n) 1 true))) = _
      rw [stepOldLabel_new_true]
      simp [horizontalLower, hj, newSide]
      exact (Fin.eq_zero i).symm
    · simp only [edgeInv_inl_old n i j hj]
      change stepFaceLabel n (Option.map D.face (FaceAttachment.faceLabel
        (topEdge n) D.sphere.toRotationSystem
          (oldD (topEdge n) ((Sum.inl (i,⟨j.val, by omega⟩) : Edge 0 n),false)))) = _
      rw [stepOldLabel_source_h]
      by_cases hj0 : j.val = 0 <;>
        simp [horizontalLower, hj0]
  · by_cases hj : j.val = n+1
    · by_cases hi : i.val = 0
      · simp only [edgeInv_inr_left_new n i j hj hi]
        change stepFaceLabel n (Option.map D.face (FaceAttachment.faceLabel
          (topEdge n) D.sphere.toRotationSystem (newD (topEdge n) 2 false))) = _
        rw [stepOldLabel_new_false, D.target]
        simp [verticalLeft, horizontalUpper, topEdge, rectanglePair,
          FK.Finite.PlaneMatroid.LabelledDualPair.faceDual]
        exact Fin.ext hi
      · simp only [edgeInv_inr_right_new n i j hj hi]
        change stepFaceLabel n (Option.map D.face (FaceAttachment.faceLabel
          (topEdge n) D.sphere.toRotationSystem (newD (topEdge n) 0 true))) = _
        rw [stepOldLabel_new_true]
        simp [verticalLeft, newSide]
        refine ⟨Fin.ne_of_val_ne hi, by have hib := i.isLt; omega, ?_⟩
        apply Fin.ext
        exact hj.symm
    · simp only [edgeInv_inr_old n i j hj]
      change stepFaceLabel n (Option.map D.face (FaceAttachment.faceLabel
        (topEdge n) D.sphere.toRotationSystem
          (oldD (topEdge n) ((Sum.inr (i,⟨j.val, by omega⟩) : Edge 0 n),true)))) = _
      rw [stepOldLabel_source_v]
      by_cases hi : i.val = 0 <;> simp [verticalLeft, hi] <;> try omega

lemma step_target (D : SignedData n) (e : Edge 0 (n+1)) :
    stepFace D (signedDualTarget (stepSphere D).toRotationSystem e) =
      (rectanglePair 0 (n+1)).faceDual.target e := by
  simp only [FK.Finite.PlaneMatroid.LabelledDualPair.faceDual, rectanglePair]
  change stepFace D ((stepSphere D).toRotationSystem.faceOf (e,!dualSide e)) = _
  rw [stepFace_faceOf, iso_dart_symm]
  rcases e with (⟨i,j⟩ | ⟨i,j⟩)
  · by_cases hj : j.val = n+2
    · simp only [edgeInv_inl_new n i j hj]
      change stepFaceLabel n (Option.map D.face (FaceAttachment.faceLabel
        (topEdge n) D.sphere.toRotationSystem (newD (topEdge n) 1 false))) = _
      rw [stepOldLabel_new_false, D.target]
      simp [horizontalUpper, topEdge, rectanglePair,
          FK.Finite.PlaneMatroid.LabelledDualPair.faceDual]
      omega
    · by_cases hs : j.val = n+1
      · have ha : Sum.inl (i,⟨j.val, by omega⟩) = topEdge n := by
          apply congrArg Sum.inl
          apply Prod.ext
          · exact Fin.eq_zero i
          · exact Fin.ext hs
        simp only [edgeInv_inl_old n i j hj]
        rw [ha]
        change stepFaceLabel n (Option.map D.face (FaceAttachment.faceLabel
          (topEdge n) D.sphere.toRotationSystem (oldD (topEdge n) (topEdge n,true)))) = _
        rw [stepOldLabel_shared_true]
        simp [horizontalUpper, hs]
        refine ⟨(Fin.eq_zero i).symm, rfl⟩
      · simp only [edgeInv_inl_old n i j hj]
        change stepFaceLabel n (Option.map D.face (FaceAttachment.faceLabel
          (topEdge n) D.sphere.toRotationSystem
            (oldD (topEdge n) ((Sum.inl (i,⟨j.val, by omega⟩) : Edge 0 n),true)))) = _
        rw [stepOldLabel_target_h]
        · by_cases htop : j.val = n+2 <;> by_cases hj0 : j.val = (n+1)+1 <;>
            simp [horizontalUpper, htop, hj0, hs] <;> omega
        · intro heq
          apply hs
          have hp := Sum.inl.inj heq
          exact congrArg (fun p : Fin 1 × Fin (n+2) => p.2.val) hp
  · by_cases hj : j.val = n+1
    · by_cases hi : i.val = 0
      · simp only [edgeInv_inr_left_new n i j hj hi]
        change stepFaceLabel n (Option.map D.face (FaceAttachment.faceLabel
          (topEdge n) D.sphere.toRotationSystem (newD (topEdge n) 2 true))) = _
        rw [stepOldLabel_new_true]
        simp [verticalRight, newSide]
        refine ⟨Fin.ext hi, by omega, by apply Fin.ext <;> exact hj.symm⟩
      · simp only [edgeInv_inr_right_new n i j hj hi]
        change stepFaceLabel n (Option.map D.face (FaceAttachment.faceLabel
          (topEdge n) D.sphere.toRotationSystem (newD (topEdge n) 0 false))) = _
        rw [stepOldLabel_new_false, D.target]
        simp [verticalRight, horizontalUpper, topEdge, rectanglePair,
          FK.Finite.PlaneMatroid.LabelledDualPair.faceDual]
        exact congrArg Fin.val (Fin.eq_one_of_ne_zero i (Fin.ne_of_val_ne hi))
    · simp only [edgeInv_inr_old n i j hj]
      change stepFaceLabel n (Option.map D.face (FaceAttachment.faceLabel
        (topEdge n) D.sphere.toRotationSystem
          (oldD (topEdge n) ((Sum.inr (i,⟨j.val, by omega⟩) : Edge 0 n),false)))) = _
      rw [stepOldLabel_target_v]
      · by_cases hi : i.val = 0
        · have h_i : i = 0 := Fin.ext hi
          simp [verticalRight, h_i]
        · have h_i : i = 1 := Fin.eq_one_of_ne_zero i (Fin.ne_of_val_ne hi)
          simp [verticalRight, h_i]
      · intro heq
        cases heq

/-- One cell attachment preserves all signed data. -/
noncomputable def stepData (D : SignedData n) : SignedData (n+1) where
  sphere := stepSphere D
  face := stepFace D
  source := step_source D
  target := step_target D

/-- Every finite one-cell-wide rectangle has the signed rotation data. -/
noncomputable def data (n : ℕ) : SignedData n := by
  induction n with
  | zero => exact baseData
  | succ n ih => exact stepData ih

noncomputable def sphere (n : ℕ) : RotationSphere (rectanglePrimal 0 n) :=
  (data n).sphere
noncomputable def faceEquiv (n : ℕ) : (sphere n).toRotationSystem.Face ≃ Face 0 n :=
  (data n).face

lemma faceEquiv_signedDualSource (n : ℕ) (e : Edge 0 n) :
    faceEquiv n (signedDualSource (sphere n).toRotationSystem e) =
      (rectanglePair 0 n).faceDual.source e := (data n).source e

lemma faceEquiv_signedDualTarget (n : ℕ) (e : Edge 0 n) :
    faceEquiv n (signedDualTarget (sphere n).toRotationSystem e) =
      (rectanglePair 0 n).faceDual.target e := (data n).target e

end
end FK.PlaneTopology.SignedCellAttachment.SignedColumn

#check FK.PlaneTopology.SignedCellAttachment.FaceAttachment.sphere
#check FK.PlaneTopology.SignedCellAttachment.FaceAttachment.faceEquiv
#check FK.PlaneTopology.SignedCellAttachment.FaceAttachment.card_face
#check FK.PlaneTopology.SignedCellAttachment.Reindex.sphere
#check FK.PlaneTopology.SignedCellAttachment.Reindex.faceEquiv
#check FK.PlaneTopology.SignedCellAttachment.SignedColumn.baseData
#check FK.PlaneTopology.SignedCellAttachment.SignedColumn.stepData
#check FK.PlaneTopology.SignedCellAttachment.SignedColumn.data
#check FK.PlaneTopology.SignedCellAttachment.SignedColumn.sphere
#check FK.PlaneTopology.SignedCellAttachment.SignedColumn.faceEquiv
#check FK.PlaneTopology.SignedCellAttachment.SignedColumn.faceEquiv_signedDualSource
#check FK.PlaneTopology.SignedCellAttachment.SignedColumn.faceEquiv_signedDualTarget

#print axioms FK.PlaneTopology.SignedCellAttachment.FaceAttachment.sphere
#print axioms FK.PlaneTopology.SignedCellAttachment.FaceAttachment.faceEquiv
#print axioms FK.PlaneTopology.SignedCellAttachment.Reindex.sphere
#print axioms FK.PlaneTopology.SignedCellAttachment.SignedColumn.baseData
#print axioms FK.PlaneTopology.SignedCellAttachment.SignedColumn.stepData
#print axioms FK.PlaneTopology.SignedCellAttachment.SignedColumn.data
#print axioms FK.PlaneTopology.SignedCellAttachment.SignedColumn.sphere
#print axioms FK.PlaneTopology.SignedCellAttachment.SignedColumn.faceEquiv
#print axioms FK.PlaneTopology.SignedCellAttachment.SignedColumn.faceEquiv_signedDualSource
#print axioms FK.PlaneTopology.SignedCellAttachment.SignedColumn.faceEquiv_signedDualTarget
