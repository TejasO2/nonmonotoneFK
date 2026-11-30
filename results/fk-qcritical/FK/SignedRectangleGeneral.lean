import FK.SignedRectangleCoverage

/-!
# Direct signed counterclockwise rotations of all rectangular grids

For every `m,n`, this file constructs the geometric rotation on
`rectanglePrimal m n`: east, north, west, south, cyclically, omitting
directions outside the rectangle.  Explicit local paths prove the
single-cycle condition.  Four-step cell paths and inductions along the bottom,
right, top and left sides identify the face-traversal orbits directly.

The resulting quotient is equivalent to `Face m n = Option (Cell m n)`.
Euler's identity produces a genuine `RotationSphere m n`, and the signed
source/target formulas use horizontal `false/true` and vertical `true/false`
as required by `SignedRectangleCoverage`.  Exterior avoidance and translated
coverage are then derived from the actual geometric faces.

This is a direct construction, not rectangle subdivision and not a
relabelled `DualPair`/`CellularSphere` certificate.
-/

namespace FK.PlaneTopology.SignedRectangleGeneral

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

/-- Eastward dart on a horizontal edge. -/
def east {m n : ℕ} (i : Fin (m+1)) (j : Fin (n+2)) :
    Dart (rectanglePrimal m n) := (Sum.inl (i,j), false)

/-- Westward dart on a horizontal edge. -/
def west {m n : ℕ} (i : Fin (m+1)) (j : Fin (n+2)) :
    Dart (rectanglePrimal m n) := (Sum.inl (i,j), true)

/-- Northward dart on a vertical edge. -/
def north {m n : ℕ} (i : Fin (m+2)) (j : Fin (n+1)) :
    Dart (rectanglePrimal m n) := (Sum.inr (i,j), false)

/-- Southward dart on a vertical edge. -/
def south {m n : ℕ} (i : Fin (m+2)) (j : Fin (n+1)) :
    Dart (rectanglePrimal m n) := (Sum.inr (i,j), true)

/-- One counterclockwise step, skipping directions absent at the boundary. -/
def next {m n : ℕ} : Dart (rectanglePrimal m n) → Dart (rectanglePrimal m n)
  | (Sum.inl (i,j), false) =>
      if hj : j.val < n+1 then north i.castSucc ⟨j.val, hj⟩
      else if hi : 0 < i.val then west ⟨i.val-1, by omega⟩ j
      else south 0 ⟨j.val-1, by omega⟩
  | (Sum.inl (i,j), true) =>
      if hj : 0 < j.val then south i.succ ⟨j.val-1, by omega⟩
      else if hi : i.val+1 < m+1 then east ⟨i.val+1, hi⟩ j
      else north i.succ 0
  | (Sum.inr (i,j), false) =>
      if hi : 0 < i.val then west ⟨i.val-1, by omega⟩ j.castSucc
      else if hj : 0 < j.val then south i ⟨j.val-1, by omega⟩
      else east 0 j.castSucc
  | (Sum.inr (i,j), true) =>
      if hi : i.val < m+1 then east ⟨i.val, hi⟩ j.succ
      else if hj : j.val+1 < n+1 then north i ⟨j.val+1, hj⟩
      else west ⟨i.val-1, by omega⟩ j.succ

/-- One clockwise step, inverse to `next`. -/
def prev {m n : ℕ} : Dart (rectanglePrimal m n) → Dart (rectanglePrimal m n)
  | (Sum.inl (i,j), false) =>
      if hj : 0 < j.val then south i.castSucc ⟨j.val-1, by omega⟩
      else if hi : 0 < i.val then west ⟨i.val-1, by omega⟩ j
      else north 0 0
  | (Sum.inl (i,j), true) =>
      if hj : j.val < n+1 then north i.succ ⟨j.val, hj⟩
      else if hi : i.val+1 < m+1 then east ⟨i.val+1, hi⟩ j
      else south i.succ ⟨j.val-1, by omega⟩
  | (Sum.inr (i,j), false) =>
      if hi : i.val < m+1 then east ⟨i.val, hi⟩ j.castSucc
      else if hj : 0 < j.val then south i ⟨j.val-1, by omega⟩
      else west ⟨i.val-1, by omega⟩ j.castSucc
  | (Sum.inr (i,j), true) =>
      if hi : 0 < i.val then west ⟨i.val-1, by omega⟩ j.succ
      else if hj : j.val+1 < n+1 then north i ⟨j.val+1, hj⟩
      else east 0 j.succ

lemma prev_next_east {m n : ℕ} (i : Fin (m+1)) (j : Fin (n+2)) :
    prev (next (east i j)) = east i j := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [east, next]
  split_ifs <;> simp only [east, west, north, south, prev] <;>
    split_ifs <;> simp_all [east, west, north, south] <;>
    try simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
  all_goals try omega
  all_goals apply Fin.ext <;> dsimp <;> omega

lemma prev_next_west {m n : ℕ} (i : Fin (m+1)) (j : Fin (n+2)) :
    prev (next (west i j)) = west i j := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [west, next]
  split_ifs <;> simp only [east, west, north, south, prev] <;>
    split_ifs <;> simp_all [east, west, north, south] <;>
    try simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
  all_goals try omega
  all_goals apply Fin.ext <;> dsimp <;> omega

lemma prev_next_north {m n : ℕ} (i : Fin (m+2)) (j : Fin (n+1)) :
    prev (next (north i j)) = north i j := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [north, next]
  split_ifs <;> simp only [east, west, north, south, prev] <;>
    split_ifs <;> simp_all [east, west, north, south] <;>
    try simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
  all_goals try omega
  all_goals apply Fin.ext <;> dsimp <;> omega

lemma prev_next_south {m n : ℕ} (i : Fin (m+2)) (j : Fin (n+1)) :
    prev (next (south i j)) = south i j := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [south, next]
  split_ifs <;> simp only [east, west, north, south, prev] <;>
    split_ifs <;> simp_all [east, west, north, south] <;>
    try simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
  all_goals try omega
  all_goals apply Fin.ext <;> dsimp <;> omega

lemma prev_next {m n : ℕ} (d : Dart (rectanglePrimal m n)) : prev (next d) = d := by
  rcases d with ⟨⟨i,j⟩ | ⟨i,j⟩, b⟩
  cases b
  · exact prev_next_east i j
  · exact prev_next_west i j
  cases b
  · exact prev_next_north i j
  · exact prev_next_south i j

lemma next_prev {m n : ℕ} : Function.RightInverse (@prev m n) (@next m n) := by
  let h : Function.LeftInverse (@prev m n) (@next m n) := prev_next
  exact h.rightInverse_of_surjective (Finite.injective_iff_surjective.mp h.injective)

/-- The explicit counterclockwise dart permutation. -/
def rotation {m n : ℕ} : Equiv.Perm (Dart (rectanglePrimal m n)) where
  toFun := next
  invFun := prev
  left_inv := prev_next
  right_inv := next_prev


lemma vertex_next_east {m n : ℕ} (i : Fin (m+1)) (j : Fin (n+2)) :
    vertex (rectanglePrimal m n) (next (east i j)) = vertex (rectanglePrimal m n) (east i j) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [east, next]
  split_ifs <;> simp only [east, west, north, south, vertex] <;>
    simp_all [east, west, north, south, vertex] <;>
    try simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
  all_goals try omega
  all_goals try apply Prod.ext
  all_goals apply Fin.ext <;> dsimp <;> omega

lemma vertex_next_west {m n : ℕ} (i : Fin (m+1)) (j : Fin (n+2)) :
    vertex (rectanglePrimal m n) (next (west i j)) = vertex (rectanglePrimal m n) (west i j) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [west, next]
  split_ifs <;> simp only [east, west, north, south, vertex] <;>
    simp_all [east, west, north, south, vertex] <;>
    try simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
  all_goals try omega
  all_goals try apply Prod.ext
  all_goals apply Fin.ext <;> dsimp <;> omega

lemma vertex_next_north {m n : ℕ} (i : Fin (m+2)) (j : Fin (n+1)) :
    vertex (rectanglePrimal m n) (next (north i j)) = vertex (rectanglePrimal m n) (north i j) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [north, next]
  split_ifs <;> simp only [east, west, north, south, vertex] <;>
    simp_all [east, west, north, south, vertex] <;>
    try simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
  all_goals try omega
  all_goals try apply Prod.ext
  all_goals apply Fin.ext <;> dsimp <;> omega

lemma vertex_next_south {m n : ℕ} (i : Fin (m+2)) (j : Fin (n+1)) :
    vertex (rectanglePrimal m n) (next (south i j)) = vertex (rectanglePrimal m n) (south i j) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [south, next]
  split_ifs <;> simp only [east, west, north, south, vertex] <;>
    simp_all [east, west, north, south, vertex] <;>
    try simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
  all_goals try omega
  all_goals try apply Prod.ext
  all_goals apply Fin.ext <;> dsimp <;> omega

lemma vertex_next {m n : ℕ} (d : Dart (rectanglePrimal m n)) :
    vertex (rectanglePrimal m n) (next d) = vertex (rectanglePrimal m n) d := by
  rcases d with ⟨⟨i,j⟩ | ⟨i,j⟩, b⟩
  cases b
  · exact vertex_next_east i j
  · exact vertex_next_west i j
  cases b
  · exact vertex_next_north i j
  · exact vertex_next_south i j

/-- Iterate the counterclockwise rotation. -/
def iterNext {m n : ℕ} : ℕ → Dart (rectanglePrimal m n) → Dart (rectanglePrimal m n)
  | 0, d => d
  | k+1, d => next (iterNext k d)

lemma sameCycle_iterNext {m n : ℕ} (d : Dart (rectanglePrimal m n)) (k : ℕ) :
    (@rotation m n).SameCycle d (iterNext k d) := by
  induction k with
  | zero => exact Equiv.Perm.SameCycle.rfl
  | succ k ih =>
      exact ih.trans ⟨1, by
        change next (iterNext k d) = next (iterNext k d)
        rfl⟩

/-- The horizontal dart nominated at a vertex: east on the left boundary,
west everywhere else. -/
def localBase {m n : ℕ} (v : Vertex m n) : Dart (rectanglePrimal m n) :=
  if h : v.1.val = 0 then east ⟨0, by omega⟩ v.2
  else west ⟨v.1.val-1, by omega⟩ v.2

/-- Explicit forward distance to the nominated dart; it is always at most three. -/
def localSteps {m n : ℕ} : Dart (rectanglePrimal m n) → ℕ
  | (Sum.inl (i,j), false) =>
      if i.val = 0 then 0 else if j.val < n+1 then 2 else 1
  | (Sum.inl (_, _), true) => 0
  | (Sum.inr (i,j), false) =>
      if 0 < i.val then 1 else if j.val = 0 then 1 else 2
  | (Sum.inr (i,j), true) =>
      if i.val = 0 then 1
      else if i.val < m+1 then if j.val+1 < n+1 then 3 else 2
      else if j.val+1 < n+1 then 2 else 1

lemma iterNext_localSteps_east {m n : ℕ} (i : Fin (m+1)) (j : Fin (n+2)) :
    iterNext (localSteps (east i j)) (east i j) =
      localBase (vertex (rectanglePrimal m n) (east i j)) := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases hi0 : i.val = 0
  · have hiz : i = 0 := Fin.ext hi0
    subst i
    simp [east, localSteps, iterNext, localBase, vertex, east, west, north, south]
  · have hiN : 0 < i.val := Nat.pos_of_ne_zero hi0
    by_cases hjN : j.val < n+1
    · simp [east, localSteps, hi0, hiN, hjN, iterNext, next, localBase, vertex, east, west, north, south]
    · simp [east, localSteps, hi0, hiN, hjN, iterNext, next, localBase, vertex, east, west, north, south]

lemma iterNext_localSteps_west {m n : ℕ} (i : Fin (m+1)) (j : Fin (n+2)) :
    iterNext (localSteps (west i j)) (west i j) =
      localBase (vertex (rectanglePrimal m n) (west i j)) := by
  simp [west, localSteps, iterNext, localBase, vertex, east, west, north, south]

lemma iterNext_localSteps_north {m n : ℕ} (i : Fin (m+2)) (j : Fin (n+1)) :
    iterNext (localSteps (north i j)) (north i j) =
      localBase (vertex (rectanglePrimal m n) (north i j)) := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases hi0 : i.val = 0
  · have hiz : i = 0 := Fin.ext hi0
    subst i
    by_cases hj0 : j.val = 0
    · have hjz : j = 0 := Fin.ext hj0
      subst j
      simp [north, localSteps, iterNext, next, localBase, vertex, east, west, north, south]
    · have hjN : 0 < j.val := Nat.pos_of_ne_zero hj0
      simp [north, localSteps, hj0, hjN, iterNext, next, localBase, vertex, east, west, north, south]
      apply Fin.ext <;> dsimp <;> omega
  · have hiN : 0 < i.val := Nat.pos_of_ne_zero hi0
    simp [north, localSteps, hi0, hiN, iterNext, next, localBase, vertex, east, west, north, south]

lemma iterNext_localSteps_south {m n : ℕ} (i : Fin (m+2)) (j : Fin (n+1)) :
    iterNext (localSteps (south i j)) (south i j) =
      localBase (vertex (rectanglePrimal m n) (south i j)) := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases hi0 : i.val = 0
  · have hiz : i = 0 := Fin.ext hi0
    subst i
    simp [south, localSteps, iterNext, next, localBase, vertex, east, west, north, south]
  · have hiN : 0 < i.val := Nat.pos_of_ne_zero hi0
    by_cases hir : i.val < m+1
    · by_cases htop : j.val+1 < n+1
      · simp [south, localSteps, hi0, hiN, hir, htop, iterNext, next, localBase, vertex, east, west, north, south]
        apply Fin.ext <;> dsimp <;> omega
      · simp [south, localSteps, hi0, hiN, hir, htop, iterNext, next, localBase, vertex, east, west, north, south]
    · by_cases htop : j.val+1 < n+1
      · simp [south, localSteps, hi0, hiN, hir, htop, iterNext, next, localBase, vertex, east, west, north, south]
        apply Fin.ext <;> dsimp <;> omega
      · simp [south, localSteps, hi0, hiN, hir, htop, iterNext, next, localBase, vertex, east, west, north, south]

lemma iterNext_localSteps {m n : ℕ} (d : Dart (rectanglePrimal m n)) :
    iterNext (localSteps d) d = localBase (vertex (rectanglePrimal m n) d) := by
  rcases d with ⟨⟨i,j⟩ | ⟨i,j⟩, b⟩
  cases b
  · exact iterNext_localSteps_east i j
  · exact iterNext_localSteps_west i j
  cases b
  · exact iterNext_localSteps_north i j
  · exact iterNext_localSteps_south i j

lemma sameCycle_localBase {m n : ℕ} (d : Dart (rectanglePrimal m n)) :
    (@rotation m n).SameCycle d (localBase (vertex (rectanglePrimal m n) d)) := by
  rw [← iterNext_localSteps d]
  exact sameCycle_iterNext d _

/-- The explicit counterclockwise rotation system on every rectangular grid. -/
def rotationSystem (m n : ℕ) : RotationSystem (rectanglePrimal m n) where
  rotation := rotation
  vertex_rotation := vertex_next
  sameCycle_rotation := by
    intro d d' hd
    apply (sameCycle_localBase d).trans
    rw [hd]
    exact (sameCycle_localBase d').symm

/-- The geometric face on the signed side of each dart. -/
def faceLabel {m n : ℕ} : Dart (rectanglePrimal m n) → Face m n
  | (Sum.inl (i,j), false) => horizontalLower i j
  | (Sum.inl (i,j), true) => horizontalUpper i j
  | (Sum.inr (i,j), false) => verticalRight i j
  | (Sum.inr (i,j), true) => verticalLeft i j

lemma faceLabel_next_reverse_east {m n : ℕ} (i : Fin (m+1)) (j : Fin (n+2)) :
    faceLabel (next (reverse (rectanglePrimal m n) (east i j))) = faceLabel (east i j) := by
  change faceLabel (next (west i j)) = faceLabel (east i j)
  have hi := i.isLt
  have hj := j.isLt
  simp only [west, next]
  split_ifs <;> simp_all [faceLabel, east, west, north, south,
    horizontalLower, horizontalUpper, verticalLeft, verticalRight]
  all_goals try split_ifs
  all_goals try simp_all [horizontalLower, horizontalUpper, verticalLeft, verticalRight]
  all_goals try omega
  all_goals try apply Prod.ext
  all_goals try apply Fin.ext
  all_goals dsimp
  all_goals try omega

lemma faceLabel_next_reverse_west {m n : ℕ} (i : Fin (m+1)) (j : Fin (n+2)) :
    faceLabel (next (reverse (rectanglePrimal m n) (west i j))) = faceLabel (west i j) := by
  change faceLabel (next (east i j)) = faceLabel (west i j)
  have hi := i.isLt
  have hj := j.isLt
  simp only [east, next]
  split_ifs <;> simp_all [faceLabel, east, west, north, south,
    horizontalLower, horizontalUpper, verticalLeft, verticalRight]
  all_goals try split_ifs
  all_goals try simp_all [horizontalLower, horizontalUpper, verticalLeft, verticalRight]
  all_goals try omega
  all_goals try apply Prod.ext
  all_goals try apply Fin.ext
  all_goals dsimp
  all_goals try omega

lemma faceLabel_next_reverse_north {m n : ℕ} (i : Fin (m+2)) (j : Fin (n+1)) :
    faceLabel (next (reverse (rectanglePrimal m n) (north i j))) = faceLabel (north i j) := by
  change faceLabel (next (south i j)) = faceLabel (north i j)
  have hi := i.isLt
  have hj := j.isLt
  simp only [south, next]
  split_ifs <;> simp_all [faceLabel, east, west, north, south,
    horizontalLower, horizontalUpper, verticalLeft, verticalRight]
  all_goals try split_ifs
  all_goals try simp_all [horizontalLower, horizontalUpper, verticalLeft, verticalRight]
  all_goals try omega
  all_goals try apply Prod.ext
  all_goals try apply Fin.ext
  all_goals dsimp
  all_goals try omega

lemma faceLabel_next_reverse_south {m n : ℕ} (i : Fin (m+2)) (j : Fin (n+1)) :
    faceLabel (next (reverse (rectanglePrimal m n) (south i j))) = faceLabel (south i j) := by
  change faceLabel (next (north i j)) = faceLabel (south i j)
  have hi := i.isLt
  have hj := j.isLt
  simp only [north, next]
  split_ifs <;> simp_all [faceLabel, east, west, north, south,
    horizontalLower, horizontalUpper, verticalLeft, verticalRight]
  all_goals try split_ifs
  all_goals try simp_all [horizontalLower, horizontalUpper, verticalLeft, verticalRight]
  all_goals try omega
  all_goals try apply Prod.ext
  all_goals try apply Fin.ext
  all_goals dsimp
  all_goals try omega

lemma faceLabel_facePerm {m n : ℕ} (d : Dart (rectanglePrimal m n)) :
    faceLabel ((rotationSystem m n).facePerm d) = faceLabel d := by
  rcases d with ⟨⟨i,j⟩ | ⟨i,j⟩, b⟩
  cases b
  · exact faceLabel_next_reverse_east i j
  · exact faceLabel_next_reverse_west i j
  cases b
  · exact faceLabel_next_reverse_north i j
  · exact faceLabel_next_reverse_south i j

lemma facePerm_pow_faceLabel {m n : ℕ} (d : Dart (rectanglePrimal m n)) (k : ℕ) :
    faceLabel (((rotationSystem m n).facePerm ^ k) d) = faceLabel d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, faceLabel_facePerm, ih]

lemma faceLabel_eq_of_sameCycle {m n : ℕ} {d d' : Dart (rectanglePrimal m n)}
    (h : (rotationSystem m n).facePerm.SameCycle d d') : faceLabel d = faceLabel d' := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  rw [← facePerm_pow_faceLabel d k, hk]

/-- Face traversal without the surrounding rotation-system packaging. -/
def faceStep {m n : ℕ} (d : Dart (rectanglePrimal m n)) :=
  next (reverse (rectanglePrimal m n) d)

/-- Iterated face traversal. -/
def facePath {m n : ℕ} : ℕ → Dart (rectanglePrimal m n) → Dart (rectanglePrimal m n)
  | 0, d => d
  | k+1, d => faceStep (facePath k d)

lemma faceStep_eq_facePerm {m n : ℕ} (d : Dart (rectanglePrimal m n)) :
    (rotationSystem m n).facePerm d = faceStep d := rfl

lemma sameCycle_facePath {m n : ℕ} (d : Dart (rectanglePrimal m n)) (k : ℕ) :
    (rotationSystem m n).facePerm.SameCycle d (facePath k d) := by
  induction k with
  | zero => exact Equiv.Perm.SameCycle.rfl
  | succ k ih =>
      exact ih.trans ⟨1, by
        change (rotationSystem m n).facePerm (facePath k d) = facePath (k+1) d
        exact faceStep_eq_facePerm _⟩

/-- The nominated exterior dart at the lower-left bottom edge. -/
def exteriorBase (m n : ℕ) : Dart (rectanglePrimal m n) :=
  east ⟨0, by omega⟩ ⟨0, by omega⟩

/-- The nominated dart of a bounded cell, on its lower edge. -/
def cellBase {m n : ℕ} (c : Cell m n) : Dart (rectanglePrimal m n) :=
  west c.1 c.2.castSucc

/-- The common representative of every geometric face. -/
def baseDart {m n : ℕ} : Face m n → Dart (rectanglePrimal m n)
  | none => exteriorBase m n
  | some c => cellBase c

lemma faceLabel_baseDart {m n : ℕ} (f : Face m n) : faceLabel (baseDart f) = f := by
  cases f with
  | none => simp [baseDart, exteriorBase, faceLabel, east, horizontalLower]
  | some c =>
      have hc := c.2.isLt
      have hc' : c.2.val ≠ n+1 := by omega
      simp [baseDart, cellBase, faceLabel, west, horizontalUpper, hc']

lemma facePath_cell_one {m n : ℕ} (c : Cell m n) :
    facePath 1 (cellBase c) = north c.1.castSucc c.2 := by
  have hc := c.2.isLt
  simp [facePath, faceStep, cellBase, reverse, next, west, east, north, south,
    Fin.val_castSucc, hc]

lemma facePath_cell_two {m n : ℕ} (c : Cell m n) :
    facePath 2 (cellBase c) = east c.1 c.2.succ := by
  have hi := c.1.isLt
  rw [show 2 = 1+1 by omega, facePath, facePath_cell_one]
  change next (south c.1.castSucc c.2) = east c.1 c.2.succ
  simp [next, south, east, hi]

lemma facePath_cell_three {m n : ℕ} (c : Cell m n) :
    facePath 3 (cellBase c) = south c.1.succ c.2 := by
  rw [show 3 = 2+1 by omega, facePath, facePath_cell_two]
  change next (west c.1 c.2.succ) = south c.1.succ c.2
  simp [next, south, west]

/-- A bottom boundary dart indexed by its horizontal coordinate. -/
def bottomDart {m n : ℕ} (k : ℕ) (hk : k < m+1) : Dart (rectanglePrimal m n) :=
  east ⟨k, hk⟩ ⟨0, by omega⟩

lemma facePath_bottom {m n : ℕ} : ∀ (k : ℕ) (hk : k < m+1),
    facePath k (exteriorBase m n) = bottomDart k hk
  | 0, hk => rfl
  | k+1, hk => by
      have hk' : k < m+1 := by omega
      rw [facePath, facePath_bottom k hk']
      simp [faceStep, bottomDart, reverse, next, east, west, north, south, hk,
        Fin.ext_iff]

/-- A dart on the right boundary, oriented north. -/
def rightDart (m n : ℕ) (k : ℕ) (hk : k < n+1) : Dart (rectanglePrimal m n) :=
  north ⟨m+1, by omega⟩ ⟨k, hk⟩

lemma facePath_right_zero {m n : ℕ} :
    facePath (m+1) (exteriorBase m n) = rightDart m n 0 (by omega) := by
  have hm : m < m+1 := by omega
  rw [facePath, facePath_bottom m hm]
  change next (west ⟨m, hm⟩ ⟨0, by omega⟩) = rightDart m n 0 (by omega)
  simp [next, rightDart, east, west, north, south, Fin.ext_iff]

lemma facePath_right {m n : ℕ} : ∀ (k : ℕ) (hk : k < n+1),
    facePath (m+1+k) (exteriorBase m n) = rightDart m n k hk
  | 0, hk => facePath_right_zero
  | k+1, hk => by
      have hk' : k < n+1 := by omega
      rw [show m+1+(k+1) = (m+1+k)+1 by omega, facePath, facePath_right k hk']
      change next (south ⟨m+1, by omega⟩ ⟨k, hk'⟩) = rightDart m n (k+1) hk
      simp [next, rightDart, east, west, north, south, hk, Fin.ext_iff]

/-- A top-boundary dart; the offset counts westward from the top-right corner. -/
def topDart (m n : ℕ) (k : ℕ) (hk : k < m+1) : Dart (rectanglePrimal m n) :=
  west ⟨m-k, by omega⟩ ⟨n+1, by omega⟩

lemma facePath_top {m n : ℕ} : ∀ (k : ℕ) (hk : k < m+1),
    facePath (m+n+2+k) (exteriorBase m n) = topDart m n k hk
  | 0, hk => by
      have hn : n < n+1 := by omega
      rw [show m+n+2+0 = (m+1+n)+1 by omega, facePath, facePath_right n hn]
      change next (south ⟨m+1, by omega⟩ ⟨n, hn⟩) = topDart m n 0 hk
      simp [next, topDart, east, west, north, south, Fin.ext_iff]
  | k+1, hk => by
      have hk' : k < m+1 := by omega
      have hkpos : 0 < m-k := by omega
      rw [show m+n+2+(k+1) = (m+n+2+k)+1 by omega, facePath, facePath_top k hk']
      change next (east ⟨m-k, by omega⟩ ⟨n+1, by omega⟩) = topDart m n (k+1) hk
      simp [next, topDart, east, west, north, south, hkpos, Fin.ext_iff]
      omega

/-- A left-boundary dart; the offset counts southward from the top-left corner. -/
def leftDart (m n : ℕ) (k : ℕ) (hk : k < n+1) : Dart (rectanglePrimal m n) :=
  south ⟨0, by omega⟩ ⟨n-k, by omega⟩

lemma facePath_left {m n : ℕ} : ∀ (k : ℕ) (hk : k < n+1),
    facePath (2*m+n+3+k) (exteriorBase m n) = leftDart m n k hk
  | 0, hk => by
      have hm : m < m+1 := by omega
      rw [show 2*m+n+3+0 = (m+n+2+m)+1 by omega, facePath, facePath_top m hm]
      change next (east ⟨m-m, by omega⟩ ⟨n+1, by omega⟩) = leftDart m n 0 hk
      simp [next, leftDart, east, west, north, south, Fin.ext_iff]
  | k+1, hk => by
      have hk' : k < n+1 := by omega
      have hkpos : 0 < n-k := by omega
      rw [show 2*m+n+3+(k+1) = (2*m+n+3+k)+1 by omega, facePath, facePath_left k hk']
      change next (north ⟨0, by omega⟩ ⟨n-k, by omega⟩) = leftDart m n (k+1) hk
      simp [next, leftDart, east, west, north, south, hkpos, Fin.ext_iff]
      omega

lemma sameCycle_cell_one {m n : ℕ} (c : Cell m n) :
    (rotationSystem m n).facePerm.SameCycle (cellBase c) (north c.1.castSucc c.2) := by
  have h := sameCycle_facePath (cellBase c) 1
  rwa [facePath_cell_one] at h

lemma sameCycle_cell_two {m n : ℕ} (c : Cell m n) :
    (rotationSystem m n).facePerm.SameCycle (cellBase c) (east c.1 c.2.succ) := by
  have h := sameCycle_facePath (cellBase c) 2
  rwa [facePath_cell_two] at h

lemma sameCycle_cell_three {m n : ℕ} (c : Cell m n) :
    (rotationSystem m n).facePerm.SameCycle (cellBase c) (south c.1.succ c.2) := by
  have h := sameCycle_facePath (cellBase c) 3
  rwa [facePath_cell_three] at h

lemma sameCycle_bottom {m n : ℕ} (k : ℕ) (hk : k < m+1) :
    (rotationSystem m n).facePerm.SameCycle (exteriorBase m n) (bottomDart k hk) := by
  have h := sameCycle_facePath (exteriorBase m n) k
  rwa [facePath_bottom k hk] at h

lemma sameCycle_right {m n : ℕ} (k : ℕ) (hk : k < n+1) :
    (rotationSystem m n).facePerm.SameCycle (exteriorBase m n) (rightDart m n k hk) := by
  have h := sameCycle_facePath (exteriorBase m n) (m+1+k)
  rwa [facePath_right k hk] at h

lemma sameCycle_top {m n : ℕ} (k : ℕ) (hk : k < m+1) :
    (rotationSystem m n).facePerm.SameCycle (exteriorBase m n) (topDart m n k hk) := by
  have h := sameCycle_facePath (exteriorBase m n) (m+n+2+k)
  rwa [facePath_top k hk] at h

lemma sameCycle_left {m n : ℕ} (k : ℕ) (hk : k < n+1) :
    (rotationSystem m n).facePerm.SameCycle (exteriorBase m n) (leftDart m n k hk) := by
  have h := sameCycle_facePath (exteriorBase m n) (2*m+n+3+k)
  rwa [facePath_left k hk] at h

/-- Every dart labelled by a cell is in that cell's nominated orbit. -/
lemma sameCycle_cell_of_faceLabel {m n : ℕ} (c : Cell m n)
    (d : Dart (rectanglePrimal m n)) (hd : faceLabel d = some c) :
    (rotationSystem m n).facePerm.SameCycle (cellBase c) d := by
  rcases c with ⟨i,j⟩
  rcases d with ⟨⟨a,b⟩ | ⟨a,b⟩, z⟩
  cases z
  · change horizontalLower a b = some (i,j) at hd
    by_cases hb : b.val = 0
    · rw [horizontalLower, dif_pos hb] at hd
      contradiction
    · rw [horizontalLower, dif_neg hb] at hd
      have hp := Option.some.inj hd
      have hai : a = i := congrArg Prod.fst hp
      have hbj : (⟨b.val-1, by omega⟩ : Fin (n+1)) = j := congrArg Prod.snd hp
      have hbfin : b = j.succ := by
        apply Fin.ext
        have hv := congrArg Fin.val hbj
        dsimp at hv ⊢
        omega
      subst a
      subst b
      exact sameCycle_cell_two (i,j)
  · change horizontalUpper a b = some (i,j) at hd
    by_cases hb : b.val = n+1
    · rw [horizontalUpper, dif_pos hb] at hd
      contradiction
    · rw [horizontalUpper, dif_neg hb] at hd
      have hp := Option.some.inj hd
      have hai : a = i := congrArg Prod.fst hp
      have hbj : (⟨b.val, by omega⟩ : Fin (n+1)) = j := congrArg Prod.snd hp
      have hbfin : b = j.castSucc := by
        apply Fin.ext
        exact congrArg (fun x : Fin (n+1) => x.val) hbj
      subst a
      subst b
      exact Equiv.Perm.SameCycle.rfl
  cases z
  · change verticalRight a b = some (i,j) at hd
    by_cases ha : a.val = m+1
    · rw [verticalRight, dif_pos ha] at hd
      contradiction
    · rw [verticalRight, dif_neg ha] at hd
      have hp := Option.some.inj hd
      have hbj : b = j := congrArg Prod.snd hp
      have hafin : a = i.castSucc := by
        apply Fin.ext
        exact congrArg (fun v : Cell m n => v.1.val)
          (show (⟨a.val, by omega⟩, b) = (i,j) from hp)
      subst a
      subst b
      exact sameCycle_cell_one (i,j)
  · change verticalLeft a b = some (i,j) at hd
    by_cases ha : a.val = 0
    · rw [verticalLeft, dif_pos ha] at hd
      contradiction
    · rw [verticalLeft, dif_neg ha] at hd
      have hp := Option.some.inj hd
      have hbj : b = j := congrArg Prod.snd hp
      have ha0 : 0 < a.val := Nat.pos_of_ne_zero ha
      have hafin : a = i.succ := by
        apply Fin.ext
        have hv := congrArg (fun v : Cell m n => v.1.val)
          (show (⟨a.val-1, by omega⟩, b) = (i,j) from hp)
        dsimp at hv ⊢
        omega
      subst a
      subst b
      exact sameCycle_cell_three (i,j)

/-- Every exterior-labelled dart is in the nominated boundary orbit. -/
lemma sameCycle_exterior_of_faceLabel {m n : ℕ}
    (d : Dart (rectanglePrimal m n)) (hd : faceLabel d = none) :
    (rotationSystem m n).facePerm.SameCycle (exteriorBase m n) d := by
  rcases d with ⟨⟨a,b⟩ | ⟨a,b⟩, z⟩
  cases z
  · change horizontalLower a b = none at hd
    by_cases hb : b.val = 0
    · have hbfin : b = ⟨0, by omega⟩ := Fin.ext hb
      change (rotationSystem m n).facePerm.SameCycle (exteriorBase m n) (east a b)
      have hdart : east a b = bottomDart a.val a.isLt := by
        rw [hbfin]
        simp [bottomDart, east, Fin.ext_iff]
      rw [hdart]
      exact sameCycle_bottom a.val a.isLt
    · rw [horizontalLower, dif_neg hb] at hd
      contradiction
  · change horizontalUpper a b = none at hd
    by_cases hb : b.val = n+1
    · have hbfin : b = ⟨n+1, by omega⟩ := Fin.ext hb
      let k := m-a.val
      have hk : k < m+1 := by dsimp [k]; omega
      have hfin : (⟨m-k, by omega⟩ : Fin (m+1)) = a := by
        apply Fin.ext
        dsimp [k]
        have ha := a.isLt
        omega
      change (rotationSystem m n).facePerm.SameCycle (exteriorBase m n) (west a b)
      have hdart : west a b = topDart m n k hk := by
        rw [hbfin]
        simp only [topDart, west]
        rw [hfin]
      rw [hdart]
      exact sameCycle_top k hk
    · rw [horizontalUpper, dif_neg hb] at hd
      contradiction
  cases z
  · change verticalRight a b = none at hd
    by_cases ha : a.val = m+1
    · let k := b.val
      have hk : k < n+1 := b.isLt
      have hafin : a = ⟨m+1, by omega⟩ := Fin.ext ha
      change (rotationSystem m n).facePerm.SameCycle (exteriorBase m n) (north a b)
      have hdart : north a b = rightDart m n k hk := by
        simp only [rightDart, north]
        rw [hafin]
      rw [hdart]
      exact sameCycle_right k hk
    · rw [verticalRight, dif_neg ha] at hd
      contradiction
  · change verticalLeft a b = none at hd
    by_cases ha : a.val = 0
    · let k := n-b.val
      have hk : k < n+1 := by dsimp [k]; omega
      have hbfin : (⟨n-k, by omega⟩ : Fin (n+1)) = b := by
        apply Fin.ext
        dsimp [k]
        have hb := b.isLt
        omega
      have hafin : a = ⟨0, by omega⟩ := Fin.ext ha
      change (rotationSystem m n).facePerm.SameCycle (exteriorBase m n) (south a b)
      have hdart : south a b = leftDart m n k hk := by
        simp only [leftDart, south]
        rw [hafin, hbfin]
      rw [hdart]
      exact sameCycle_left k hk
    · rw [verticalLeft, dif_neg ha] at hd
      contradiction

lemma sameCycle_baseDart {m n : ℕ} (d : Dart (rectanglePrimal m n)) :
    (rotationSystem m n).facePerm.SameCycle (baseDart (faceLabel d)) d := by
  cases h : faceLabel d with
  | none =>
      change (rotationSystem m n).facePerm.SameCycle (exteriorBase m n) d
      exact sameCycle_exterior_of_faceLabel d h
  | some c =>
      change (rotationSystem m n).facePerm.SameCycle (cellBase c) d
      exact sameCycle_cell_of_faceLabel c d h

/-- The actual face-cycle quotient is precisely the cell-plus-exterior type. -/
noncomputable def combFaceEquiv (m n : ℕ) : (rotationSystem m n).Face ≃ Face m n where
  toFun f := Quotient.liftOn f faceLabel (fun _ _ h => faceLabel_eq_of_sameCycle h)
  invFun f := (rotationSystem m n).faceOf (baseDart f)
  left_inv f := by
    refine Quotient.inductionOn f (fun d => ?_)
    exact (rotationSystem m n).faceOf_eq_iff.2 (sameCycle_baseDart d)
  right_inv f := faceLabel_baseDart f

noncomputable instance fintypeFace (m n : ℕ) : Fintype (rotationSystem m n).Face :=
  (rotationSystem m n).dualPair.fintypeFace

theorem card_face (m n : ℕ) :
    Fintype.card (rotationSystem m n).Face = (m+1)*(n+1)+1 := by
  rw [Fintype.card_congr (combFaceEquiv m n)]
  simp [Face, Cell]

/-- The exact spherical counterclockwise rotation on every finite rectangle. -/
def sphere (m n : ℕ) : RotationSphere (rectanglePrimal m n) where
  toRotationSystem := rotationSystem m n
  nonemptyVertex := ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩
  nonemptyDart := ⟨exteriorBase m n⟩
  primal_preconnected := primal_preconnected m n
  euler := by
    change Fintype.card (rotationSystem m n).Face +
      Fintype.card (GridRectangleCellRepair.Vertex m n) =
        Fintype.card (GridRectangleCellRepair.Edge m n) + 2
    rw [card_face]
    simp [GridRectangleCellRepair.Vertex, GridRectangleCellRepair.Edge]
    ring

/-- The face equivalence carried by the actual `RotationSphere`. -/
noncomputable def faceEquiv (m n : ℕ) : (sphere m n).toRotationSystem.Face ≃ Face m n :=
  combFaceEquiv m n

/-- Every lower/left signed source face is the specified actual face. -/
theorem faceEquiv_signedDualSource (m n : ℕ) (e : Edge m n) :
    faceEquiv m n (signedDualSource (sphere m n).toRotationSystem e) =
      (rectanglePair m n).faceDual.source e := by
  cases e with
  | inl e =>
      rcases e with ⟨i,j⟩
      rfl
  | inr e =>
      rcases e with ⟨i,j⟩
      rfl

/-- Every upper/right signed target face is the specified actual face. -/
theorem faceEquiv_signedDualTarget (m n : ℕ) (e : Edge m n) :
    faceEquiv m n (signedDualTarget (sphere m n).toRotationSystem e) =
      (rectanglePair m n).faceDual.target e := by
  cases e with
  | inl e =>
      rcases e with ⟨i,j⟩
      rfl
  | inr e =>
      rcases e with ⟨i,j⟩
      rfl

/-- Strict-interior exterior avoidance whenever both coordinates are at least one. -/
theorem exists_exteriorAvoiding_vertex {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ u : Vertex m n, ∀ d : Dart (rectanglePrimal m n),
      vertex (rectanglePrimal m n) d = u →
        (sphere m n).toRotationSystem.faceOf d ≠
          nominatedExterior (sphere m n).toRotationSystem (faceEquiv m n) :=
  exists_exteriorAvoiding_vertex_of_one_le hm hn (sphere m n).toRotationSystem
    (faceEquiv m n) (faceEquiv_signedDualSource m n) (faceEquiv_signedDualTarget m n)

/-- Whole-grid exterior-avoiding coverage at every integer translation. -/
theorem exteriorAvoidingCoverage {m n : ℕ} (a : GridV) :
    ExteriorAvoidingCoverage (translatedGridPrimalEmbedding a)
      (sphere m n).toRotationSystem
      (nominatedExterior (sphere m n).toRotationSystem (faceEquiv m n)) :=
  exteriorAvoidingCoverage_of_signed_faces a (sphere m n).toRotationSystem
    (faceEquiv m n) (faceEquiv_signedDualSource m n) (faceEquiv_signedDualTarget m n)

#check FK.PlaneTopology.SignedRectangleGeneral.rotationSystem
#check FK.PlaneTopology.SignedRectangleGeneral.combFaceEquiv
#check FK.PlaneTopology.SignedRectangleGeneral.sphere
#check FK.PlaneTopology.SignedRectangleGeneral.faceEquiv_signedDualSource
#check FK.PlaneTopology.SignedRectangleGeneral.faceEquiv_signedDualTarget
#check FK.PlaneTopology.SignedRectangleGeneral.exists_exteriorAvoiding_vertex
#check FK.PlaneTopology.SignedRectangleGeneral.exteriorAvoidingCoverage

#print axioms FK.PlaneTopology.SignedRectangleGeneral.rotationSystem
#print axioms FK.PlaneTopology.SignedRectangleGeneral.combFaceEquiv
#print axioms FK.PlaneTopology.SignedRectangleGeneral.sphere
#print axioms FK.PlaneTopology.SignedRectangleGeneral.faceEquiv_signedDualSource
#print axioms FK.PlaneTopology.SignedRectangleGeneral.faceEquiv_signedDualTarget
#print axioms FK.PlaneTopology.SignedRectangleGeneral.exists_exteriorAvoiding_vertex
#print axioms FK.PlaneTopology.SignedRectangleGeneral.exteriorAvoidingCoverage

end FK.PlaneTopology.SignedRectangleGeneral
