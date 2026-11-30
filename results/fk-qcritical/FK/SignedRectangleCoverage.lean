import FK.GridDualExteriorAssembly

/-!
# Exterior-avoiding coverage for signed rectangular rotation data

`GridDualExteriorAssembly` uses `faceOf (e,false)` and `faceOf (e,true)`
for every edge.  That convention is incompatible with an actual rotation
system.  This file uses the geometrically corrected signed convention:
horizontal edges use `false/true`, while vertical edges use `true/false`.
The concrete source/target faces remain `horizontalLower`/`verticalLeft`
and `horizontalUpper`/`verticalRight` respectively.

For every rotation system satisfying these signed formulas, at every integer
translation, every primal vertex avoiding the nominated exterior has all its
whole-grid incident edges represented.  Thus the exterior-avoiding coverage
input is proved, rather than assumed.  No rotation family or final uniqueness
claim is constructed here.
-/

namespace FK.PlaneTopology.SignedRectangleCoverage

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
open FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding

/-- The dart representing the concrete lower/left face: `false` on horizontal
edges and `true` on vertical edges. -/
def dualSide {m n : ℕ} : Edge m n → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

/-- The rotation-system representative of the concrete lower/left face. -/
def signedDualSource {m n : ℕ} (R : RotationSystem (rectanglePrimal m n))
    (e : Edge m n) : R.Face := R.faceOf (e, dualSide e)

/-- The rotation-system representative of the concrete upper/right face. -/
def signedDualTarget {m n : ℕ} (R : RotationSystem (rectanglePrimal m n))
    (e : Edge m n) : R.Face := R.faceOf (e, !dualSide e)

/-- The face identified with the single exterior of the concrete rectangle. -/
def nominatedExterior {m n : ℕ} (R : RotationSystem (rectanglePrimal m n))
    (faceEquiv : R.Face ≃ Face m n) : R.Face := faceEquiv.symm none

lemma signedSource_eq_exterior {m n : ℕ}
    (R : RotationSystem (rectanglePrimal m n)) (faceEquiv : R.Face ≃ Face m n)
    (hsource : ∀ e, faceEquiv (signedDualSource R e) =
      (rectanglePair m n).faceDual.source e)
    {e : Edge m n} (he : (rectanglePair m n).faceDual.source e = none) :
    signedDualSource R e = nominatedExterior R faceEquiv := by
  apply faceEquiv.injective
  change faceEquiv (signedDualSource R e) = faceEquiv (faceEquiv.symm none)
  rw [hsource e, he, Equiv.apply_symm_apply]

lemma signedTarget_eq_exterior {m n : ℕ}
    (R : RotationSystem (rectanglePrimal m n)) (faceEquiv : R.Face ≃ Face m n)
    (htarget : ∀ e, faceEquiv (signedDualTarget R e) =
      (rectanglePair m n).faceDual.target e)
    {e : Edge m n} (he : (rectanglePair m n).faceDual.target e = none) :
    signedDualTarget R e = nominatedExterior R faceEquiv := by
  apply faceEquiv.injective
  change faceEquiv (signedDualTarget R e) = faceEquiv (faceEquiv.symm none)
  rw [htarget e, he, Equiv.apply_symm_apply]

/-- A local incident edge with the correct opposite vertex supplies the exact
whole-grid coverage witness, including its canonical subtype label. -/
lemma coverage_witness_of_joins {m n : ℕ} (a : GridV) {u v : Vertex m n}
    {z : GridV} (e : Edge m n)
    (hz : gridGraph.Adj (translatedGridVertex a u) z)
    (hjoin : (rectanglePrimal m n).Joins e u v)
    (hv : translatedGridVertex a v = z) :
    ∃ (e : Edge m n) (v : Vertex m n), (rectanglePrimal m n).Joins e u v ∧
      (translatedGridPrimalEmbedding a).label e =
        (⟨s(translatedGridVertex a u, z), hz⟩ : gridGraph.edgeSet) ∧
      (translatedGridPrimalEmbedding a).vertex v = z := by
  refine ⟨e, v, hjoin, ?_, hv⟩
  apply Subtype.ext
  rcases hjoin with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · have h := (translatedGridPrimalEmbedding a).endpoint e
    change s(translatedGridVertex a ((rectanglePrimal m n).source e),
      translatedGridVertex a ((rectanglePrimal m n).target e)) = _ at h
    rw [hs, ht, hv] at h
    exact h.symm
  · have h := (translatedGridPrimalEmbedding a).endpoint e
    change s(translatedGridVertex a ((rectanglePrimal m n).source e),
      translatedGridVertex a ((rectanglePrimal m n).target e)) = _ at h
    rw [hs, ht, hv] at h
    exact h.symm.trans Sym2.eq_swap

/-- A vertex with no dart on the exterior is strictly inside the rectangle.
The proof exhibits a concrete exterior dart on each of the four sides. -/
lemma strict_coordinates_of_avoids_exterior {m n : ℕ}
    (R : RotationSystem (rectanglePrimal m n)) (faceEquiv : R.Face ≃ Face m n)
    (hsource : ∀ e, faceEquiv (signedDualSource R e) =
      (rectanglePair m n).faceDual.source e)
    (htarget : ∀ e, faceEquiv (signedDualTarget R e) =
      (rectanglePair m n).faceDual.target e)
    {u : Vertex m n}
    (hu : ∀ d : Dart (rectanglePrimal m n), vertex (rectanglePrimal m n) d = u →
      R.faceOf d ≠ nominatedExterior R faceEquiv) :
    0 < u.1.val ∧ u.1.val < m + 1 ∧ 0 < u.2.val ∧ u.2.val < n + 1 := by
  by_cases hy0 : u.2.val = 0
  · exfalso
    by_cases hxmax : u.1.val = m + 1
    · let j : Fin (n + 1) := ⟨0, by omega⟩
      let e : Edge m n := Sum.inr (u.1, j)
      apply hu (e, false)
      · change (u.1, j.castSucc) = u
        apply Prod.ext
        · rfl
        · apply Fin.ext
          exact hy0.symm
      · change signedDualTarget R e = nominatedExterior R faceEquiv
        apply signedTarget_eq_exterior R faceEquiv htarget
        change verticalRight u.1 j = none
        simp [verticalRight, hxmax]
    · let i : Fin (m + 1) := ⟨u.1.val, by have := u.1.isLt; omega⟩
      let e : Edge m n := Sum.inl (i, u.2)
      apply hu (e, false)
      · change (i.castSucc, u.2) = u
        apply Prod.ext
        · apply Fin.ext
          rfl
        · rfl
      · change signedDualSource R e = nominatedExterior R faceEquiv
        apply signedSource_eq_exterior R faceEquiv hsource
        change horizontalLower i u.2 = none
        simp [horizontalLower, hy0]
  by_cases hx0 : u.1.val = 0
  · exfalso
    let j : Fin (n + 1) := ⟨u.2.val - 1, by have := u.2.isLt; omega⟩
    let e : Edge m n := Sum.inr (u.1, j)
    apply hu (e, true)
    · change (u.1, j.succ) = u
      apply Prod.ext
      · rfl
      · apply Fin.ext
        simp [j]
        omega
    · change signedDualSource R e = nominatedExterior R faceEquiv
      apply signedSource_eq_exterior R faceEquiv hsource
      change verticalLeft u.1 j = none
      simp [verticalLeft, hx0]
  by_cases hytop : u.2.val = n + 1
  · exfalso
    let i : Fin (m + 1) := ⟨u.1.val - 1, by have := u.1.isLt; omega⟩
    let e : Edge m n := Sum.inl (i, u.2)
    apply hu (e, true)
    · change (i.succ, u.2) = u
      apply Prod.ext
      · apply Fin.ext
        simp [i]
        omega
      · rfl
    · change signedDualTarget R e = nominatedExterior R faceEquiv
      apply signedTarget_eq_exterior R faceEquiv htarget
      change horizontalUpper i u.2 = none
      simp [horizontalUpper, hytop]
  by_cases hxmax : u.1.val = m + 1
  · exfalso
    let j : Fin (n + 1) := ⟨u.2.val, by have := u.2.isLt; omega⟩
    let e : Edge m n := Sum.inr (u.1, j)
    apply hu (e, false)
    · change (u.1, j.castSucc) = u
      apply Prod.ext
      · rfl
      · apply Fin.ext
        rfl
    · change signedDualTarget R e = nominatedExterior R faceEquiv
      apply signedTarget_eq_exterior R faceEquiv htarget
      change verticalRight u.1 j = none
      simp [verticalRight, hxmax]
  exact ⟨Nat.pos_of_ne_zero hx0, by have := u.1.isLt; omega,
    Nat.pos_of_ne_zero hy0, by have := u.2.isLt; omega⟩

lemma concreteSource_eq_none_of_exterior {m n : ℕ}
    (R : RotationSystem (rectanglePrimal m n)) (faceEquiv : R.Face ≃ Face m n)
    (hsource : ∀ e, faceEquiv (signedDualSource R e) =
      (rectanglePair m n).faceDual.source e)
    {e : Edge m n} (he : signedDualSource R e = nominatedExterior R faceEquiv) :
    (rectanglePair m n).faceDual.source e = (none : Face m n) := by
  have h := congrArg faceEquiv he
  rw [hsource e] at h
  change @Eq (Face m n) ((rectanglePair m n).faceDual.source e) none
  simpa [nominatedExterior] using h

lemma concreteTarget_eq_none_of_exterior {m n : ℕ}
    (R : RotationSystem (rectanglePrimal m n)) (faceEquiv : R.Face ≃ Face m n)
    (htarget : ∀ e, faceEquiv (signedDualTarget R e) =
      (rectanglePair m n).faceDual.target e)
    {e : Edge m n} (he : signedDualTarget R e = nominatedExterior R faceEquiv) :
    (rectanglePair m n).faceDual.target e = (none : Face m n) := by
  have h := congrArg faceEquiv he
  rw [htarget e] at h
  change @Eq (Face m n) ((rectanglePair m n).faceDual.target e) none
  simpa [nominatedExterior] using h

/-- Conversely, every strictly interior vertex avoids the nominated exterior.
Together with `strict_coordinates_of_avoids_exterior`, this identifies exactly
the vertices at which coverage imposes a condition. -/
lemma avoids_exterior_of_strict_coordinates {m n : ℕ}
    (R : RotationSystem (rectanglePrimal m n)) (faceEquiv : R.Face ≃ Face m n)
    (hsource : ∀ e, faceEquiv (signedDualSource R e) =
      (rectanglePair m n).faceDual.source e)
    (htarget : ∀ e, faceEquiv (signedDualTarget R e) =
      (rectanglePair m n).faceDual.target e)
    {u : Vertex m n}
    (hu : 0 < u.1.val ∧ u.1.val < m + 1 ∧ 0 < u.2.val ∧ u.2.val < n + 1) :
    ∀ d : Dart (rectanglePrimal m n), vertex (rectanglePrimal m n) d = u →
      R.faceOf d ≠ nominatedExterior R faceEquiv := by
  rintro ⟨e, b⟩ hd hext
  cases e with
  | inl e =>
      rcases e with ⟨i, j⟩
      cases b
      · change (i.castSucc, j) = u at hd
        have hj : j = u.2 := congrArg Prod.snd hd
        subst j
        have hn := concreteSource_eq_none_of_exterior R faceEquiv hsource hext
        change horizontalLower i u.2 = none at hn
        simp [horizontalLower, show u.2.val ≠ 0 by omega] at hn
      · change (i.succ, j) = u at hd
        have hj : j = u.2 := congrArg Prod.snd hd
        subst j
        have hn := concreteTarget_eq_none_of_exterior R faceEquiv htarget hext
        change horizontalUpper i u.2 = none at hn
        simp [horizontalUpper, show u.2.val ≠ n + 1 by omega] at hn
  | inr e =>
      rcases e with ⟨i, j⟩
      cases b
      · change (i, j.castSucc) = u at hd
        have hi : i = u.1 := congrArg Prod.fst hd
        subst i
        have hn := concreteTarget_eq_none_of_exterior R faceEquiv htarget hext
        change verticalRight u.1 j = none at hn
        simp [verticalRight, show u.1.val ≠ m + 1 by omega] at hn
      · change (i, j.succ) = u at hd
        have hi : i = u.1 := congrArg Prod.fst hd
        subst i
        have hn := concreteSource_eq_none_of_exterior R faceEquiv hsource hext
        change verticalLeft u.1 j = none at hn
        simp [verticalLeft, show u.1.val ≠ 0 by omega] at hn

/-- With at least two cells in each direction, the coverage condition is
nonvacuous: the local vertex `(1,1)` avoids the exterior. -/
theorem exists_exteriorAvoiding_vertex_of_one_le {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (R : RotationSystem (rectanglePrimal m n)) (faceEquiv : R.Face ≃ Face m n)
    (hsource : ∀ e, faceEquiv (signedDualSource R e) =
      (rectanglePair m n).faceDual.source e)
    (htarget : ∀ e, faceEquiv (signedDualTarget R e) =
      (rectanglePair m n).faceDual.target e) :
    ∃ u : Vertex m n, ∀ d : Dart (rectanglePrimal m n),
      vertex (rectanglePrimal m n) d = u →
        R.faceOf d ≠ nominatedExterior R faceEquiv := by
  let u : Vertex m n := (⟨1, by omega⟩, ⟨1, by omega⟩)
  refine ⟨u, avoids_exterior_of_strict_coordinates R faceEquiv hsource htarget ?_⟩
  exact ⟨by simp [u], by simp [u]; omega, by simp [u], by simp [u]; omega⟩

/-- Whole-grid exterior-avoiding coverage for the repaired signed incidence
interface, at every rectangle size and every integer translation. -/
theorem exteriorAvoidingCoverage_of_signed_faces {m n : ℕ} (a : GridV)
    (R : RotationSystem (rectanglePrimal m n)) (faceEquiv : R.Face ≃ Face m n)
    (hsource : ∀ e, faceEquiv (signedDualSource R e) =
      (rectanglePair m n).faceDual.source e)
    (htarget : ∀ e, faceEquiv (signedDualTarget R e) =
      (rectanglePair m n).faceDual.target e) :
    ExteriorAvoidingCoverage (translatedGridPrimalEmbedding a) R
      (nominatedExterior R faceEquiv) := by
  intro u hu z hz
  have hstrict := strict_coordinates_of_avoids_exterior R faceEquiv hsource htarget hu
  change gridAdj (translatedGridVertex a u) z at hz
  have hz' := hz
  rcases hz with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
  · -- The neighbour below `u` is the source of a vertical rectangle edge.
    change a.1 + (u.1.val : ℤ) = z.1 at hx
    change a.2 + (u.2.val : ℤ) = z.2 + 1 at hy
    let j : Fin (n + 1) := ⟨u.2.val - 1, by omega⟩
    let e : Edge m n := Sum.inr (u.1, j)
    let v : Vertex m n := (u.1, j.castSucc)
    have hjoin : (rectanglePrimal m n).Joins e u v := by
      apply Or.inr
      refine ⟨rfl, ?_⟩
      change (u.1, j.succ) = u
      apply Prod.ext
      · rfl
      · apply Fin.ext
        simp [j]
        omega
    apply coverage_witness_of_joins a e hz' hjoin
    apply Prod.ext
    · change a.1 + (u.1.val : ℤ) = z.1
      exact hx
    · change a.2 + ((u.2.val - 1 : ℕ) : ℤ) = z.2
      rw [Nat.cast_sub (by omega : 1 ≤ u.2.val), Nat.cast_one]
      omega
  · -- The neighbour above `u` is the target of a vertical rectangle edge.
    change a.1 + (u.1.val : ℤ) = z.1 at hx
    change z.2 = a.2 + (u.2.val : ℤ) + 1 at hy
    let j : Fin (n + 1) := ⟨u.2.val, by omega⟩
    let e : Edge m n := Sum.inr (u.1, j)
    let v : Vertex m n := (u.1, j.succ)
    have hjoin : (rectanglePrimal m n).Joins e u v := by
      apply Or.inl
      exact ⟨rfl, rfl⟩
    apply coverage_witness_of_joins a e hz' hjoin
    apply Prod.ext
    · change a.1 + (u.1.val : ℤ) = z.1
      exact hx
    · change a.2 + ((u.2.val + 1 : ℕ) : ℤ) = z.2
      simp only [Nat.cast_add, Nat.cast_one]
      omega
  · -- The neighbour on the left is the source of a horizontal rectangle edge.
    change a.2 + (u.2.val : ℤ) = z.2 at hy
    change a.1 + (u.1.val : ℤ) = z.1 + 1 at hx
    let i : Fin (m + 1) := ⟨u.1.val - 1, by omega⟩
    let e : Edge m n := Sum.inl (i, u.2)
    let v : Vertex m n := (i.castSucc, u.2)
    have hjoin : (rectanglePrimal m n).Joins e u v := by
      apply Or.inr
      refine ⟨rfl, ?_⟩
      change (i.succ, u.2) = u
      apply Prod.ext
      · apply Fin.ext
        simp [i]
        omega
      · rfl
    apply coverage_witness_of_joins a e hz' hjoin
    apply Prod.ext
    · change a.1 + ((u.1.val - 1 : ℕ) : ℤ) = z.1
      rw [Nat.cast_sub (by omega : 1 ≤ u.1.val), Nat.cast_one]
      omega
    · change a.2 + (u.2.val : ℤ) = z.2
      exact hy
  · -- The neighbour on the right is the target of a horizontal rectangle edge.
    change a.2 + (u.2.val : ℤ) = z.2 at hy
    change z.1 = a.1 + (u.1.val : ℤ) + 1 at hx
    let i : Fin (m + 1) := ⟨u.1.val, by omega⟩
    let e : Edge m n := Sum.inl (i, u.2)
    let v : Vertex m n := (i.succ, u.2)
    have hjoin : (rectanglePrimal m n).Joins e u v := by
      apply Or.inl
      exact ⟨rfl, rfl⟩
    apply coverage_witness_of_joins a e hz' hjoin
    apply Prod.ext
    · change a.1 + ((u.1.val + 1 : ℕ) : ℤ) = z.1
      simp only [Nat.cast_add, Nat.cast_one]
      omega
    · change a.2 + (u.2.val : ℤ) = z.2
      exact hy

end FK.PlaneTopology.SignedRectangleCoverage

#check @FK.PlaneTopology.SignedRectangleCoverage.dualSide
#check @FK.PlaneTopology.SignedRectangleCoverage.signedDualSource
#check @FK.PlaneTopology.SignedRectangleCoverage.signedDualTarget
#check @FK.PlaneTopology.SignedRectangleCoverage.nominatedExterior
#check @FK.PlaneTopology.SignedRectangleCoverage.signedSource_eq_exterior
#check @FK.PlaneTopology.SignedRectangleCoverage.signedTarget_eq_exterior
#check @FK.PlaneTopology.SignedRectangleCoverage.coverage_witness_of_joins
#check @FK.PlaneTopology.SignedRectangleCoverage.strict_coordinates_of_avoids_exterior
#check @FK.PlaneTopology.SignedRectangleCoverage.concreteSource_eq_none_of_exterior
#check @FK.PlaneTopology.SignedRectangleCoverage.concreteTarget_eq_none_of_exterior
#check @FK.PlaneTopology.SignedRectangleCoverage.avoids_exterior_of_strict_coordinates
#check @FK.PlaneTopology.SignedRectangleCoverage.exists_exteriorAvoiding_vertex_of_one_le
#check @FK.PlaneTopology.SignedRectangleCoverage.exteriorAvoidingCoverage_of_signed_faces

#print axioms FK.PlaneTopology.SignedRectangleCoverage.dualSide
#print axioms FK.PlaneTopology.SignedRectangleCoverage.signedDualSource
#print axioms FK.PlaneTopology.SignedRectangleCoverage.signedDualTarget
#print axioms FK.PlaneTopology.SignedRectangleCoverage.nominatedExterior
#print axioms FK.PlaneTopology.SignedRectangleCoverage.signedSource_eq_exterior
#print axioms FK.PlaneTopology.SignedRectangleCoverage.signedTarget_eq_exterior
#print axioms FK.PlaneTopology.SignedRectangleCoverage.coverage_witness_of_joins
#print axioms FK.PlaneTopology.SignedRectangleCoverage.strict_coordinates_of_avoids_exterior
#print axioms FK.PlaneTopology.SignedRectangleCoverage.concreteSource_eq_none_of_exterior
#print axioms FK.PlaneTopology.SignedRectangleCoverage.concreteTarget_eq_none_of_exterior
#print axioms FK.PlaneTopology.SignedRectangleCoverage.avoids_exterior_of_strict_coordinates
#print axioms FK.PlaneTopology.SignedRectangleCoverage.exists_exteriorAvoiding_vertex_of_one_le
#print axioms FK.PlaneTopology.SignedRectangleCoverage.exteriorAvoidingCoverage_of_signed_faces
