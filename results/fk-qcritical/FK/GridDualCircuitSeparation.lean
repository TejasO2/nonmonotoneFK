import FK.GridDualIncidence

/-!
# Primal separation by open dual diamond cuts

This file supplies the complementary (closed-cut) direction for the actual
square-lattice face dual. An open dual diamond cut makes every crossed primal
edge closed. The shifted primal diamond enclosed by that dual cut therefore
contains the whole primal open component of each of its vertices.

No dual connectivity or Euler-characteristic hypothesis is needed: the input
is the entire diamond crossing cut, not merely an arbitrary connected cycle.
-/

namespace FK.PlaneTopology.GridDualCircuitSeparation

open Set
open scoped Classical
open CurvatureVariance.Infra.Percolation
open FK.Configuration
open FK.InfiniteVolume.ConventionGeometry
open FK.InfiniteVolume.ConventionTransport
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridOpenCuts
open FK.PlaneTopology.GridDualIncidence

/-- Twice the `ℓ¹` distance of a primal lattice vertex from `(1/2,1/2)`.
This is an integer. -/
def twiceShiftedL1 (p : GridV) : ℤ := |2 * p.1 - 1| + |2 * p.2 - 1|

/-- The primal vertices strictly inside the dual diamond of combinatorial
radius `k`. In real coordinates this is `l1 (gridVertex p - (1/2,1/2)) < k+1/2`. -/
def primalInterior (k : ℕ) : Set GridV :=
  {p | twiceShiftedL1 p < 2 * (k : ℤ) + 1}

/-- Integer form of `lvl`, convenient for the coordinate calculation. -/
def lvlZ (p : GridV) : ℤ := (lvl p : ℤ)

lemma lvlZ_eq_abs (p : GridV) : lvlZ p = |p.1| + |p.2| := by
  unfold lvlZ lvl
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  push_cast
  rfl

/-- Coordinate lemma for a rightward primal step. If its endpoints lie on
opposite sides of the shifted diamond, the two incident dual vertices have
levels `k` and `k+1`. -/
lemma levels_right_of_interior_cross (m n : ℤ) (k : ℕ)
    (h : ((|2 * m - 1| + |2 * n - 1| < 2 * (k : ℤ) + 1) ∧
        2 * (k : ℤ) + 1 ≤ |2 * (m + 1) - 1| + |2 * n - 1|) ∨
      ((|2 * (m + 1) - 1| + |2 * n - 1| < 2 * (k : ℤ) + 1) ∧
        2 * (k : ℤ) + 1 ≤ |2 * m - 1| + |2 * n - 1|)) :
    ((|m| + |n - 1| = (k : ℤ) ∧ |m| + |n| = (k : ℤ) + 1) ∨
      (|m| + |n| = (k : ℤ) ∧ |m| + |n - 1| = (k : ℤ) + 1)) := by
  have hmnorm : 2 * (m + 1) - 1 = 2 * m + 1 := by ring
  rw [hmnorm] at h
  have hm : m = 0 ∨ 1 ≤ m ∨ m ≤ -1 := by omega
  rcases hm with rfl | hm | hm
  · norm_num at h
    omega
  · have hn : n = 0 ∨ 1 ≤ n ∨ n ≤ -1 := by omega
    rcases hn with rfl | hn | hn
    · simp only [abs_of_nonneg (by omega : 0 ≤ m), abs_of_nonneg (by omega : 0 ≤ 2 * m - 1),
        abs_of_nonneg (by omega : 0 ≤ 2 * m + 1)] at h ⊢
      norm_num at h ⊢
      omega
    · simp only [abs_of_nonneg (by omega : 0 ≤ m), abs_of_nonneg (by omega : 0 ≤ n),
        abs_of_nonneg (by omega : 0 ≤ n - 1), abs_of_nonneg (by omega : 0 ≤ 2 * m - 1),
        abs_of_nonneg (by omega : 0 ≤ 2 * m + 1), abs_of_nonneg (by omega : 0 ≤ 2 * n - 1)] at h ⊢
      omega
    · simp only [abs_of_nonneg (by omega : 0 ≤ m), abs_of_nonpos (by omega : n ≤ 0),
        abs_of_nonpos (by omega : n - 1 ≤ 0), abs_of_nonneg (by omega : 0 ≤ 2 * m - 1),
        abs_of_nonneg (by omega : 0 ≤ 2 * m + 1), abs_of_nonpos (by omega : 2 * n - 1 ≤ 0)] at h ⊢
      omega
  · have hn : n = 0 ∨ 1 ≤ n ∨ n ≤ -1 := by omega
    rcases hn with rfl | hn | hn
    · simp only [abs_of_nonpos (by omega : m ≤ 0), abs_of_nonpos (by omega : 2 * m + 1 ≤ 0),
        abs_of_nonpos (by omega : 2 * m - 1 ≤ 0)] at h ⊢
      norm_num at h ⊢
      omega
    · simp only [abs_of_nonpos (by omega : m ≤ 0), abs_of_nonneg (by omega : 0 ≤ n),
        abs_of_nonneg (by omega : 0 ≤ n - 1), abs_of_nonpos (by omega : 2 * m + 1 ≤ 0),
        abs_of_nonpos (by omega : 2 * m - 1 ≤ 0), abs_of_nonneg (by omega : 0 ≤ 2 * n - 1)] at h ⊢
      omega
    · simp only [abs_of_nonpos (by omega : m ≤ 0), abs_of_nonpos (by omega : n ≤ 0),
        abs_of_nonpos (by omega : n - 1 ≤ 0), abs_of_nonpos (by omega : 2 * m + 1 ≤ 0),
        abs_of_nonpos (by omega : 2 * m - 1 ≤ 0), abs_of_nonpos (by omega : 2 * n - 1 ≤ 0)] at h ⊢
      omega

/-- The analogous coordinate lemma for an upward primal step. -/
lemma levels_up_of_interior_cross (m n : ℤ) (k : ℕ)
    (h : ((|2 * m - 1| + |2 * n - 1| < 2 * (k : ℤ) + 1) ∧
        2 * (k : ℤ) + 1 ≤ |2 * m - 1| + |2 * (n + 1) - 1|) ∨
      ((|2 * m - 1| + |2 * (n + 1) - 1| < 2 * (k : ℤ) + 1) ∧
        2 * (k : ℤ) + 1 ≤ |2 * m - 1| + |2 * n - 1|)) :
    ((|m - 1| + |n| = (k : ℤ) ∧ |m| + |n| = (k : ℤ) + 1) ∨
      (|m| + |n| = (k : ℤ) ∧ |m - 1| + |n| = (k : ℤ) + 1)) := by
  have hn : 2 * (n + 1) - 1 = 2 * n + 1 := by ring
  rw [hn] at h
  have h' : ((|2 * n - 1| + |2 * m - 1| < 2 * (k : ℤ) + 1) ∧
        2 * (k : ℤ) + 1 ≤ |2 * (n + 1) - 1| + |2 * m - 1|) ∨
      ((|2 * (n + 1) - 1| + |2 * m - 1| < 2 * (k : ℤ) + 1) ∧
        2 * (k : ℤ) + 1 ≤ |2 * n - 1| + |2 * m - 1|) := by
    rw [hn]
    rcases h with h | h
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  rcases levels_right_of_interior_cross n m k h' with h | h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- Natural-level restatement of `levels_right_of_interior_cross`. -/
lemma lvl_right_of_interior_cross (m n : ℤ) (k : ℕ)
    (h : (((m, n) : GridV) ∈ primalInterior k ∧ ((m + 1, n) : GridV) ∉ primalInterior k) ∨
      (((m + 1, n) : GridV) ∈ primalInterior k ∧ ((m, n) : GridV) ∉ primalInterior k)) :
    (lvl (m, n - 1) = k ∧ lvl (m, n) = k + 1) ∨
      (lvl (m, n) = k ∧ lvl (m, n - 1) = k + 1) := by
  have h' : ((|2 * m - 1| + |2 * n - 1| < 2 * (k : ℤ) + 1) ∧
        2 * (k : ℤ) + 1 ≤ |2 * (m + 1) - 1| + |2 * n - 1|) ∨
      ((|2 * (m + 1) - 1| + |2 * n - 1| < 2 * (k : ℤ) + 1) ∧
        2 * (k : ℤ) + 1 ≤ |2 * m - 1| + |2 * n - 1|) := by
    simpa only [primalInterior, Set.mem_ofPred_eq, twiceShiftedL1, not_lt] using h
  have hz := levels_right_of_interior_cross m n k h'
  have hz' : ((lvlZ (m, n - 1) = (k : ℤ) ∧ lvlZ (m, n) = (k : ℤ) + 1) ∨
      (lvlZ (m, n) = (k : ℤ) ∧ lvlZ (m, n - 1) = (k : ℤ) + 1)) := by
    simpa only [lvlZ_eq_abs] using hz
  change (((lvl (m, n - 1) : ℤ) = (k : ℤ) ∧ (lvl (m, n) : ℤ) = (k : ℤ) + 1) ∨
    ((lvl (m, n) : ℤ) = (k : ℤ) ∧ (lvl (m, n - 1) : ℤ) = (k : ℤ) + 1)) at hz'
  rcases hz' with hz | hz
  · left
    constructor
    · exact_mod_cast hz.1
    · have hzk : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hzk] at hz
      exact_mod_cast hz.2
  · right
    constructor
    · exact_mod_cast hz.1
    · have hzk : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hzk] at hz
      exact_mod_cast hz.2

/-- Natural-level restatement of `levels_up_of_interior_cross`. -/
lemma lvl_up_of_interior_cross (m n : ℤ) (k : ℕ)
    (h : (((m, n) : GridV) ∈ primalInterior k ∧ ((m, n + 1) : GridV) ∉ primalInterior k) ∨
      (((m, n + 1) : GridV) ∈ primalInterior k ∧ ((m, n) : GridV) ∉ primalInterior k)) :
    (lvl (m - 1, n) = k ∧ lvl (m, n) = k + 1) ∨
      (lvl (m, n) = k ∧ lvl (m - 1, n) = k + 1) := by
  have h' : ((|2 * m - 1| + |2 * n - 1| < 2 * (k : ℤ) + 1) ∧
        2 * (k : ℤ) + 1 ≤ |2 * m - 1| + |2 * (n + 1) - 1|) ∨
      ((|2 * m - 1| + |2 * (n + 1) - 1| < 2 * (k : ℤ) + 1) ∧
        2 * (k : ℤ) + 1 ≤ |2 * m - 1| + |2 * n - 1|) := by
    simpa only [primalInterior, Set.mem_ofPred_eq, twiceShiftedL1, not_lt] using h
  have hz := levels_up_of_interior_cross m n k h'
  have hz' : ((lvlZ (m - 1, n) = (k : ℤ) ∧ lvlZ (m, n) = (k : ℤ) + 1) ∨
      (lvlZ (m, n) = (k : ℤ) ∧ lvlZ (m - 1, n) = (k : ℤ) + 1)) := by
    simpa only [lvlZ_eq_abs] using hz
  change (((lvl (m - 1, n) : ℤ) = (k : ℤ) ∧ (lvl (m, n) : ℤ) = (k : ℤ) + 1) ∨
    ((lvl (m, n) : ℤ) = (k : ℤ) ∧ (lvl (m - 1, n) : ℤ) = (k : ℤ) + 1)) at hz'
  rcases hz' with hz | hz
  · left
    constructor
    · exact_mod_cast hz.1
    · have hzk : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hzk] at hz
      exact_mod_cast hz.2
  · right
    constructor
    · exact_mod_cast hz.1
    · have hzk : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hzk] at hz
      exact_mod_cast hz.2

/-- The crossed dual edge of a rightward primal step leaving the shifted
interior is in the dual diamond cut. -/
lemma crossEdge_right_mem_diamondCut (m n : ℤ) (k : ℕ)
    (h : (((m, n) : GridV) ∈ primalInterior k ∧ ((m + 1, n) : GridV) ∉ primalInterior k) ∨
      (((m + 1, n) : GridV) ∈ primalInterior k ∧ ((m, n) : GridV) ∉ primalInterior k)) :
    crossEdge (⟨s((m, n), (m + 1, n)), gridAdj_fst_add m n⟩ : gridGraph.edgeSet) ∈
      diamondCut k := by
  refine ⟨(m, n - 1), (m, n),
    (show gridAdj (m, n - 1) (m, n) from Or.inl ⟨rfl, Or.inr (by omega)⟩), ?_,
    lvl_right_of_interior_cross m n k h⟩
  rw [crossEdge_apply_mk]
  apply Subtype.ext
  change crossPair (m, n) (m + 1, n) = s((m, n - 1), (m, n))
  unfold crossPair
  rw [dualLo_horiz (p := (m, n)) (q := (m + 1, n)) rfl (Or.inr (by omega)),
    dualHi_horiz (p := (m, n)) (q := (m + 1, n)) rfl (Or.inr (by omega))]
  norm_num [min_eq_left (show m ≤ m + 1 by omega)]

/-- The crossed dual edge of an upward primal step leaving the shifted
interior is in the dual diamond cut. -/
lemma crossEdge_up_mem_diamondCut (m n : ℤ) (k : ℕ)
    (h : (((m, n) : GridV) ∈ primalInterior k ∧ ((m, n + 1) : GridV) ∉ primalInterior k) ∨
      (((m, n + 1) : GridV) ∈ primalInterior k ∧ ((m, n) : GridV) ∉ primalInterior k)) :
    crossEdge (⟨s((m, n), (m, n + 1)), gridAdj_snd_add m n⟩ : gridGraph.edgeSet) ∈
      diamondCut k := by
  refine ⟨(m - 1, n), (m, n),
    (show gridAdj (m - 1, n) (m, n) from Or.inr ⟨rfl, Or.inr (by omega)⟩), ?_,
    lvl_up_of_interior_cross m n k h⟩
  rw [crossEdge_apply_mk]
  apply Subtype.ext
  change crossPair (m, n) (m, n + 1) = s((m - 1, n), (m, n))
  unfold crossPair
  rw [dualLo_vert (p := (m, n)) (q := (m, n + 1)) rfl (Or.inr (by omega)),
    dualHi_vert (p := (m, n)) (q := (m, n + 1)) rfl (Or.inr (by omega))]
  norm_num [min_eq_left (show n ≤ n + 1 by omega)]

/-- Exact discrete crossing control. Any primal lattice step with one endpoint
in the shifted interior and the other outside crosses a dual edge of the
`k`-th diamond cut. -/
lemma crossEdge_mem_diamondCut_of_interior_cross {p q : GridV} {k : ℕ}
    (h : gridAdj p q)
    (hcross : (p ∈ primalInterior k ∧ q ∉ primalInterior k) ∨
      (q ∈ primalInterior k ∧ p ∉ primalInterior k)) :
    crossEdge (⟨s(p, q), h⟩ : gridGraph.edgeSet) ∈ diamondCut k := by
  rcases p with ⟨m, n⟩
  rcases q with ⟨m', n'⟩
  rcases h with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
  · have hm : m' = m := hx.symm
    subst m'
    have hn : n = n' + 1 := hy
    subst n
    have hc : (((m, n') : GridV) ∈ primalInterior k ∧
          ((m, n' + 1) : GridV) ∉ primalInterior k) ∨
        (((m, n' + 1) : GridV) ∈ primalInterior k ∧
          ((m, n') : GridV) ∉ primalInterior k) := by
      rcases hcross with hc | hc
      · exact Or.inr ⟨hc.1, hc.2⟩
      · exact Or.inl ⟨hc.1, hc.2⟩
    have he : (⟨s((m, n' + 1), (m, n')),
          show gridAdj (m, n' + 1) (m, n') from Or.inl ⟨rfl, Or.inl (by omega)⟩⟩ :
          gridGraph.edgeSet) =
        ⟨s((m, n'), (m, n' + 1)), gridAdj_snd_add m n'⟩ := by
      apply Subtype.ext
      exact Sym2.eq_swap
    rw [he]
    exact crossEdge_up_mem_diamondCut m n' k hc
  · have hm : m' = m := hx.symm
    subst m'
    have hn : n' = n + 1 := hy
    subst n'
    exact crossEdge_up_mem_diamondCut m n k hcross
  · have hn : n' = n := hy.symm
    subst n'
    have hm : m = m' + 1 := hx
    subst m
    have hc : (((m', n) : GridV) ∈ primalInterior k ∧
          ((m' + 1, n) : GridV) ∉ primalInterior k) ∨
        (((m' + 1, n) : GridV) ∈ primalInterior k ∧
          ((m', n) : GridV) ∉ primalInterior k) := by
      rcases hcross with hc | hc
      · exact Or.inr ⟨hc.1, hc.2⟩
      · exact Or.inl ⟨hc.1, hc.2⟩
    have he : (⟨s((m' + 1, n), (m', n)),
          show gridAdj (m' + 1, n) (m', n) from Or.inr ⟨rfl, Or.inl (by omega)⟩⟩ :
          gridGraph.edgeSet) =
        ⟨s((m', n), (m' + 1, n)), gridAdj_fst_add m' n⟩ := by
      apply Subtype.ext
      exact Sym2.eq_swap
    rw [he]
    exact crossEdge_right_mem_diamondCut m' n k hc
  · have hn : n' = n := hy.symm
    subst n'
    have hm : m' = m + 1 := hx
    subst m'
    exact crossEdge_right_mem_diamondCut m n k hcross

/-- The centre of the face-dual lattice in primal plane coordinates. -/
noncomputable def dualShift : ℝ × ℝ := (1 / 2, 1 / 2)

/-- The discrete shifted norm is twice the actual plane `ℓ¹` distance. -/
lemma cast_twiceShiftedL1 (p : GridV) :
    (twiceShiftedL1 p : ℝ) = 2 * l1 (gridVertex p - dualShift) := by
  simp only [twiceShiftedL1, Int.cast_add, Int.cast_abs, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat, Int.cast_one, gridVertex, dualShift, l1]
  rw [show (2 * (p.1 : ℝ) - 1) = 2 * ((p.1 : ℝ) - 1 / 2) by ring,
    show (2 * (p.2 : ℝ) - 1) = 2 * ((p.2 : ℝ) - 1 / 2) by ring,
    abs_mul, abs_mul]
  norm_num
  ring

/-- `primalInterior` is the literal open diamond in the primal plane, after
translating its centre to the dual origin. -/
lemma mem_primalInterior_iff (p : GridV) (k : ℕ) :
    p ∈ primalInterior k ↔
      l1 (gridVertex p - dualShift) < (k : ℝ) + 1 / 2 := by
  change twiceShiftedL1 p < 2 * (k : ℤ) + 1 ↔ _
  constructor
  · intro h
    have h' : (twiceShiftedL1 p : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [cast_twiceShiftedL1] at h'
    push_cast at h'
    linarith
  · intro h
    have h' : (twiceShiftedL1 p : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by
      rw [cast_twiceShiftedL1]
      push_cast
      linarith
    exact_mod_cast h'

/-- The shifted primal diamond has finitely many lattice vertices. -/
lemma finite_primalInterior (k : ℕ) : (primalInterior k).Finite := by
  let I : Set ℤ := Set.Icc (-(k : ℤ) - 1) ((k : ℤ) + 1)
  have hI : I.Finite := Set.finite_Icc _ _
  apply (hI.prod hI).subset
  intro p hp
  have h1 := le_abs_self (2 * p.1 - 1)
  have h1' := neg_abs_le (2 * p.1 - 1)
  have h2 := le_abs_self (2 * p.2 - 1)
  have h2' := neg_abs_le (2 * p.2 - 1)
  have ha1 := abs_nonneg (2 * p.1 - 1)
  have ha2 := abs_nonneg (2 * p.2 - 1)
  change twiceShiftedL1 p < 2 * (k : ℤ) + 1 at hp
  unfold twiceShiftedL1 at hp
  change (-(k : ℤ) - 1 ≤ p.1 ∧ p.1 ≤ (k : ℤ) + 1) ∧
    (-(k : ℤ) - 1 ≤ p.2 ∧ p.2 ≤ (k : ℤ) + 1)
  constructor <;> constructor <;> omega

/-- Open dual diamond cuts are open-connected in the actual dual graph. -/
lemma dualDiamondCut_openLabelConnected (k : ℕ) {ω : gridGraph.edgeSet → Bool}
    (hopen : ∀ f ∈ diamondCut k, dualConfig gridCrossEquiv ω f = true) :
    OpenLabelConnected gridDual (dualConfig gridCrossEquiv ω) (diamondCut k) :=
  diamondCut_openLabelConnected k hopen

/-- The same shell instantiates the repository's geometric separator-circuit
interface in the self-dual grid coordinates. -/
lemma separatorOpenCircuit_dualDiamond (k : ℕ) {ω : gridGraph.edgeSet → Bool}
    (hopen : ∀ f ∈ diamondCut k, dualConfig gridCrossEquiv ω f = true) :
    SeparatorOpenCircuit gridRealization (dualConfig gridCrossEquiv ω)
      (diamondCut k) (diamondSep k) :=
  separatorOpenCircuit_diamond_of_open hopen

/-- Every primal open connection starting in the shifted interior remains
there when all crossed dual cut edges are open. -/
lemma mem_primalInterior_of_openConnected (k : ℕ) {ω : gridGraph.edgeSet → Bool}
    (hopen : ∀ f ∈ diamondCut k, dualConfig gridCrossEquiv ω f = true)
    {x y : GridV} (hx : x ∈ primalInterior k)
    (hxy : OpenConnected gridGraph ω Set.univ x y) : y ∈ primalInterior k := by
  obtain ⟨p, hp⟩ := hxy
  induction p with
  | nil => exact hx
  | @cons a b c hab p ih =>
      have hparts := isOpenIn_cons.mp hp
      have hb : b ∈ primalInterior k := by
        by_contra hb
        let e : gridGraph.edgeSet := ⟨s(a, b), hab⟩
        have hcross : crossEdge e ∈ diamondCut k :=
          crossEdge_mem_diamondCut_of_interior_cross hab (Or.inl ⟨‹a ∈ primalInterior k›, hb⟩)
        have hd := hopen (crossEdge e) hcross
        change (!(ω (gridCrossEquiv.symm (crossEdge e)))) = true at hd
        have he : gridCrossEquiv.symm (crossEdge e) = e := by
          exact gridCrossEquiv.symm_apply_apply e
        rw [he] at hd
        have hfalse : ω e = false := by
          apply Bool.eq_false_iff.mpr
          intro htrue
          simp [htrue] at hd
        have htrue : ω e = true := hparts.1.2
        rw [hfalse] at htrue
        contradiction
      exact ih hb hparts.2

/-- **Finite-component separation.** An open dual diamond cut traps every
primal open component rooted in its explicit finite shifted interior. -/
theorem openComponent_finite_of_open_dualDiamondCut (k : ℕ)
    {ω : gridGraph.edgeSet → Bool}
    (hopen : ∀ f ∈ diamondCut k, dualConfig gridCrossEquiv ω f = true)
    {x : GridV} (hx : x ∈ primalInterior k) :
    {y : GridV | OpenConnected gridGraph ω Set.univ x y}.Finite := by
  refine (finite_primalInterior k).subset ?_
  intro y hy
  exact mem_primalInterior_of_openConnected k hopen hx hy

/-- Hence no interior vertex belongs to an infinite primal open cluster. -/
theorem not_exteriorInfiniteCluster_of_open_dualDiamondCut (k : ℕ)
    {ω : gridGraph.edgeSet → Bool}
    (hopen : ∀ f ∈ diamondCut k, dualConfig gridCrossEquiv ω f = true)
    {x : GridV} (hx : x ∈ primalInterior k) :
    ¬ ExteriorInfiniteCluster gridGraph ω Set.univ x := by
  intro hxinf
  exact hxinf (openComponent_finite_of_open_dualDiamondCut k hopen hx)

/-- The shifted interiors are cofinal in the lattice: every prescribed vertex
has a sufficiently large dual diamond containing it. -/
lemma exists_mem_primalInterior (p : GridV) :
    ∃ k : ℕ, p ∈ primalInterior k := by
  have hp : 0 ≤ twiceShiftedL1 p := by
    unfold twiceShiftedL1
    positivity
  refine ⟨(twiceShiftedL1 p).natAbs, ?_⟩
  change twiceShiftedL1 p < 2 * (((twiceShiftedL1 p).natAbs : ℕ) : ℤ) + 1
  rw [Int.natAbs_of_nonneg hp]
  omega

/-- **Cofinal dual-cut nonpercolation.** If every primal vertex is enclosed by
an open dual diamond cut, every primal open component is finite. No dual
quasi-transitivity, measure, or FK parameter hypothesis is involved. -/
theorem noInfiniteOpenCluster_of_cofinal_open_dualDiamondCuts
    {ω : gridGraph.edgeSet → Bool}
    (h : ∀ x : GridV, ∃ k : ℕ, x ∈ primalInterior k ∧
      ∀ f ∈ diamondCut k, dualConfig gridCrossEquiv ω f = true) :
    FK.Planar.NoInfiniteOpenCluster gridGraph ω := by
  intro x
  obtain ⟨k, hx, hopen⟩ := h x
  exact openComponent_finite_of_open_dualDiamondCut k hopen hx

end FK.PlaneTopology.GridDualCircuitSeparation

/-! ## Numbered axiom audit -/

-- [01]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.twiceShiftedL1
-- [02]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.primalInterior
-- [03]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.lvlZ
-- [04]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.lvlZ_eq_abs
-- [05]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.levels_right_of_interior_cross
-- [06]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.levels_up_of_interior_cross
-- [07]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.lvl_right_of_interior_cross
-- [08]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.lvl_up_of_interior_cross
-- [09]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.crossEdge_right_mem_diamondCut
-- [10]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.crossEdge_up_mem_diamondCut
-- [11]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.crossEdge_mem_diamondCut_of_interior_cross
-- [12]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.dualShift
-- [13]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.cast_twiceShiftedL1
-- [14]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.mem_primalInterior_iff
-- [15]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.finite_primalInterior
-- [16]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.dualDiamondCut_openLabelConnected
-- [17]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.separatorOpenCircuit_dualDiamond
-- [18]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.mem_primalInterior_of_openConnected
-- [19]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.openComponent_finite_of_open_dualDiamondCut
-- [20]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.not_exteriorInfiniteCluster_of_open_dualDiamondCut
-- [21]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.noInfiniteOpenCluster_of_cofinal_open_dualDiamondCuts
-- [22]
#print axioms FK.PlaneTopology.GridDualCircuitSeparation.exists_mem_primalInterior
