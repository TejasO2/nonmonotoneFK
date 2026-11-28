import BBR.Basic
import BBR.Setting

/-!
# Theorem 3.2, Step 0

If `a, g ∈ S_r` are not separated and `|a_j - g_j| ≥ 2`, then the integers strictly between `a_j`
and `g_j` form a nonempty interval avoiding `[-(r-5), r-5]`; hence `a_j, g_j` have a common sign
and `|a_j|, |g_j| ≥ r - 5` (this needs `r ≥ 6`, so that `[-(r-5), r-5]` contains `-1, 0, 1`).
-/

namespace BBR

variable {d : ℕ}

/-- **Step 0 of Theorem 3.2.** If `a, g` are not separated in `S_r` (`r ≥ 6`) and
`|a_j - g_j| ≥ 2`, then `a_j` and `g_j` have the same sign and `|a_j|, |g_j| ≥ r - 5`. -/
theorem step0_same_sign (r : ℤ) (hr : 6 ≤ r) (a g : Site d) (hns : ¬ Separated 0 r a g)
    (j : Fin d) (hj : 2 ≤ |a j - g j|) :
    ((0 < a j ∧ 0 < g j) ∨ (a j < 0 ∧ g j < 0)) ∧ r - 5 ≤ |a j| ∧ r - 5 ≤ |g j| := by
  -- every integer strictly between `a_j` and `g_j` lies outside `[-(r-5), r-5]`
  have key : ∀ s : ℤ, ((a j < s ∧ s < g j) ∨ (g j < s ∧ s < a j)) → r - 5 < |s| := by
    intro s hs
    by_contra hlt
    exact hns ⟨j, s, not_lt.mp hlt, by simpa only [Pi.zero_apply, sub_zero] using hs⟩
  have h0 := key 0
  have h1 := key (a j + 1)
  have h2 := key (a j - 1)
  have h3 := key (g j + 1)
  have h4 := key (g j - 1)
  simp only [abs_eq_max_neg] at h0 h1 h2 h3 h4 hj ⊢
  omega

/-- **Step 0 of Theorem 3.2**, last sentence: for `r ≥ 20`, a site of `S_r` has at most one
coordinate of absolute value at least `r - 7`. -/
theorem step0_one_big (r : ℤ) (hr : 20 ≤ r) (x : Site d) (hx : norm1 x = r) (i j : Fin d)
    (hi : r - 7 ≤ |x i|) (hj : r - 7 ≤ |x j|) : i = j := by
  by_contra hij
  have h2 := Finset.add_le_sum (f := fun m => |x m|) (s := Finset.univ)
    (fun m _ => abs_nonneg (x m)) (Finset.mem_univ i) (Finset.mem_univ j) hij
  unfold norm1 at hx
  linarith

end BBR
