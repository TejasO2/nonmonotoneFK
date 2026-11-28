import BBR.EscapeII
import BBR.EscapeIA
import BBR.EscapeIB2

/-!
# Theorem 3.2 (escape)

Assembly of the five cases. If `a, g` are separated in `S_r`, take `k = 0`. Otherwise, Type II
(every coordinate of `a` and `g` has absolute value at most `r - 7`) splits into Case II-A (a good
coordinate exists) and Case II-B (none does); Type I (some coordinate `p` has
`max(|a_p|, |g_p|) ≥ r - 6`) splits into Case I-A (a good small coordinate exists), Case I-B1 (some
small `j` has `a_j = g_j` and `|a_j| ≥ 2`) and Case I-B2 (all other cases).
-/

namespace BBR

variable {d : ℕ}

/-- **Theorem 3.2 (escape).** Let `d ≥ 2` and `r ≥ max(2d+1, 20)`. Let `a ≠ g` be sites of `S_r`
that do not form a corner pair. Then the conclusion `EscapeConcl r a g` holds. -/
theorem escape (hd : 2 ≤ d) (r : ℤ) (hr : 2 * (d : ℤ) + 1 ≤ r) (hr20 : 20 ≤ r) (a g : Site d)
    (ha : norm1 a = r) (hg : norm1 g = r) (hag : a ≠ g) (hnc : ¬ IsCornerPair 0 r a g) :
    EscapeConcl r a g := by
  by_cases hs : Separated 0 r a g
  · -- `a` and `g` are separated: `k = 0` with the one-site walks `(a)` and `(g)`
    refine ⟨0, [a], [g], a, g, le_rfl, by norm_num, ⟨by simp, List.isChain_singleton a⟩,
      ⟨by simp, List.isChain_singleton g⟩, rfl, rfl, rfl, rfl, by rw [ha, sub_zero],
      by rw [hg, sub_zero], ?_, ?_, ?_, ?_, ?_, by rwa [sub_zero]⟩
    · simp only [List.mem_singleton]
      rintro x rfl hx
      exact absurd rfl hx
    · simp only [List.mem_singleton]
      rintro x rfl hx
      exact absurd rfl hx
    · simp only [List.mem_singleton]
      rintro x rfl _
      rfl
    · simp only [List.mem_singleton]
      rintro x rfl _
      rfl
    · simp only [List.mem_singleton]
      rintro x rfl y rfl
      refine ⟨hag, fun hadj => ?_⟩
      have := adj_layer hadj 0
      rw [dist1_zero_right, dist1_zero_right] at this
      omega
  · have h : EscapeSetup d r a g := ⟨hd, hr, hr20, ha, hg, hag, hs⟩
    by_cases hII : ∀ j, |a j| ≤ r - 7 ∧ |g j| ≤ r - 7
    · -- Type II
      by_cases hgood : ∃ j, a j ≠ g j ∧ a j ≠ 0 ∧ g j ≠ 0
      · exact escape_II_A h hII hgood
      · refine escape_II_B h hII fun j hj => ?_
        by_contra hcon
        exact hgood ⟨j, hj, not_or.mp hcon⟩
    · -- Type I
      obtain ⟨p, hp⟩ := not_forall.mp hII
      have hp' : r - 6 ≤ max |a p| |g p| := by
        by_contra hlt
        exact hp ⟨by omega, by omega⟩
      by_cases hgood : ∃ j, j ≠ p ∧ a j ≠ g j ∧ a j ≠ 0 ∧ g j ≠ 0
      · exact escape_I_A h p hp' hgood
      · have hnogood : ∀ j, j ≠ p → a j ≠ g j → a j = 0 ∨ g j = 0 := by
          intro j hjp hj
          by_contra hcon
          exact hgood ⟨j, hjp, hj, not_or.mp hcon⟩
        by_cases hB1 : ∃ j, j ≠ p ∧ a j = g j ∧ 2 ≤ |a j|
        · exact escape_I_B1 h p hp' hnogood hB1
        · refine escape_I_B2 h p hp' hnogood (fun j hjp hj => ?_) hnc
          by_contra hcon
          exact hB1 ⟨j, hjp, hj, by omega⟩

end BBR
