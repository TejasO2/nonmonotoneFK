import BBR.EscapeStep0

/-!
# Theorem 3.2, Type I: Cases I-A and I-B1

Type I: some coordinate `p` has `max(|a_p|, |g_p|) ≥ r - 6`; the coordinates `j ≠ p`
are called small.
-/

namespace BBR

variable {d : ℕ}

/-! ### Auxiliary facts about norms, distances and unit steps -/

/-- Two distinct coordinates of a site contribute at most its norm. -/
private theorem abs_add_abs_le_norm1_of_ne (x : Site d) {j p : Fin d} (hjp : j ≠ p) :
    |x j| + |x p| ≤ norm1 x := by
  have h := norm1_nonneg (Function.update (Function.update x j 0) p 0)
  rw [norm1_update, norm1_update, Function.update_of_ne hjp.symm] at h
  simp only [abs_zero, add_zero] at h
  linarith

/-- A lower bound for `|x - y|` from two coordinates `j ≠ p` and the mass of the remaining
coordinates. -/
private theorem dist1_ge_two_coords (x y : Site d) {j p : Fin d} (hjp : j ≠ p) :
    |x j - y j| + |x p - y p| + (norm1 x - |x j| - |x p|) - (norm1 y - |y j| - |y p|) ≤
      dist1 x y := by
  have h := abs_norm1_sub_le_dist1 (Function.update (Function.update x j (y j)) p (y p)) y
  rw [norm1_update, norm1_update, dist1_update_left, dist1_update_left,
    Function.update_of_ne hjp.symm] at h
  have h' := le_abs_self (norm1 x - |x j| + |y j| - |x p| + |y p| - norm1 y)
  simp only [sub_self, abs_zero, add_zero] at h
  linarith

/-- Distinct sites of the same layer are at distance at least `2`. -/
private theorem two_le_dist1_of_norm1_eq {x y : Site d} (hxy : x ≠ y) (h : norm1 x = norm1 y) :
    2 ≤ dist1 x y := by
  have h0 := dist1_nonneg x y
  have h1 : dist1 x y ≠ 0 := fun h' => hxy ((dist1_eq_zero_iff x y).1 h')
  have h2 : dist1 x y ≠ 1 := by
    intro h'
    have h3 := adj_layer (x := x) (y := y) h' 0
    rw [dist1_zero_right, dist1_zero_right] at h3
    omega
  omega

/-- Sites at distance at least `2` are distinct and not adjacent. -/
private theorem ne_and_not_adj_of_two_le_dist1 {x y : Site d} (h : 2 ≤ dist1 x y) :
    x ≠ y ∧ ¬ Adj x y := by
  refine ⟨?_, fun h' => ?_⟩
  · rintro rfl
    rw [dist1_self] at h
    omega
  · unfold Adj at h'
    omega

/-- Changing one coordinate by one gives an adjacent site. -/
private theorem adj_update_of_abs_eq_one (x : Site d) (j : Fin d) {t : ℤ} (ht : |t - x j| = 1) :
    Adj x (Function.update x j t) := by
  unfold Adj
  rw [dist1_comm, dist1_update_left, dist1_self, sub_self, abs_zero, ht]
  omega

/-- Two sites that differ from `x` only in coordinate `j`, by values differing by one, are
adjacent. -/
private theorem adj_update_update_of_abs_eq_one (x : Site d) (j : Fin d) {s t : ℤ}
    (h : |t - s| = 1) : Adj (Function.update x j s) (Function.update x j t) := by
  have h' := adj_update_of_abs_eq_one (Function.update x j s) j (t := t)
    (by rw [Function.update_self]; exact h)
  rwa [Function.update_idem] at h'

/-! ### Packaging the conclusion -/

/-- Separation is symmetric in the two sites. -/
private theorem separated_symm {c x y : Site d} {ρ : ℤ} (h : Separated c ρ x y) :
    Separated c ρ y x := by
  obtain ⟨i, s, hs, h'⟩ := h
  exact ⟨i, s, hs, h'.symm⟩

/-- The conclusion of Theorem 3.2 is symmetric in the two ports. -/
private theorem escapeConcl_symm {r : ℤ} {a g : Site d} (h : EscapeConcl r a g) :
    EscapeConcl r g a := by
  obtain ⟨k, γa, γg, a', g', hk0, hk3, hwa, hwg, hha, hla, hhg, hlg, ha', hg', hla', hlg',
    hua, hug, hE2, hE3⟩ := h
  refine ⟨k, γg, γa, g', a', hk0, hk3, hwg, hwa, hhg, hlg, hha, hla, hg', ha', hlg', hla', hug,
    hua, fun x hx y hy => ?_, separated_symm hE3⟩
  obtain ⟨h1, h2⟩ := hE2 y hy x hx
  exact ⟨Ne.symm h1, fun h' => h2 (adj_comm.1 h')⟩

/-- The conclusion of Theorem 3.2 with `k = 1` and the walks `(a, a')`, `(g, g')`. -/
private theorem escapeConcl_of_one_step {r : ℤ} {a a' g g' : Site d}
    (ha : norm1 a = r) (hg : norm1 g = r) (ha' : norm1 a' = r - 1) (hg' : norm1 g' = r - 1)
    (haa : Adj a a') (hgg : Adj g g') (h1 : 2 ≤ dist1 a g) (h2 : 2 ≤ dist1 a g')
    (h3 : 2 ≤ dist1 a' g) (h4 : 2 ≤ dist1 a' g') (hsep : Separated 0 (r - 1) a' g') :
    EscapeConcl r a g := by
  refine ⟨1, [a, a'], [g, g'], a', g', by omega, by omega,
    ⟨List.cons_ne_nil _ _, List.isChain_pair.2 haa⟩,
    ⟨List.cons_ne_nil _ _, List.isChain_pair.2 hgg⟩,
    rfl, rfl, rfl, rfl, ha', hg', ?_, ?_, ?_, ?_, ?_, hsep⟩
  · intro x hx hxa
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact absurd rfl hxa
    · omega
  · intro x hx hxg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact absurd rfl hxg
    · omega
  · intro x hx hx1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · omega
    · rfl
  · intro x hx hx1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · omega
    · rfl
  · intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      exact ne_and_not_adj_of_two_le_dist1 ‹_›

/-- The conclusion of Theorem 3.2 with `k = 2` and the walks `(a, a₁, a₂)`, `(g, g₁, g₂)`. -/
private theorem escapeConcl_of_two_steps {r : ℤ} {a a₁ a₂ g g₁ g₂ : Site d}
    (ha : norm1 a = r) (ha₁ : norm1 a₁ = r - 1) (ha₂ : norm1 a₂ = r - 2)
    (hg : norm1 g = r) (hg₁ : norm1 g₁ = r - 1) (hg₂ : norm1 g₂ = r - 2)
    (haa₁ : Adj a a₁) (ha₁a₂ : Adj a₁ a₂) (hgg₁ : Adj g g₁) (hg₁g₂ : Adj g₁ g₂)
    (hdist : ∀ x ∈ [a, a₁, a₂], ∀ y ∈ [g, g₁, g₂], 2 ≤ dist1 x y)
    (hsep : Separated 0 (r - 2) a₂ g₂) : EscapeConcl r a g := by
  refine ⟨2, [a, a₁, a₂], [g, g₁, g₂], a₂, g₂, by omega, by omega,
    ⟨List.cons_ne_nil _ _, List.isChain_cons_cons.2 ⟨haa₁, List.isChain_pair.2 ha₁a₂⟩⟩,
    ⟨List.cons_ne_nil _ _, List.isChain_cons_cons.2 ⟨hgg₁, List.isChain_pair.2 hg₁g₂⟩⟩,
    rfl, rfl, rfl, rfl, ha₂, hg₂, ?_, ?_, ?_, ?_,
    fun x hx y hy => ne_and_not_adj_of_two_le_dist1 (hdist x hx y hy), hsep⟩
  · intro x hx hxa
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact absurd rfl hxa
    · omega
    · omega
  · intro x hx hxg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact absurd rfl hxg
    · omega
    · omega
  · intro x hx hx2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · omega
    · omega
    · rfl
  · intro x hx hx2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · omega
    · omega
    · rfl

/-! ### Type I preliminaries -/

/-- Type I: `a_p` and `g_p` have a common sign `σ` and absolute value at least `r - 7`. -/
private theorem typeI_sign {r : ℤ} {a g : Site d} (h : EscapeSetup d r a g) {p : Fin d}
    (hp : r - 6 ≤ max |a p| |g p|) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ r - 7 ≤ σ * a p ∧ r - 7 ≤ σ * g p := by
  have hr := h.hr20
  have hcases : (r - 7 ≤ a p ∧ r - 7 ≤ g p) ∨ (a p ≤ -(r - 7) ∧ g p ≤ -(r - 7)) := by
    by_cases h2 : 2 ≤ |a p - g p|
    · obtain ⟨hs, h5a, h5g⟩ := step0_same_sign r (by linarith) a g h.hns p h2
      simp only [abs_eq_max_neg] at h5a h5g
      omega
    · simp only [abs_eq_max_neg] at h2 hp
      omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨1, Or.inl rfl, by linarith, by linarith⟩
  · exact ⟨-1, Or.inr rfl, by linarith, by linarith⟩

/-- Type I: every small coordinate `j ≠ p` has `|a_j - g_j| ≤ 1`. -/
private theorem typeI_small {r : ℤ} {a g : Site d} (h : EscapeSetup d r a g) {p : Fin d}
    (hp : r - 6 ≤ max |a p| |g p|) {j : Fin d} (hjp : j ≠ p) : |a j - g j| ≤ 1 := by
  obtain ⟨σ, hσ, hap, -⟩ := typeI_sign h hp
  have hr := h.hr20
  have h1 := abs_add_abs_le_norm1_of_ne a hjp
  rw [h.ha] at h1
  by_contra h2
  obtain ⟨-, h5a, -⟩ := step0_same_sign r (by linarith) a g h.hns j (by omega)
  rcases hσ with rfl | rfl <;> simp only [abs_eq_max_neg] at h1 h5a <;> omega

/-! ### Case I-A -/

/-- Case I-A for the port `X` with the smaller `|X_j|` in a good small coordinate `j` and the other
port `Y`: the walks are `(X, X - τ e_j)` and `(Y, Y - σ e_p)`, where `τ` is the sign of `X_j`
(so `Y_j = X_j + τ`) and `σ` is the common sign of `X_p` and `Y_p`. -/
private theorem escape_I_A_core {r : ℤ} {X Y : Site d} {j p : Fin d} (hjp : j ≠ p)
    (hr : 20 ≤ r) (hX : norm1 X = r) (hY : norm1 Y = r) (hXY : X ≠ Y) {σ τ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hXp : r - 7 ≤ σ * X p) (hYp : r - 7 ≤ σ * Y p)
    (hτ : τ = 1 ∨ τ = -1) (hXj : 1 ≤ τ * X j) (hYj : Y j = X j + τ) :
    EscapeConcl r X Y := by
  have hXjp := abs_add_abs_le_norm1_of_ne X hjp
  have hlow := dist1_ge_two_coords X Y hjp
  have hXY2 := two_le_dist1_of_norm1_eq hXY (hX.trans hY.symm)
  rw [hX] at hXjp
  rw [hX, hY, hYj] at hlow
  refine escapeConcl_of_one_step (a' := Function.update X j (X j - τ))
    (g' := Function.update Y p (Y p - σ)) hX hY ?_ ?_ ?_ ?_ hXY2 ?_ ?_ ?_ ?_
  · rw [norm1_update, hX]
    rcases hτ with rfl | rfl <;> simp only [abs_eq_max_neg] <;> omega
  · rw [norm1_update, hY]
    rcases hσ with rfl | rfl <;> simp only [abs_eq_max_neg] <;> omega
  · exact adj_update_of_abs_eq_one X j
      (by rcases hτ with rfl | rfl <;> simp only [abs_eq_max_neg] <;> omega)
  · exact adj_update_of_abs_eq_one Y p
      (by rcases hσ with rfl | rfl <;> simp only [abs_eq_max_neg] <;> omega)
  · -- `|X - down Y| ≥ 2`: the down step moves `Y_p` towards `X_p` only if `|X_p| < |Y_p|`,
    -- and then `|X - Y| ≥ 4`
    rw [dist1_comm, dist1_update_left, dist1_comm Y X]
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
      simp only [abs_eq_max_neg] at hlow ⊢ <;> omega
  · -- `|X' - Y| = |X - Y| + 1`
    rw [dist1_update_left, hYj]
    rcases hτ with rfl | rfl <;> simp only [abs_eq_max_neg] <;> omega
  · -- `X'` and `down Y` differ by two in coordinate `j`
    have h := abs_sub_apply_le_dist1 (Function.update X j (X j - τ))
      (Function.update Y p (Y p - σ)) j
    rw [Function.update_self, Function.update_of_ne hjp, hYj] at h
    rcases hτ with rfl | rfl <;> simp only [abs_eq_max_neg] at h <;> omega
  · -- (E3) in coordinate `j` with `s = X_j`
    refine ⟨j, X j, ?_, ?_⟩
    · rcases hσ with rfl | rfl <;> simp only [abs_eq_max_neg] at hXjp ⊢ <;> omega
    · simp only [Pi.zero_apply, sub_zero, Function.update_self, Function.update_of_ne hjp, hYj]
      rcases hτ with rfl | rfl <;> omega

/-! ### Case I-B1 -/

/-- Case I-B1 for the port `X` with `|X_p| ≥ |Y_p|` and a small coordinate `j` with
`X_j = Y_j` and `|X_j| ≥ 2`: the walks are `(X, X - τ e_j, X - 2τ e_j)` and
`(Y, Y - σ e_p, Y - 2σ e_p)`, where `τ` is the sign of `X_j` and `σ` the common sign of `X_p`
and `Y_p`. -/
private theorem escape_I_B1_core {r : ℤ} {X Y : Site d} {j p : Fin d} (hjp : j ≠ p)
    (hr : 20 ≤ r) (hX : norm1 X = r) (hY : norm1 Y = r) (hXY : X ≠ Y) {σ τ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hYp : r - 7 ≤ σ * Y p) (hXYp : σ * Y p ≤ σ * X p)
    (hτ : τ = 1 ∨ τ = -1) (hXj : 2 ≤ τ * X j) (hYj : Y j = X j) :
    EscapeConcl r X Y := by
  have hXjp := abs_add_abs_le_norm1_of_ne X hjp
  have hXY2 := two_le_dist1_of_norm1_eq hXY (hX.trans hY.symm)
  rw [hX] at hXjp
  refine escapeConcl_of_two_steps (a₁ := Function.update X j (X j - τ))
    (a₂ := Function.update X j (X j - 2 * τ)) (g₁ := Function.update Y p (Y p - σ))
    (g₂ := Function.update Y p (Y p - 2 * σ)) hX ?_ ?_ hY ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [norm1_update, hX]
    rcases hτ with rfl | rfl <;> simp only [abs_eq_max_neg] <;> omega
  · rw [norm1_update, hX]
    rcases hτ with rfl | rfl <;> simp only [abs_eq_max_neg] <;> omega
  · rw [norm1_update, hY]
    rcases hσ with rfl | rfl <;> simp only [abs_eq_max_neg] <;> omega
  · rw [norm1_update, hY]
    rcases hσ with rfl | rfl <;> simp only [abs_eq_max_neg] <;> omega
  · exact adj_update_of_abs_eq_one X j
      (by rcases hτ with rfl | rfl <;> simp only [abs_eq_max_neg] <;> omega)
  · exact adj_update_update_of_abs_eq_one X j
      (by rcases hτ with rfl | rfl <;> simp only [abs_eq_max_neg] <;> omega)
  · exact adj_update_of_abs_eq_one Y p
      (by rcases hσ with rfl | rfl <;> simp only [abs_eq_max_neg] <;> omega)
  · exact adj_update_update_of_abs_eq_one Y p
      (by rcases hσ with rfl | rfl <;> simp only [abs_eq_max_neg] <;> omega)
  · -- the `s`-th site of `γX` and the `t`-th site of `γY` are at distance `|X - Y| + s + t`
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy]
    · exact hXY2
    all_goals first
      | (rw [dist1_update_left, Function.update_of_ne hjp, hYj, dist1_comm X,
          dist1_update_left, dist1_comm Y X]
         rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
           simp only [abs_eq_max_neg] <;> omega)
      | (rw [dist1_comm, dist1_update_left, dist1_comm Y X]
         rcases hσ with rfl | rfl <;> simp only [abs_eq_max_neg] <;> omega)
      | (rw [dist1_update_left, hYj]
         rcases hτ with rfl | rfl <;> simp only [abs_eq_max_neg] <;> omega)
  · -- (E3) in coordinate `j` with `s = X_j - τ`
    refine ⟨j, X j - τ, ?_, ?_⟩
    · rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
        simp only [abs_eq_max_neg] at hXjp ⊢ <;> omega
    · simp only [Pi.zero_apply, sub_zero, Function.update_self, Function.update_of_ne hjp, hYj]
      rcases hτ with rfl | rfl <;> omega

/-! ### The two cases -/

/-- **Case I-A**: a good small coordinate exists. -/
theorem escape_I_A {r : ℤ} {a g : Site d} (h : EscapeSetup d r a g) (p : Fin d)
    (hp : r - 6 ≤ max |a p| |g p|) (hgood : ∃ j, j ≠ p ∧ a j ≠ g j ∧ a j ≠ 0 ∧ g j ≠ 0) :
    EscapeConcl r a g := by
  obtain ⟨j, hjp, hne, ha0, hg0⟩ := hgood
  have hsm := typeI_small h hp hjp
  obtain ⟨σ, hσ, hap, hgp⟩ := typeI_sign h hp
  -- `a_j` and `g_j` have the same sign and differ by one
  have key : (∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ 1 ≤ τ * a j ∧ g j = a j + τ) ∨
      (∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ 1 ≤ τ * g j ∧ a j = g j + τ) := by
    simp only [abs_eq_max_neg] at hsm
    rcases lt_or_gt_of_ne ha0 with ha1 | ha1 <;> rcases lt_or_gt_of_ne hne with hag | hag
    · exact Or.inr ⟨-1, Or.inr rfl, by omega, by omega⟩
    · exact Or.inl ⟨-1, Or.inr rfl, by omega, by omega⟩
    · exact Or.inl ⟨1, Or.inl rfl, by omega, by omega⟩
    · exact Or.inr ⟨1, Or.inl rfl, by omega, by omega⟩
  rcases key with ⟨τ, hτ, hXj, hYj⟩ | ⟨τ, hτ, hXj, hYj⟩
  · exact escape_I_A_core hjp h.hr20 h.ha h.hg h.hag hσ hap hgp hτ hXj hYj
  · exact escapeConcl_symm
      (escape_I_A_core hjp h.hr20 h.hg h.ha (Ne.symm h.hag) hσ hgp hap hτ hXj hYj)

/-- **Case I-B1**: no good small coordinate exists, but some small `j` has `a_j = g_j` and
`|a_j| ≥ 2`. -/
theorem escape_I_B1 {r : ℤ} {a g : Site d} (h : EscapeSetup d r a g) (p : Fin d)
    (hp : r - 6 ≤ max |a p| |g p|) (hnogood : ∀ j, j ≠ p → a j ≠ g j → a j = 0 ∨ g j = 0)
    (hB1 : ∃ j, j ≠ p ∧ a j = g j ∧ 2 ≤ |a j|) :
    EscapeConcl r a g := by
  -- the walks below do not need the absence of good small coordinates
  have _ := hnogood
  obtain ⟨j, hjp, hajg, ha2⟩ := hB1
  obtain ⟨σ, hσ, hap, hgp⟩ := typeI_sign h hp
  have hτ : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ 2 ≤ τ * a j := by
    simp only [abs_eq_max_neg] at ha2
    rcases le_or_gt 0 (a j) with h0 | h0
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  obtain ⟨τ, hτ, haj⟩ := hτ
  rcases le_total (σ * g p) (σ * a p) with hle | hle
  · exact escape_I_B1_core hjp h.hr20 h.ha h.hg h.hag hσ hgp hle hτ haj hajg.symm
  · exact escapeConcl_symm (escape_I_B1_core hjp h.hr20 h.hg h.ha (Ne.symm h.hag) hσ hap hle hτ
      (by rw [← hajg]; exact haj) hajg)

end BBR
