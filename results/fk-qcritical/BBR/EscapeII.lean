import BBR.EscapeStep0

/-!
# Theorem 3.2, Type II (Cases II-A and II-B)

Type II: every coordinate of `a` and of `g` has absolute value at most `r - 7`. By Step 0,
`|a_j - g_j| ≤ 1` for every `j`.

Inward steps `x - sgn(x_i) e_i` are written with `Function.update`. All distance estimates reduce,
via `dist1_update_left`, to integer arithmetic in one or two coordinates. Two facts are used
repeatedly: distinct sites of the same layer are at even distance, hence at distance at least `2`;
and for sites `x, y` of the same layer, `|x - y| = ∑_m (|x_m - y_m| - |x_m| + |y_m|)`, a sum of
nonnegative terms.
-/

namespace BBR

variable {d : ℕ}

/-! ### Distances, layers and inward steps -/

/-- The sign of a nonzero integer. -/
private lemma sign_cases (t : ℤ) (ht : t ≠ 0) :
    (0 < t ∧ Int.sign t = 1) ∨ (t < 0 ∧ Int.sign t = -1) := by
  rcases lt_or_gt_of_ne ht with h | h
  · exact Or.inr ⟨h, Int.sign_eq_neg_one_of_neg h⟩
  · exact Or.inl ⟨h, Int.sign_eq_one_of_pos h⟩

/-- Sites at distance at least two are distinct and not adjacent. -/
private lemma ne_not_adj_of_two_le {x y : Site d} (h : 2 ≤ dist1 x y) : x ≠ y ∧ ¬ Adj x y := by
  refine ⟨?_, fun hxy => ?_⟩
  · rintro rfl
    rw [dist1_self] at h
    omega
  · unfold Adj at hxy
    omega

/-- Distinct sites of the same layer are at even distance, hence at distance at least two. -/
private lemma two_le_dist1_of_norm1_eq {x y : Site d} (hne : x ≠ y) (h : norm1 x = norm1 y) :
    2 ≤ dist1 x y := by
  have hpar : (dist1 x y + norm1 x + norm1 y) % 2 = 0 := by
    unfold dist1 norm1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_int_mod,
      Finset.sum_eq_zero]
    · rfl
    · intro m _
      simp only [Pi.sub_apply, abs_eq_max_neg]
      omega
  have h0 : dist1 x y ≠ 0 := fun h0 => hne ((dist1_eq_zero_iff x y).mp h0)
  have h1 := dist1_nonneg x y
  omega

/-- For sites of the same layer, `|x - y| = ∑_m (|x_m - y_m| - |x_m| + |y_m|)`, a sum of
nonnegative terms; we keep the terms of two distinct coordinates. -/
private lemma dist1_ge_two_coords (x y : Site d) (h : norm1 x = norm1 y) {i j : Fin d}
    (hij : i ≠ j) :
    (|x i - y i| - |x i| + |y i|) + (|x j - y j| - |x j| + |y j|) ≤ dist1 x y := by
  have hsum : dist1 x y = ∑ m, (|x m - y m| - |x m| + |y m|) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    unfold dist1 norm1 at *
    simp only [Pi.sub_apply]
    linarith
  rw [hsum]
  exact Finset.add_le_sum (f := fun m => |x m - y m| - |x m| + |y m|)
    (fun m _ => by have := abs_sub_abs_le_abs_sub (x m) (y m); linarith) (Finset.mem_univ i)
    (Finset.mem_univ j) hij

/-- A site whose norm exceeds `|x_j|` has a nonzero coordinate other than `j`. -/
private lemma exists_ne_coord {x : Site d} {j : Fin d} (h : |x j| < norm1 x) :
    ∃ i, i ≠ j ∧ x i ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have : norm1 x = |x j| := by
    unfold norm1
    exact Finset.sum_eq_single j (fun m _ hm => by rw [hcon m hm, abs_zero]) (by simp)
  omega

/-- The inward step `x - sgn(x_i) e_i` of `x` in coordinate `i`. -/
private def inStep (x : Site d) (i : Fin d) : Site d :=
  Function.update x i (x i - Int.sign (x i))

private lemma inStep_self (x : Site d) (i : Fin d) : inStep x i i = x i - Int.sign (x i) := by
  simp [inStep]

private lemma inStep_ne (x : Site d) {i m : Fin d} (h : m ≠ i) : inStep x i m = x m := by
  simp [inStep, Function.update_of_ne h]

private lemma norm1_inStep (x : Site d) {i : Fin d} (h : x i ≠ 0) :
    norm1 (inStep x i) = norm1 x - 1 := by
  rw [inStep, norm1_update]
  have := sign_cases (x i) h
  simp only [abs_eq_max_neg]
  omega

private lemma dist1_inStep (x y : Site d) (i : Fin d) :
    dist1 (inStep x i) y = dist1 x y - |x i - y i| + |x i - Int.sign (x i) - y i| := by
  rw [inStep, dist1_update_left]

private lemma adj_inStep (x : Site d) {i : Fin d} (h : x i ≠ 0) : Adj x (inStep x i) := by
  unfold Adj
  rw [dist1_comm, dist1_inStep, dist1_self]
  have := sign_cases (x i) h
  simp only [sub_self, abs_eq_max_neg]
  omega

/-- An inward step changes the distance to a fixed site by at most one. -/
private lemma dist1_inStep_ge (x y : Site d) {i : Fin d} (h : x i ≠ 0) :
    dist1 y x - 1 ≤ dist1 y (inStep x i) := by
  have h1 := dist1_triangle y (inStep x i) x
  have h2 := adj_inStep x h
  unfold Adj at h2
  rw [dist1_comm x] at h2
  linarith

/-! ### Assembling the conclusion from explicit walks -/

/-- The conclusion of Theorem 3.2 is symmetric in the two ports. -/
private lemma escapeConcl_symm {r : ℤ} {a g : Site d} (h : EscapeConcl r a g) :
    EscapeConcl r g a := by
  obtain ⟨k, γa, γg, a', g', hk0, hk3, hwa, hwg, hha, hla, hhg, hlg, hna, hng, hEa, hEg, hLa, hLg,
    hE2, x, s, hs, hsep⟩ := h
  refine ⟨k, γg, γa, g', a', hk0, hk3, hwg, hwa, hhg, hlg, hha, hla, hng, hna, hEg, hEa, hLg, hLa,
    fun y hy z hz => ?_, x, s, hs, hsep.symm⟩
  obtain ⟨h1, h2⟩ := hE2 z hz y hy
  exact ⟨Ne.symm h1, fun h3 => h2 (adj_comm.mp h3)⟩

/-- The conclusion of Theorem 3.2 with `k = 1` and walks `(a, a₁)`, `(g, g₁)`. -/
private lemma escapeConcl_of_one {r : ℤ} {a g a₁ g₁ : Site d} (ha : norm1 a = r)
    (hg : norm1 g = r) (ha₁ : norm1 a₁ = r - 1) (hg₁ : norm1 g₁ = r - 1) (haa₁ : Adj a a₁)
    (hgg₁ : Adj g g₁) (hd : ∀ x ∈ [a, a₁], ∀ y ∈ [g, g₁], 2 ≤ dist1 x y)
    (hsep : Separated 0 (r - 1) a₁ g₁) : EscapeConcl r a g := by
  refine ⟨1, [a, a₁], [g, g₁], a₁, g₁, by norm_num, by norm_num, ⟨by simp, by simpa using haa₁⟩,
    ⟨by simp, by simpa using hgg₁⟩, rfl, rfl, rfl, rfl, ha₁, hg₁, ?_, ?_, ?_, ?_,
    fun x hx y hy => ne_not_adj_of_two_le (hd x hx y hy), hsep⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) hx
    · exact absurd rfl hx
    · omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) hx
    · exact absurd rfl hx
    · omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) hx
    · omega
    · rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) hx
    · omega
    · rfl

/-- The conclusion of Theorem 3.2 with `k = 2` and walks `(a, a₁, a₂)`, `(g, g₁, g₂)`. -/
private lemma escapeConcl_of_two {r : ℤ} {a g a₁ g₁ a₂ g₂ : Site d} (ha : norm1 a = r)
    (hg : norm1 g = r) (ha₁ : norm1 a₁ = r - 1) (hg₁ : norm1 g₁ = r - 1)
    (ha₂ : norm1 a₂ = r - 2) (hg₂ : norm1 g₂ = r - 2) (haa₁ : Adj a a₁) (ha₁a₂ : Adj a₁ a₂)
    (hgg₁ : Adj g g₁) (hg₁g₂ : Adj g₁ g₂)
    (hd : ∀ x ∈ [a, a₁, a₂], ∀ y ∈ [g, g₁, g₂], 2 ≤ dist1 x y)
    (hsep : Separated 0 (r - 2) a₂ g₂) : EscapeConcl r a g := by
  refine ⟨2, [a, a₁, a₂], [g, g₁, g₂], a₂, g₂, by norm_num, by norm_num,
    ⟨by simp, by simp [haa₁, ha₁a₂]⟩, ⟨by simp, by simp [hgg₁, hg₁g₂]⟩, rfl, rfl, rfl, rfl,
    ha₂, hg₂, ?_, ?_, ?_, ?_, fun x hx y hy => ne_not_adj_of_two_le (hd x hx y hy), hsep⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl) hx
    · exact absurd rfl hx
    · omega
    · omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl) hx
    · exact absurd rfl hx
    · omega
    · omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl) hx
    · omega
    · omega
    · rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl) hx
    · omega
    · omega
    · rfl

/-! ### Step 0 in Type II -/

/-- In Type II, Step 0 gives `|a_j - g_j| ≤ 1` for every `j`. -/
private lemma typeII_abs_sub_le_one {r : ℤ} {a g : Site d} (h : EscapeSetup d r a g)
    (hII : ∀ j, |a j| ≤ r - 7 ∧ |g j| ≤ r - 7) (j : Fin d) : |a j - g j| ≤ 1 := by
  by_contra hcon
  have := (step0_same_sign r (by linarith [h.hr20]) a g h.hns j
    (by linarith [not_le.mp hcon])).2.1
  linarith [(hII j).1]

/-! ### Case II-A -/

/-- Case II-A after naming the ports: `X` is the port with the smaller `|X_j|` in the good
coordinate `j`, so `Y_j = X_j + sgn(X_j)`. The walks are `(X, X')` and `(Y, Y')`, where `X'` is the
inward step of `X` in coordinate `j` and `Y'` is the inward step of `Y` in any coordinate
`i ≠ j` with `Y_i ≠ 0`. If that step moves `Y_i` towards `X_i`, then the coordinates `i` and `j`
each contribute at least `2` to `|X - Y| = ∑_m (|X_m - Y_m| - |X_m| + |Y_m|)`, so `|X - Y| ≥ 4` and
`|X - Y'| ≥ 3`; otherwise `|X - Y'| = |X - Y| + 1`. -/
private lemma escape_II_A_core {r : ℤ} {X Y : Site d} (hX : norm1 X = r) (hY : norm1 Y = r)
    (hXY : X ≠ Y) (j : Fin d) (hXj0 : X j ≠ 0) (hYj : Y j = X j + Int.sign (X j))
    (hXjr : |X j| ≤ r - 7) (hYjr : |Y j| ≤ r - 7) : EscapeConcl r X Y := by
  obtain ⟨i, hij, hYi⟩ := exists_ne_coord (x := Y) (j := j) (by omega)
  have hsX := sign_cases (X j) hXj0
  have hsY := sign_cases (Y i) hYi
  have hD2 := two_le_dist1_of_norm1_eq hXY (hX.trans hY.symm)
  have hu := dist1_ge_two_coords X Y (hX.trans hY.symm) hij
  have hYi' : inStep Y i j = Y j := inStep_ne Y (Ne.symm hij)
  have e1 := dist1_inStep X Y j
  have e2 := dist1_inStep Y X i
  have e3 := abs_sub_apply_le_dist1 (inStep X j) (inStep Y i) j
  rw [inStep_self, hYi'] at e3
  rw [dist1_comm Y X] at e2
  refine escapeConcl_of_one hX hY (by rw [norm1_inStep X hXj0, hX])
    (by rw [norm1_inStep Y hYi, hY]) (adj_inStep X hXj0) (adj_inStep Y hYi) ?_ ⟨j, X j, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) y (rfl | rfl)
    · exact hD2
    · rw [dist1_comm, e2]
      simp only [abs_eq_max_neg] at hu hsY ⊢
      omega
    · rw [e1, hYj]
      simp only [abs_eq_max_neg] at hsX ⊢
      omega
    · rw [hYj] at e3
      simp only [abs_eq_max_neg] at hsX e3
      omega
  · simp only [abs_eq_max_neg] at hXjr ⊢
    omega
  · simp only [Pi.zero_apply, sub_zero, inStep_self, hYi', hYj]
    omega

/-- **Case II-A**: every coordinate of `a` and `g` has absolute value at most `r - 7`, and a good
coordinate exists (some `j` with `a_j ≠ g_j`, `a_j ≠ 0`, `g_j ≠ 0`). -/
theorem escape_II_A {r : ℤ} {a g : Site d} (h : EscapeSetup d r a g)
    (hII : ∀ j, |a j| ≤ r - 7 ∧ |g j| ≤ r - 7) (hgood : ∃ j, a j ≠ g j ∧ a j ≠ 0 ∧ g j ≠ 0) :
    EscapeConcl r a g := by
  obtain ⟨j, hne, ha0, hg0⟩ := hgood
  have h1 := typeII_abs_sub_le_one h hII j
  have hsa := sign_cases (a j) ha0
  have hsg := sign_cases (g j) hg0
  -- `a_j` and `g_j` have the same sign and differ by one
  have hc : g j = a j + Int.sign (a j) ∨ a j = g j + Int.sign (g j) := by
    simp only [abs_eq_max_neg] at h1
    omega
  rcases hc with hc | hc
  · exact escape_II_A_core h.ha h.hg h.hag j ha0 hc (hII j).1 (hII j).2
  · exact escapeConcl_symm (escape_II_A_core h.hg h.ha h.hag.symm j hg0 hc (hII j).2 (hII j).1)

/-! ### Case II-B -/

/-- Case II-B once a coordinate `j` with `a_j = g_j`, `|a_j| ≥ 2` and two successive inward steps
of `g` in coordinates `i₁, i₂ ≠ j` are chosen: the walks are `(a, a₁, a₂)`, two inward steps of `a`
in coordinate `j`, and `(g, g₁, g₂)`. Every site `y` of the second walk has `y_j = a_j`, so
`|a_s - y| = |a - y| + s`; hence (E2) only needs `|a - g₁|, |a - g₂| ≥ 2`. -/
private lemma escape_II_B_core {r : ℤ} {a g : Site d} (ha : norm1 a = r) (hg : norm1 g = r)
    (hag : a ≠ g) (j : Fin d) (hj : a j = g j) (hx2 : 2 ≤ |a j|) (hxr : |a j| ≤ r - 7)
    (i₁ i₂ : Fin d) (hi₁ : i₁ ≠ j) (hi₂ : i₂ ≠ j) (hg₁ : g i₁ ≠ 0) (hg₂ : inStep g i₁ i₂ ≠ 0)
    (hd₁ : 2 ≤ dist1 a (inStep g i₁)) (hd₂ : 2 ≤ dist1 a (inStep (inStep g i₁) i₂)) :
    EscapeConcl r a g := by
  have ha0 : a j ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hx2
    omega
  have hsa := sign_cases (a j) ha0
  have ha₁0 : a j - Int.sign (a j) ≠ 0 := by
    simp only [abs_eq_max_neg] at hx2
    omega
  have hsa₁ := sign_cases (a j - Int.sign (a j)) ha₁0
  have ha₁0' : inStep a j j ≠ 0 := by rw [inStep_self]; exact ha₁0
  have hD := two_le_dist1_of_norm1_eq hag (ha.trans hg.symm)
  -- every site `y` of the walk of `g` has `y_j = a_j`
  have hy₀ : g j = a j := hj.symm
  have hy₁ : inStep g i₁ j = a j := by rw [inStep_ne g (Ne.symm hi₁), hj]
  have hy₂ : inStep (inStep g i₁) i₂ j = a j := by rw [inStep_ne _ (Ne.symm hi₂), hy₁]
  -- the steps of `a` move its `j`-th coordinate away from `a_j`
  have hda₁ : ∀ y : Site d, y j = a j → dist1 (inStep a j) y = dist1 a y + 1 := by
    intro y hy
    rw [dist1_inStep, hy]
    simp only [sub_self, abs_eq_max_neg]
    omega
  have hda₂ : ∀ y : Site d, y j = a j → dist1 (inStep (inStep a j) j) y = dist1 a y + 2 := by
    intro y hy
    rw [dist1_inStep, hda₁ y hy, hy, inStep_self]
    simp only [abs_eq_max_neg]
    omega
  refine escapeConcl_of_two ha hg (by rw [norm1_inStep a ha0, ha])
    (by rw [norm1_inStep g hg₁, hg]) (by rw [norm1_inStep _ ha₁0', norm1_inStep a ha0, ha]; ring)
    (by rw [norm1_inStep _ hg₂, norm1_inStep g hg₁, hg]; ring) (adj_inStep a ha0)
    (adj_inStep _ ha₁0') (adj_inStep g hg₁) (adj_inStep _ hg₂) ?_
    ⟨j, a j - Int.sign (a j), ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl)
    · exact hD
    · exact hd₁
    · exact hd₂
    · rw [hda₁ _ hy₀]; omega
    · rw [hda₁ _ hy₁]; omega
    · rw [hda₁ _ hy₂]; omega
    · rw [hda₂ _ hy₀]; omega
    · rw [hda₂ _ hy₁]; omega
    · rw [hda₂ _ hy₂]; omega
  · simp only [abs_eq_max_neg] at hxr ⊢
    omega
  · simp only [Pi.zero_apply, sub_zero, inStep_self, hy₂]
    omega

/-- **Case II-B**: every coordinate of `a` and `g` has absolute value at most `r - 7`, and no good
coordinate exists. -/
theorem escape_II_B {r : ℤ} {a g : Site d} (h : EscapeSetup d r a g)
    (hII : ∀ j, |a j| ≤ r - 7 ∧ |g j| ≤ r - 7) (hnogood : ∀ j, a j ≠ g j → a j = 0 ∨ g j = 0) :
    EscapeConcl r a g := by
  have hΔ := typeII_abs_sub_le_one h hII
  -- a coordinate `j` with `a_j = g_j` and `|a_j| ≥ 2` (here `r ≥ 2d + 1` is used)
  obtain ⟨j, hj, hx2⟩ : ∃ j, a j = g j ∧ 2 ≤ |a j| := by
    by_contra hcon
    push Not at hcon
    have hle : ∀ m ∈ Finset.univ, |a m| ≤ 1 := by
      intro m _
      by_cases hm : a m = g m
      · have := hcon m hm
        omega
      · have h2 := hΔ m
        rcases hnogood m hm with h1 | h1
        · rw [h1, abs_zero]
          omega
        · rw [h1, sub_zero] at h2
          exact h2
    have hsum := Finset.sum_le_sum hle
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      at hsum
    have ha' := h.ha
    unfold norm1 at ha'
    have hd0 : (0 : ℤ) ≤ d := Nat.cast_nonneg d
    linarith [h.hr]
  have hxr := (hII j).1
  have hD := two_le_dist1_of_norm1_eq h.hag (h.ha.trans h.hg.symm)
  -- the first inward step of `g`, in a coordinate `i₁ ≠ j`, ends at distance at least `3` from `a`:
  -- any such step does if `|a - g| ≥ 4`; if `|a - g| = 2`, take `i₁` with `a_{i₁} = g_{i₁} ≠ 0`
  obtain ⟨i₁, hi₁, hg₁, hd₁⟩ : ∃ i₁, i₁ ≠ j ∧ g i₁ ≠ 0 ∧ 3 ≤ dist1 a (inStep g i₁) := by
    by_cases h4 : 4 ≤ dist1 a g
    · obtain ⟨i₁, hi₁, hg₁⟩ := exists_ne_coord (x := g) (j := j) (by rw [h.hg, ← hj]; linarith)
      exact ⟨i₁, hi₁, hg₁, by linarith [dist1_inStep_ge g a hg₁]⟩
    · -- if `|a - g| ≤ 3`, then `g` has a nonzero coordinate `i₁ ≠ j` with `a_{i₁} = g_{i₁}`
      obtain ⟨i₁, hi₁, hag₁, hg₁⟩ : ∃ i₁, i₁ ≠ j ∧ a i₁ = g i₁ ∧ g i₁ ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have hle : ∀ m ∈ Finset.univ.erase j, |g m| ≤ |a m - g m| := by
          intro m hm
          have hmj := Finset.ne_of_mem_erase hm
          by_cases hm' : a m = g m
          · rw [hcon m hmj hm', abs_zero]
            exact abs_nonneg _
          · rcases hnogood m hm' with h1 | h1
            · rw [h1, zero_sub, abs_neg]
            · rw [h1, abs_zero]
              exact abs_nonneg _
        have e1 : |g j| + ∑ m ∈ Finset.univ.erase j, |g m| = ∑ m, |g m| :=
          Finset.add_sum_erase _ (fun m => |g m|) (Finset.mem_univ j)
        have e2 := Finset.sum_le_sum hle
        have e3 : ∑ m ∈ Finset.univ.erase j, |a m - g m| ≤ ∑ m, |a m - g m| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ)
            (fun m _ _ => abs_nonneg _)
        have hg' := h.hg
        unfold norm1 at hg'
        unfold dist1 norm1 at h4
        simp only [Pi.sub_apply] at h4
        rw [← hj] at e1
        linarith
      refine ⟨i₁, hi₁, hg₁, ?_⟩
      rw [dist1_comm, dist1_inStep, hag₁, dist1_comm]
      have := sign_cases (g i₁) hg₁
      simp only [sub_self, abs_eq_max_neg]
      omega
  -- the second inward step of `g`, in any coordinate `i₂ ≠ j`, changes the distance by at most one
  have hg₁j : inStep g i₁ j = a j := by rw [inStep_ne g (Ne.symm hi₁), hj]
  obtain ⟨i₂, hi₂, hg₂⟩ := exists_ne_coord (x := inStep g i₁) (j := j)
    (by rw [norm1_inStep g hg₁, h.hg, hg₁j]; linarith)
  exact escape_II_B_core h.ha h.hg h.hag j hj hx2 hxr i₁ i₂ hi₁ hi₂ hg₁ hg₂ (by omega)
    (by linarith [dist1_inStep_ge (inStep g i₁) a hg₂])

end BBR
