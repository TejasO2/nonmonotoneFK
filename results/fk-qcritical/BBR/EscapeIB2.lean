import BBR.EscapeStep0

/-!
# Theorem 3.2, Type I: Case I-B2

Notation of the paper: `p` is the big coordinate, `σ = σ_p ∈ {1, -1}` the common sign of `a_p` and
`g_p`, and `down x = x - σ e_p`. One port `X ∈ {a, g}` has a small coordinate `i` with
`X_i = τ ≠ 0 = Y_i`, where `Y` is the other port. The walk of `X` is
`X, down X, down² X, X₃ = down² X + τ e_i, down X₃, down² X₃`, with layers
`r, r-1, r-2, r-1, r-2, r-3`.
* If some small coordinate `j ≠ i` has `X_j ≠ Y_j` (the case `Q ≥ 2` of the paper), the walk of
  `Y` is `Y, down Y, down² Y, down³ Y`.
* Otherwise (`Q = 1`), `X` and `Y` agree off `{p, i}`, so `X_p = Y_p - σ`. Since `{a, g}` is not a
  corner pair, `Y` has a small coordinate `j` with `|Y_j| = 1`, and the walk of `Y` is
  `Y, Y₁ = Y - Y_j e_j, down Y₁, down² Y₁`.

In both cases `k = 3`, and the end sites are separated in coordinate `i` by `s = τ`.
-/

namespace BBR

variable {d : ℕ}

/-- Linear integer arithmetic with absolute values: `omega` after rewriting `|t| = max t (-t)` and
removing trivial `True`/`False` subformulas (which `omega` does not handle). -/
local macro (name := escapeAbsOmega) "abs_omega" : tactic =>
  `(tactic| ((try simp only [abs_eq_max_neg, true_and, and_true, false_and, and_false, or_false,
    false_or] at *) <;> omega))

/-! ### Elementary facts -/

/-- The ℓ¹ distance is at least the contribution of two distinct coordinates. -/
private theorem abs_add_abs_le_dist1 (x y : Site d) {k₁ k₂ : Fin d} (h : k₁ ≠ k₂) :
    |x k₁ - y k₁| + |x k₂ - y k₂| ≤ dist1 x y := by
  unfold dist1 norm1
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {k₁, k₂})
    (fun k _ _ => abs_nonneg ((x - y) k))
  rw [Finset.sum_pair h] at this
  simpa only [Pi.sub_apply] using this

/-- Sites at distance at least `2` are distinct and not adjacent. -/
private theorem ne_and_not_adj_of_two_le_dist1 {x y : Site d} (h : 2 ≤ dist1 x y) :
    x ≠ y ∧ ¬ Adj x y := by
  refine ⟨?_, fun hxy => ?_⟩
  · rintro rfl
    rw [dist1_self] at h
    omega
  · unfold Adj at hxy
    omega

/-- Changing one coordinate of `x` by `±1` gives an adjacent site, with explicit norm and
coordinates. -/
private theorem exists_step (x : Site d) (k : Fin d) (t : ℤ) (ht : |t - x k| = 1) :
    ∃ y : Site d, Adj x y ∧ norm1 y = norm1 x - |x k| + |t| ∧ y k = t ∧
      ∀ l, l ≠ k → y l = x l := by
  refine ⟨Function.update x k t, ?_, norm1_update x k t, Function.update_self k t x,
    fun l hl => Function.update_of_ne hl t x⟩
  unfold Adj
  rw [dist1_comm, dist1_update_left, dist1_self]
  simpa only [sub_self, abs_zero, zero_add] using ht

/-- Signed unit vectors in two distinct coordinates are orthogonal. -/
private theorem orth_single {p i : Fin d} (hip : i ≠ p) {σ τ : ℤ} (hτ : τ ≠ 0) :
    Orth (Pi.single p σ : Site d) (Pi.single i τ) := by
  refine ⟨fun h => hτ ?_, fun h => hτ ?_⟩
  · have := congrFun h i
    simpa only [Pi.single_eq_same, Pi.single_eq_of_ne hip] using this
  · have := congrFun h i
    simpa only [Pi.single_eq_same, Pi.neg_apply, Pi.single_eq_of_ne hip, neg_zero] using this

/-- The conclusion of Theorem 3.2 is symmetric in the two ports. -/
private theorem escapeConcl_swap {r : ℤ} {a g : Site d} (h : EscapeConcl r g a) :
    EscapeConcl r a g := by
  obtain ⟨k, γ₁, γ₂, e₁, e₂, hk0, hk3, hw₁, hw₂, hh₁, hl₁, hh₂, hl₂, hn₁, hn₂, hlay₁, hlay₂,
    hend₁, hend₂, hE2, hE3⟩ := h
  refine ⟨k, γ₂, γ₁, e₂, e₁, hk0, hk3, hw₂, hw₁, hh₂, hl₂, hh₁, hl₁, hn₂, hn₁, hlay₂, hlay₁,
    hend₂, hend₁, fun x hx y hy => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hE2 y hy x hx
    exact ⟨fun hxy => h1 hxy.symm, fun hxy => h2 (adj_comm.mp hxy)⟩
  · obtain ⟨i, s, hs, hi⟩ := hE3
    exact ⟨i, s, hs, hi.symm⟩

/-- Two explicit walks `(X, x₁, …, x₅)` and `(Y, y₁, y₂, y₃)` with the layers
`r, r-1, r-2, r-1, r-2, r-3` and `r, r-1, r-2, r-3`, at pairwise distance at least `2`, whose end
sites are separated in `S_{r-3}`, give the conclusion of Theorem 3.2 with `k = 3`. -/
private theorem escapeConcl_of_walks {r : ℤ} {X Y : Site d} (x1 x2 x3 x4 x5 y1 y2 y3 : Site d)
    (hX : norm1 X = r) (hY : norm1 Y = r)
    (a1 : Adj X x1) (a2 : Adj x1 x2) (a3 : Adj x2 x3) (a4 : Adj x3 x4) (a5 : Adj x4 x5)
    (b1 : Adj Y y1) (b2 : Adj y1 y2) (b3 : Adj y2 y3)
    (n1 : norm1 x1 = r - 1) (n2 : norm1 x2 = r - 2) (n3 : norm1 x3 = r - 1)
    (n4 : norm1 x4 = r - 2) (n5 : norm1 x5 = r - 3)
    (m1 : norm1 y1 = r - 1) (m2 : norm1 y2 = r - 2) (m3 : norm1 y3 = r - 3)
    (hdist : ∀ x ∈ [X, x1, x2, x3, x4, x5], ∀ y ∈ [Y, y1, y2, y3], 2 ≤ dist1 x y)
    (hsep : Separated 0 (r - 3) x5 y3) : EscapeConcl r X Y := by
  refine ⟨3, [X, x1, x2, x3, x4, x5], [Y, y1, y2, y3], x5, y3, by omega, le_rfl,
    ⟨List.cons_ne_nil _ _, .cons_cons a1 (.cons_cons a2 (.cons_cons a3 (.cons_cons a4
      (.cons_cons a5 (.singleton _)))))⟩,
    ⟨List.cons_ne_nil _ _, .cons_cons b1 (.cons_cons b2 (.cons_cons b3 (.singleton _)))⟩,
    rfl, rfl, rfl, rfl, n5, m3, ?_, ?_, ?_, ?_,
    fun x hx y hy => ne_and_not_adj_of_two_le_dist1 (hdist x hx y hy), hsep⟩
  · intro x hx hxX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hxX
    all_goals omega
  · intro y hy hyY
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hyY
    all_goals omega
  · intro x hx hx3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | omega
  · intro y hy hy3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    all_goals first | rfl | omega

/-! ### The walks -/

/-- The walk of `X`: `X, down X, down² X, X₃ = down² X + τ e_i, down X₃, down² X₃`, where
`down x = x - σ e_p` and `X_i = τ = ±1`. -/
private theorem exists_walk_X {r : ℤ} {X : Site d} {p i : Fin d} {σ τ : ℤ} (hX : norm1 X = r)
    (hip : i ≠ p) (hτ : τ = 1 ∨ τ = -1)
    (hXp : (σ = 1 ∧ 13 ≤ X p) ∨ (σ = -1 ∧ X p ≤ -13)) (hXi : X i = τ) :
    ∃ x1 x2 x3 x4 x5 : Site d, Adj X x1 ∧ Adj x1 x2 ∧ Adj x2 x3 ∧ Adj x3 x4 ∧ Adj x4 x5 ∧
      norm1 x1 = r - 1 ∧ norm1 x2 = r - 2 ∧ norm1 x3 = r - 1 ∧ norm1 x4 = r - 2 ∧
      norm1 x5 = r - 3 ∧
      x1 p = X p - σ ∧ x2 p = X p - 2 * σ ∧ x3 p = X p - 2 * σ ∧ x4 p = X p - 3 * σ ∧
      x5 p = X p - 4 * σ ∧
      x1 i = τ ∧ x2 i = τ ∧ x3 i = τ + τ ∧ x4 i = τ + τ ∧ x5 i = τ + τ ∧
      ∀ l, l ≠ p → l ≠ i → x1 l = X l ∧ x2 l = X l ∧ x3 l = X l ∧ x4 l = X l ∧ x5 l = X l := by
  obtain ⟨x1, a1, n1, p1, o1⟩ := exists_step X p (X p - σ) (by abs_omega)
  replace n1 : norm1 x1 = r - 1 := by rw [n1, hX]; abs_omega
  have i1 : x1 i = τ := by rw [o1 i hip, hXi]
  obtain ⟨x2, a2, n2, p2, o2⟩ := exists_step x1 p (X p - 2 * σ) (by rw [p1]; abs_omega)
  replace n2 : norm1 x2 = r - 2 := by rw [n2, n1, p1]; abs_omega
  have i2 : x2 i = τ := by rw [o2 i hip, i1]
  obtain ⟨x3, a3, n3, p3, o3⟩ := exists_step x2 i (τ + τ) (by rw [i2]; abs_omega)
  replace n3 : norm1 x3 = r - 1 := by rw [n3, n2, i2]; abs_omega
  have q3 : x3 p = X p - 2 * σ := by rw [o3 p hip.symm, p2]
  obtain ⟨x4, a4, n4, p4, o4⟩ := exists_step x3 p (X p - 3 * σ) (by rw [q3]; abs_omega)
  replace n4 : norm1 x4 = r - 2 := by rw [n4, n3, q3]; abs_omega
  have i4 : x4 i = τ + τ := by rw [o4 i hip, p3]
  obtain ⟨x5, a5, n5, p5, o5⟩ := exists_step x4 p (X p - 4 * σ) (by rw [p4]; abs_omega)
  replace n5 : norm1 x5 = r - 3 := by rw [n5, n4, p4]; abs_omega
  have i5 : x5 i = τ + τ := by rw [o5 i hip, i4]
  refine ⟨x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, n1, n2, n3, n4, n5, p1, p2, q3, p4, p5,
    i1, i2, p3, i4, i5, fun l hlp hli => ?_⟩
  have h1 := o1 l hlp
  have h2 := o2 l hlp
  have h3 := o3 l hli
  have h4 := o4 l hlp
  have h5 := o5 l hlp
  exact ⟨h1, by rw [h2, h1], by rw [h3, h2, h1], by rw [h4, h3, h2, h1],
    by rw [h5, h4, h3, h2, h1]⟩

/-- The walk `Y, down Y, down² Y, down³ Y` (used when `Q ≥ 2`). -/
private theorem exists_walk_Y_down {r : ℤ} {Y : Site d} {p : Fin d} {σ : ℤ} (hY : norm1 Y = r)
    (hYp : (σ = 1 ∧ 13 ≤ Y p) ∨ (σ = -1 ∧ Y p ≤ -13)) :
    ∃ y1 y2 y3 : Site d, Adj Y y1 ∧ Adj y1 y2 ∧ Adj y2 y3 ∧
      norm1 y1 = r - 1 ∧ norm1 y2 = r - 2 ∧ norm1 y3 = r - 3 ∧
      ∀ l, l ≠ p → y1 l = Y l ∧ y2 l = Y l ∧ y3 l = Y l := by
  obtain ⟨y1, b1, m1, p1, o1⟩ := exists_step Y p (Y p - σ) (by abs_omega)
  replace m1 : norm1 y1 = r - 1 := by rw [m1, hY]; abs_omega
  obtain ⟨y2, b2, m2, p2, o2⟩ := exists_step y1 p (Y p - 2 * σ) (by rw [p1]; abs_omega)
  replace m2 : norm1 y2 = r - 2 := by rw [m2, m1, p1]; abs_omega
  obtain ⟨y3, b3, m3, -, o3⟩ := exists_step y2 p (Y p - 3 * σ) (by rw [p2]; abs_omega)
  replace m3 : norm1 y3 = r - 3 := by rw [m3, m2, p2]; abs_omega
  refine ⟨y1, y2, y3, b1, b2, b3, m1, m2, m3, fun l hl => ?_⟩
  have h1 := o1 l hl
  have h2 := o2 l hl
  have h3 := o3 l hl
  exact ⟨h1, by rw [h2, h1], by rw [h3, h2, h1]⟩

/-- The walk `Y, Y₁ = Y - Y_j e_j, down Y₁, down² Y₁` for `|Y_j| = 1` (used when `Q = 1`). -/
private theorem exists_walk_Y_side {r : ℤ} {Y : Site d} {p j : Fin d} {σ : ℤ} (hY : norm1 Y = r)
    (hjp : j ≠ p) (hYp : (σ = 1 ∧ 13 ≤ Y p) ∨ (σ = -1 ∧ Y p ≤ -13))
    (hYj : |Y j| = 1) :
    ∃ y1 y2 y3 : Site d, Adj Y y1 ∧ Adj y1 y2 ∧ Adj y2 y3 ∧
      norm1 y1 = r - 1 ∧ norm1 y2 = r - 2 ∧ norm1 y3 = r - 3 ∧
      y1 j = 0 ∧ y2 j = 0 ∧ y3 j = 0 ∧
      ∀ l, l ≠ p → l ≠ j → y1 l = Y l ∧ y2 l = Y l ∧ y3 l = Y l := by
  obtain ⟨y1, b1, m1, p1, o1⟩ := exists_step Y j 0 (by abs_omega)
  replace m1 : norm1 y1 = r - 1 := by rw [m1, hY]; abs_omega
  have q1 : y1 p = Y p := o1 p hjp.symm
  obtain ⟨y2, b2, m2, p2, o2⟩ := exists_step y1 p (Y p - σ) (by rw [q1]; abs_omega)
  replace m2 : norm1 y2 = r - 2 := by rw [m2, m1, q1]; abs_omega
  obtain ⟨y3, b3, m3, -, o3⟩ := exists_step y2 p (Y p - 2 * σ) (by rw [p2]; abs_omega)
  replace m3 : norm1 y3 = r - 3 := by rw [m3, m2, p2]; abs_omega
  have j2 : y2 j = 0 := by rw [o2 j hjp, p1]
  have j3 : y3 j = 0 := by rw [o3 j hjp, j2]
  refine ⟨y1, y2, y3, b1, b2, b3, m1, m2, m3, p1, j2, j3, fun l hlp hlj => ?_⟩
  have h1 := o1 l hlj
  have h2 := o2 l hlp
  have h3 := o3 l hlp
  exact ⟨h1, by rw [h2, h1], by rw [h3, h2, h1]⟩

/-! ### The two sub-cases -/

/-- The sub-case `Q ≥ 2`: some small coordinate `j ≠ i` has `X_j ≠ Y_j`. -/
private theorem escape_Q_two {r : ℤ} {X Y : Site d} {p i j : Fin d} {σ τ : ℤ} (hr : 20 ≤ r)
    (hX : norm1 X = r) (hY : norm1 Y = r) (hip : i ≠ p) (hjp : j ≠ p) (hji : j ≠ i)
    (hτ : τ = 1 ∨ τ = -1)
    (hXp : (σ = 1 ∧ 13 ≤ X p) ∨ (σ = -1 ∧ X p ≤ -13))
    (hYp : (σ = 1 ∧ 13 ≤ Y p) ∨ (σ = -1 ∧ Y p ≤ -13))
    (hXi : X i = τ) (hYi : Y i = 0) (hXYj : X j ≠ Y j) : EscapeConcl r X Y := by
  obtain ⟨x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, n1, n2, n3, n4, n5, -, -, -, -, -,
    i1, i2, i3, i4, i5, ho⟩ := exists_walk_X hX hip hτ hXp hXi
  obtain ⟨y1, y2, y3, b1, b2, b3, m1, m2, m3, hoY⟩ := exists_walk_Y_down (p := p) hY hYp
  obtain ⟨j1, j2, j3, j4, j5⟩ := ho j hjp hji
  obtain ⟨k1, k2, k3⟩ := hoY j hjp
  obtain ⟨l1, l2, l3⟩ := hoY i hip
  refine escapeConcl_of_walks x1 x2 x3 x4 x5 y1 y2 y3 hX hY a1 a2 a3 a4 a5 b1 b2 b3
    n1 n2 n3 n4 n5 m1 m2 m3 ?_ ⟨i, τ, ?_⟩
  · have hXl : ∀ x ∈ [X, x1, x2, x3, x4, x5], x j = X j ∧ 1 ≤ |x i| := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, by rw [hXi]; abs_omega⟩
      · exact ⟨j1, by rw [i1]; abs_omega⟩
      · exact ⟨j2, by rw [i2]; abs_omega⟩
      · exact ⟨j3, by rw [i3]; abs_omega⟩
      · exact ⟨j4, by rw [i4]; abs_omega⟩
      · exact ⟨j5, by rw [i5]; abs_omega⟩
    have hYl : ∀ y ∈ [Y, y1, y2, y3], y j = Y j ∧ y i = 0 := by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ⟨rfl, hYi⟩
      · exact ⟨k1, by rw [l1, hYi]⟩
      · exact ⟨k2, by rw [l2, hYi]⟩
      · exact ⟨k3, by rw [l3, hYi]⟩
    intro x hx y hy
    obtain ⟨h1, h2⟩ := hXl x hx
    obtain ⟨h3, h4⟩ := hYl y hy
    have h5 := abs_add_abs_le_dist1 x y hji
    rw [h1, h3, h4, sub_zero] at h5
    have h6 : X j - Y j ≠ 0 := sub_ne_zero.mpr hXYj
    clear hXl hYl
    abs_omega
  · simp only [Pi.zero_apply, sub_zero]
    rw [i5, l3, hYi]
    abs_omega

/-- The sub-case `Q = 1`: `X_p = Y_p - σ`, and `Y` has a small coordinate `j ≠ i` with
`|Y_j| = 1` and `X_j = Y_j`. -/
private theorem escape_Q_one {r : ℤ} {X Y : Site d} {p i j : Fin d} {σ τ : ℤ} (hr : 20 ≤ r)
    (hX : norm1 X = r) (hY : norm1 Y = r) (hip : i ≠ p) (hjp : j ≠ p) (hji : j ≠ i)
    (hτ : τ = 1 ∨ τ = -1)
    (hXp : (σ = 1 ∧ 13 ≤ X p) ∨ (σ = -1 ∧ X p ≤ -13))
    (hYp : (σ = 1 ∧ 13 ≤ Y p) ∨ (σ = -1 ∧ Y p ≤ -13))
    (hXi : X i = τ) (hYi : Y i = 0) (hXYp : X p = Y p - σ) (hYj : |Y j| = 1)
    (hXj : X j = Y j) : EscapeConcl r X Y := by
  obtain ⟨x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, n1, n2, n3, n4, n5, p1, p2, p3, p4, p5,
    i1, i2, i3, i4, i5, ho⟩ := exists_walk_X hX hip hτ hXp hXi
  obtain ⟨y1, y2, y3, b1, b2, b3, m1, m2, m3, k1, k2, k3, hoY⟩ :=
    exists_walk_Y_side hY hjp hYp hYj
  obtain ⟨j1, j2, j3, j4, j5⟩ := ho j hjp hji
  obtain ⟨l1, l2, l3⟩ := hoY i hip hji.symm
  refine escapeConcl_of_walks x1 x2 x3 x4 x5 y1 y2 y3 hX hY a1 a2 a3 a4 a5 b1 b2 b3
    n1 n2 n3 n4 n5 m1 m2 m3 ?_ ⟨i, τ, ?_⟩
  · have hXl : ∀ x ∈ [X, x1, x2, x3, x4, x5],
        x j = Y j ∧ 1 ≤ |x i| ∧ 1 ≤ |x p - Y p| := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hXj, by rw [hXi]; abs_omega, by rw [hXYp]; abs_omega⟩
      · exact ⟨by rw [j1, hXj], by rw [i1]; abs_omega, by rw [p1, hXYp]; abs_omega⟩
      · exact ⟨by rw [j2, hXj], by rw [i2]; abs_omega, by rw [p2, hXYp]; abs_omega⟩
      · exact ⟨by rw [j3, hXj], by rw [i3]; abs_omega, by rw [p3, hXYp]; abs_omega⟩
      · exact ⟨by rw [j4, hXj], by rw [i4]; abs_omega, by rw [p4, hXYp]; abs_omega⟩
      · exact ⟨by rw [j5, hXj], by rw [i5]; abs_omega, by rw [p5, hXYp]; abs_omega⟩
    have hYl : ∀ y ∈ [Y, y1, y2, y3], y = Y ∨ (y i = 0 ∧ y j = 0) := by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨by rw [l1, hYi], k1⟩
      · exact Or.inr ⟨by rw [l2, hYi], k2⟩
      · exact Or.inr ⟨by rw [l3, hYi], k3⟩
    intro x hx y hy
    obtain ⟨h1, h2, h3⟩ := hXl x hx
    rcases hYl y hy with hyY | ⟨h4, h5⟩
    · rw [hyY]
      have h6 := abs_add_abs_le_dist1 x Y hip
      rw [hYi, sub_zero] at h6
      clear hXl hYl
      omega
    · have h6 := abs_add_abs_le_dist1 x y hji
      rw [h1, h4, h5, sub_zero, sub_zero] at h6
      clear hXl hYl
      omega
  · simp only [Pi.zero_apply, sub_zero]
    rw [i5, l3, hYi]
    abs_omega

/-- Case I-B2 for an ordered pair of ports `(X, Y)` with `X_i = τ ≠ 0 = Y_i`: the choice between
the two sub-cases, and the use of the hypothesis that `{X, Y}` is not a corner pair. -/
private theorem escape_ordered {r : ℤ} {X Y : Site d} {p i : Fin d} {σ τ : ℤ} (hr : 20 ≤ r)
    (hX : norm1 X = r) (hY : norm1 Y = r) (hip : i ≠ p)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hXp : (σ = 1 ∧ 13 ≤ X p) ∨ (σ = -1 ∧ X p ≤ -13))
    (hYp : (σ = 1 ∧ 13 ≤ Y p) ∨ (σ = -1 ∧ Y p ≤ -13))
    (hXi : X i = τ) (hYi : Y i = 0) (hYsmall : ∀ l, l ≠ p → |Y l| ≤ 1)
    (hnc : ¬ (Y = r • (Pi.single p σ : Site d) ∧
      X = (r - 1) • (Pi.single p σ : Site d) + Pi.single i τ)) :
    EscapeConcl r X Y := by
  by_cases hQ : ∃ j, j ≠ p ∧ j ≠ i ∧ X j ≠ Y j
  · obtain ⟨j, hjp, hji, hXYj⟩ := hQ
    exact escape_Q_two hr hX hY hip hjp hji hτ hXp hYp hXi hYi hXYj
  push Not at hQ
  -- `X` is `Y` with the coordinates `i` and `p` changed, so `|X_p| = |Y_p| - 1`.
  have hXeq : X = Function.update (Function.update Y i τ) p (X p) := by
    funext l
    by_cases hlp : l = p
    · rw [hlp, Function.update_self]
    · rw [Function.update_of_ne hlp]
      by_cases hli : l = i
      · rw [hli, Function.update_self, hXi]
      · rw [Function.update_of_ne hli, hQ l hlp hli]
  have hnX := norm1_update (Function.update Y i τ) p (X p)
  rw [← hXeq, norm1_update, Function.update_of_ne hip.symm, hYi] at hnX
  have hXYp : X p = Y p - σ := by abs_omega
  -- `Y` is not a corner of `S_r`, since `{X, Y}` is not a corner pair.
  obtain ⟨j, hjp, hYj⟩ : ∃ j, j ≠ p ∧ Y j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hnc
    have hYeq : Y = Function.update (0 : Site d) p (Y p) := by
      funext l
      by_cases hlp : l = p
      · rw [hlp, Function.update_self]
      · rw [Function.update_of_ne hlp, hcon l hlp, Pi.zero_apply]
    have hnY := norm1_update (0 : Site d) p (Y p)
    rw [← hYeq, norm1_zero, Pi.zero_apply, hY] at hnY
    have hval : Y p = r * σ ∧ X p = (r - 1) * σ := by
      clear hXeq hYeq
      rcases hσ with rfl | rfl <;> constructor <;> abs_omega
    constructor
    · funext l
      by_cases hlp : l = p
      · rw [hlp, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, hval.1]
      · rw [Pi.smul_apply, Pi.single_eq_of_ne hlp, smul_eq_mul, mul_zero, hcon l hlp]
    · funext l
      by_cases hlp : l = p
      · rw [hlp, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hip),
          smul_eq_mul, add_zero, hval.2]
      · rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hlp, smul_eq_mul, mul_zero, zero_add]
        by_cases hli : l = i
        · rw [hli, Pi.single_eq_same, hXi]
        · rw [Pi.single_eq_of_ne hli, hQ l hlp hli, hcon l hlp]
  have hji : j ≠ i := by
    rintro rfl
    exact hYj hYi
  have hYj' : |Y j| = 1 := by
    have := hYsmall j hjp
    clear hXeq
    abs_omega
  exact escape_Q_one hr hX hY hip hjp hji hτ hXp hYp hXi hYi hXYp hYj' (hQ j hjp hji)

/-- **Case I-B2**: Type I, no good small coordinate, and every small `j` with `a_j = g_j` has
`|a_j| ≤ 1`; `{a, g}` is not a corner pair. -/
theorem escape_I_B2 {r : ℤ} {a g : Site d} (h : EscapeSetup d r a g) (p : Fin d)
    (hp : r - 6 ≤ max |a p| |g p|) (hnogood : ∀ j, j ≠ p → a j ≠ g j → a j = 0 ∨ g j = 0)
    (hnB1 : ∀ j, j ≠ p → a j = g j → |a j| ≤ 1) (hnc : ¬ IsCornerPair 0 r a g) :
    EscapeConcl r a g := by
  have hr := h.hr20
  -- `a_p` and `g_p` have a common sign, and `|a_p|, |g_p| ≥ r - 7`.
  have hbig : ((0 < a p ∧ 0 < g p) ∨ (a p < 0 ∧ g p < 0)) ∧ r - 7 ≤ |a p| ∧ r - 7 ≤ |g p| := by
    by_cases hΔ : 2 ≤ |a p - g p|
    · obtain ⟨h1, h2, h3⟩ := step0_same_sign r (by omega) a g h.hns p hΔ
      exact ⟨h1, by omega, by omega⟩
    · rw [le_max_iff] at hp
      abs_omega
  -- Every small coordinate takes values in `{-1, 0, 1}` on `a` and `g`.
  have hsmall : ∀ l, l ≠ p → |a l| ≤ 1 ∧ |g l| ≤ 1 := by
    intro l hl
    have hdiff : |a l - g l| ≤ 1 := by
      by_contra hcon
      obtain ⟨-, h3, -⟩ := step0_same_sign r (by omega) a g h.hns l (by omega)
      exact hl (step0_one_big r hr a h.ha p l hbig.2.1 (by omega)).symm
    by_cases hal : a l = g l
    · have := hnB1 l hl hal
      rw [← hal]
      exact ⟨this, this⟩
    · have := hnogood l hl hal
      abs_omega
  -- The sign `σ = σ_p`.
  obtain ⟨σ, hσ, haσ, hgσ⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ((σ = 1 ∧ 13 ≤ a p) ∨ (σ = -1 ∧ a p ≤ -13)) ∧
      ((σ = 1 ∧ 13 ≤ g p) ∨ (σ = -1 ∧ g p ≤ -13)) := by
    rcases hbig with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, h3, h4⟩
    · exact ⟨1, Or.inl rfl, by abs_omega, by abs_omega⟩
    · exact ⟨-1, Or.inr rfl, by abs_omega, by abs_omega⟩
  -- `Q ≥ 1`: some small coordinate `i` has `a_i ≠ g_i`.
  obtain ⟨i, hip, hai⟩ : ∃ i, i ≠ p ∧ a i ≠ g i := by
    by_contra hcon
    push Not at hcon
    apply h.hag
    have hag : a = Function.update g p (a p) := by
      funext l
      by_cases hlp : l = p
      · rw [hlp, Function.update_self]
      · rw [Function.update_of_ne hlp, hcon l hlp]
    have hn := norm1_update g p (a p)
    rw [← hag, h.ha, h.hg] at hn
    have hap : a p = g p := by
      clear hag
      abs_omega
    rw [hag, hap, Function.update_eq_self]
  -- Choose `X ∈ {a, g}` with `X_i = τ ≠ 0 = Y_i`.
  rcases hnogood i hip hai with ha0 | hg0
  · -- `X = g`, `Y = a`
    have hτ : g i = 1 ∨ g i = -1 := by
      have := (hsmall i hip).2
      abs_omega
    apply escapeConcl_swap
    refine escape_ordered hr h.hg h.ha hip hσ hτ hgσ haσ rfl ha0 (fun l hl => (hsmall l hl).1) ?_
    rintro ⟨h1, h2⟩
    exact hnc ⟨Pi.single p σ, Pi.single i (g i), isUnitVec_single p hσ, isUnitVec_single i hτ,
      orth_single hip (by omega), Or.inl ⟨by rw [zero_add]; exact h1, by rw [zero_add]; exact h2⟩⟩
  · -- `X = a`, `Y = g`
    have hτ : a i = 1 ∨ a i = -1 := by
      have := (hsmall i hip).1
      abs_omega
    refine escape_ordered hr h.ha h.hg hip hσ hτ haσ hgσ rfl hg0 (fun l hl => (hsmall l hl).2) ?_
    rintro ⟨h1, h2⟩
    exact hnc ⟨Pi.single p σ, Pi.single i (a i), isUnitVec_single p hσ, isUnitVec_single i hτ,
      orth_single hip (by omega), Or.inr ⟨by rw [zero_add]; exact h1, by rw [zero_add]; exact h2⟩⟩

end BBR
