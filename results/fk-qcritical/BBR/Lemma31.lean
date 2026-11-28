import BBR.Layers

/-!
# Lemma 3.1 ([BBR, Lemma 8] in every dimension)

Centre `0`.

We may assume `a_i > s > g_i`. The red walk enters the half annulus
`A_+ = (S_{r-1} ∪ S_{r-2}) ∩ {x : x_i > s}`, crosses it to `(r-2) e_i` (Lemma 2.3), steps down to
`(r-4) e_i`, and then follows a staircase in the layers `r-5, r-4` to `(r-4) e_1` and the axis to
`m e_1`. The green walk is the negative of the same construction for `-g` and `-s`.
Every red site is of one of two kinds: either `x_i ≥ s + 1` and `|x| ≥ r - 2`, or `x` has
nonnegative coordinates and `m ≤ |x| ≤ r - 4` (or `x = (r-3) e_i`); the green sites are the
negatives of sites of the same kinds for `-s`. Any red and green sites are at distance at least `2`.
-/

namespace BBR

variable {d : ℕ}

/-! ### Sites with nonnegative coordinates -/

private lemma norm1_eq_sum_of_nonneg {x : Site d} (h : ∀ j, 0 ≤ x j) : norm1 x = ∑ j, x j :=
  Finset.sum_congr rfl fun j _ => abs_of_nonneg (h j)

private lemma norm1_add_of_nonneg {x y : Site d} (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j) :
    norm1 (x + y) = norm1 x + norm1 y := by
  rw [norm1_eq_sum_of_nonneg hx, norm1_eq_sum_of_nonneg hy,
    norm1_eq_sum_of_nonneg (x := x + y) fun j => add_nonneg (hx j) (hy j),
    ← Finset.sum_add_distrib]
  rfl

private lemma single_nonneg (i : Fin d) {p : ℤ} (hp : 0 ≤ p) (j : Fin d) :
    0 ≤ (Pi.single i p : Site d) j := by
  rw [Pi.single_apply]
  split_ifs <;> omega

private lemma norm1_single (i : Fin d) (p : ℤ) : norm1 (Pi.single i p : Site d) = |p| := by
  unfold norm1
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, abs_zero]) (by simp)]
  simp

private lemma norm1_single_add_single (k i : Fin d) {p q : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    norm1 (Pi.single k p + Pi.single i q : Site d) = p + q := by
  rw [norm1_add_of_nonneg (single_nonneg k hp) (single_nonneg i hq), norm1_single, norm1_single,
    abs_of_nonneg hp, abs_of_nonneg hq]

private lemma smul_single_one (i : Fin d) (t : ℤ) :
    t • (Pi.single i 1 : Site d) = Pi.single i t := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- `x` is adjacent to `x + e_j`. -/
private lemma adj_add_single (x : Site d) (j : Fin d) : Adj x (x + Pi.single j 1) :=
  (adj_iff_exists_unitVec _ _).2 ⟨_, isUnitVec_single j (Or.inl rfl), rfl⟩

/-- Two consecutive sites `(t+1) e_j` and `t e_j` of a coordinate axis are adjacent. -/
private lemma adj_single_succ (j : Fin d) (t : ℤ) :
    Adj (Pi.single j (t + 1) : Site d) (Pi.single j t) := by
  rw [adj_comm, Pi.single_add]
  exact adj_add_single _ _

private lemma adj_neg_neg (x y : Site d) : Adj (-x) (-y) ↔ Adj x y := by
  unfold Adj dist1
  rw [show -x - -y = -(x - y) by abel, norm1_neg]

/-! ### The axis and the staircase -/

/-- The walk `(m + n) e_k, (m + n - 1) e_k, …, m e_k` along a coordinate axis. -/
private def axisWalk (k : Fin d) (m : ℤ) : ℕ → List (Site d)
  | 0 => [Pi.single k m]
  | n + 1 => Pi.single k (m + ((n : ℤ) + 1)) :: axisWalk k m n

private lemma axisWalk_head (k : Fin d) (m : ℤ) (n : ℕ) :
    (axisWalk k m n).head? = some (Pi.single k (m + n)) := by
  cases n with
  | zero => simp [axisWalk]
  | succ n => simp [axisWalk]

private lemma axisWalk_last (k : Fin d) (m : ℤ) (n : ℕ) :
    (axisWalk k m n).getLast? = some (Pi.single k m) := by
  induction n with
  | zero => simp [axisWalk]
  | succ n ih => rw [axisWalk, List.getLast?_cons, ih, Option.getD_some]

private lemma axisWalk_chain (k : Fin d) (m : ℤ) (n : ℕ) : (axisWalk k m n).IsChain Adj := by
  induction n with
  | zero => exact List.isChain_singleton _
  | succ n ih =>
    refine List.IsChain.cons ih fun y hy => ?_
    rw [axisWalk_head, Option.mem_def, Option.some_inj] at hy
    subst hy
    rw [← add_assoc]
    exact adj_single_succ k _

private lemma mem_axisWalk {k : Fin d} {m : ℤ} {n : ℕ} {x : Site d} (hx : x ∈ axisWalk k m n) :
    ∃ t : ℕ, t ≤ n ∧ x = Pi.single k (m + t) := by
  induction n with
  | zero =>
    simp only [axisWalk, List.mem_singleton] at hx
    exact ⟨0, le_rfl, by simp [hx]⟩
  | succ n ih =>
    simp only [axisWalk, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨n + 1, le_rfl, by push_cast; rfl⟩
    · obtain ⟨t, ht, rfl⟩ := ih hx
      exact ⟨t, by omega, rfl⟩

/-- The staircase from `(L - n) e_k + n e_i` to `L e_k`, alternating the steps `-e_i` and
`+e_k`. -/
private def stairWalk (k i : Fin d) (L : ℤ) : ℕ → List (Site d)
  | 0 => [Pi.single k L]
  | n + 1 => (Pi.single k (L - ((n : ℤ) + 1)) + Pi.single i ((n : ℤ) + 1)) ::
      (Pi.single k (L - ((n : ℤ) + 1)) + Pi.single i (n : ℤ)) :: stairWalk k i L n

private lemma stairWalk_head (k i : Fin d) (L : ℤ) (n : ℕ) :
    (stairWalk k i L n).head? = some (Pi.single k (L - n) + Pi.single i (n : ℤ)) := by
  cases n with
  | zero => simp [stairWalk]
  | succ n => simp [stairWalk]

private lemma stairWalk_last (k i : Fin d) (L : ℤ) (n : ℕ) :
    (stairWalk k i L n).getLast? = some (Pi.single k L) := by
  induction n with
  | zero => simp [stairWalk]
  | succ n ih => rw [stairWalk, List.getLast?_cons_cons, List.getLast?_cons, ih, Option.getD_some]

private lemma stairWalk_chain (k i : Fin d) (L : ℤ) (n : ℕ) : (stairWalk k i L n).IsChain Adj := by
  induction n with
  | zero => exact List.isChain_singleton _
  | succ n ih =>
    rw [stairWalk, List.isChain_cons_cons]
    constructor
    · rw [adj_comm, Pi.single_add, ← add_assoc]
      exact adj_add_single _ _
    · refine List.IsChain.cons ih fun y hy => ?_
      rw [stairWalk_head, Option.mem_def, Option.some_inj] at hy
      subst hy
      rw [show L - (n : ℤ) = L - ((n : ℤ) + 1) + 1 by ring, Pi.single_add, add_right_comm]
      exact adj_add_single _ _

private lemma mem_stairWalk {k i : Fin d} {L : ℤ} {n : ℕ} (hn : (n : ℤ) ≤ L) {x : Site d}
    (hx : x ∈ stairWalk k i L n) :
    ∃ p q : ℤ, 0 ≤ p ∧ 0 ≤ q ∧ (p + q = L ∨ p + q = L - 1) ∧
      x = Pi.single k p + Pi.single i q := by
  induction n with
  | zero =>
    simp only [stairWalk, List.mem_singleton] at hx
    exact ⟨L, 0, by simpa using hn, le_rfl, Or.inl (add_zero L), by simp [hx]⟩
  | succ n ih =>
    push_cast at hn
    simp only [stairWalk, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨_, _, by omega, by omega, Or.inl (by ring), rfl⟩
    · exact ⟨_, _, by omega, by omega, Or.inr (by ring), rfl⟩
    · exact ih (by omega) hx

/-- The second stage: from `L e_i` by the staircase to `L e_k`, then along the axis to `m e_k`.
(If `i = k` the staircase just oscillates between `L e_k` and `(L-1) e_k`.) -/
private def secondStage (k i : Fin d) (m L : ℤ) : List (Site d) :=
  stairWalk k i L L.toNat ++ axisWalk k m (L - m - 1).toNat

private lemma secondStage_spec (k i : Fin d) (m L : ℤ) (hm : 1 ≤ m) (hL : m + 2 ≤ L) :
    IsWalk (secondStage k i m L) ∧ (secondStage k i m L).head? = some (Pi.single i L) ∧
      (secondStage k i m L).getLast? = some (Pi.single k m) ∧
      ∀ x ∈ secondStage k i m L, (∀ j, 0 ≤ x j) ∧ m ≤ norm1 x ∧ norm1 x ≤ L ∧
        (norm1 x ≤ m → x = Pi.single k m) := by
  have hn₁ : ((L.toNat : ℕ) : ℤ) = L := Int.toNat_of_nonneg (by omega)
  have hn₂ : (((L - m - 1).toNat : ℕ) : ℤ) = L - m - 1 := Int.toNat_of_nonneg (by omega)
  have hhead : (secondStage k i m L).head? = some (Pi.single i L) := by
    rw [secondStage, List.head?_append, stairWalk_head, hn₁, sub_self, Pi.single_zero, zero_add]
    rfl
  refine ⟨⟨fun h => by simp [h] at hhead, ?_⟩, hhead, ?_, ?_⟩
  · refine (stairWalk_chain k i L _).append (axisWalk_chain k m _) fun x hx y hy => ?_
    rw [stairWalk_last, Option.mem_def, Option.some_inj] at hx
    rw [axisWalk_head, Option.mem_def, Option.some_inj, hn₂,
      show m + (L - m - 1) = L - 1 by ring] at hy
    subst hx hy
    have h := adj_single_succ k (L - 1)
    rwa [sub_add_cancel] at h
  · rw [secondStage, List.getLast?_append, axisWalk_last]
    rfl
  · intro x hx
    rw [secondStage, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨p, q, hp, hq, hpq, rfl⟩ := mem_stairWalk (by omega) hx
      rw [norm1_single_add_single k i hp hq]
      exact ⟨fun j => add_nonneg (single_nonneg k hp j) (single_nonneg i hq j), by omega,
        by omega, fun h => by omega⟩
    · obtain ⟨t, ht, rfl⟩ := mem_axisWalk hx
      have ht' : (t : ℤ) ≤ ((L - m - 1).toNat : ℕ) := by exact_mod_cast ht
      have h0 : (0 : ℤ) ≤ t := by positivity
      rw [norm1_single, abs_of_nonneg (by omega)]
      refine ⟨single_nonneg k (by omega), by omega, by omega, fun h => ?_⟩
      rw [show (t : ℤ) = 0 by omega, add_zero]

/-! ### Entering the annulus -/

/-- The inward step of `a` in a coordinate `j` with `a_j ≠ 0`. -/
private lemma inward_step (a : Site d) (j : Fin d) (hj : a j ≠ 0) :
    Adj a (Function.update a j (a j - Int.sign (a j))) ∧
      norm1 (Function.update a j (a j - Int.sign (a j))) = norm1 a - 1 := by
  have key : |a j - Int.sign (a j)| = |a j| - 1 ∧ |Int.sign (a j)| = 1 := by
    rcases lt_or_gt_of_ne hj with h | h
    · rw [Int.sign_eq_neg_one_of_neg h, abs_of_neg h, abs_of_nonpos (by omega)]
      exact ⟨by ring, by simp⟩
    · rw [Int.sign_eq_one_of_pos h, abs_of_pos h, abs_of_nonneg (by omega)]
      exact ⟨rfl, by simp⟩
  constructor
  · unfold Adj
    rw [dist1_comm, dist1_update_left, dist1_self, sub_self, abs_zero,
      show a j - Int.sign (a j) - a j = -Int.sign (a j) by ring, abs_neg, key.2]
    ring
  · rw [norm1_update, key.1]
    ring

/-- `a ∈ S_r` with `a_i > s ≥ -(r-5)` has a neighbour in `S_{r-1}` whose `i`-th coordinate
exceeds `s`. -/
private lemma enter_annulus (r s : ℤ) (a : Site d) (i : Fin d) (ha : norm1 a = r)
    (hs : |s| ≤ r - 5) (hsa : s < a i) : ∃ a', Adj a a' ∧ norm1 a' = r - 1 ∧ s < a' i := by
  rw [abs_le] at hs
  by_cases h : ∃ j, j ≠ i ∧ a j ≠ 0
  · obtain ⟨j, hji, hj⟩ := h
    obtain ⟨h1, h2⟩ := inward_step a j hj
    refine ⟨_, h1, by rw [h2, ha], ?_⟩
    rw [Function.update_of_ne (Ne.symm hji)]
    exact hsa
  · push Not at h
    have hai : |a i| = r := by
      rw [← ha]
      unfold norm1
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [h j hj, abs_zero]) (by simp)]
    have hai' : a i = r := by
      rcases abs_cases (a i) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    obtain ⟨h1, h2⟩ := inward_step a i (by omega)
    refine ⟨_, h1, by rw [h2, ha], ?_⟩
    rw [Function.update_self, hai', Int.sign_eq_one_of_pos (by omega)]
    omega

/-! ### The two kinds of sites -/

/-- Sites of the first kind: `x_i ≥ s + 1` and `|x| ≥ r - 2`. -/
private def KindA (r s : ℤ) (i : Fin d) (x : Site d) : Prop := s + 1 ≤ x i ∧ r - 2 ≤ norm1 x

/-- Sites of the second kind: nonnegative coordinates, `|x| ≥ m`, and `|x| ≤ r - 4` unless
`x = (r - 3) e_i`. -/
private def KindB (m r : ℤ) (i : Fin d) (x : Site d) : Prop :=
  (∀ j, 0 ≤ x j) ∧ m ≤ norm1 x ∧ (norm1 x ≤ r - 4 ∨ x = Pi.single i (r - 3))

/-- A site of either kind for `s` and the negative of a site of either kind for `-s` are at
distance at least `2`. -/
private lemma kind_sep {m r s : ℤ} {i : Fin d} (hm : 1 ≤ m) (hs : |s| ≤ r - 5) {x z : Site d}
    (hx : KindA r s i x ∨ KindB m r i x) (hz : KindA r (-s) i z ∨ KindB m r i z) :
    2 ≤ dist1 x (-z) := by
  rw [abs_le] at hs
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2, hx3⟩ <;> rcases hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2, hz3⟩
  · have h := abs_sub_apply_le_dist1 x (-z) i
    rw [Pi.neg_apply, sub_neg_eq_add, abs_of_nonneg (by omega)] at h
    omega
  · rcases hz3 with hz3 | rfl
    · have h := abs_norm1_sub_le_dist1 x (-z)
      rw [norm1_neg, abs_of_nonneg (by omega)] at h
      omega
    · have h := abs_sub_apply_le_dist1 x (-(Pi.single i (r - 3))) i
      rw [Pi.neg_apply, Pi.single_eq_same, sub_neg_eq_add, abs_of_nonneg (by omega)] at h
      omega
  · rcases hx3 with hx3 | rfl
    · have h := abs_norm1_sub_le_dist1 x (-z)
      rw [norm1_neg, abs_sub_comm, abs_of_nonneg (by omega)] at h
      omega
    · have h := abs_sub_apply_le_dist1 (Pi.single i (r - 3)) (-z) i
      rw [Pi.neg_apply, Pi.single_eq_same, sub_neg_eq_add, abs_of_nonneg (by omega)] at h
      omega
  · have h : dist1 x (-z) = norm1 x + norm1 z := by
      unfold dist1
      rw [sub_neg_eq_add]
      exact norm1_add_of_nonneg hx1 hz1
    omega

/-! ### One half of the construction -/

private lemma getLast?_cons_of_getLast? {x z : Site d} {l : List (Site d)}
    (h : l.getLast? = some z) : (x :: l).getLast? = some z := by
  rw [List.getLast?_cons, h, Option.getD_some]

private lemma getLast?_append_of_getLast? {z : Site d} {l l' : List (Site d)}
    (h : l'.getLast? = some z) : (l ++ l').getLast? = some z := by
  rw [List.getLast?_append, h]
  rfl

/-- The red walk of Lemma 3.1 when `a_i > s`: from `a` to `m e_1`, with all sites other than `a` in
`B_{r-1}`, only the last site in `B_m`, and every site of one of the two kinds. -/
private lemma half_walk (hd : 2 ≤ d) (m r : ℤ) (hm : 1 ≤ m) (hr : m + 10 ≤ r) (a : Site d)
    (ha : norm1 a = r) (i : Fin d) (s : ℤ) (hs : |s| ≤ r - 5) (hsa : s < a i) :
    ∃ P : List (Site d), IsWalk P ∧ P.head? = some a ∧ P.getLast? = some (m • e1) ∧
      (∀ x ∈ P, x ≠ a → norm1 x ≤ r - 1) ∧ (∀ x ∈ P, norm1 x ≤ m → x = m • e1) ∧
      ∀ x ∈ P, KindA r s i x ∨ KindB m r i x := by
  have hs' := abs_le.1 hs
  -- entering the annulus
  obtain ⟨a', haa', ha'n, ha'i⟩ := enter_annulus r s a i ha hs hsa
  -- crossing the half annulus `A_+` (Lemma 2.3 with `n = r - 2`)
  have hA := two_layers hd (r - 2) (by omega) i s (by omega)
  obtain ⟨P₁, hP₁, hP₁h, hP₁l, hP₁m⟩ := hA.2 a' ⟨Or.inr (by omega), ha'i⟩ _ hA.1
  rw [smul_single_one] at hP₁l
  -- the second stage
  set k : Fin d := ⟨0, by omega⟩
  have he1 : (m • e1 : Site d) = Pi.single k m := by
    rw [e1_eq_single (by omega), smul_single_one]
  obtain ⟨hQw, hQh, hQl, hQm⟩ := secondStage_spec k i m (r - 4) hm (by omega)
  set Q := secondStage k i m (r - 4)
  have hc : norm1 (Pi.single i (r - 3) : Site d) = r - 3 := by
    rw [norm1_single, abs_of_nonneg (by omega)]
  refine ⟨a :: (P₁ ++ Pi.single i (r - 3) :: Q), ⟨List.cons_ne_nil _ _, ?_⟩, rfl, ?_, ?_, ?_, ?_⟩
  · refine List.IsChain.cons (List.IsChain.append hP₁.1.2 (List.IsChain.cons hQw.2 ?_) ?_) ?_
    · intro y hy
      rw [hQh, Option.mem_def, Option.some_inj] at hy
      subst hy
      have h := adj_single_succ i (r - 4)
      rwa [show r - 4 + 1 = r - 3 by ring] at h
    · intro x hx y hy
      rw [hP₁l, Option.mem_def, Option.some_inj] at hx
      rw [List.head?_cons, Option.mem_def, Option.some_inj] at hy
      subst hx hy
      have h := adj_single_succ i (r - 3)
      rwa [show r - 3 + 1 = r - 2 by ring] at h
    · intro y hy
      rw [List.head?_append, hP₁h, Option.mem_def] at hy
      simp only [Option.some_or, Option.some_inj] at hy
      subst hy
      exact haa'
  · rw [he1]
    exact getLast?_cons_of_getLast? (getLast?_append_of_getLast? (getLast?_cons_of_getLast? hQl))
  · intro x hx hxa
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | rfl | hx
    · exact absurd rfl hxa
    · rcases (hP₁m x hx).1 with h | h <;> omega
    · omega
    · have := (hQm x hx).2.2.1
      omega
  · intro x hx hxm
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | rfl | hx
    · omega
    · rcases (hP₁m x hx).1 with h | h <;> omega
    · omega
    · rw [he1]
      exact (hQm x hx).2.2.2 hxm
  · intro x hx
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | rfl | hx
    · exact Or.inl ⟨by omega, by omega⟩
    · obtain ⟨h1, h2⟩ := hP₁m x hx
      exact Or.inl ⟨by omega, by rcases h1 with h | h <;> omega⟩
    · exact Or.inr ⟨single_nonneg i (by omega), by omega, Or.inr rfl⟩
    · obtain ⟨h1, h2, h3, -⟩ := hQm x hx
      exact Or.inr ⟨h1, h2, Or.inl h3⟩

/-! ### Lemma 3.1 -/

/-- Lemma 3.1 in the case `a_i > s > g_i`, where the red walk ends at `m e_1`. -/
private lemma lemma_3_1_of_lt (hd : 2 ≤ d) (m r : ℤ) (hm : 1 ≤ m) (hr : m + 10 ≤ r)
    (a g : Site d) (ha : norm1 a = r) (hg : norm1 g = r) (i : Fin d) (s : ℤ) (hs : |s| ≤ r - 5)
    (hgs : g i < s) (hsa : s < a i) :
    ∃ Pa Pg : List (Site d), IsWalk Pa ∧ IsWalk Pg ∧ Pa.head? = some a ∧ Pg.head? = some g ∧
      Pa.getLast? = some (m • e1) ∧ Pg.getLast? = some (-(m • e1)) ∧
      (∀ x ∈ Pa, x ≠ a → norm1 x ≤ r - 1) ∧ (∀ x ∈ Pg, x ≠ g → norm1 x ≤ r - 1) ∧
      (∀ x ∈ Pa, norm1 x ≤ m → Pa.getLast? = some x) ∧
      (∀ x ∈ Pg, norm1 x ≤ m → Pg.getLast? = some x) ∧
      (∀ x ∈ Pa, ∀ y ∈ Pg, x ≠ y ∧ ¬ Adj x y) := by
  obtain ⟨Pa, hPa, hPah, hPal, hPar, hPam, hPak⟩ := half_walk hd m r hm hr a ha i s hs hsa
  obtain ⟨P', hP', hP'h, hP'l, hP'r, hP'm, hP'k⟩ :=
    half_walk hd m r hm hr (-g) (by rw [norm1_neg, hg]) i (-s) (by rw [abs_neg]; exact hs)
      (by rw [Pi.neg_apply]; omega)
  refine ⟨Pa, P'.map Neg.neg, hPa, ⟨?_, ?_⟩, hPah, ?_, hPal, ?_, hPar, ?_, ?_, ?_, ?_⟩
  · simpa using hP'.1
  · exact List.isChain_map_of_isChain _ (fun x y h => (adj_neg_neg x y).2 h) hP'.2
  · rw [List.head?_map, hP'h]
    simp
  · rw [List.getLast?_map, hP'l]
    rfl
  · intro y hy hyg
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    rw [norm1_neg]
    exact hP'r z hz fun h => hyg (by rw [h, neg_neg])
  · intro x hx hxm
    rw [hPam x hx hxm, hPal]
  · intro y hy hym
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    rw [norm1_neg] at hym
    rw [hP'm z hz hym, List.getLast?_map, hP'l]
    rfl
  · intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have h := kind_sep hm hs (hPak x hx) (hP'k z hz)
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · rw [h', dist1_self] at h
      omega
    · unfold Adj at h'
      omega

/-- **Lemma 3.1.** Let `d ≥ 2`, `m ≥ 1`, `r ≥ m + 10`, and let `a, g ∈ S_r` be separated. Then there
are a red walk `Pa` starting at `a` and a green walk `Pg` starting at `g` such that one ends at
`m e_1` and the other at `-m e_1`; all their sites other than `a` and `g` lie in `B_{r-1}`; all their
sites other than the two end sites lie outside `B_m`; and no red site equals or is adjacent to a
green site. -/
theorem lemma_3_1 (hd : 2 ≤ d) (m r : ℤ) (hm : 1 ≤ m) (hr : m + 10 ≤ r) (a g : Site d)
    (ha : norm1 a = r) (hg : norm1 g = r) (hsep : Separated 0 r a g) :
    ∃ Pa Pg : List (Site d), IsWalk Pa ∧ IsWalk Pg ∧ Pa.head? = some a ∧ Pg.head? = some g ∧
      ((Pa.getLast? = some (m • e1) ∧ Pg.getLast? = some (-(m • e1))) ∨
        (Pa.getLast? = some (-(m • e1)) ∧ Pg.getLast? = some (m • e1))) ∧
      (∀ x ∈ Pa, x ≠ a → norm1 x ≤ r - 1) ∧ (∀ x ∈ Pg, x ≠ g → norm1 x ≤ r - 1) ∧
      (∀ x ∈ Pa, norm1 x ≤ m → Pa.getLast? = some x) ∧
      (∀ x ∈ Pg, norm1 x ≤ m → Pg.getLast? = some x) ∧
      (∀ x ∈ Pa, ∀ y ∈ Pg, x ≠ y ∧ ¬ Adj x y) := by
  obtain ⟨i, s, hs, hsep⟩ := hsep
  simp only [Pi.zero_apply, sub_zero] at hsep
  rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨Pg, Pa, hPg, hPa, hPgh, hPah, hPgl, hPal, hPgr, hPar, hPgm, hPam, hc⟩ :=
      lemma_3_1_of_lt hd m r hm hr g a hg ha i s hs h1 h2
    exact ⟨Pa, Pg, hPa, hPg, hPah, hPgh, Or.inr ⟨hPal, hPgl⟩, hPar, hPgr, hPam, hPgm,
      fun x hx y hy => ⟨(hc y hy x hx).1.symm, fun h => (hc y hy x hx).2 (adj_comm.1 h)⟩⟩
  · obtain ⟨Pa, Pg, hPa, hPg, hPah, hPgh, hPal, hPgl, hPar, hPgr, hPam, hPgm, hc⟩ :=
      lemma_3_1_of_lt hd m r hm hr a g ha hg i s hs h1 h2
    exact ⟨Pa, Pg, hPa, hPg, hPah, hPgh, Or.inl ⟨hPal, hPgl⟩, hPar, hPgr, hPam, hPgm, hc⟩

end BBR
