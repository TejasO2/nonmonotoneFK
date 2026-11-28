import BBR.MainCase

/-!
# Theorem 2.13, Case 3 (`|v| ≥ L - K - 10`)

We follow [BBR, pp. 11–12], with `r` replaced by `K`. No enhancement sees `v`, so every crossing
of `E(ω ∪ {v}, α)` passes through `v`; cutting a crossing at its first site on `S_L` shows
`|v| ≤ L`. Choose `w` with `|w| = L - K - 20` and `|v - w| = |v| - |w| ≤ K + 20`, and put
`Ω' = B_{K+30}(w)`, in which no enhancement reads or writes (Lemma 2.4). Let `u` be the first
site in `Ω'` of a crossing `Q` of `E(ω ∪ {v}, α)` cut at `S_L`. Then `|u - w| = K + 30`, `u` comes
before `v` on `Q` (so `|u| < L`) and `u ∈ ω`. Replace `ω ∩ Ω'` by a path `P'` from `u` to `S_L`
through `w` (`exists_new_path`). In the new state `w` is p-pivotal: `Q` up to `u` followed by `P'`
is a crossing, and a crossing avoiding `w` uses no site of `Ω'` other than `u`, so it would be a
crossing of `E(ω \ {v}, α)`. Proposition 2.12 at `w` concludes.

The crossing `Q` is used directly instead of the deletion step (Lemma 2.5): the site `u ∈ ω` and
the p-pivotality of `v` in `(ω, α)` already give the contradiction. This also covers `|v| = L`,
where no ball around `v` lies inside `B_{L-1}`.
-/

namespace BBR

variable {d : ℕ}

/-- If the first site of a walk lies outside `X`, and every site of the walk adjacent to a site of
`X` lies in `X`, then the walk avoids `X`. -/
private theorem avoid_of_closed {X : Set (Site d)} :
    ∀ {Q : List (Site d)}, Q.IsChain Adj → (∀ x ∈ Q.head?, x ∉ X) →
      (∀ x ∈ X, ∀ y ∈ Q, Adj y x → y ∈ X) → ∀ x ∈ Q, x ∉ X
  | [], _, _, _ => by simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  | [a], _, h0, _ => by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, List.head?_cons,
      Option.mem_def, Option.some.injEq, forall_eq'] using h0
  | a :: b :: l, hc, h0, hcl => by
    rw [List.isChain_cons_cons] at hc
    have ha : a ∉ X := h0 a rfl
    have hb : b ∉ X := fun hb => ha (hcl b hb a (by simp only [List.mem_cons, true_or]) hc.1)
    have ih := avoid_of_closed hc.2
      (by simpa only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq'] using hb)
      (fun x hx y hy hxy => hcl x hx y (List.mem_cons_of_mem _ hy) hxy)
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha
    · exact ih x hx

/-- A path whose end sites lie outside `X` avoids `X` if every site of the path adjacent to a site
of `X` lies in `X` or equals a given site `u ∉ X`: the path would have to enter and leave `X`
through `u`, visiting `u` twice. -/
private theorem avoid_of_closed_except {X : Set (Site d)} {u : Site d} {Q : List (Site d)}
    (hc : Q.IsChain Adj) (hnd : Q.Nodup) (huX : u ∉ X)
    (h0 : ∀ x ∈ Q.head?, x ∉ X) (h1 : ∀ x ∈ Q.getLast?, x ∉ X)
    (hcl : ∀ x ∈ X, ∀ y ∈ Q, Adj y x → y ∈ X ∨ y = u) : ∀ x ∈ Q, x ∉ X := by
  by_cases hu : u ∈ Q
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hu
    have hnd' := List.nodup_append.1 hnd
    have hus : u ∉ s := fun h => hnd'.2.2 u h u (by simp only [List.mem_cons, true_or]) rfl
    have hut : u ∉ t := (List.nodup_cons.1 hnd'.2.1).1
    have hs : ∀ x ∈ s, x ∉ X := by
      refine avoid_of_closed hc.left_of_append ?_ ?_
      · intro x hx
        apply h0 x
        rw [List.head?_append, hx]
        rfl
      · intro x hx y hy hxy
        have hy' : y ∈ s ++ u :: t := List.mem_append_left _ hy
        exact (hcl x hx y hy' hxy).resolve_right (fun h => hus (h ▸ hy))
    have ht : ∀ x ∈ t.reverse, x ∉ X := by
      refine avoid_of_closed ?_ ?_ ?_
      · rw [List.isChain_reverse]
        exact (hc.right_of_append.tail).imp (fun a b h => adj_comm.1 h)
      · intro x hx
        apply h1 x
        rw [List.head?_reverse] at hx
        rw [List.getLast?_append, List.getLast?_cons, hx]
        rfl
      · intro x hx y hy hxy
        rw [List.mem_reverse] at hy
        have hy' : y ∈ s ++ u :: t := List.mem_append_right _ (List.mem_cons_of_mem _ hy)
        exact (hcl x hx y hy' hxy).resolve_right (fun h => hut (h ▸ hy))
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hs x hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact huX
      · exact ht x (List.mem_reverse.2 hx)
  · exact avoid_of_closed hc h0
      (fun x hx y hy hxy => (hcl x hx y hy hxy).resolve_right (fun h => hu (h ▸ hy)))

/-- A crossing can be cut at its first site on `S_L`: there is a walk from `0` to a site of norm `L`
in `A` all of whose sites have norm at most `L`, and less than `L` except for the last one. -/
private theorem exists_crossing_walk_lt {A : Set (Site d)} {L : ℕ} (hL : 0 < L)
    (h : Crosses L A) :
    ∃ Q : List (Site d), IsWalk Q ∧ Q.head? = some 0 ∧
      (∃ y, Q.getLast? = some y ∧ norm1 y = L) ∧ (∀ x ∈ Q, x ∈ A) ∧
      (∀ (j : ℕ) (hj : j + 1 < Q.length), norm1 Q[j] < L) ∧ (∀ x ∈ Q, norm1 x ≤ L) := by
  classical
  obtain ⟨y, hy, P, hP, hh, hl, hA⟩ := h
  rw [mem_sphere, dist1_zero_right] at hy
  have hne : P ≠ [] := hP.1.1
  have hlen : 0 < P.length := List.length_pos_iff.2 hne
  rw [List.getLast?_eq_getElem?] at hl
  rw [List.head?_eq_getElem?] at hh
  have hP0 : P[0] = 0 := by
    rw [List.getElem?_eq_getElem hlen] at hh
    exact Option.some_inj.1 hh
  have hPl : P[P.length - 1] = y := by
    rw [List.getElem?_eq_getElem (by omega)] at hl
    exact Option.some_inj.1 hl
  have hex : ∃ k, ∃ hk : k < P.length, (L : ℤ) ≤ norm1 P[k] :=
    ⟨P.length - 1, by omega, by rw [hPl, hy]⟩
  obtain ⟨k, ⟨hk, hkL⟩, hmin⟩ : ∃ k, (∃ hk : k < P.length, (L : ℤ) ≤ norm1 P[k]) ∧
      ∀ j (hj : j < P.length), j < k → norm1 P[j] < L := by
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    intro j hj hjk
    have := Nat.find_min hex hjk
    push Not at this
    exact this hj
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      rw [hP0, norm1_zero] at hkL
      omega
    · exact ⟨k - 1, by omega⟩
  have hkle : norm1 P[k + 1] ≤ L := by
    have hadj := hP.1.2.getElem k hk
    have h1 := hmin k (by omega) (by omega)
    have h2 := adj_layer hadj 0
    simp only [dist1_zero_right] at h2
    omega
  refine ⟨P.take (k + 1 + 1), ⟨?_, hP.1.2.take _⟩, ?_, ⟨P[k + 1], ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [ne_eq, List.take_eq_nil_iff, Nat.add_eq_zero_iff, one_ne_zero, and_false, and_self,
      hne, or_self, not_false_eq_true]
  · rw [List.head?_take, ite_eq_right_iff.2 (fun h => absurd h (by omega)), List.head?_eq_getElem?,
      List.getElem?_eq_getElem hlen, hP0]
  · rw [List.getLast?_eq_getElem?, List.length_take, min_eq_left (by omega)]
    simp only [add_tsub_cancel_right, lt_add_iff_pos_right, Order.lt_one_iff,
      List.getElem?_take_of_lt, getElem?_eq_some_getElem_iff]
  · omega
  · intro x hx
    exact hA x (List.mem_of_mem_take hx)
  · intro j hj
    rw [List.length_take, min_eq_left (by omega)] at hj
    rw [List.getElem_take]
    exact hmin j (by omega) (by omega)
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_take, min_eq_left (by omega)] at hj
    rw [List.getElem_take]
    rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
    · exact (hmin j (by omega) hjk).le
    · have : j = k + 1 := by omega
      subst this
      exact hkle

/-- Moving towards the origin one coordinate step at a time: a site of norm `t + n` is at distance
exactly `n` from some site of norm `t`. -/
private theorem exists_closer (t : ℤ) (ht : 0 ≤ t) :
    ∀ (n : ℕ) (x : Site d), norm1 x = t + n → ∃ y : Site d, norm1 y = t ∧ dist1 x y = n
  | 0, x, hx => ⟨x, by simpa only [CharP.cast_eq_zero, add_zero] using hx,
      by simp only [dist1_self, CharP.cast_eq_zero]⟩
  | n + 1, x, hx => by
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra h
      push Not at h
      have : x = 0 := funext h
      subst this
      rw [norm1_zero] at hx
      push_cast at hx
      omega
    obtain ⟨s, hs, hxs⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ |x j - s| = |x j| - 1 := by
      rcases lt_or_gt_of_ne hj with h | h
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [abs_of_neg h, abs_of_nonpos (by omega)]
        ring
      · refine ⟨1, Or.inl rfl, ?_⟩
        rw [abs_of_pos h, abs_of_nonneg (by omega)]
    have hx' : norm1 (Function.update x j (x j - s)) = t + n := by
      rw [norm1_update, hxs, hx]
      push_cast
      ring
    have hxx' : dist1 x (Function.update x j (x j - s)) = 1 := by
      rw [dist1_comm, dist1_update_left, dist1_self]
      rcases hs with rfl | rfl
      · simp only [sub_self, abs_zero, sub_sub_cancel_left, Int.reduceNeg, abs_neg, abs_one,
          zero_add]
      · simp only [sub_self, abs_zero, Int.reduceNeg, sub_neg_eq_add, add_sub_cancel_left, abs_one,
          zero_add]
    obtain ⟨y, hy, hdy⟩ := exists_closer t ht n _ hx'
    refine ⟨y, hy, ?_⟩
    have h1 := dist1_triangle x (Function.update x j (x j - s)) y
    have h2 := abs_norm1_sub_le_dist1 x y
    rw [hx, hy] at h2
    rw [hxx', hdy] at h1
    push_cast at h1 h2 ⊢
    rw [abs_le] at h2
    omega

/-- The box of sites lying coordinatewise between `a` and `b`. -/
private def box (a b : Site d) : Set (Site d) :=
  {z | ∀ j, min (a j) (b j) ≤ z j ∧ z j ≤ max (a j) (b j)}

private theorem containsPath_box (a b : Site d) : ContainsPath (box a b) a b := by
  obtain ⟨P, hP, hh, hl, -, hb⟩ := exists_monotone_path a b
  exact ⟨P, hP, hh, hl, fun z hz => hb z hz⟩

/-- A site in the box spanned by `a` and `b` lies on a geodesic from `a` to `b`. -/
private theorem dist1_add_of_mem_box {a b x : Site d} (hx : x ∈ box a b) :
    dist1 a x + dist1 x b = dist1 a b := by
  unfold dist1 norm1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply]
  obtain ⟨h1, h2⟩ := hx j
  rcases abs_cases (a j - x j) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
    rcases abs_cases (x j - b j) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rcases abs_cases (a j - b j) with ⟨e3, _⟩ | ⟨e3, _⟩ <;> omega

/-- One coordinate of the two halves of the first segment: `c = max (min p q) (min 0 (max p q))` is
the point of the interval between `p` and `q` closest to `0`. Between `p` and `c` the absolute
value is at most `|p|`; between `c` and `q` it is at most `|q|`. -/
private theorem clamp_left (p q z : ℤ)
    (h1 : min p (max (min p q) (min 0 (max p q))) ≤ z)
    (h2 : z ≤ max p (max (min p q) (min 0 (max p q)))) :
    |z| ≤ |p| ∧ min p q ≤ z ∧ z ≤ max p q := by
  refine ⟨?_, by omega, by omega⟩
  rcases abs_cases z with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases p with ⟨e2, _⟩ | ⟨e2, _⟩ <;> omega

private theorem clamp_right (p q z : ℤ)
    (h1 : min (max (min p q) (min 0 (max p q))) q ≤ z)
    (h2 : z ≤ max (max (min p q) (min 0 (max p q))) q) :
    |z| ≤ |q| ∧ min p q ≤ z ∧ z ≤ max p q := by
  refine ⟨?_, by omega, by omega⟩
  rcases abs_cases z with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases q with ⟨e2, _⟩ | ⟨e2, _⟩ <;> omega

/-- The path `P'` of Case 3: from `u` (with `|u - w| = K + 30`, `|u| < L`) to `S_L` through `w`
(with `|w| = L - K - 20`). It is given by a first segment `F` (from `u` to a neighbour of `w`),
the site `w`, and a second segment `S` (from a neighbour of `w` to a site `z` of `S_L`). No site
of `F` is adjacent to a site of `S`, all sites other than `u` lie in `B_{K+29}(w)`, and the sites
of `F` have norm less than `L`. The first segment runs inwards from `u` to the site `c` of the box
spanned by `u` and `w - εe_i` nearest to the origin, then outwards to `w - εe_i`; the second
segment is straight, `w + εe_i, …, w + (K + 20)εe_i`. -/
private theorem exists_new_path (u w : Site d) (K L : ℤ) (hK : 0 ≤ K)
    (hw : norm1 w = L - K - 20) (hu : dist1 u w = K + 30) (huL : norm1 u < L) :
    ∃ (F S : Set (Site d)) (z : Site d), norm1 z = L ∧ ContainsPath (F ∪ insert w S) u z ∧
      (∀ x ∈ F, ∀ y ∈ S, ¬ Adj x y) ∧ (∀ x ∈ F, x ≠ u → dist1 x w ≤ K + 29) ∧
      (∀ x ∈ S, dist1 x w ≤ K + 29) ∧ (∀ x ∈ F, norm1 x < L) := by
  -- a coordinate `i` and a sign `ε` such that the last step `w - ε e_i → w` increases the norm
  obtain ⟨i, ε, hε, hεw, hεu⟩ : ∃ (i : Fin d) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ 1 ≤ ε * w i ∧
      1 ≤ ε * (w i - u i) := by
    by_contra h
    push Not at h
    have hsum : dist1 u w = norm1 u - norm1 w := by
      unfold dist1 norm1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.sub_apply]
      have h1 := h j 1 (Or.inl rfl)
      have h2 := h j (-1) (Or.inr rfl)
      rcases abs_cases (u j - w j) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
        rcases abs_cases (u j) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
        rcases abs_cases (w j) with ⟨e3, _⟩ | ⟨e3, _⟩ <;> omega
    omega
  have hε1 : |ε| = 1 := by
    rcases hε with rfl | rfl
    · simp only [abs_one]
    · simp only [Int.reduceNeg, abs_neg, abs_one]
  -- `t = w - ε e_i`, the turning point `c`, and the end `z = w + (K + 20) ε e_i` on `S_L`
  set t : Site d := Function.update w i (w i - ε) with ht
  set z : Site d := Function.update w i (w i + ε * (K + 20)) with hz
  have ht_i : t i = w i - ε := by simp only [ht, Function.update_self]
  have ht_j : ∀ j, j ≠ i → t j = w j := fun j hj => by rw [ht, Function.update_of_ne hj]
  have hz_i : z i = w i + ε * (K + 20) := by simp only [hz, Function.update_self]
  have hz_j : ∀ j, j ≠ i → z j = w j := fun j hj => by rw [hz, Function.update_of_ne hj]
  let c : Site d := fun j => max (min (u j) (t j)) (min 0 (max (u j) (t j)))
  let F : Set (Site d) := box u c ∪ box c t
  let S : Set (Site d) := box w z \ {w}
  have hF_ut : ∀ x ∈ F, x ∈ box u t := by
    rintro x (hx | hx) j
    · exact (clamp_left (u j) (t j) (x j) (hx j).1 (hx j).2).2
    · exact (clamp_right (u j) (t j) (x j) (hx j).1 (hx j).2).2
  have hut_w : ∀ x ∈ box u t, x ∈ box u w := by
    intro x hx j
    obtain ⟨h1, h2⟩ := hx j
    by_cases hj : j = i
    · subst hj
      rw [ht_i] at h1 h2
      rcases hε with rfl | rfl <;> constructor <;> omega
    · rw [ht_j j hj] at h1 h2
      exact ⟨h1, h2⟩
  have hF_i : ∀ x ∈ F, ε * (x i - w i) ≤ -1 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hF_ut x hx i
    rw [ht_i] at h1 h2
    rcases hε with rfl | rfl <;> omega
  have hS_i : ∀ y ∈ S, 1 ≤ ε * (y i - w i) := by
    rintro y ⟨hy, hyw⟩
    have hyi : y i ≠ w i := by
      intro h
      apply hyw
      funext j
      by_cases hj : j = i
      · subst hj
        exact h
      · obtain ⟨h1, h2⟩ := hy j
        rw [hz_j j hj] at h1 h2
        omega
    obtain ⟨h1, h2⟩ := hy i
    rw [hz_i] at h1 h2
    rcases hε with rfl | rfl <;> omega
  refine ⟨F, S, z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `|z| = L`
    rw [hz, norm1_update]
    rcases hε with rfl | rfl
    · rw [abs_of_pos (by omega), abs_of_nonneg (by omega)]
      linarith
    · rw [abs_of_neg (by omega), abs_of_nonpos (by omega)]
      linarith
  · -- the path
    have hsub1 : box u c ⊆ F ∪ insert w S := fun x hx => Or.inl (Or.inl hx)
    have hsub2 : box c t ⊆ F ∪ insert w S := fun x hx => Or.inl (Or.inr hx)
    have hsub3 : box w z ⊆ F ∪ insert w S := fun x hx => by
      by_cases h : x = w
      · exact Or.inr (Set.mem_insert_iff.2 (Or.inl h))
      · exact Or.inr (Set.mem_insert_iff.2 (Or.inr ⟨hx, h⟩))
    have htw : Adj t w := by
      show dist1 t w = 1
      rw [ht, dist1_update_left, dist1_self]
      rcases hε with rfl | rfl
      · simp only [sub_self, abs_zero, sub_sub_cancel_left, Int.reduceNeg, abs_neg, abs_one,
          zero_add]
      · simp only [sub_self, abs_zero, Int.reduceNeg, sub_neg_eq_add, add_sub_cancel_left, abs_one,
          zero_add]
    refine (((containsPath_box u c).mono hsub1).trans ((containsPath_box c t).mono hsub2)).trans ?_
    exact (containsPath_of_adj (hsub2 (containsPath_box c t).mem_right)
      (hsub3 (containsPath_box w z).mem_left) htw).trans ((containsPath_box w z).mono hsub3)
  · -- no site of `F` is adjacent to a site of `S`
    intro x hx y hy hxy
    have h1 := hF_i x hx
    have h2 := hS_i y hy
    have h3 := abs_sub_apply_le_dist1 x y i
    rw [show dist1 x y = 1 from hxy, abs_le] at h3
    rcases hε with rfl | rfl <;> omega
  · -- distances to `w` along `F`
    intro x hx hxu
    have h1 := dist1_add_of_mem_box (hut_w x (hF_ut x hx))
    have h2 : dist1 u x ≠ 0 := fun h => hxu ((dist1_eq_zero_iff u x).1 h).symm
    have h3 := dist1_nonneg u x
    omega
  · -- distances to `w` along `S`
    rintro x ⟨hx, -⟩
    have h1 := dist1_add_of_mem_box hx
    have h2 := dist1_nonneg x z
    have h3 : dist1 x w = dist1 w x := dist1_comm x w
    have h4 : dist1 w z = K + 20 := by
      rw [dist1_comm, hz, dist1_update_left, dist1_self, sub_self, abs_zero,
        show w i + ε * (K + 20) - w i = ε * (K + 20) by ring, abs_mul, hε1,
        abs_of_nonneg (by omega)]
      ring
    omega
  · -- norms along `F`
    rintro x (hx | hx)
    · have : norm1 x ≤ norm1 u := by
        unfold norm1
        exact Finset.sum_le_sum fun j _ => (clamp_left (u j) (t j) (x j) (hx j).1 (hx j).2).1
      omega
    · have h1 : norm1 x ≤ norm1 t := by
        unfold norm1
        exact Finset.sum_le_sum fun j _ => (clamp_right (u j) (t j) (x j) (hx j).1 (hx j).2).1
      have h2 : norm1 t = norm1 w - 1 := by
        rw [ht, norm1_update]
        rcases hε with rfl | rfl
        · rw [abs_of_pos (by omega), abs_of_nonneg (by omega)]
          ring
        · rw [abs_of_neg (by omega), abs_of_nonpos (by omega)]
          ring
      omega

/-- **Theorem 2.13, Case 3** (cf. [BBR, pp. 11–12]). With `ρ₀`, `K`, `R = 3K + 100`,
`L₀ = 100R` as in (2.2): if `L ≥ L₀`, `v` is p-pivotal for `R_L` in `(ω, α)`, `α ∩ B_R(v) = ∅` and
`|v| ≥ L - K - 10`, then some `c ∈ B_R(v)` is s-pivotal in a state `(ω'', α)` with `ω''` agreeing
with `ω` outside `B_R(v)`. -/
theorem case3 (hd : 2 ≤ d) (E0 : Set (Site d) → Set (Site d)) (rE : ℕ) (hE : HasRange E0 rE)
    (m : ℕ) (ωg : Set (Site d)) (hg : IsGadget E0 rE m ωg) (K : ℕ)
    (hK : CLProperty d (max (2 * d + 1) (max (m + 13) 20)) K)
    (hKρ : max (2 * d + 1) (max (m + 13) 20) + 1 ≤ K)
    (L : ℕ) (hL : 100 * (3 * K + 100) ≤ L) (ω α : Set (Site d)) (v : Site d)
    (hpiv : PPivotal E0 L ω α v) (hα : α ∩ ball v (3 * (K : ℤ) + 100) = ∅)
    (hv : (L : ℤ) - K - 10 ≤ norm1 v) :
    ∃ (ω'' : Set (Site d)) (c : Site d), (∀ x, x ∉ ball v (3 * (K : ℤ) + 100) → (x ∈ ω'' ↔ x ∈ ω)) ∧
      c ∈ ball v (3 * (K : ℤ) + 100) ∧ SPivotal E0 L ω'' α c := by
  classical
  have hrE : rE < m := hg.1
  have hKm : m + 14 ≤ K := by omega
  -- activation sites are far from `v`
  have hfar : ∀ a ∈ α, 3 * (K : ℤ) + 100 < dist1 a v := by
    intro a ha
    by_contra h
    push Not at h
    have : a ∈ α ∩ ball v (3 * (K : ℤ) + 100) := ⟨ha, h⟩
    rw [hα] at this
    exact this
  /- Step 1: `|v| ≤ L`, and `v` lies on a crossing walk cut at its first site on `S_L`. No
  enhancement sees `v`, so every crossing in `E(ω ∪ {v}, α)` passes through `v`. -/
  obtain ⟨Y₀, -, hY₀⟩ := locality E0 rE hE ω α {v} (by
    intro a ha x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [dist1_comm]
    have := hfar a ha
    omega)
  have hE₀ins : enhanced E0 (insert v ω) α = insert v ω ∪ Y₀ := (hY₀ _ (by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    simp only [Set.mem_insert_iff, hx, false_or])).1
  have hE₀del : enhanced E0 (ω \ {v}) α = (ω \ {v}) ∪ Y₀ := (hY₀ _ (by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, hx, not_false_eq_true, and_true])).1
  obtain ⟨Q, hQw, hQh, ⟨y, hQl, hy⟩, hQA, hQlt, hQle⟩ :=
    exists_crossing_walk_lt (by omega) hpiv.1
  have hvQ : v ∈ Q := by
    by_contra hvQ
    apply hpiv.2
    refine ⟨y, by rw [mem_sphere, dist1_zero_right]; exact hy, ?_⟩
    rw [containsPath_iff_walk]
    refine ⟨Q, hQw, hQh, hQl, fun x hx => ?_⟩
    have hxA := hQA x hx
    rw [hE₀ins] at hxA
    rw [hE₀del]
    have hxv : x ≠ v := fun h => hvQ (h ▸ hx)
    rcases hxA with hxA | hxA
    · exact Or.inl ⟨(Set.mem_insert_iff.1 hxA).resolve_left hxv, hxv⟩
    · exact Or.inr hxA
  have hvL : norm1 v ≤ L := hQle v hvQ
  /- Step 2: a site `w` with `|w| = L - K - 20` and `|v - w| = |v| - |w| ≤ K + 20`, and the
  region `Ω' = B_{K+30}(w)`. -/
  obtain ⟨n, hn⟩ : ∃ n : ℕ, norm1 v = ((L : ℤ) - K - 20) + n :=
    ⟨(norm1 v - ((L : ℤ) - K - 20)).toNat, by omega⟩
  obtain ⟨w, hw, hvw⟩ := exists_closer ((L : ℤ) - K - 20) (by omega) n v hn
  have hvw' : dist1 w v ≤ K + 20 := by rw [dist1_comm]; omega
  set Ω : Set (Site d) := ball w ((K : ℤ) + 30) with hΩ
  have hvΩ : v ∈ Ω := by rw [hΩ, mem_ball, dist1_comm]; omega
  have hwΩ : w ∈ Ω := by rw [hΩ, mem_ball, dist1_self]; omega
  have h0Ω : (0 : Site d) ∉ Ω := by
    rw [hΩ, mem_ball, dist1_comm, dist1_zero_right]
    omega
  -- no enhancement reads or writes in `Ω'`
  obtain ⟨Y, hYd, hY⟩ := locality E0 rE hE ω α Ω (by
    intro a ha x hx
    have h1 := hfar a ha
    have h2 := dist1_triangle a x w
    have h3 := dist1_triangle a w v
    have h4 := dist1_comm x a
    rw [hΩ, mem_ball] at hx
    omega)
  have hYΩ : ∀ x ∈ Ω, x ∉ Y := fun x hx hxY => Set.disjoint_left.1 hYd hxY hx
  have hEY : ∀ ω₁ : Set (Site d), (∀ x, x ∉ Ω → (x ∈ ω₁ ↔ x ∈ ω)) →
      enhanced E0 ω₁ α = ω₁ ∪ Y := fun ω₁ h => (hY ω₁ h).1
  have hEins : enhanced E0 (insert v ω) α = insert v ω ∪ Y := hEY _ (by
    intro x hx
    have : x ≠ v := fun h => hx (h ▸ hvΩ)
    simp only [Set.mem_insert_iff, this, false_or])
  have hEdel : enhanced E0 (ω \ {v}) α = (ω \ {v}) ∪ Y := hEY _ (by
    intro x hx
    have : x ≠ v := fun h => hx (h ▸ hvΩ)
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, this, not_false_eq_true, and_true])
  /- Step 3: the first site `u` of `Q` in `Ω'`. It satisfies `|u - w| = K + 30`, comes before `v`
  on `Q` (so `|u| < L`), and is open in `ω`. -/
  have hexΩ : ∃ k, ∃ hk : k < Q.length, Q[k] ∈ Ω := by
    obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hvQ
    exact ⟨k, hk, hkv ▸ hvΩ⟩
  obtain ⟨k, ⟨hk, hkΩ⟩, hkmin⟩ : ∃ k, (∃ hk : k < Q.length, Q[k] ∈ Ω) ∧
      ∀ j (hj : j < Q.length), j < k → Q[j] ∉ Ω := by
    refine ⟨Nat.find hexΩ, Nat.find_spec hexΩ, ?_⟩
    intro j hj hjk
    have := Nat.find_min hexΩ hjk
    push Not at this
    exact this hj
  have hQlen : 0 < Q.length := List.length_pos_iff.2 hQw.1
  have hQ0 : Q[0] = 0 := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hQlen] at hQh
    exact Option.some_inj.1 hQh
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      rw [hQ0] at hkΩ
      exact absurd hkΩ h0Ω
    · exact ⟨k - 1, by omega⟩
  set u := Q[k + 1] with hu
  have huw : dist1 u w = K + 30 := by
    have h1 : dist1 u w ≤ K + 30 := hkΩ
    have h2 : ¬ (dist1 Q[k] w ≤ K + 30) := hkmin k (by omega) (by omega)
    have h3 := adj_layer (hQw.2.getElem k hk) w
    rw [← hu] at h3
    omega
  have huv : u ≠ v := by
    intro h
    rw [h, dist1_comm] at huw
    omega
  have hu_not_last : k + 1 + 1 < Q.length := by
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hvQ
    have hjk : k + 1 ≤ j := by
      by_contra hjk
      push Not at hjk
      exact hkmin j hj hjk (hjv ▸ hvΩ)
    have hjne : j ≠ k + 1 := by
      rintro rfl
      exact huv hjv
    omega
  have huL : norm1 u < L := hQlt (k + 1) hu_not_last
  have huω : u ∈ ω := by
    have := hQA u (List.getElem_mem _)
    rw [hEins] at this
    rcases this with h | h
    · exact (Set.mem_insert_iff.1 h).resolve_left huv
    · exact absurd h (hYΩ u hkΩ)
  /- Step 4: the new path `P' = F, w, S` from `u` to `S_L` through `w`, and the configuration
  `ω̂ = (ω \ Ω') ∪ P'`. -/
  obtain ⟨F, S, z, hzL, hT, hFS, hdF, hdS, hFL⟩ :=
    exists_new_path u w (K : ℤ) (L : ℤ) (by omega) (by omega) huw huL
  have hTΩ : F ∪ insert w S ⊆ Ω := by
    intro x hx
    rcases hx with hx | hx
    · by_cases hxu : x = u
      · rw [hxu]
        exact hkΩ
      · have := hdF x hx hxu
        rw [hΩ, mem_ball]
        omega
    · rcases Set.mem_insert_iff.1 hx with rfl | hx
      · exact hwΩ
      · have := hdS x hx
        rw [hΩ, mem_ball]
        omega
  set ωh : Set (Site d) := (ω \ Ω) ∪ (F ∪ insert w S) with hωh
  have hωh_agree : ∀ x, x ∉ Ω → (x ∈ ωh ↔ x ∈ ω) := by
    intro x hx
    constructor
    · rintro (⟨h, -⟩ | h)
      · exact h
      · exact absurd (hTΩ h) hx
    · intro h
      exact Or.inl ⟨h, hx⟩
  /- Step 5: `w` is p-pivotal in `(ω̂, α)`. -/
  have hpivw : PPivotal E0 L ωh α w := by
    constructor
    · -- a crossing: `Q` up to `u`, then `P'`
      have hE1 : enhanced E0 (insert w ωh) α = insert w ωh ∪ Y := hEY _ (by
        intro x hx
        have : x ≠ w := fun h => hx (h ▸ hwΩ)
        rw [Set.mem_insert_iff, ← hωh_agree x hx]
        simp only [this, false_or])
      rw [hE1]
      refine ⟨z, by rw [mem_sphere, dist1_zero_right]; exact hzL, ?_⟩
      refine ContainsPath.trans (y := u) ?_ (hT.mono ?_)
      · rw [containsPath_iff_walk]
        refine ⟨Q.take (k + 1 + 1), ⟨?_, hQw.2.take _⟩, ?_, ?_, ?_⟩
        · simp only [ne_eq, List.take_eq_nil_iff, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            and_self, hQw.1, or_self, not_false_eq_true]
        · rw [List.head?_take, ite_eq_right_iff.2 (fun h => absurd h (by omega)), hQh]
        · rw [List.getLast?_eq_getElem?, List.length_take, min_eq_left (by omega)]
          simp only [add_tsub_cancel_right, lt_add_iff_pos_right, Order.lt_one_iff,
            List.getElem?_take_of_lt, hu, getElem?_eq_some_getElem_iff]
        · intro x hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          rw [List.length_take, min_eq_left (by omega)] at hj
          rw [List.getElem_take]
          rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
          · have hjΩ := hkmin j (by omega) hjk
            have hjA := hQA _ (List.getElem_mem (by omega : j < Q.length))
            rw [hEins] at hjA
            rcases hjA with h | h
            · have hjv : Q[j] ≠ v := fun h' => hjΩ (h' ▸ hvΩ)
              exact Or.inl (Set.mem_insert_of_mem _
                (Or.inl ⟨(Set.mem_insert_iff.1 h).resolve_left hjv, hjΩ⟩))
            · exact Or.inr h
          · have : j = k + 1 := by omega
            subst this
            exact Or.inl (Set.mem_insert_of_mem _ (Or.inr hT.mem_left))
      · intro x hx
        exact Or.inl (Set.mem_insert_of_mem _ (Or.inr hx))
    · -- no crossing avoids `w`
      have hE2 : enhanced E0 (ωh \ {w}) α = (ωh \ {w}) ∪ Y := hEY _ (by
        intro x hx
        have : x ≠ w := fun h => hx (h ▸ hwΩ)
        rw [← hωh_agree x hx]
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, this, not_false_eq_true, and_true])
      rw [hE2]
      rintro ⟨y', hy', Γ, hΓ, hΓh, hΓl, hΓA⟩
      apply hpiv.2
      rw [hEdel]
      -- the open sites in `Ω'` are those of `F ∪ S`
      have hΓΩ : ∀ x ∈ Γ, x ∈ Ω → x ∈ F ∨ x ∈ S := by
        intro x hx hxΩ
        rcases hΓA x hx with ⟨h, hxw⟩ | h
        · rcases h with ⟨-, h⟩ | h
          · exact absurd hxΩ h
          · rcases h with h | h
            · exact Or.inl h
            · exact Or.inr ((Set.mem_insert_iff.1 h).resolve_left hxw)
        · exact absurd h (hYΩ x hxΩ)
      have hadjΩ : ∀ x y : Site d, dist1 x w ≤ K + 29 → Adj y x → y ∈ Ω := by
        intro x y hx hxy
        have := dist1_triangle y x w
        rw [show dist1 y x = 1 from hxy] at this
        rw [hΩ, mem_ball]
        omega
      have hΓ0 : ∀ x ∈ Γ.head?, x ∉ Ω := by
        intro x hx
        rw [hΓh, Option.mem_def, Option.some_inj] at hx
        rw [← hx]
        exact h0Ω
      -- `Γ` avoids `S`
      have hΓS : ∀ x ∈ Γ, x ∉ S := by
        refine avoid_of_closed hΓ.1.2 (fun x hx hxS => hΓ0 x hx (hTΩ (Or.inr
          (Set.mem_insert_of_mem _ hxS)))) ?_
        intro x hx y hy hyx
        rcases hΓΩ y hy (hadjΩ x y (hdS x hx) hyx) with h | h
        · exact absurd hyx (hFS y h x hx)
        · exact h
      -- `Γ` avoids `F \ {u}`
      have hΓF : ∀ x ∈ Γ, x ∉ F \ {u} := by
        refine avoid_of_closed_except hΓ.1.2 hΓ.2 (fun h => h.2 rfl)
          (fun x hx hxF => hΓ0 x hx (hTΩ (Or.inl hxF.1))) ?_ ?_
        · intro x hx hxF
          rw [hΓl, Option.mem_def, Option.some_inj] at hx
          subst hx
          rw [mem_sphere, dist1_zero_right] at hy'
          have := hFL _ hxF.1
          omega
        · intro x hx y hy hyx
          rcases hΓΩ y hy (hadjΩ x y (hdF x hx.1 hx.2) hyx) with h | h
          · by_cases hyu : y = u
            · exact Or.inr hyu
            · exact Or.inl ⟨h, hyu⟩
          · exact absurd h (hΓS y hy)
      refine ⟨y', hy', Γ, hΓ, hΓh, hΓl, fun x hx => ?_⟩
      rcases hΓA x hx with ⟨h, hxw⟩ | h
      · rcases h with ⟨hxω, hxΩ⟩ | h
        · exact Or.inl ⟨hxω, fun h' => hxΩ (h' ▸ hvΩ)⟩
        · have hxΩ := hTΩ h
          rcases hΓΩ x hx hxΩ with h' | h'
          · have hxu : x = u := by
              by_contra hxu
              exact hΓF x hx ⟨h', hxu⟩
            subst hxu
            exact Or.inl ⟨huω, huv⟩
          · exact absurd h' (hΓS x hx)
      · exact Or.inr h
  /- Step 6: the main case at `w`. -/
  have hαw : α ∩ ball w ((K : ℤ) + rE) = ∅ := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro ha hab
    have h1 := hfar a ha
    have h2 := dist1_triangle a w v
    rw [mem_ball] at hab
    omega
  obtain ⟨ω'', c, hω'', hc, hsp⟩ := main_case hd E0 rE hE m ωg hg K hK hKρ L ωh α w hpivw
    (by omega) (by omega) hαw
  refine ⟨ω'', c, fun x hx => ?_, ?_, hsp⟩
  · rw [mem_ball] at hx
    have h1 := dist1_triangle x w v
    rw [hω'' x (by rw [mem_ball]; omega)]
    exact hωh_agree x (by rw [hΩ, mem_ball]; omega)
  · rw [mem_ball] at hc ⊢
    have h1 := dist1_triangle c w v
    omega

end BBR
