import BBR.TwoBall

/-!
# The Corner Lemma CL(d) (Theorem 4.8), by a finitary counting argument

The proof is a finitary double-counting argument in a large cube. It replaces the compactness,
Krylov–Bogolyubov and mass-transport argument of §4.2–4.6; the statement is CL(d) exactly as in
§2.7.

Outline. Let `P` be an induced path through `v` with both ends outside `B_K(v)`, and suppose that
the conclusion of CL(d) fails for `P`. Then every ball `B_ρ(c)` with `ρ ≥ ρ₀`,
`B_{ρ+1}(c) ⊆ B_K(v)` and `|P ∩ B_ρ(c)| ≥ 3` is corner-paired ("(Cor)"), and every site of `P` in
`B_K(v)` has exactly two neighbours in `P` ("(Deg)"). Write `V` for the set of sites of `P`,
`Q_n` for the cube `{x : |x_i - v_i| ≤ n}` (so `|Q_n| = (2n+1)^d`), `U` for the `2d` signed unit
vectors and `A_r(π)` for the set of apexes `z` of corner-paired balls `B_r(z - rπ)` with pole `π`.

* Two corner-paired balls of radius `r` with different poles `π₁ ≠ π₂` cannot have apexes in the
  position excluded by Lemma 4.5. Hence a segment `{z - j u : 0 ≤ j ≤ r}` in the direction
  `u = π₂ - π₁` (perpendicular poles) or `u = π₁` (antipodal poles) contains at most two sites of
  `A_r(π₁) ∩ A_r(π₂)`, and double counting gives `(r+1) |A_r(π₁) ∩ A_r(π₂) ∩ Q_m| ≤ 2 |Q_{m+2r}|`.
* Pointwise `∑_π 1[z ∈ A_r(π)] ≤ 1[z ∈ V] + #{(π₁, π₂) : π₁ ≠ π₂, z ∈ A_r(π₁) ∩ A_r(π₂)}`.
* By (Cor), the set `W` of centres `y` with `|P ∩ B_r(y)| ≥ 3` satisfies
  `|W ∩ Q_m| ≤ ∑_π |A_r(π) ∩ Q_{m+r}|` (map `y` to its apex and pole).
* By (Deg), every site of `V ∩ Q_m` has `2d - 2` neighbours outside `V`, all of them in `W`, so
  `(2d-2) |V ∩ Q_m| ≤ 2d |(W \ V) ∩ Q_{m+1}|`, and `V ∩ Q_m ⊆ W`.
* Density: for `c ∈ Q_k` the ball `B_{dk+1}(c)` contains `v` and its two neighbours on `P`, so
  `(2k+1)^d ≤ 2d |V ∩ Q_{2dk+1}|`.

Combining these for a fixed large `r` and then a large `k` gives a contradiction.
-/

namespace BBR

open Finset

open scoped Classical

variable {d : ℕ}

/-! ### Cubes -/

/-- The cube `Q_n(v) = {x : |x_i - v_i| ≤ n for all i}`. -/
private def cube (v : Site d) (n : ℕ) : Finset (Site d) :=
  Fintype.piFinset (fun i => Finset.Icc (v i - n) (v i + n))

private theorem mem_cube {v x : Site d} {n : ℕ} : x ∈ cube v n ↔ ∀ i, |x i - v i| ≤ n := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private theorem card_cube (v : Site d) (n : ℕ) : (cube v n).card = (2 * n + 1) ^ d := by
  rw [cube, Fintype.card_piFinset]
  have : ∀ i, (Finset.Icc (v i - n) (v i + n)).card = 2 * n + 1 := by
    intro i
    rw [Int.card_Icc]
    omega
  simp only [this, prod_const, card_univ, Fintype.card_fin]

private theorem cube_mono {v : Site d} {n m : ℕ} (h : n ≤ m) : cube v n ⊆ cube v m := by
  intro x hx
  rw [mem_cube] at hx ⊢
  intro i
  have := hx i
  have : (n : ℤ) ≤ m := by exact_mod_cast h
  linarith

private theorem dist1_le_of_mem_cube {v x : Site d} {n : ℕ} (hx : x ∈ cube v n) :
    dist1 x v ≤ (d : ℤ) * n := by
  rw [mem_cube] at hx
  unfold dist1 norm1
  calc ∑ i, |(x - v) i| ≤ ∑ _i : Fin d, (n : ℤ) := Finset.sum_le_sum fun i _ => by
        simpa only [Pi.sub_apply] using hx i
    _ = d * n := by simp only [sum_const, card_univ, Fintype.card_fin, Int.nsmul_eq_mul]

private theorem ball_subset_of_mem_cube {v y : Site d} {n : ℕ} {s K : ℤ} (hy : y ∈ cube v n)
    (h : s + (d : ℤ) * n ≤ K) : ball y s ⊆ ball v K := by
  intro x hx
  rw [mem_ball] at hx ⊢
  have := dist1_triangle x y v
  have := dist1_le_of_mem_cube hy
  linarith

private theorem add_mem_cube {v c w : Site d} {n m : ℕ} (hc : c ∈ cube v n)
    (hw : ∀ i, |w i| ≤ m) : c + w ∈ cube v (n + m) := by
  rw [mem_cube] at hc ⊢
  intro i
  have h1 := hc i
  have h2 := hw i
  have h3 : |c i + w i - v i| ≤ |c i - v i| + |w i| := by
    have := abs_add_le (c i - v i) (w i)
    rwa [show c i - v i + w i = c i + w i - v i by ring] at this
  simp only [Pi.add_apply]
  push_cast
  linarith

private theorem mem_cube_of_adj {v x y : Site d} {n : ℕ} (hx : x ∈ cube v n) (h : Adj x y) :
    y ∈ cube v (n + 1) := by
  have hy : y = x + (y - x) := by abel
  rw [hy]
  refine add_mem_cube hx fun i => ?_
  have h1 := abs_sub_apply_le_dist1 y x i
  have h2 : dist1 y x = 1 := by rw [dist1_comm]; exact h
  simp only [Pi.sub_apply]
  push_cast
  linarith

/-- The `2d` signed unit vectors. -/
private def unitVecs (d : ℕ) : Finset (Site d) := nbrs 0

private theorem mem_unitVecs {π : Site d} : π ∈ unitVecs d ↔ IsUnitVec π := by
  rw [unitVecs, mem_nbrs, Adj, dist1, zero_sub, norm1_neg]
  rfl

private theorem card_unitVecs : (unitVecs d).card = 2 * d := card_nbrs 0

private theorem abs_apply_le_one_of_isUnitVec {π : Site d} (h : IsUnitVec π) (i : Fin d) :
    |π i| ≤ 1 := by
  have := abs_apply_le_norm1 π i
  rw [h] at this
  exact this

/-! ### Paths: first and last sites, interior sites, neighbours -/

private theorem exists_isFirstIn {P : List (Site d)} {D : Set (Site d)} (h : ∃ x ∈ P, x ∈ D) :
    ∃ a, IsFirstIn P D a := by
  have hex : ∃ i, ∃ hi : i < P.length, P[i] ∈ D := by
    obtain ⟨x, hx, hxD⟩ := h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨i, hi, hxD⟩
  obtain ⟨hi, hiD⟩ := Nat.find_spec hex
  refine ⟨P[Nat.find hex], Nat.find hex, hi, rfl, hiD, fun j hj hjD => ?_⟩
  exact Nat.find_min hex hj ⟨_, hjD⟩

private theorem exists_isLastIn {P : List (Site d)} {D : Set (Site d)} (h : ∃ x ∈ P, x ∈ D) :
    ∃ g, IsLastIn P D g := by
  set s := (Finset.range P.length).filter (fun i => ∃ hi : i < P.length, P[i] ∈ D) with hs
  have hne : s.Nonempty := by
    obtain ⟨x, hx, hxD⟩ := h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨i, by simp only [hs, mem_filter, mem_range, hi, hxD, exists_const, and_self]⟩
  obtain ⟨_, hi, hiD⟩ := Finset.mem_filter.1 (Finset.max'_mem s hne)
  refine ⟨_, s.max' hne, hi, rfl, hiD, fun j hj hij hjD => ?_⟩
  have : j ∈ s := by simp only [hs, mem_filter, mem_range, hj, hjD, exists_const, and_self]
  have := Finset.le_max' s j this
  omega

private theorem three_le_countIn {P : List (Site d)} {D : Set (Site d)} {a b c : Site d}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (haD : a ∈ D) (hbD : b ∈ D) (hcD : c ∈ D)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ countIn P D := by
  unfold countIn
  have hfin : {x | x ∈ P ∧ x ∈ D}.Finite :=
    (P.finite_toSet).subset fun x hx => hx.1
  have := (Set.two_lt_ncard_iff hfin).2 ⟨a, b, c, ⟨ha, haD⟩, ⟨hb, hbD⟩, ⟨hc, hcD⟩, hab, hac, hbc⟩
  omega

private theorem exists_mem_of_countIn {P : List (Site d)} {D : Set (Site d)}
    (h : 0 < countIn P D) : ∃ x ∈ P, x ∈ D := by
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (Nat.pos_iff_ne_zero.1 h)
  exact ⟨x, hx.1, hx.2⟩

/-- The apex of a corner-paired ball is a site of `P` (it is one of the two ports). -/
private theorem apex_mem {P : List (Site d)} {c : Site d} {r : ℤ} {π δ : Site d}
    (h : CornerPairedWith P c r π δ) : c + r • π ∈ P := by
  obtain ⟨_, _, _, a, g, ⟨i, hi, hia, _⟩, ⟨j, hj, hjg, _⟩, hag⟩ := h
  rcases hag with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rw [← hia]; exact List.getElem_mem hi
  · rw [← hjg]; exact List.getElem_mem hj

/-- A site of `P` in `B_K(v)` is not an end of `P`. -/
private theorem interior_index {P : List (Site d)} {v x : Site d} {K : ℕ}
    (hhead : ∀ y ∈ P.head?, y ∉ ball v K) (hlast : ∀ y ∈ P.getLast?, y ∉ ball v K)
    (hx : x ∈ P) (hxK : x ∈ ball v K) :
    ∃ (i : ℕ) (_ : 0 < i) (_ : i + 1 < P.length), P[i] = x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  refine ⟨i, ?_, ?_, rfl⟩
  · rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      refine absurd hxK (hhead _ ?_)
      rw [List.head?_eq_getElem?]
      simp only [Option.mem_def, getElem?_eq_some_getElem_iff]
    · exact h0
  · by_contra hcon
    have : i = P.length - 1 := by omega
    subst this
    refine absurd hxK (hlast _ ?_)
    rw [List.getLast?_eq_getElem?]
    simp only [Option.mem_def, getElem?_eq_some_getElem_iff]

private theorem adj_getElem_pred {P : List (Site d)} (hP : IsInducedPath P) {i : ℕ} (h1 : 0 < i)
    (h2 : i < P.length) : Adj P[i] P[i - 1] := by
  have := hP.1.1.2.getElem (i - 1) (by omega)
  rw [adj_comm]
  convert this using 2
  omega

private theorem adj_getElem_succ {P : List (Site d)} (hP : IsInducedPath P) {i : ℕ}
    (h2 : i + 1 < P.length) : Adj P[i] P[i + 1] :=
  hP.1.1.2.getElem i h2

/-- In an induced path, the neighbours on the path of an interior site are its predecessor and
its successor. -/
private theorem nbr_eq_pred_or_succ {P : List (Site d)} (hP : IsInducedPath P) {i : ℕ}
    (h1 : 0 < i) (h2 : i + 1 < P.length) {y : Site d} (hy : y ∈ P) (hadj : Adj P[i] y) :
    y = P[i - 1] ∨ y = P[i + 1] := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  rcases lt_trichotomy (j + 1) i with h | h | h
  · exact absurd (adj_comm.1 hadj) (hP.2 j i hj (by omega) h)
  · left; congr 1; omega
  · rcases lt_trichotomy j (i + 1) with h' | h' | h'
    · have : j = i := by omega
      subst this
      exact absurd hadj (adj_irrefl _)
    · right; subst h'; rfl
    · exact absurd hadj (hP.2 i j (by omega) hj h')

/-- A ball containing an interior site of an induced path together with its predecessor and its
successor contains at least three sites of the path. -/
private theorem three_le_countIn_of_interior {P : List (Site d)} (hP : IsInducedPath P) {i : ℕ}
    (h1 : 0 < i) (h2 : i + 1 < P.length) {c : Site d} {ρ : ℤ} (hi : P[i] ∈ ball c ρ)
    (hpred : P[i - 1] ∈ ball c ρ) (hsucc : P[i + 1] ∈ ball c ρ) : 3 ≤ countIn P (ball c ρ) := by
  have hnd := hP.1.2
  refine three_le_countIn (List.getElem_mem _) (List.getElem_mem _) (List.getElem_mem _) hi hpred
    hsucc ?_ ?_ ?_
  · rw [Ne, hnd.getElem_inj_iff]; omega
  · rw [Ne, hnd.getElem_inj_iff]; omega
  · rw [Ne, hnd.getElem_inj_iff]; omega

/-- If an interior site of an induced path lies in `B_{ρ-1}(c)`, then `B_ρ(c)` contains at least
three sites of the path. -/
private theorem three_le_countIn_of_near {P : List (Site d)} (hP : IsInducedPath P) {i : ℕ}
    (h1 : 0 < i) (h2 : i + 1 < P.length) {c : Site d} {ρ : ℤ} (hi : dist1 P[i] c + 1 ≤ ρ) :
    3 ≤ countIn P (ball c ρ) := by
  have hp := adj_getElem_pred hP h1 (by omega)
  have hs := adj_getElem_succ hP h2
  have hp' : dist1 P[i - 1] P[i] = 1 := by rw [dist1_comm]; exact hp
  have hs' : dist1 P[i + 1] P[i] = 1 := by rw [dist1_comm]; exact hs
  have t1 := dist1_triangle P[i - 1] P[i] c
  have t2 := dist1_triangle P[i + 1] P[i] c
  refine three_le_countIn_of_interior hP h1 h2 ?_ ?_ ?_ <;> rw [mem_ball] <;> linarith

/-! ### The hypothesis (Cor) -/

/-- (Cor) for the balls inside `B_K(v)`: every ball `B_ρ(c)` with `ρ ≥ ρ₀`,
`B_{ρ+1}(c) ⊆ B_K(v)` and `|P ∩ B_ρ(c)| ≥ 3` is corner-paired. -/
private def CorHyp (P : List (Site d)) (v : Site d) (ρ₀ K : ℕ) : Prop :=
  ∀ (c : Site d) (ρ : ℕ), ρ₀ ≤ ρ → ball c ((ρ : ℤ) + 1) ⊆ ball v K → 3 ≤ countIn P (ball c ρ) →
    ∃ π δ, CornerPairedWith P c ρ π δ

private theorem corHyp_of_not {P : List (Site d)} {v : Site d} {ρ₀ K : ℕ}
    (hcon : ¬ ∃ (c : Site d) (ρ : ℕ), ρ₀ ≤ ρ ∧ ball c ((ρ : ℤ) + 1) ⊆ ball v K ∧
      3 ≤ countIn P (ball c ρ) ∧
      ∃ a g : Site d, IsFirstIn P (ball c ρ) a ∧ IsLastIn P (ball c ρ) g ∧
        ¬ IsCornerPair c ρ a g) :
    CorHyp P v ρ₀ K := by
  intro c ρ hρ hsub h3
  obtain ⟨a, ha⟩ := exists_isFirstIn (exists_mem_of_countIn (P := P) (D := ball c ρ) (by omega))
  obtain ⟨g, hg⟩ := exists_isLastIn (exists_mem_of_countIn (P := P) (D := ball c ρ) (by omega))
  have hcp : IsCornerPair c ρ a g := by
    by_contra hn
    exact hcon ⟨c, ρ, hρ, hsub, h3, a, g, ha, hg, hn⟩
  exact cornerPaired_of_isCornerPair P c ρ a g ha hg hcp

/-! ### Apexes with two poles (Lemma 4.5 at equal radii) -/

/-- `z ∈ A_r(π)`: the ball `B_r(z - rπ)` is corner-paired with pole `π` (and apex `z`). -/
private def IsApex (P : List (Site d)) (r : ℕ) (π z : Site d) : Prop :=
  ∃ δ, CornerPairedWith P (z - (r : ℤ) • π) r π δ

/-- The direction of the lines used for two different poles: `π₂ - π₁` if the poles are
perpendicular, `π₁` if they are antipodal. -/
private def lineDir (π₁ π₂ : Site d) : Site d := if π₂ = -π₁ then π₁ else π₂ - π₁

private theorem lineDir_ne_zero {π₁ π₂ : Site d} (h₁ : IsUnitVec π₁) (hne : π₁ ≠ π₂) :
    lineDir π₁ π₂ ≠ 0 := by
  unfold lineDir
  split_ifs
  · intro h0
    have : norm1 π₁ = 0 := by rw [h0, norm1_zero]
    rw [h₁] at this
    exact one_ne_zero this
  · exact sub_ne_zero.2 hne.symm

private theorem abs_lineDir_le {π₁ π₂ : Site d} (h₁ : IsUnitVec π₁) (h₂ : IsUnitVec π₂)
    (i : Fin d) : |lineDir π₁ π₂ i| ≤ 2 := by
  have a1 := abs_apply_le_one_of_isUnitVec h₁ i
  have a2 := abs_apply_le_one_of_isUnitVec h₂ i
  unfold lineDir
  split_ifs
  · linarith
  · have := abs_sub (π₂ i) (π₁ i)
    simp only [Pi.sub_apply]
    linarith

/-- Lemma 4.5 with `r₁ = r₂ = r`: if `i + 2 ≤ j ≤ r` and `u = lineDir π₁ π₂`, the sites
`w - i u` and `w - j u` do not both lie in `A_r(π₁) ∩ A_r(π₂)`. -/
private theorem apex_pair_gap {P : List (Site d)} {r : ℕ} (hr : 2 ≤ r) {π₁ π₂ : Site d}
    (hne : π₁ ≠ π₂) (w : Site d) {i j : ℕ} (hij : i + 2 ≤ j) (hjr : j ≤ r)
    (hi : IsApex P r π₁ (w - (i : ℤ) • lineDir π₁ π₂) ∧ IsApex P r π₂ (w - (i : ℤ) • lineDir π₁ π₂))
    (hj : IsApex P r π₁ (w - (j : ℤ) • lineDir π₁ π₂) ∧
      IsApex P r π₂ (w - (j : ℤ) • lineDir π₁ π₂)) : False := by
  have hr' : (2 : ℤ) ≤ r := by exact_mod_cast hr
  unfold lineDir at hi hj
  split_ifs at hi hj with hanti
  · obtain ⟨δ₁, hδ₁⟩ := hi.1
    obtain ⟨δ₂, hδ₂⟩ := hj.2
    refine (two_ball P _ _ r r hr' hr' π₁ δ₁ π₂ δ₂ hδ₁ hδ₂ hne ((j : ℤ) - i)).2
      ⟨hanti, ?_, by omega, ?_⟩
    · rw [sub_smul]; abel
    · rw [min_self]; omega
  · obtain ⟨δ₁, hδ₁⟩ := hj.1
    obtain ⟨δ₂, hδ₂⟩ := hi.2
    refine (two_ball P _ _ r r hr' hr' π₁ δ₁ π₂ δ₂ hδ₁ hδ₂ hne ((j : ℤ) - i)).1
      ⟨⟨hne.symm, hanti⟩, ?_, by omega, ?_⟩
    · rw [sub_smul]; abel
    · rw [min_self]; omega

/-- Double counting along lines: if every `z ∈ s` gives `r + 1` distinct sites `z + j u ∈ t`
(`0 ≤ j ≤ r`), and every site `w` arises from at most two `j`, then `(r+1)|s| ≤ 2|t|`. -/
private theorem line_count {s t : Finset (Site d)} {u : Site d} (hu : u ≠ 0) (r : ℕ)
    (hst : ∀ z ∈ s, ∀ j : ℕ, j ≤ r → z + (j : ℤ) • u ∈ t)
    (hfew : ∀ w : Site d,
      ((Finset.range (r + 1)).filter (fun j : ℕ => w - (j : ℤ) • u ∈ s)).card ≤ 2) :
    s.card * (r + 1) ≤ t.card * 2 := by
  have hinj : Function.Injective (fun j : ℕ => (j : ℤ) • u) :=
    (smul_left_injective ℤ hu).comp Nat.cast_injective
  apply Finset.card_mul_le_card_mul (fun z w => ∃ j : ℕ, j ≤ r ∧ w = z + (j : ℤ) • u)
  · intro z hz
    calc r + 1 = ((Finset.range (r + 1)).image (fun j : ℕ => z + (j : ℤ) • u)).card := by
          rw [card_image_of_injective _ (show Function.Injective (fun j : ℕ => z + (j : ℤ) • u)
            from (add_right_injective z).comp hinj), card_range]
      _ ≤ _ := by
          apply card_le_card
          intro w hw
          rw [mem_image] at hw
          obtain ⟨j, hj, rfl⟩ := hw
          rw [mem_range] at hj
          rw [mem_bipartiteAbove]
          exact ⟨hst z hz j (by omega), j, by omega, rfl⟩
  · intro w _
    calc _ ≤ (((Finset.range (r + 1)).filter (fun j : ℕ => w - (j : ℤ) • u ∈ s)).image
            (fun j : ℕ => w - (j : ℤ) • u)).card := by
          apply card_le_card
          intro z hz
          rw [mem_bipartiteBelow] at hz
          obtain ⟨hzs, j, hj, rfl⟩ := hz
          rw [mem_image]
          refine ⟨j, ?_, by abel⟩
          rw [mem_filter, mem_range]
          exact ⟨by omega, by rwa [add_sub_cancel_right]⟩
      _ ≤ _ := card_image_le
      _ ≤ 2 := hfew w

/-- Pairs of poles: `(r+1) |A_r(π₁) ∩ A_r(π₂) ∩ Q_m| ≤ 2 |Q_{m+2r}|` for poles `π₁ ≠ π₂`
(the coordinates of `lineDir π₁ π₂` are at most `2` in absolute value). -/
private theorem pair_count (P : List (Site d)) (v : Site d) {r : ℕ} (hr : 2 ≤ r) {π₁ π₂ : Site d}
    (h₁ : IsUnitVec π₁) (h₂ : IsUnitVec π₂) (hne : π₁ ≠ π₂) (m : ℕ) :
    ((cube v m).filter (fun z => IsApex P r π₁ z ∧ IsApex P r π₂ z)).card * (r + 1) ≤
      (cube v (m + 2 * r)).card * 2 := by
  apply line_count (lineDir_ne_zero h₁ hne) r
  · intro z hz j hj
    refine add_mem_cube (mem_filter.1 hz).1 fun i => ?_
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
    have := abs_lineDir_le h₁ h₂ i
    have hj' : (j : ℤ) ≤ r := by exact_mod_cast hj
    push_cast
    nlinarith
  · intro w
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 hcon
    simp only [mem_filter, mem_range] at ha hb hc
    have key : ∀ i j : ℕ, i + 2 ≤ j → j < r + 1 →
        (w - (i : ℤ) • lineDir π₁ π₂ ∈ cube v m ∧ IsApex P r π₁ (w - (i : ℤ) • lineDir π₁ π₂) ∧
          IsApex P r π₂ (w - (i : ℤ) • lineDir π₁ π₂)) →
        (w - (j : ℤ) • lineDir π₁ π₂ ∈ cube v m ∧ IsApex P r π₁ (w - (j : ℤ) • lineDir π₁ π₂) ∧
          IsApex P r π₂ (w - (j : ℤ) • lineDir π₁ π₂)) → False :=
      fun i j hij hj hi' hj' => apex_pair_gap hr hne w hij (by omega) hi'.2 hj'.2
    rcases (by omega : a + 2 ≤ b ∨ b + 2 ≤ a ∨ a + 2 ≤ c ∨ c + 2 ≤ a ∨ b + 2 ≤ c ∨ c + 2 ≤ b)
      with h | h | h | h | h | h
    · exact key a b h hb.1 ha.2 hb.2
    · exact key b a h ha.1 hb.2 ha.2
    · exact key a c h hc.1 ha.2 hc.2
    · exact key c a h ha.1 hc.2 ha.2
    · exact key b c h hc.1 hb.2 hc.2
    · exact key c b h hb.1 hc.2 hb.2

/-- Summing `pair_count` over the ordered pairs of different poles. -/
private theorem offDiag_count (P : List (Site d)) (v : Site d) {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    (∑ p ∈ (unitVecs d).offDiag,
      ((cube v m).filter (fun z => IsApex P r p.1 z ∧ IsApex P r p.2 z)).card) * (r + 1) ≤
      8 * d ^ 2 * (cube v (m + 2 * r)).card := by
  rw [Finset.sum_mul]
  calc _ ≤ ∑ _p ∈ (unitVecs d).offDiag, (cube v (m + 2 * r)).card * 2 := by
        apply Finset.sum_le_sum
        intro p hp
        rw [mem_offDiag, mem_unitVecs, mem_unitVecs] at hp
        exact pair_count P v hr hp.1 hp.2.1 hp.2.2 m
    _ = (unitVecs d).offDiag.card * ((cube v (m + 2 * r)).card * 2) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ (4 * d ^ 2) * ((cube v (m + 2 * r)).card * 2) := by
        apply Nat.mul_le_mul_right
        rw [offDiag_card, card_unitVecs]
        have : 2 * d * (2 * d) = 4 * d ^ 2 := by ring
        omega
    _ = _ := by ring

/-- Pointwise `∑_π 1[z ∈ A_r(π)] ≤ 1[z ∈ V] + #{(π₁, π₂) : π₁ ≠ π₂, z ∈ A_r(π₁) ∩ A_r(π₂)}`,
summed over a cube. -/
private theorem apex_sum_le (P : List (Site d)) (r : ℕ) (Q : Finset (Site d)) :
    ∑ π ∈ unitVecs d, (Q.filter (IsApex P r π)).card ≤
      (Q.filter (· ∈ P)).card + ∑ p ∈ (unitVecs d).offDiag,
        (Q.filter (fun z => IsApex P r p.1 z ∧ IsApex P r p.2 z)).card := by
  have e1 : ∑ π ∈ unitVecs d, (Q.filter (IsApex P r π)).card =
      ∑ z ∈ Q, ((unitVecs d).filter (fun π => IsApex P r π z)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have e2 : ∑ p ∈ (unitVecs d).offDiag,
      (Q.filter (fun z => IsApex P r p.1 z ∧ IsApex P r p.2 z)).card =
      ∑ z ∈ Q, (((unitVecs d).filter (fun π => IsApex P r π z)).offDiag).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext p
    simp only [mem_filter, mem_offDiag]
    tauto
  rw [e1, e2, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [offDiag_card]
  set n := ((unitVecs d).filter (fun π => IsApex P r π z)).card with hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨π, hπ⟩ := Finset.card_pos.1 hpos
    rw [mem_filter] at hπ
    obtain ⟨δ, hδ⟩ := hπ.2
    have hz : z ∈ P := by
      have := apex_mem hδ
      rwa [sub_add_cancel] at this
    simp only [hz, ↓reduceIte]
    have : n ≤ n * n := Nat.le_mul_self n
    have : n * n = n * (n - 1) + n := by
      rw [Nat.mul_sub, mul_one]; omega
    have : n - 1 ≤ n * (n - 1) := Nat.le_mul_of_pos_left _ hpos
    omega

/-! ### The counting lemmas -/

/-- Centres: by (Cor), the centres `y ∈ Q_m` of balls `B_r(y)` with at least three sites of `P`
are counted by their apexes and poles, `|W ∩ Q_m| ≤ ∑_π |A_r(π) ∩ Q_{m+r}|`. -/
private theorem W_count (P : List (Site d)) (v : Site d) {ρ₀ K r : ℕ} (m : ℕ)
    (hcor : CorHyp P v ρ₀ K) (hr : ρ₀ ≤ r) (hK : d * m + r + 1 ≤ K) :
    ((cube v m).filter (fun y => 3 ≤ countIn P (ball y r))).card ≤
      ∑ π ∈ unitVecs d, ((cube v (m + r)).filter (IsApex P r π)).card := by
  calc _ ≤ ((unitVecs d).biUnion
        (fun π => (cube v m).filter (fun y => ∃ δ, CornerPairedWith P y r π δ))).card := by
        apply card_le_card
        intro y hy
        rw [mem_filter] at hy
        have hsub : ball y ((r : ℤ) + 1) ⊆ ball v K := by
          apply ball_subset_of_mem_cube hy.1
          have : ((d * m + r + 1 : ℕ) : ℤ) ≤ K := by exact_mod_cast hK
          push_cast at this
          linarith
        obtain ⟨π, δ, h⟩ := hcor y r hr hsub hy.2
        rw [mem_biUnion]
        exact ⟨π, mem_unitVecs.2 h.1, mem_filter.2 ⟨hy.1, δ, h⟩⟩
    _ ≤ ∑ π ∈ unitVecs d,
        ((cube v m).filter (fun y => ∃ δ, CornerPairedWith P y r π δ)).card := card_biUnion_le
    _ ≤ _ := by
        refine Finset.sum_le_sum fun π hπ => ?_
        rw [mem_unitVecs] at hπ
        refine card_le_card_of_injOn (fun y => y + (r : ℤ) • π) ?_ ?_
        · intro y hy
          rw [mem_coe, mem_filter] at hy ⊢
          refine ⟨add_mem_cube hy.1 fun i => ?_, ?_⟩
          · rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
            have := abs_apply_le_one_of_isUnitVec hπ i
            have : (0 : ℤ) ≤ r := by positivity
            nlinarith
          · obtain ⟨δ, hδ⟩ := hy.2
            refine ⟨δ, ?_⟩
            rwa [add_sub_cancel_right]
        · intro y₁ _ y₂ _ h
          simpa only [zsmul_eq_mul, Int.cast_natCast, add_left_inj] using h

/-- A site of `P` in `B_K(v)` is the centre of a ball `B_r(x)`, `r ≥ 1`, with at least three
sites of `P`. -/
private theorem three_le_countIn_of_mem {P : List (Site d)} {v x : Site d} {K r : ℕ}
    (hP : IsInducedPath P) (hhead : ∀ y ∈ P.head?, y ∉ ball v K)
    (hlast : ∀ y ∈ P.getLast?, y ∉ ball v K) (hx : x ∈ P) (hxK : x ∈ ball v K) (hr : 1 ≤ r) :
    3 ≤ countIn P (ball x r) := by
  obtain ⟨i, h1, h2, rfl⟩ := interior_index hhead hlast hx hxK
  apply three_le_countIn_of_near hP h1 h2
  rw [dist1_self]
  exact_mod_cast hr

/-- `|(W \ V) ∩ Q_m| + |V ∩ Q_m| ≤ |W ∩ Q_m|`, since `V ∩ Q_m ⊆ W` by (Deg). -/
private theorem W_split (P : List (Site d)) (v : Site d) {K r : ℕ} (m : ℕ) (hr : 1 ≤ r)
    (hP : IsInducedPath P) (hhead : ∀ y ∈ P.head?, y ∉ ball v K)
    (hlast : ∀ y ∈ P.getLast?, y ∉ ball v K) (hK : d * m ≤ K) :
    ((cube v m).filter (fun y => 3 ≤ countIn P (ball y r) ∧ y ∉ P)).card +
        ((cube v m).filter (· ∈ P)).card ≤
      ((cube v m).filter (fun y => 3 ≤ countIn P (ball y r))).card := by
  rw [← card_union_of_disjoint]
  · apply card_le_card
    intro y hy
    rw [mem_union, mem_filter, mem_filter] at hy
    rw [mem_filter]
    rcases hy with ⟨h1, h2, _⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · refine ⟨h1, three_le_countIn_of_mem hP hhead hlast h2 ?_ hr⟩
      rw [mem_ball]
      have := dist1_le_of_mem_cube h1
      have : ((d * m : ℕ) : ℤ) ≤ K := by exact_mod_cast hK
      push_cast at this
      linarith
  · rw [disjoint_filter]
    intro y _ h1 h2
    exact h1.2 h2

/-- Degrees: `(2d-2) |V ∩ Q_m| ≤ 2d |(W \ V) ∩ Q_{m+1}|`. By (Deg) every site of `V ∩ Q_m` has
at least `2d - 2` neighbours outside `V`, and all of them lie in `W`; every site has `2d`
neighbours. -/
private theorem deg_count (P : List (Site d)) (v : Site d) {K r : ℕ} (m : ℕ) (hr : 2 ≤ r)
    (hP : IsInducedPath P) (hhead : ∀ y ∈ P.head?, y ∉ ball v K)
    (hlast : ∀ y ∈ P.getLast?, y ∉ ball v K) (hK : d * m ≤ K) :
    ((cube v m).filter (· ∈ P)).card * (2 * d - 2) ≤
      ((cube v (m + 1)).filter (fun y => 3 ≤ countIn P (ball y r) ∧ y ∉ P)).card * (2 * d) := by
  apply Finset.card_mul_le_card_mul (fun x y => Adj x y)
  · intro x hx
    rw [mem_filter] at hx
    obtain ⟨hxQ, hxP⟩ := hx
    have hxK : x ∈ ball v K := by
      rw [mem_ball]
      have := dist1_le_of_mem_cube hxQ
      have : ((d * m : ℕ) : ℤ) ≤ K := by exact_mod_cast hK
      push_cast at this
      linarith
    obtain ⟨i, h1, h2, rfl⟩ := interior_index hhead hlast hxP hxK
    have hsub : (nbrs P[i]).filter (· ∉ P) ⊆ ((cube v (m + 1)).filter
        (fun y => 3 ≤ countIn P (ball y r) ∧ y ∉ P)).bipartiteAbove (fun x y => Adj x y) P[i] := by
      intro y hy
      rw [mem_filter, mem_nbrs] at hy
      rw [mem_bipartiteAbove, mem_filter]
      refine ⟨⟨mem_cube_of_adj hxQ hy.1, ?_, hy.2⟩, hy.1⟩
      apply three_le_countIn_of_interior hP h1 h2
      · rw [mem_ball]
        have : (1 : ℤ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
        rw [show dist1 P[i] y = 1 from hy.1]; exact this
      · have hp := adj_getElem_pred hP h1 (by omega)
        have t := dist1_triangle P[i - 1] P[i] y
        have e1 : dist1 P[i - 1] P[i] = 1 := by rw [dist1_comm]; exact hp
        have e2 : dist1 P[i] y = 1 := hy.1
        have : (2 : ℤ) ≤ r := by exact_mod_cast hr
        rw [mem_ball]; linarith
      · have hs := adj_getElem_succ hP h2
        have t := dist1_triangle P[i + 1] P[i] y
        have e1 : dist1 P[i + 1] P[i] = 1 := by rw [dist1_comm]; exact hs
        have e2 : dist1 P[i] y = 1 := hy.1
        have : (2 : ℤ) ≤ r := by exact_mod_cast hr
        rw [mem_ball]; linarith
    have hcard : 2 * d - 2 ≤ ((nbrs P[i]).filter (· ∉ P)).card := by
      have := card_filter_add_card_filter_not (s := nbrs P[i]) (fun y => y ∈ P)
      rw [card_nbrs] at this
      have hle : ((nbrs P[i]).filter (· ∈ P)).card ≤ 2 := by
        calc _ ≤ ({P[i - 1], P[i + 1]} : Finset (Site d)).card := by
              apply card_le_card
              intro y hy
              rw [mem_filter, mem_nbrs] at hy
              rcases nbr_eq_pred_or_succ hP h1 h2 hy.2 hy.1 with h | h <;>
                simp only [h, mem_insert, mem_singleton, true_or, or_true]
          _ ≤ 2 := card_le_two
      omega
    exact le_trans hcard (card_le_card hsub)
  · intro y _
    calc _ ≤ (nbrs y).card := by
          apply card_le_card
          intro x hx
          rw [mem_bipartiteBelow] at hx
          rw [mem_nbrs, adj_comm]
          exact hx.2
      _ = 2 * d := card_nbrs y

/-- Density: `(2k+1)^d ≤ 2d |V ∩ Q_{2dk+1}|`. For `c ∈ Q_k` the ball `B_{dk+1}(c)` contains `v`
and its two neighbours on `P`, so it is corner-paired by (Cor), and `c ↦ (apex, pole)` is
injective. -/
private theorem density (P : List (Site d)) (v : Site d) {ρ₀ K : ℕ} (k : ℕ) (hd : 1 ≤ d)
    (hP : IsInducedPath P) (hv : v ∈ P) (hhead : ∀ y ∈ P.head?, y ∉ ball v K)
    (hlast : ∀ y ∈ P.getLast?, y ∉ ball v K) (hcor : CorHyp P v ρ₀ K) (hk : ρ₀ ≤ d * k + 1)
    (hK : 2 * (d * k) + 2 ≤ K) :
    (cube v k).card ≤ ((cube v (2 * d * k + 1)).filter (· ∈ P)).card * (2 * d) := by
  have hvK : v ∈ ball v K := by
    rw [mem_ball, dist1_self]; positivity
  obtain ⟨i, h1, h2, hvi⟩ := interior_index hhead hlast hv hvK
  calc (cube v k).card ≤ ((unitVecs d).biUnion
        (fun π => (cube v k).filter
          (fun c => ∃ δ, CornerPairedWith P c ((d * k + 1 : ℕ) : ℤ) π δ))).card := by
        apply card_le_card
        intro c hc
        have hcv := dist1_le_of_mem_cube hc
        have h3 : 3 ≤ countIn P (ball c ((d * k + 1 : ℕ) : ℤ)) := by
          apply three_le_countIn_of_near hP h1 h2
          rw [hvi, dist1_comm]
          push_cast
          linarith
        have hsub : ball c (((d * k + 1 : ℕ) : ℤ) + 1) ⊆ ball v K := by
          apply ball_subset_of_mem_cube hc
          have : ((2 * (d * k) + 2 : ℕ) : ℤ) ≤ K := by exact_mod_cast hK
          push_cast at this ⊢
          linarith
        obtain ⟨π, δ, h⟩ := hcor c (d * k + 1) hk hsub h3
        rw [mem_biUnion]
        exact ⟨π, mem_unitVecs.2 h.1, mem_filter.2 ⟨hc, δ, h⟩⟩
    _ ≤ ∑ π ∈ unitVecs d, ((cube v k).filter
          (fun c => ∃ δ, CornerPairedWith P c ((d * k + 1 : ℕ) : ℤ) π δ)).card :=
        card_biUnion_le
    _ ≤ ∑ _π ∈ unitVecs d, ((cube v (2 * d * k + 1)).filter (· ∈ P)).card := by
        refine Finset.sum_le_sum fun π hπ => ?_
        rw [mem_unitVecs] at hπ
        refine card_le_card_of_injOn (fun c => c + ((d * k + 1 : ℕ) : ℤ) • π) ?_ ?_
        · intro c hc
          rw [mem_coe, mem_filter] at hc ⊢
          obtain ⟨δ, hδ⟩ := hc.2
          refine ⟨?_, apex_mem hδ⟩
          have hmem := add_mem_cube (m := d * k + 1) hc.1
            (w := ((d * k + 1 : ℕ) : ℤ) • π) fun i => by
              rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
              have := abs_apply_le_one_of_isUnitVec hπ i
              have : (0 : ℤ) ≤ ((d * k + 1 : ℕ) : ℤ) := by positivity
              nlinarith
          refine cube_mono ?_ hmem
          have : k ≤ d * k := Nat.le_mul_of_pos_left k hd
          have : 2 * d * k = 2 * (d * k) := by ring
          omega
        · intro c₁ _ c₂ _ h
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, zsmul_eq_mul, Int.cast_add,
            Int.cast_mul, Int.cast_natCast, Int.cast_one, add_left_inj] using h
    _ = _ := by rw [sum_const, card_unitVecs, smul_eq_mul, mul_comm]

/-- `|V ∩ Q_m| + |Q_n| ≤ |V ∩ Q_n| + |Q_m|` for `n ≤ m`. -/
private theorem cube_filter_split (P : List (Site d)) (v : Site d) {n m : ℕ} (h : n ≤ m) :
    ((cube v m).filter (· ∈ P)).card + (cube v n).card ≤
      ((cube v n).filter (· ∈ P)).card + (cube v m).card := by
  have e := card_union_add_card_inter ((cube v m).filter (· ∈ P)) (cube v n)
  have h1 : ((cube v m).filter (· ∈ P)) ∪ cube v n ⊆ cube v m :=
    union_subset (filter_subset _ _) (cube_mono h)
  have h2 : ((cube v m).filter (· ∈ P)) ∩ cube v n ⊆ (cube v n).filter (· ∈ P) := by
    intro x hx
    rw [mem_inter, mem_filter] at hx
    rw [mem_filter]
    exact ⟨hx.2, hx.1.2⟩
  have := card_le_card h1
  have := card_le_card h2
  omega

/-! ### Arithmetic -/

private theorem pow_succ_le_add (x y n : ℕ) :
    (x + y) ^ (n + 1) ≤ x ^ (n + 1) + (n + 1) * y * (x + y) ^ n := by
  induction n with
  | zero => simp only [zero_add, pow_one, one_mul, pow_zero, mul_one, le_refl]
  | succ n ih =>
    have h1 : x ^ (n + 1) ≤ (x + y) ^ (n + 1) := Nat.pow_le_pow_left (Nat.le_add_right x y) _
    calc (x + y) ^ (n + 1 + 1) = (x + y) ^ (n + 1) * (x + y) := pow_succ _ _
      _ ≤ (x ^ (n + 1) + (n + 1) * y * (x + y) ^ n) * (x + y) := Nat.mul_le_mul_right _ ih
      _ = x ^ (n + 1) * x + x ^ (n + 1) * y + (n + 1) * y * (x + y) ^ (n + 1) := by ring
      _ ≤ x ^ (n + 1) * x + (x + y) ^ (n + 1) * y + (n + 1) * y * (x + y) ^ (n + 1) := by
          gcongr
      _ = x ^ (n + 1 + 1) + (n + 1 + 1) * y * (x + y) ^ (n + 1) := by ring

/-- The combination of the counting lemmas. -/
private theorem combine_ineq {D2 a R b Qk f0 w f1 WQ SA fM S2 QM QN1 QM2 : ℕ}
    (hE : Qk ≤ f0 * D2) (hD : f0 * a ≤ w * D2) (hD' : w + f1 ≤ WQ) (hC : WQ ≤ SA)
    (hC' : SA ≤ fM + S2) (hB : S2 * R ≤ b * QM2) (hsplit : fM + QN1 ≤ f1 + QM) :
    R * a * Qk + D2 * D2 * R * QN1 ≤ D2 * D2 * R * QM + D2 * D2 * b * QM2 := by
  have h1 : w + QN1 ≤ QM + S2 := by omega
  have h2 : a * Qk ≤ D2 * D2 * w := by
    calc a * Qk ≤ a * (f0 * D2) := Nat.mul_le_mul_left _ hE
      _ = (f0 * a) * D2 := by ring
      _ ≤ (w * D2) * D2 := Nat.mul_le_mul_right _ hD
      _ = D2 * D2 * w := by ring
  have h3 : D2 * D2 * R * (w + QN1) ≤ D2 * D2 * R * (QM + S2) := Nat.mul_le_mul_left _ h1
  have h4 : D2 * D2 * (S2 * R) ≤ D2 * D2 * (b * QM2) := Nat.mul_le_mul_left _ hB
  have h5 : R * (a * Qk) ≤ R * (D2 * D2 * w) := Nat.mul_le_mul_left _ h2
  calc R * a * Qk + D2 * D2 * R * QN1 = R * (a * Qk) + D2 * D2 * R * QN1 := by ring
    _ ≤ R * (D2 * D2 * w) + D2 * D2 * R * QN1 := Nat.add_le_add_right h5 _
    _ = D2 * D2 * R * (w + QN1) := by ring
    _ ≤ D2 * D2 * R * (QM + S2) := h3
    _ = D2 * D2 * R * QM + D2 * D2 * (S2 * R) := by ring
    _ ≤ D2 * D2 * R * QM + D2 * D2 * (b * QM2) := Nat.add_le_add_left h4 _
    _ = _ := by ring

/-- The final inequality fails for `r` and then `k` large. -/
private theorem final_contra (r k : ℕ) (hd : 2 ≤ d) (hr : 32 * d ^ 4 * (2 * d + 1) ^ d < r + 1)
    (hk1 : 6 * r ≤ 2 * k) (hk2 : 8 * d ^ 3 * r * (r + 1) * (2 * d + 1) ^ d < 2 * k + 1)
    (h : (r + 1) * (2 * d - 2) * (2 * k + 1) ^ d +
        2 * d * (2 * d) * (r + 1) * (2 * (2 * d * k + 1 + 1) + 1) ^ d ≤
      2 * d * (2 * d) * (r + 1) * (2 * (2 * d * k + 1 + 1 + r) + 1) ^ d +
        2 * d * (2 * d) * (8 * d ^ 2) * (2 * (2 * d * k + 1 + 1 + r + 2 * r) + 1) ^ d) :
    False := by
  obtain ⟨e, hde⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  set X := 2 * k + 1 with hX
  set A := 2 * (2 * d * k + 1 + 1) + 1 with hA
  set B := 2 * (2 * d * k + 1 + 1 + r + 2 * r) + 1 with hB
  set c := 2 * d + 1 with hc
  have hA2 : 2 * (2 * d * k + 1 + 1 + r) + 1 = A + 2 * r := by rw [hA]; ring
  rw [hA2] at h
  have hAB : A + 2 * r ≤ B := by rw [hA, hB]; omega
  have hBX : B ≤ c * X := by
    rw [hB, hc, hX]
    have : 2 * d * k + 1 + 1 + r + 2 * r = 2 * (d * k) + 2 + 3 * r := by ring
    rw [this]
    have : (2 * d + 1) * (2 * k + 1) = 4 * (d * k) + 2 * d + 2 * k + 1 := by ring
    rw [this]
    omega
  set L := (r + 1) * (2 * d - 2) with hL
  set F := 2 * d * (2 * d) * (r + 1) with hF
  set G := 2 * d * (2 * d) * (8 * d ^ 2) with hG
  set Y := X ^ e with hY
  set Pw := c ^ e with hPw
  have hpow : (A + 2 * r) ^ d ≤ A ^ d + d * (2 * r) * (A + 2 * r) ^ e := by
    have := pow_succ_le_add A (2 * r) e
    rw [hde]
    exact this
  have h1 : (A + 2 * r) ^ e ≤ Pw * Y := by
    rw [hPw, hY, ← mul_pow]
    exact Nat.pow_le_pow_left (le_trans hAB hBX) e
  have h3 : B ^ d ≤ (Pw * c) * (Y * X) := by
    rw [hPw, hY, ← pow_succ, ← pow_succ, ← mul_pow, ← hde]
    exact Nat.pow_le_pow_left hBX d
  have hXd : X ^ d = Y * X := by rw [hY, hde, pow_succ]
  have hcd : c ^ d = Pw * c := by rw [hPw, hde, pow_succ]
  -- cancel the common term `F * A^d`
  have h4 : L * X ^ d ≤ F * (d * (2 * r) * (A + 2 * r) ^ e) + G * B ^ d := by
    have := Nat.mul_le_mul_left F hpow
    rw [Nat.mul_add] at this
    omega
  have h5 : L * (Y * X) ≤ F * (d * (2 * r) * (Pw * Y)) + G * ((Pw * c) * (Y * X)) := by
    calc L * (Y * X) = L * X ^ d := by rw [hXd]
      _ ≤ F * (d * (2 * r) * (A + 2 * r) ^ e) + G * B ^ d := h4
      _ ≤ F * (d * (2 * r) * (Pw * Y)) + G * ((Pw * c) * (Y * X)) := by gcongr
  have hYpos : 0 < Y := by rw [hY]; positivity
  have h6 : L * X ≤ F * (d * (2 * r) * Pw) + G * (Pw * c) * X := by
    have : (L * X) * Y ≤ (F * (d * (2 * r) * Pw) + G * (Pw * c) * X) * Y := by
      calc (L * X) * Y = L * (Y * X) := by ring
        _ ≤ F * (d * (2 * r) * (Pw * Y)) + G * ((Pw * c) * (Y * X)) := h5
        _ = (F * (d * (2 * r) * Pw) + G * (Pw * c) * X) * Y := by ring
    exact Nat.le_of_mul_le_mul_right this hYpos
  -- `G * c^d < r + 1 ≤ L`
  have hGc : G * (Pw * c) + 1 ≤ L := by
    have e1 : G * (Pw * c) = 32 * d ^ 4 * c ^ d := by rw [hG, hcd]; ring
    have e2 : r + 1 ≤ L := by
      rw [hL]
      have : 1 ≤ 2 * d - 2 := by omega
      nlinarith
    rw [e1]
    omega
  have h7 : (G * (Pw * c) + 1) * X ≤ L * X := Nat.mul_le_mul_right _ hGc
  have h8 : X ≤ F * (d * (2 * r) * Pw) := by
    have : (G * (Pw * c) + 1) * X = G * (Pw * c) * X + X := by ring
    omega
  have hPwc : Pw ≤ c ^ d := by
    rw [hcd]
    exact Nat.le_mul_of_pos_right _ (by rw [hc]; omega)
  have h9 : F * (d * (2 * r) * Pw) ≤ 8 * d ^ 3 * r * (r + 1) * c ^ d := by
    have : F * (d * (2 * r) * Pw) = 8 * d ^ 3 * r * (r + 1) * Pw := by rw [hF]; ring
    rw [this]
    exact Nat.mul_le_mul_left _ hPwc
  omega

/-! ### The Corner Lemma -/

/-- **Theorem 4.8 (the Corner Lemma).** CL(d) holds for every `d ≥ 2`. -/
theorem corner_lemma (hd : 2 ≤ d) : CornerLemma d := by
  intro ρ₀ hρ₀
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = 32 * d ^ 4 * (2 * d + 1) ^ d + ρ₀ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 8 * d ^ 3 * r * (r + 1) * (2 * d + 1) ^ d + 3 * r + ρ₀ :=
    ⟨_, rfl⟩
  refine ⟨d * (2 * d * k + 1 + 1) + r + 1 + (2 * (d * k) + 2), ?_⟩
  intro P v hP hv hhead hlast
  by_contra hcon
  set K := d * (2 * d * k + 1 + 1) + r + 1 + (2 * (d * k) + 2) with hK
  have hcor : CorHyp P v ρ₀ K := corHyp_of_not hcon
  have hr2 : 2 ≤ r := by omega
  have hrρ : ρ₀ ≤ r := by omega
  have hdk : k ≤ d * k := Nat.le_mul_of_pos_left k (by omega)
  have hdN : d * (2 * d * k + 1) ≤ d * (2 * d * k + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
  -- density
  have hE := density P v k (by omega) hP hv hhead hlast hcor (by omega) (by omega)
  -- the degree count
  have hD := deg_count P v (K := K) (r := r) (2 * d * k + 1) hr2 hP hhead hlast (by omega)
  have hD' := W_split P v (K := K) (r := r) (2 * d * k + 1 + 1) (by omega) hP hhead hlast
    (by omega)
  -- the apex count
  have hC := W_count P v (2 * d * k + 1 + 1) hcor hrρ (by omega)
  have hC' := apex_sum_le P r (cube v (2 * d * k + 1 + 1 + r))
  have hB := offDiag_count P v hr2 (2 * d * k + 1 + 1 + r)
  have hsplit := cube_filter_split P v (n := 2 * d * k + 1 + 1) (m := 2 * d * k + 1 + 1 + r)
    (by omega)
  have hall := combine_ineq hE hD hD' hC hC' hB hsplit
  rw [card_cube, card_cube, card_cube, card_cube] at hall
  refine final_contra r k hd ?_ ?_ ?_ hall
  · omega
  · omega
  · omega

end BBR
