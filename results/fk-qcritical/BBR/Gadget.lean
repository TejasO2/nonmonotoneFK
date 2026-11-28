import BBR.GadgetPair

/-!
# Lemma 2.2 (the gadget; [BBR, Lemma 6] in ℓ¹ form)

We follow [BBR, §4] with a single routing scheme. Put `R = r_E + 1`. Since `E0 ω ⊆ B_{r_E} ⊆
B^∞_{r_E}`, `essential_pair` gives a configuration `ω` and sites `u, v ∈ ω ∩ S^∞_R` joined in
`(ω ∪ E0 ω) ∩ B^∞_R` but not in `ω ∩ B^∞_R`; in particular `|u - v| ≥ 2`.

Each of `u, v` is pushed out by one and two steps along a coordinate in which it is extreme,
giving `u1, u2` and `v1, v2`. The two routes start along a common coordinate `c`: the coordinate
along which `u` is pushed, unless `u` and `v` are pushed along the same coordinate in the same
direction, in which case `c` is a coordinate in which `u` and `v` differ. Call `x` the one of
`u, v` whose route moves down along `c`, and `y` the other one. From `x2` the route moves along `c`
down to the hyperplane `x_c = -(R + 4)`, then along the first coordinate to the face
`x_1 = -(R + 4)`, inside this face to `-(R + 4) e_1`, and along the axis to `-m e_1`, where
`m = d (r_E + 6)`; the route from `y2` is the mirror image, ending at `m e_1`. Each piece is a box
spanned by two consecutive corners, which contains a monotone path between them. All sites of the
routes except `x1, y1` lie outside `B^∞_{R+1}`, and no site of one route equals or is adjacent to a
site of the other.

The gadget is `ω_g = (ω ∩ B^∞_R) ∪ (route of x) ∪ (route of y)`. It contains no path between the
terminals: the sites of the route of `x`, together with the sites joined to `x` in `ω ∩ B^∞_R`, form
a set closed under adjacency in `ω_g` (a cut argument). Since `ω_g ∩ B_{r_E} = ω ∩ B_{r_E}`, we
have `E0 ω_g = E0 ω`, and `ω_g ∪ E0 ω_g` contains a path from `-m e_1` through `x1, x, y, y1` to
`m e_1`.
-/

namespace BBR

variable {d : ℕ}

/-- A set `T` closed under adjacency inside `A` contains every site joined in `A` to a site
of `T`. -/
private theorem mem_of_containsPath_of_closed {A T : Set (Site d)} {x y : Site d}
    (hcl : ∀ a ∈ T, ∀ b ∈ A, Adj a b → b ∈ T) (hx : x ∈ T) (h : ContainsPath A x y) :
    y ∈ T := by
  obtain ⟨P, ⟨⟨_, hch⟩, _⟩, hhead, hlast, hA⟩ := h
  have key := (List.IsChain.iff_mem.mp hch).induction (fun z => z ∈ T) P
    (fun a b hab ha => hcl a ha b (hA b hab.2.1) hab.2.2) (fun lne => by
      cases P with
      | nil => exact absurd rfl lne
      | cons a l =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simpa only [hhead, List.head_cons] using hx)
  exact key y (List.mem_of_getLast? hlast)

private theorem far_of_two_le {z z' : Site d} (h : 2 ≤ dist1 z z') : z ≠ z' ∧ ¬ Adj z z' := by
  refine ⟨fun hzz => ?_, fun hadj => ?_⟩
  · subst hzz; rw [dist1_self] at h; omega
  · unfold Adj at hadj; omega

private theorem far_of_coord {z z' : Site d} (k : Fin d) (h : 2 ≤ |z k - z' k|) :
    z ≠ z' ∧ ¬ Adj z z' :=
  far_of_two_le (le_trans h (abs_sub_apply_le_dist1 z z' k))

private theorem dist1_le_of_forall {a b z z' : Site d} (h : ∀ k, |a k - b k| ≤ |z k - z' k|) :
    dist1 a b ≤ dist1 z z' := by
  unfold dist1 norm1
  exact Finset.sum_le_sum fun k _ => by simpa only [Pi.sub_apply] using h k

private theorem mem_ballInf_zero {z : Site d} {N : ℤ} : z ∈ ballInf 0 N ↔ ∀ k, |z k| ≤ N := by
  simp only [ballInf, Pi.zero_apply, sub_zero, Set.mem_ofPred_eq]

private theorem norm1_le_of_forall {z : Site d} {N : ℤ} (h : ∀ k, |z k| ≤ N) :
    norm1 z ≤ d * N := by
  unfold norm1
  calc ∑ k, |z k| ≤ ∑ _k : Fin d, N := Finset.sum_le_sum fun k _ => h k
    _ = d * N := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Int.nsmul_eq_mul]

private theorem abs_le_of_mem_ball {z : Site d} {N : ℤ} (h : z ∈ ball 0 N) (k : Fin d) :
    |z k| ≤ N := by
  have := abs_apply_le_norm1 z k
  rw [mem_ball, dist1_zero_right] at h
  linarith

/-- Routes from two sites `u, v` of `S^∞_R` to the terminals `-m e_1` and `m e_1`: the sets
`Pu ∋ u1` and `Pv ∋ v1` (with `u1` adjacent to `u` and `v1` adjacent to `v`) avoid `B^∞_R`, the
only site of `B^∞_R` adjacent to a site of `Pu` is `u` (and similarly for `Pv` and `v`), the routes
lie in `B_m` and meet `S_m` only in their terminal, and no site of `Pu` equals or is adjacent to a
site of `Pv`. -/
private def Routes (R : ℤ) (u v : Site d) : Prop :=
  ∃ (m : ℕ) (u1 v1 : Site d) (Pu Pv : Set (Site d)),
    (d : ℤ) * R < m ∧ Adj u u1 ∧ Adj v v1 ∧
    ContainsPath Pu u1 (-((m : ℤ) • e1)) ∧ ContainsPath Pv v1 ((m : ℤ) • e1) ∧
    (∀ z ∈ Pu, ∀ b ∈ ballInf 0 R, Adj z b → b = u) ∧
    (∀ z ∈ Pv, ∀ b ∈ ballInf 0 R, Adj z b → b = v) ∧
    (∀ z ∈ Pu, z ∉ ballInf 0 R) ∧ (∀ z ∈ Pv, z ∉ ballInf 0 R) ∧
    (∀ z ∈ Pu, norm1 z ≤ m ∧ (norm1 z = m → z = -((m : ℤ) • e1))) ∧
    (∀ z ∈ Pv, norm1 z ≤ m ∧ (norm1 z = m → z = (m : ℤ) • e1)) ∧
    (∀ z ∈ Pu, ∀ z' ∈ Pv, z ≠ z' ∧ ¬ Adj z z')

/-- Assembly of the gadget: the part of `ω` in `B^∞_R` together with the two routes. -/
private theorem gadget_of_routes (hd : 2 ≤ d) (E0 : Set (Site d) → Set (Site d)) (rE : ℕ)
    (hE : HasRange E0 rE) (R : ℤ) (hR : R = (rE : ℤ) + 1) (ω : Set (Site d)) (u v : Site d)
    (hu : u ∈ ω) (huR : u ∈ ballInf 0 R)
    (hjoin : ContainsPath ((ω ∪ E0 ω) ∩ ballInf 0 R) u v)
    (hnot : ¬ ContainsPath (ω ∩ ballInf 0 R) u v)
    (hRt : Routes R u v) : ∃ (m : ℕ) (ωg : Set (Site d)), IsGadget E0 rE m ωg := by
  obtain ⟨m, u1, v1, Pu, Pv, hdm, hadju, hadjv, hPu, hPv, hnu, hnv, hou, hov, hnormu, hnormv,
    hsep⟩ := hRt
  have hd1 : (1 : ℤ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hR1 : (1 : ℤ) ≤ R := by rw [hR]; have := Int.natCast_nonneg rE; omega
  have hrEm : (rE : ℤ) < m := by nlinarith
  have hWnorm : ∀ z ∈ ω ∩ ballInf 0 R, norm1 z < m := fun z hz =>
    lt_of_le_of_lt (norm1_le_of_forall (mem_ballInf_zero.mp hz.2)) (by nlinarith)
  have hme1 : norm1 ((m : ℤ) • (e1 : Site d)) = m := by
    rw [norm1_smul_e1 (by omega), Nat.abs_cast]
  refine ⟨m, (ω ∩ ballInf 0 R) ∪ Pu ∪ Pv, by exact_mod_cast hrEm, ?_, ?_, ?_, ?_⟩
  · -- inside `B_m`
    intro z hz
    rw [mem_ball, dist1_zero_right]
    rcases hz with (hz | hz) | hz
    · exact (hWnorm z hz).le
    · exact (hnormu z hz).1
    · exact (hnormv z hz).1
  · -- the sphere `S_m`
    ext z
    simp only [Set.mem_inter_iff, mem_sphere, dist1_zero_right, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨(hz | hz) | hz, hzm⟩
      · exact absurd hzm (ne_of_lt (hWnorm z hz))
      · exact Or.inr ((hnormu z hz).2 hzm)
      · exact Or.inl ((hnormv z hz).2 hzm)
    · rintro (rfl | rfl)
      · exact ⟨Or.inr hPv.mem_right, hme1⟩
      · exact ⟨Or.inl (Or.inr hPu.mem_right), by rw [norm1_neg]; exact hme1⟩
  · -- no path without the enhancement: the `u`-side is closed under adjacency
    intro hpath
    have hcl : ∀ a ∈ Pu ∪ {z | ContainsPath (ω ∩ ballInf 0 R) u z},
        ∀ b ∈ (ω ∩ ballInf 0 R) ∪ Pu ∪ Pv, Adj a b →
          b ∈ Pu ∪ {z | ContainsPath (ω ∩ ballInf 0 R) u z} := by
      rintro a (ha | ha) b ((hb | hb) | hb) hab
      · right
        rw [hnu a ha b hb.2 hab]
        exact containsPath_refl ⟨hu, huR⟩
      · exact Or.inl hb
      · exact absurd hab (hsep a ha b hb).2
      · exact Or.inr (ContainsPath.trans ha (containsPath_of_adj ha.mem_right hb hab))
      · exact Or.inl hb
      · exfalso
        apply hnot
        have hav := hnv b hb a (ContainsPath.mem_right ha).2 (adj_comm.mp hab)
        rw [← hav]
        exact ha
    rcases mem_of_containsPath_of_closed hcl (Or.inl hPu.mem_right) hpath with h | h
    · exact (hsep _ h _ hPv.mem_right).1 rfl
    · exact hov _ hPv.mem_right (ContainsPath.mem_right h).2
  · -- a path with the enhancement
    have hE0 : E0 ((ω ∩ ballInf 0 R) ∪ Pu ∪ Pv) = E0 ω := by
      apply hE.1
      ext z
      simp only [Set.mem_inter_iff, Set.mem_union]
      constructor
      · rintro ⟨(hz | hz) | hz, hzb⟩
        · exact ⟨hz.1, hzb⟩
        · exact absurd (mem_ballInf_zero.mpr fun k => by
            have := abs_le_of_mem_ball hzb k; omega) (hou z hz)
        · exact absurd (mem_ballInf_zero.mpr fun k => by
            have := abs_le_of_mem_ball hzb k; omega) (hov z hz)
      · rintro ⟨hz, hzb⟩
        exact ⟨Or.inl (Or.inl ⟨hz, mem_ballInf_zero.mpr fun k => by
          have := abs_le_of_mem_ball hzb k; omega⟩), hzb⟩
    rw [hE0]
    have h1 : ContainsPath ((ω ∩ ballInf 0 R) ∪ Pu ∪ Pv ∪ E0 ω) (-((m : ℤ) • e1)) u1 :=
      hPu.symm.mono fun z hz => Or.inl (Or.inl (Or.inr hz))
    have h3 : ContainsPath ((ω ∩ ballInf 0 R) ∪ Pu ∪ Pv ∪ E0 ω) u v :=
      hjoin.mono fun z hz => by
        rcases hz with ⟨hz | hz, hzR⟩
        · exact Or.inl (Or.inl (Or.inl ⟨hz, hzR⟩))
        · exact Or.inr hz
    have h2 : ContainsPath ((ω ∩ ballInf 0 R) ∪ Pu ∪ Pv ∪ E0 ω) u1 u :=
      containsPath_of_adj (Or.inl (Or.inl (Or.inr hPu.mem_left))) h3.mem_left
        (adj_comm.mp hadju)
    have h4 : ContainsPath ((ω ∩ ballInf 0 R) ∪ Pu ∪ Pv ∪ E0 ω) v v1 :=
      containsPath_of_adj h3.mem_right (Or.inl (Or.inr hPv.mem_left)) hadjv
    have h5 : ContainsPath ((ω ∩ ballInf 0 R) ∪ Pu ∪ Pv ∪ E0 ω) v1 ((m : ℤ) • e1) :=
      hPv.mono fun z hz => Or.inl (Or.inr hz)
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-! ### Boxes -/

/-- The box spanned by two sites: the sites lying coordinatewise between them. -/
private def box (x y : Site d) : Set (Site d) :=
  {z | ∀ k, min (x k) (y k) ≤ z k ∧ z k ≤ max (x k) (y k)}

private theorem containsPath_box (x y : Site d) : ContainsPath (box x y) x y := by
  obtain ⟨P, hP, hh, hl, _, hbox⟩ := exists_monotone_path x y
  exact ⟨P, hP, hh, hl, fun z hz => hbox z hz⟩

private theorem abs_le_of_mem_box {x y z : Site d} {B : ℤ} (hx : ∀ k, |x k| ≤ B)
    (hy : ∀ k, |y k| ≤ B) (hz : z ∈ box x y) (k : Fin d) : |z k| ≤ B := by
  have h1 := abs_le.mp (hx k)
  have h2 := abs_le.mp (hy k)
  have h3 := hz k
  rw [abs_le]
  omega

private theorem smul_e1_apply {o : Fin d} (ho : (o : ℕ) = 0) (τ : ℤ) (l : Fin d) :
    (τ • (e1 : Site d)) l = if l = o then τ else 0 := by
  by_cases h : l = o
  · subst h
    simp only [Pi.smul_apply, e1, ho, ↓reduceIte, Int.zsmul_eq_mul, mul_one]
  · have h' : (l : ℕ) ≠ 0 := fun h' => h (Fin.ext (by rw [h', ho]))
    simp only [Pi.smul_apply, e1, h', ↓reduceIte, Int.zsmul_eq_mul, mul_zero, h]

private theorem dist1_update_update (w : Site d) (k : Fin d) (a b : ℤ) :
    dist1 (Function.update w k a) (Function.update w k b) = |a - b| := by
  unfold dist1 norm1
  rw [Finset.sum_eq_single k]
  · simp only [Pi.sub_apply, Function.update_self]
  · intro l _ hl
    simp only [Pi.sub_apply, Function.update_of_ne hl, sub_self, abs_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-! ### Pushing sites of `S^∞_R` outward -/

/-- Pushing `x` and `y` outward along coordinates where they are extreme does not decrease the
difference in any coordinate. -/
private theorem push_coord (R : ℤ) (x y : Site d) (hx : ∀ l, |x l| ≤ R) (hy : ∀ l, |y l| ≤ R)
    (i j : Fin d) (s t : ℤ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hxi : x i = s * R) (hyj : y j = t * R) (e f : ℤ) (he : 0 ≤ e) (hf : 0 ≤ f) (l : Fin d) :
    |x l - y l| ≤
      |Function.update x i (s * (R + e)) l - Function.update y j (t * (R + f)) l| := by
  have hxl := abs_le.mp (hx l)
  have hyl := abs_le.mp (hy l)
  rw [Function.update_apply, Function.update_apply]
  split_ifs with h1 h2 h2
  · subst h1; subst h2
    rw [abs_eq_max_neg, abs_eq_max_neg]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> omega
  · subst h1
    rw [abs_eq_max_neg, abs_eq_max_neg]
    rcases hs with rfl | rfl <;> omega
  · subst h2
    rw [abs_eq_max_neg, abs_eq_max_neg]
    rcases ht with rfl | rfl <;> omega
  · exact le_refl _

/-- The only neighbour in `B^∞_R` of the site `x + s e_i` (where `x i = s R`) is `x`. -/
private theorem push_adj (R : ℤ) (x b : Site d) (hb : ∀ l, |b l| ≤ R)
    (i : Fin d) (s : ℤ) (hs : s = 1 ∨ s = -1) (hxi : x i = s * R)
    (h : Adj (Function.update x i (s * (R + 1))) b) : b = x := by
  unfold Adj at h
  rw [dist1_update_left] at h
  have hbi := abs_le.mp (hb i)
  have h0 : dist1 x b = 0 := by
    have := dist1_nonneg x b
    rw [hxi] at h
    rw [abs_eq_max_neg, abs_eq_max_neg] at h
    rcases hs with rfl | rfl <;> omega
  exact ((dist1_eq_zero_iff x b).mp h0).symm

/-- The coordinate `c` along which the two routes start: `x` will move down and `y` up. -/
private theorem start_coord (R : ℤ) (x y : Site d) (hx : ∀ l, |x l| ≤ R) (hy : ∀ l, |y l| ≤ R)
    (i j c : Fin d) (s t : ℤ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hxi : x i = s * R) (hyj : y j = t * R)
    (hG1 : Function.update x i (s * (R + 2)) c ≤ Function.update y j (t * (R + 2)) c)
    (hG2 : c = i → s = -1) (hG3 : c = j → t = 1) :
    |x c - y c| ≤ Function.update y j (t * (R + 1)) c - Function.update x i (s * (R + 1)) c := by
  have hxc := abs_le.mp (hx c)
  have hyc := abs_le.mp (hy c)
  rw [Function.update_apply, Function.update_apply] at hG1 ⊢
  rw [abs_eq_max_neg]
  by_cases hci : c = i <;> by_cases hcj : c = j
  · have := hG2 hci; have := hG3 hcj
    subst hci; subst hcj; subst s; subst t
    simp only [↓reduceIte] at hG1 ⊢
    omega
  · have := hG2 hci
    subst hci; subst s
    simp only [↓reduceIte, hcj] at hG1 ⊢
    omega
  · have := hG3 hcj
    subst hcj; subst t
    simp only [↓reduceIte, hci] at hG1 ⊢
    omega
  · simp only [hci, hcj, ↓reduceIte] at hG1 ⊢
    omega

/-- The starting pieces of the two routes are at distance at least `|x - y|`. -/
private theorem start_sep (R : ℤ) (x y : Site d) (hx : ∀ l, |x l| ≤ R) (hy : ∀ l, |y l| ≤ R)
    (i j c : Fin d) (s t : ℤ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hxi : x i = s * R) (hyj : y j = t * R)
    (hG1 : Function.update x i (s * (R + 2)) c ≤ Function.update y j (t * (R + 2)) c)
    (hG2 : c = i → s = -1) (hG3 : c = j → t = 1) (z z' : Site d)
    (hzc : z c ≤ Function.update x i (s * (R + 1)) c)
    (hzl : ∀ l, l ≠ c → z l = Function.update x i (s * (R + 1)) l ∨
      z l = Function.update x i (s * (R + 2)) l)
    (hzc' : Function.update y j (t * (R + 1)) c ≤ z' c)
    (hzl' : ∀ l, l ≠ c → z' l = Function.update y j (t * (R + 1)) l ∨
      z' l = Function.update y j (t * (R + 2)) l) :
    dist1 x y ≤ dist1 z z' := by
  apply dist1_le_of_forall
  intro l
  by_cases hl : l = c
  · subst hl
    have := start_coord R x y hx hy i j l s t hs ht hxi hyj hG1 hG2 hG3
    simp only [abs_eq_max_neg] at this ⊢
    omega
  · have k1 : (0 : ℤ) ≤ 1 := by norm_num
    have k2 : (0 : ℤ) ≤ 2 := by norm_num
    rcases hzl l hl with h | h <;> rcases hzl' l hl with h' | h' <;> rw [h, h']
    · exact push_coord R x y hx hy i j s t hs ht hxi hyj 1 1 k1 k1 l
    · exact push_coord R x y hx hy i j s t hs ht hxi hyj 1 2 k1 k2 l
    · exact push_coord R x y hx hy i j s t hs ht hxi hyj 2 1 k2 k1 l
    · exact push_coord R x y hx hy i j s t hs ht hxi hyj 2 2 k2 k2 l

/-! ### One route -/

/-- One route. The site `w ∈ B^∞_R` with `w k = r R` is pushed out along coordinate `k` to
`w1 = w + r e_k` and `w2 = w + 2 r e_k`. From `w2` the route moves along coordinate `c` to the
hyperplane `x_c = -σ (R + 4)`, then along the first coordinate `o` to the face
`x_o = -σ (R + 4)`, inside this face to `-σ (R + 4) e_1`, and along the axis to `-σ m e_1`.
Every site other than `w1` has a coordinate of absolute value at least `R + 2`. The last
conclusion classifies the sites: the first piece (`w1` and the segment from `w2`), the second
piece (on the hyperplane `x_c = -σ (R + 4)`), and the rest (with `σ x_o ≤ -(R + 4)`). -/
private theorem side_route (o : Fin d) (ho : (o : ℕ) = 0) (R : ℤ) (hR : 1 ≤ R)
    (m : ℕ) (hm : (d : ℤ) * (R + 4) < m) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (w : Site d) (hw : ∀ l, |w l| ≤ R) (k c : Fin d) (r : ℤ) (hr : r = 1 ∨ r = -1)
    (hwk : w k = r * R) (hck : c = k → r = -σ) :
    ∃ P : Set (Site d),
      ContainsPath P (Function.update w k (r * (R + 1))) ((-σ * m) • e1) ∧
      (∀ z ∈ P, z = Function.update w k (r * (R + 1)) ∨ ∃ l, R + 2 ≤ |z l|) ∧
      (∀ z ∈ P, norm1 z ≤ m ∧ (norm1 z = m → z = (-σ * m) • e1)) ∧
      (∀ z ∈ P, ((σ * z c ≤ σ * Function.update w k (r * (R + 1)) c ∧
          ∀ l, l ≠ c → z l = Function.update w k (r * (R + 1)) l ∨
            z l = Function.update w k (r * (R + 2)) l) ∧ σ * z c ≤ R + 2 ∧ σ * z o ≤ R + 2) ∨
        (σ * z c = -(R + 4) ∧ σ * z o ≤ R + 2) ∨ σ * z o ≤ -(R + 4)) := by
  have hd1 : (1 : ℤ) ≤ d := by
    have : 0 < d := Fin.pos o
    exact_mod_cast this
  have hmN : R + 4 < m := by nlinarith
  obtain ⟨w1, hw1⟩ : ∃ p : Site d, p = Function.update w k (r * (R + 1)) := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ p : Site d, p = Function.update w k (r * (R + 2)) := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ p : Site d, p = Function.update w2 c (-σ * (R + 4)) := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p : Site d, p = Function.update p1 o (-σ * (R + 4)) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ p : Site d, p = (-σ * (R + 4)) • e1 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ p : Site d, p = (-σ * (m : ℤ)) • e1 := ⟨_, rfl⟩
  rw [← hw1, ← hw2, ← hf]
  -- coordinates of the corner points
  have hw1k : w1 k = r * (R + 1) := by rw [hw1, Function.update_self]
  have hw1n : ∀ l, l ≠ k → w1 l = w l := fun l hl => by rw [hw1, Function.update_of_ne hl]
  have hw2k : w2 k = r * (R + 2) := by rw [hw2, Function.update_self]
  have hw2n : ∀ l, l ≠ k → w2 l = w l := fun l hl => by rw [hw2, Function.update_of_ne hl]
  have hp1c : p1 c = -σ * (R + 4) := by rw [hp1, Function.update_self]
  have hp1n : ∀ l, l ≠ c → p1 l = w2 l := fun l hl => by rw [hp1, Function.update_of_ne hl]
  have hp2o : p2 o = -σ * (R + 4) := by rw [hp2, Function.update_self]
  have hp2n : ∀ l, l ≠ o → p2 l = p1 l := fun l hl => by rw [hp2, Function.update_of_ne hl]
  have hp2c : p2 c = -σ * (R + 4) := by
    by_cases h : c = o
    · rw [h, hp2o]
    · rw [hp2n c h, hp1c]
  have heo : e o = -σ * (R + 4) := by simp only [he, smul_e1_apply ho, ↓reduceIte]
  have hen : ∀ l, l ≠ o → e l = 0 := fun l hl => by
    simp only [he, smul_e1_apply ho, hl, ↓reduceIte]
  have hfo : f o = -σ * (m : ℤ) := by simp only [hf, smul_e1_apply ho, ↓reduceIte]
  have hfn : ∀ l, l ≠ o → f l = 0 := fun l hl => by
    simp only [hf, smul_e1_apply ho, hl, ↓reduceIte]
  -- bounds on the corner points
  have hσN : |-σ * (R + 4)| = R + 4 := by
    rw [abs_eq_max_neg]; rcases hσ with rfl | rfl <;> omega
  have bw1 : ∀ l, |w1 l| ≤ R + 1 := by
    intro l
    by_cases hl : l = k
    · rw [hl, hw1k, abs_le]; rcases hr with rfl | rfl <;> constructor <;> omega
    · rw [hw1n l hl]; have := abs_le.mp (hw l); rw [abs_le]; constructor <;> omega
  have bw2 : ∀ l, |w2 l| ≤ R + 2 := by
    intro l
    by_cases hl : l = k
    · rw [hl, hw2k, abs_le]; rcases hr with rfl | rfl <;> constructor <;> omega
    · rw [hw2n l hl]; have := abs_le.mp (hw l); rw [abs_le]; constructor <;> omega
  have bp1 : ∀ l, |p1 l| ≤ R + 4 := by
    intro l
    by_cases hl : l = c
    · rw [hl, hp1c, hσN]
    · rw [hp1n l hl]; have := bw2 l; omega
  have bp2 : ∀ l, |p2 l| ≤ R + 4 := by
    intro l
    by_cases hl : l = o
    · rw [hl, hp2o, hσN]
    · rw [hp2n l hl]; exact bp1 l
  have be : ∀ l, |e l| ≤ R + 4 := by
    intro l
    by_cases hl : l = o
    · rw [hl, heo, hσN]
    · rw [hen l hl, abs_zero]; omega
  -- the route
  obtain ⟨P, hP⟩ : ∃ P : Set (Site d),
      P = {w1} ∪ box w2 p1 ∪ box p1 p2 ∪ box p2 e ∪ box e f := ⟨_, rfl⟩
  have hPmem : ∀ z, z ∈ P ↔
      z = w1 ∨ z ∈ box w2 p1 ∨ z ∈ box p1 p2 ∨ z ∈ box p2 e ∨ z ∈ box e f := by
    intro z; rw [hP]; simp only [Set.mem_union, Set.mem_singleton_iff, or_assoc]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · -- the route is connected
    have hA : Adj w1 w2 := by
      unfold Adj; rw [hw1, hw2, dist1_update_update]
      rcases hr with rfl | rfl <;> norm_num
    have h1 : ContainsPath P w1 w2 :=
      containsPath_of_adj ((hPmem _).mpr (Or.inl rfl))
        ((hPmem _).mpr (Or.inr (Or.inl (containsPath_box w2 p1).mem_left))) hA
    have h2 : ContainsPath P w2 p1 := (containsPath_box w2 p1).mono
      fun z hz => (hPmem z).mpr (Or.inr (Or.inl hz))
    have h3 : ContainsPath P p1 p2 := (containsPath_box p1 p2).mono
      fun z hz => (hPmem z).mpr (Or.inr (Or.inr (Or.inl hz)))
    have h4 : ContainsPath P p2 e := (containsPath_box p2 e).mono
      fun z hz => (hPmem z).mpr (Or.inr (Or.inr (Or.inr (Or.inl hz))))
    have h5 : ContainsPath P e f := (containsPath_box e f).mono
      fun z hz => (hPmem z).mpr (Or.inr (Or.inr (Or.inr (Or.inr hz))))
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  · -- every site other than `w1` is outside `B^∞_{R+1}`
    intro z hz
    rcases (hPmem z).mp hz with rfl | hz | hz | hz | hz
    · left; rfl
    · right
      by_cases hck' : c = k
      · refine ⟨c, ?_⟩
        have h1 := hz c
        have hr' := hck hck'
        rw [hp1c, hck', hw2k] at h1
        rw [hck', abs_eq_max_neg]
        rcases hσ with rfl | rfl <;> rcases hr with rfl | rfl <;> omega
      · refine ⟨k, ?_⟩
        have h1 := hz k
        rw [hp1n k (Ne.symm hck'), hw2k] at h1
        rw [abs_eq_max_neg]
        rcases hr with rfl | rfl <;> omega
    · right; refine ⟨c, ?_⟩
      have h1 := hz c
      rw [hp1c, hp2c] at h1
      rw [abs_eq_max_neg]
      rcases hσ with rfl | rfl <;> omega
    · right; refine ⟨o, ?_⟩
      have h1 := hz o
      rw [hp2o, heo] at h1
      rw [abs_eq_max_neg]
      rcases hσ with rfl | rfl <;> omega
    · right; refine ⟨o, ?_⟩
      have h1 := hz o
      rw [heo, hfo] at h1
      rw [abs_eq_max_neg]
      rcases hσ with rfl | rfl <;> omega
  · -- the route lies in `B_m` and meets `S_m` only at its end
    have hsmall : ∀ z : Site d, (∀ l, |z l| ≤ R + 4) → norm1 z ≤ m ∧ (norm1 z = m → z = f) := by
      intro z hzl
      have := norm1_le_of_forall hzl
      refine ⟨by linarith, fun h => ?_⟩
      exfalso; linarith
    intro z hz
    rcases (hPmem z).mp hz with rfl | hz | hz | hz | hz
    · exact hsmall _ fun l => by have := bw1 l; linarith
    · exact hsmall _ (abs_le_of_mem_box (fun l => by have := bw2 l; linarith) bp1 hz)
    · exact hsmall _ (abs_le_of_mem_box bp1 bp2 hz)
    · exact hsmall _ (abs_le_of_mem_box bp2 be hz)
    · -- the axis
      have hzo := hz o
      rw [heo, hfo] at hzo
      have hzn : ∀ l, l ≠ o → z l = 0 := by
        intro l hl
        have := hz l
        rw [hen l hl, hfn l hl] at this
        simp only [min_self, max_self] at this
        omega
      have hz_eq : z = (z o) • e1 := by
        funext l
        rw [smul_e1_apply ho]
        split_ifs with h
        · rw [h]
        · exact hzn l h
      have hn : norm1 z = |z o| := by
        conv_lhs => rw [hz_eq]
        exact norm1_smul_e1 (by omega) (z o)
      rw [hn, abs_eq_max_neg]
      refine ⟨by rcases hσ with rfl | rfl <;> omega, fun h => ?_⟩
      have hzo' : z o = -σ * (m : ℤ) := by rcases hσ with rfl | rfl <;> omega
      rw [hz_eq, hzo', hf]
  · -- classification of the sites
    intro z hz
    rcases (hPmem z).mp hz with rfl | hz | hz | hz | hz
    · left
      refine ⟨⟨le_refl _, fun l _ => Or.inl rfl⟩, ?_, ?_⟩
      · have := abs_le.mp (bw1 c); rcases hσ with rfl | rfl <;> omega
      · have := abs_le.mp (bw1 o); rcases hσ with rfl | rfl <;> omega
    · left
      have hzc := hz c
      rw [hp1c] at hzc
      have hb2c := abs_le.mp (bw2 c)
      have hzn : ∀ l, l ≠ c → z l = w2 l := by
        intro l hl
        have := hz l
        rw [hp1n l hl] at this
        simp only [min_self, max_self] at this
        omega
      have hc1 : σ * z c ≤ σ * w1 c := by
        by_cases hck' : c = k
        · have hr' := hck hck'
          rw [hck'] at hzc hb2c ⊢
          rw [hw2k] at hzc hb2c
          rw [hw1k]
          rcases hσ with rfl | rfl <;> rcases hr with rfl | rfl <;> omega
        · rw [hw2n c hck'] at hzc hb2c
          rw [hw1n c hck']
          rcases hσ with rfl | rfl <;> omega
      have hc2 : σ * z c ≤ R + 2 := by rcases hσ with rfl | rfl <;> omega
      refine ⟨⟨hc1, fun l hl => Or.inr (hzn l hl)⟩, hc2, ?_⟩
      by_cases hoc : o = c
      · rw [hoc]; exact hc2
      · rw [hzn o hoc]
        have := abs_le.mp (bw2 o)
        rcases hσ with rfl | rfl <;> omega
    · right; left
      have hzc := hz c
      rw [hp1c, hp2c] at hzc
      have hzo := hz o
      rw [hp2o] at hzo
      have hp1o : σ * p1 o ≤ R + 2 := by
        by_cases hoc : o = c
        · rw [hoc, hp1c]; rcases hσ with rfl | rfl <;> omega
        · rw [hp1n o hoc]; have := abs_le.mp (bw2 o); rcases hσ with rfl | rfl <;> omega
      constructor
      · rcases hσ with rfl | rfl <;> omega
      · rcases hσ with rfl | rfl <;> omega
    · right; right
      have hzo := hz o
      rw [hp2o, heo] at hzo
      rcases hσ with rfl | rfl <;> omega
    · right; right
      have hzo := hz o
      rw [heo, hfo] at hzo
      rcases hσ with rfl | rfl <;> omega

/-! ### The two routes -/

/-- The two routes, when `x` is pushed along coordinate `i` (with `x i = s R`), `y` along
coordinate `j` (with `y j = t R`), and both routes start along coordinate `c`: `x` moves down to
`x_c = -(R + 4)` and `y` moves up to `y_c = R + 4`. This needs `x2 c ≤ y2 c`, and that neither
start goes back towards `B^∞_R`. -/
private theorem routes_of_push (hd : 2 ≤ d) (R : ℤ) (hR : 1 ≤ R) (m : ℕ)
    (hm : (d : ℤ) * (R + 4) < m) (x y : Site d) (hx : ∀ l, |x l| ≤ R) (hy : ∀ l, |y l| ≤ R)
    (i j c : Fin d) (s t : ℤ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hxi : x i = s * R) (hyj : y j = t * R) (hxy : 2 ≤ dist1 x y)
    (hG1 : Function.update x i (s * (R + 2)) c ≤ Function.update y j (t * (R + 2)) c)
    (hG2 : c = i → s = -1) (hG3 : c = j → t = 1) :
    Routes R x y := by
  have ho : ((⟨0, by omega⟩ : Fin d) : ℕ) = 0 := rfl
  obtain ⟨Px, hPx1, hPx2, hPx3, hPx4⟩ := side_route ⟨0, by omega⟩ ho R hR m hm 1 (Or.inl rfl)
    x hx i c s hs hxi (fun h => by rw [hG2 h])
  obtain ⟨Py, hPy1, hPy2, hPy3, hPy4⟩ := side_route ⟨0, by omega⟩ ho R hR m hm (-1) (Or.inr rfl)
    y hy j c t ht hyj (fun h => by rw [hG3 h]; norm_num)
  have hd1 : (1 : ℤ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hneg : ((-1 : ℤ) * (m : ℤ)) • (e1 : Site d) = -((m : ℤ) • e1) := by
    rw [neg_one_mul, neg_smul]
  have hpos : (-(-1 : ℤ) * (m : ℤ)) • (e1 : Site d) = (m : ℤ) • e1 := by
    rw [neg_neg, one_mul]
  rw [hneg] at hPx1 hPx3
  rw [hpos] at hPy1 hPy3
  have hadj : ∀ (w : Site d) (k : Fin d) (r : ℤ), (r = 1 ∨ r = -1) → w k = r * R →
      Adj w (Function.update w k (r * (R + 1))) := by
    intro w k r hr hwk
    rw [adj_comm]
    unfold Adj
    rw [dist1_update_left, dist1_self, sub_self, abs_zero, hwk]
    rcases hr with rfl | rfl <;> norm_num
  -- sites far from `B^∞_R`
  have hfar : ∀ z b : Site d, (∃ l, R + 2 ≤ |z l|) → (∀ l, |b l| ≤ R) → ¬ Adj z b := by
    rintro z b ⟨l, hl⟩ hb
    refine (far_of_coord l ?_).2
    have := abs_le.mp (hb l)
    rw [abs_eq_max_neg] at hl ⊢
    omega
  have hout : ∀ (w z : Site d) (k : Fin d) (r : ℤ), (r = 1 ∨ r = -1) → w k = r * R →
      (z = Function.update w k (r * (R + 1)) ∨ ∃ l, R + 2 ≤ |z l|) → z ∉ ballInf 0 R := by
    rintro w z k r hr hwk (rfl | ⟨l, hl⟩) hz
    · have := mem_ballInf_zero.mp hz k
      rw [Function.update_self, abs_eq_max_neg] at this
      rcases hr with rfl | rfl <;> omega
    · have := mem_ballInf_zero.mp hz l
      rw [abs_eq_max_neg] at this hl
      omega
  refine ⟨m, Function.update x i (s * (R + 1)), Function.update y j (t * (R + 1)), Px, Py,
    by nlinarith, hadj x i s hs hxi, hadj y j t ht hyj, hPx1, hPy1, ?_, ?_,
    fun z hz => hout x z i s hs hxi (hPx2 z hz), fun z hz => hout y z j t ht hyj (hPy2 z hz),
    hPx3, hPy3, ?_⟩
  · intro z hz b hb hzb
    rcases hPx2 z hz with rfl | hl
    · exact push_adj R x b (mem_ballInf_zero.mp hb) i s hs hxi hzb
    · exact absurd hzb (hfar z b hl (mem_ballInf_zero.mp hb))
  · intro z hz b hb hzb
    rcases hPy2 z hz with rfl | hl
    · exact push_adj R y b (mem_ballInf_zero.mp hb) j t ht hyj hzb
    · exact absurd hzb (hfar z b hl (mem_ballInf_zero.mp hb))
  · -- the routes are far apart
    intro z hz z' hz'
    rcases hPx4 z hz with ⟨⟨hzc, hzl⟩, hzc2, hzo2⟩ | ⟨hzc, hzo⟩ | hzo <;>
      rcases hPy4 z' hz' with ⟨⟨hzc', hzl'⟩, hzc2', hzo2'⟩ | ⟨hzc', hzo'⟩ | hzo'
    · apply far_of_two_le
      refine le_trans hxy (start_sep R x y hx hy i j c s t hs ht hxi hyj hG1 hG2 hG3 z z'
        (by linarith) hzl (by linarith) hzl')
    all_goals first
      | exact far_of_coord c (by rw [abs_eq_max_neg]; omega)
      | exact far_of_coord ⟨0, by omega⟩ (by rw [abs_eq_max_neg]; omega)

/-- Routes exist for `(u, v)` or for `(v, u)`. If `u` and `v` are not pushed out along the same
coordinate in the same direction, the routes start along the coordinate along which `u` is pushed;
otherwise they start along a coordinate in which `u` and `v` differ. -/
private theorem routes_or (hd : 2 ≤ d) (R : ℤ) (hR : 1 ≤ R) (m : ℕ)
    (hm : (d : ℤ) * (R + 4) < m) (u v : Site d) (hu : u ∈ sphereInf 0 R)
    (hv : v ∈ sphereInf 0 R) (huv : 2 ≤ dist1 u v) :
    Routes R u v ∨ Routes R v u := by
  obtain ⟨hub, i, hui⟩ := hu
  obtain ⟨hvb, j, hvj⟩ := hv
  simp only [Pi.zero_apply, sub_zero] at hub hui hvb hvj
  obtain ⟨s, hs, hsi⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ u i = s * R := by
    rcases (abs_eq (by omega : (0 : ℤ) ≤ R)).mp hui with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  obtain ⟨t, ht, htj⟩ : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ v j = t * R := by
    rcases (abs_eq (by omega : (0 : ℤ) ≤ R)).mp hvj with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  have hvu : 2 ≤ dist1 v u := by rwa [dist1_comm]
  by_cases hsame : i = j ∧ s = t
  · obtain ⟨rfl, rfl⟩ := hsame
    have hne : u ≠ v := by
      intro h; rw [h, dist1_self] at huv; omega
    obtain ⟨k, hk⟩ : ∃ k, u k ≠ v k := by
      by_contra h
      push Not at h
      exact hne (funext h)
    have hki : k ≠ i := by
      intro h; subst h; exact hk (by rw [hsi, htj])
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · left
      refine routes_of_push hd R hR m hm u v hub hvb i i k s s hs hs hsi htj huv ?_
        (fun h => absurd h hki) (fun h => absurd h hki)
      rw [Function.update_of_ne hki, Function.update_of_ne hki]
      exact hlt.le
    · right
      refine routes_of_push hd R hR m hm v u hvb hub i i k s s hs hs htj hsi hvu ?_
        (fun h => absurd h hki) (fun h => absurd h hki)
      rw [Function.update_of_ne hki, Function.update_of_ne hki]
      exact hgt.le
  · rcases hs with rfl | rfl
    · -- `u` is pushed up along `i`: the route of `v` moves down along `i`
      right
      refine routes_of_push hd R hR m hm v u hvb hub j i i t 1 ht (Or.inl rfl) htj hsi hvu ?_
        ?_ (fun _ => rfl)
      · rw [Function.update_self, Function.update_apply]
        have := abs_le.mp (hvb i)
        split_ifs <;> rcases ht with rfl | rfl <;> omega
      · intro h; subst h
        rcases ht with rfl | rfl
        · exact absurd ⟨rfl, rfl⟩ hsame
        · rfl
    · -- `u` is pushed down along `i`: it moves on down along `i`
      left
      refine routes_of_push hd R hR m hm u v hub hvb i j i (-1) t (Or.inr rfl) ht hsi htj huv ?_
        (fun _ => rfl) ?_
      · rw [Function.update_self, Function.update_apply]
        have := abs_le.mp (hvb i)
        split_ifs <;> rcases ht with rfl | rfl <;> omega
      · intro h; subst h
        rcases ht with rfl | rfl
        · rfl
        · exact absurd ⟨rfl, rfl⟩ hsame

/-! ### The gadget -/

/-- **Lemma 2.2.** Let `E0` be an essential enhancement of site percolation on `ℤ^d` with range
`rE`. There are an integer `m > rE` and a finite set `ω_g` with `ω_g ⊆ B_m`,
`ω_g ∩ S_m = {m e_1, -m e_1}`, such that `ω_g` contains no path from `-m e_1` to `m e_1` while
`ω_g ∪ E0(ω_g)` does. -/
theorem gadget (hd : 2 ≤ d) (E0 : Set (Site d) → Set (Site d)) (rE : ℕ) (hE : HasRange E0 rE)
    (hess : IsEssential E0) : ∃ (m : ℕ) (ωg : Set (Site d)), IsGadget E0 rE m ωg := by
  have hsub : ∀ ω, E0 ω ⊆ ballInf 0 rE := fun ω z hz =>
    mem_ballInf_zero.mpr (abs_le_of_mem_ball (hE.2 ω hz))
  obtain ⟨ω, u, v, hu, hv, huS, hvS, hjoin, hnot⟩ := essential_pair E0 rE hsub hess
  have hR1 : (1 : ℤ) ≤ (rE : ℤ) + 1 := by have := Int.natCast_nonneg rE; omega
  have huv : 2 ≤ dist1 u v := by
    have h0 : u ≠ v := fun h => hnot (h ▸ containsPath_refl ⟨hu, huS.1⟩)
    have h1 : ¬ Adj u v := fun h => hnot (containsPath_of_adj ⟨hu, huS.1⟩ ⟨hv, hvS.1⟩ h)
    have h2 : dist1 u v ≠ 0 := fun h => h0 ((dist1_eq_zero_iff u v).mp h)
    have := dist1_nonneg u v
    unfold Adj at h1
    omega
  have hm : (d : ℤ) * ((rE : ℤ) + 1 + 4) < ((d * (rE + 6) : ℕ) : ℤ) := by
    have : (0 : ℤ) < d := by exact_mod_cast (by omega : 0 < d)
    push_cast
    nlinarith
  rcases routes_or hd ((rE : ℤ) + 1) hR1 (d * (rE + 6)) hm u v huS hvS huv with h | h
  · exact gadget_of_routes hd E0 rE hE _ rfl ω u v hu huS.1 hjoin hnot h
  · exact gadget_of_routes hd E0 rE hE _ rfl ω v u hv hvS.1 hjoin.symm (fun h' => hnot h'.symm) h

end BBR
