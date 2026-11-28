import BBRAG.Measure

/-!
# `p_c^site(ℤ^d) > 0` (path counting)

If the origin lies in an infinite open cluster, for every `n` some path of `n` steps from the
origin has all its `n + 1` sites open; there are at most `(2d)^n` such walks, each open with
probability `p^{n+1}`. So `θ(p) = 0` for `p < 1/(2d)`, and `p_c ≥ 1/(4d) > 0`. This certifies
that the conclusion of Conjecture 1 is not vacuous.
-/

open MeasureTheory ProbabilityTheory unitInterval

namespace BBR

variable {d : ℕ}

/-- A finite set containing every walk with `n` steps starting at `a`, as lists of `n + 1`
sites: the first site is `a`, and each further site is one of the `2d` neighbours of the
previous one. -/
private noncomputable def nStepWalks : ℕ → Site d → Finset (List (Site d))
  | 0, a => {[a]}
  | n + 1, a => (nbrs a).biUnion fun b => (nStepWalks n b).image (List.cons a)

private theorem card_nStepWalks_le (n : ℕ) (a : Site d) :
    (nStepWalks n a).card ≤ (2 * d) ^ n := by
  induction n generalizing a with
  | zero => simp [nStepWalks]
  | succ n ih =>
    rw [nStepWalks]
    calc ((nbrs a).biUnion fun b => (nStepWalks n b).image (List.cons a)).card
        ≤ ∑ b ∈ nbrs a, ((nStepWalks n b).image (List.cons a)).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ nbrs a, (2 * d) ^ n :=
          Finset.sum_le_sum fun b _ => Finset.card_image_le.trans (ih b)
      _ = (2 * d) ^ (n + 1) := by
          rw [Finset.sum_const, card_nbrs, smul_eq_mul, pow_succ, mul_comm]

private theorem length_of_mem_nStepWalks {n : ℕ} {a : Site d} {P : List (Site d)}
    (h : P ∈ nStepWalks n a) : P.length = n + 1 := by
  induction n generalizing a P with
  | zero =>
    rw [nStepWalks, Finset.mem_singleton] at h
    rw [h]
    rfl
  | succ n ih =>
    rw [nStepWalks, Finset.mem_biUnion] at h
    obtain ⟨b, -, hb⟩ := h
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hb
    rw [List.length_cons, ih hQ]

private theorem mem_nStepWalks {n : ℕ} {a : Site d} {l : List (Site d)}
    (h : (a :: l).IsChain Adj) (hl : l.length = n) : a :: l ∈ nStepWalks n a := by
  induction n generalizing a l with
  | zero =>
    rw [List.length_eq_zero_iff] at hl
    subst hl
    simp [nStepWalks]
  | succ n ih =>
    obtain ⟨b, l', rfl⟩ : ∃ b l', l = b :: l' := by
      cases l with
      | nil => simp at hl
      | cons b l' => exact ⟨b, l', rfl⟩
    rw [nStepWalks, Finset.mem_biUnion]
    refine ⟨b, mem_nbrs.mpr h.rel, Finset.mem_image.mpr ⟨b :: l', ih h.of_cons ?_, rfl⟩⟩
    simpa using hl

/-- Along a walk, the distance from the first site grows by at most one per step. -/
private theorem dist1_le_steps_of_isChain {a : Site d} {l : List (Site d)}
    (h : (a :: l).IsChain Adj) : ∀ z ∈ a :: l, dist1 z a ≤ l.length := by
  induction l generalizing a with
  | nil =>
    intro z hz
    rw [List.mem_singleton.mp hz, dist1_self]
    simp
  | cons b l ih =>
    intro z hz
    have hab : Adj a b := h.rel
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [dist1_self]
      positivity
    · have h1 := ih h.of_cons z hz
      have h2 := dist1_triangle z b a
      have h3 : dist1 b a = 1 := by rw [dist1_comm]; exact hab
      simp only [List.length_cons]
      push_cast
      linarith

/-- If the open cluster of the origin is infinite, then for every `n` some path with `n + 1`
sites starting at the origin has all its sites open. -/
private theorem exists_long_open_path_of_infinite {ω : Set (Site d)}
    (hω : OriginInInfiniteCluster ω) (n : ℕ) :
    ∃ P : List (Site d), P.IsChain Adj ∧ P.Nodup ∧ P.head? = some 0 ∧ P.length = n + 1 ∧
      ∀ z ∈ P, z ∈ ω := by
  obtain ⟨x, hx, hxn⟩ := (Set.Infinite.sdiff hω (ball_finite (0 : Site d) n)).nonempty
  obtain ⟨P, hP, h0, hxP, hPω⟩ := hx
  obtain ⟨a, l, rfl⟩ : ∃ a l, P = a :: l := by
    cases P with
    | nil => simp at h0
    | cons a l => exact ⟨a, l, rfl⟩
  simp only [List.head?_cons, Option.some.injEq] at h0
  subst h0
  have hlen : dist1 x 0 ≤ l.length :=
    dist1_le_steps_of_isChain hP.1.2 x (List.mem_of_mem_getLast? hxP)
  have hn : ¬ dist1 x 0 ≤ n := hxn
  refine ⟨(0 :: l).take (n + 1), hP.1.2.take (n + 1), hP.2.sublist (List.take_sublist _ _),
    by simp, ?_, fun z hz => hPω z (List.mem_of_mem_take hz)⟩
  rw [List.length_take, List.length_cons]
  omega

/-- The union bound over the walks with `n` steps from the origin:
`P_p(0 lies in an infinite open cluster) ≤ (2d)^n p^{n+1}`. -/
private theorem sitePerc_infiniteCluster_le_pathCount (p : I) (n : ℕ) :
    sitePerc d p {ω | OriginInInfiniteCluster ω} ≤
      ((2 * d) ^ n : ℕ) * ENNReal.ofReal ((p : ℝ) ^ (n + 1)) := by
  classical
  set F := (nStepWalks n (0 : Site d)).filter (fun P => P.Nodup)
  set C : List (Site d) → Set (Set (Site d)) :=
    fun P => {ω | ∀ x ∈ P.toFinset, (x ∈ ω ↔ x ∈ P.toFinset)} with hCdef
  have hsub : {ω | OriginInInfiniteCluster ω} ⊆ ⋃ P ∈ F, C P := by
    intro ω hω
    obtain ⟨P, hc, hnd, h0, hlen, hPω⟩ := exists_long_open_path_of_infinite hω n
    obtain ⟨a, l, rfl⟩ : ∃ a l, P = a :: l := by
      cases P with
      | nil => simp at h0
      | cons a l => exact ⟨a, l, rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at h0
    subst h0
    refine Set.mem_biUnion (Finset.mem_filter.mpr
      ⟨mem_nStepWalks hc (by simpa using hlen), hnd⟩) ?_
    intro x hx
    exact ⟨fun _ => hx, fun _ => hPω x (List.mem_toFinset.mp hx)⟩
  have hC : ∀ P ∈ F, sitePerc d p (C P) = ENNReal.ofReal ((p : ℝ) ^ (n + 1)) := by
    intro P hP
    rw [Finset.mem_filter] at hP
    have hcard : P.toFinset.card = n + 1 := by
      rw [List.toFinset_card_of_nodup hP.2]
      exact length_of_mem_nStepWalks hP.1
    rw [hCdef, sitePerc_cyl P.toFinset P.toFinset subset_rfl p, wt]
    congr 1
    rw [Finset.prod_congr rfl (fun x hx => ite_eq_left hx), Finset.prod_const, hcard]
  calc sitePerc d p {ω | OriginInInfiniteCluster ω} ≤ sitePerc d p (⋃ P ∈ F, C P) :=
        measure_mono hsub
    _ ≤ ∑ P ∈ F, sitePerc d p (C P) := measure_biUnion_finset_le F C
    _ = ∑ _P ∈ F, ENNReal.ofReal ((p : ℝ) ^ (n + 1)) := Finset.sum_congr rfl hC
    _ = (F.card : ENNReal) * ENNReal.ofReal ((p : ℝ) ^ (n + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * d) ^ n : ℕ) * ENNReal.ofReal ((p : ℝ) ^ (n + 1)) := by
        gcongr
        exact (Finset.card_filter_le _ _).trans (card_nStepWalks_le n 0)

/-- `θ(p) = 0` when `2 d p < 1`. -/
private theorem theta0_eq_zero_of_two_mul_lt_one (p : I) (hp : 2 * (d : ℝ) * p < 1) :
    theta0 d p = 0 := by
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hbound : ∀ n : ℕ,
      (sitePerc d p {ω | OriginInInfiniteCluster ω}).toReal ≤ (2 * d * (p : ℝ)) ^ n := by
    intro n
    have h1 := sitePerc_infiniteCluster_le_pathCount (d := d) p n
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at h1
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    calc (((2 * d) ^ n : ℕ) : ℝ) * (p : ℝ) ^ (n + 1) = (2 * d * p) ^ n * p := by
          push_cast
          ring
      _ ≤ (2 * d * p) ^ n := mul_le_of_le_one_right (by positivity) hp1
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 2 * (d : ℝ) * p) hp
  exact le_antisymm (ge_of_tendsto' hlim hbound) ENNReal.toReal_nonneg

theorem pcSite_pos (hd : 1 ≤ d) : 0 < pcSite d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq0 : (0 : ℝ) < 1 / (4 * d) := by positivity
  have hq1 : (1 : ℝ) / (4 * d) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  let p : I := ⟨1 / (4 * d), hq0.le, hq1⟩
  have h0 : theta0 d p = 0 := by
    refine theta0_eq_zero_of_two_mul_lt_one p ?_
    show 2 * (d : ℝ) * (1 / (4 * d)) < 1
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have h2 : 2 * (d : ℝ) * (1 / (4 * d)) = 1 / 2 := by
      field_simp
      ring
    rw [h2]
    norm_num
  have hbdd : BddAbove {x : ℝ | ∃ p : I, (p : ℝ) = x ∧ theta0 d p = 0} :=
    ⟨1, fun x ⟨p, hp, _⟩ => hp ▸ p.2.2⟩
  exact hq0.trans_le (le_csSup hbdd ⟨p, rfl, h0⟩)

end BBR
