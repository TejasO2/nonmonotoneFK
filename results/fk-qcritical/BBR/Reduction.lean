import BBR.Case3
import BBR.Gadget
import BBR.Layers

/-!
# Theorem 2.13 (CL(d) implies Claim 5): Cases 1 and 2 and the assembly

Case 1 is Proposition 2.12; Case 2 moves the pivotal site out to `S_{K+19}`; Case 3 is in `Case3.lean`.
-/

namespace BBR

variable {d : ℕ}

/-- The property of CL(d) is monotone in `K`. -/
private lemma reduction_clProperty_mono {ρ₀ K₀ K : ℕ} (h : CLProperty d ρ₀ K₀) (hK : K₀ ≤ K) :
    CLProperty d ρ₀ K := by
  intro P v hP hv hhead hlast
  have hsub : ball v (K₀ : ℤ) ⊆ ball v (K : ℤ) := ball_mono (by exact_mod_cast hK)
  obtain ⟨c, ρ, hρ, hball, h3, a, g, ha, hg, hnc⟩ :=
    h P v hP hv (fun x hx hxb => hhead x hx (hsub hxb)) (fun x hx hxb => hlast x hx (hsub hxb))
  exact ⟨c, ρ, hρ, hball.trans hsub, h3, a, g, ha, hg, hnc⟩

/-- A ray from `v` along the first coordinate axis, moving away from the origin: its sites
`f s`, `s ≥ 0`, have norm `|v| + s`, and `|f s - f s'| = |s - s'|`. -/
private lemma reduction_exists_ray (hd : 1 ≤ d) (v : Site d) :
    ∃ f : ℤ → Site d, (∀ s, 0 ≤ s → norm1 (f s) = norm1 v + s) ∧
      (∀ s s', dist1 (f s) (f s') = |s - s'|) ∧ f 0 = v := by
  set i : Fin d := ⟨0, by omega⟩
  obtain ⟨σ, hσ, hσv⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ 0 ≤ σ * v i := by
    by_cases h : 0 ≤ v i
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  refine ⟨fun s => Function.update v i (v i + s * σ), ?_, ?_, ?_⟩
  · intro s hs
    simp only
    rw [norm1_update]
    rcases hσ with rfl | rfl
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
  · intro s s'
    simp only
    rw [dist1_update_left, dist1_comm, dist1_update_left, dist1_self, Function.update_self]
    have e1 : v i - v i = 0 := by ring
    have e2 : v i + s' * σ - v i = s' * σ := by ring
    have e3 : v i - (v i + s' * σ) = -(s' * σ) := by ring
    have e4 : v i + s * σ - (v i + s' * σ) = (s - s') * σ := by ring
    have hσ1 : |σ| = 1 := by
      rcases hσ with rfl | rfl <;> norm_num
    rw [e1, e2, e3, e4, abs_neg, abs_mul, abs_mul, hσ1, abs_zero]
    ring
  · simp only [zero_mul, add_zero, Function.update_eq_self]

/-- A walk that meets `B` and ends outside `B` leaves `B` for the last time: there are adjacent
sites `x' ∈ B` and `x'' ∉ B` such that the rest of the walk, from `x''` on, avoids `B`. -/
private lemma reduction_exists_last_exit {A B : Set (Site d)} :
    ∀ {Γ : List (Site d)} {y : Site d}, IsWalk Γ → Γ.getLast? = some y → (∀ z ∈ Γ, z ∈ A) →
      (∃ z ∈ Γ, z ∈ B) → y ∉ B →
      ∃ x' x'', x' ∈ B ∧ x'' ∉ B ∧ Adj x' x'' ∧ ContainsPath (A \ B) x'' y
  | [], _, hΓ, _, _, _, _ => absurd rfl hΓ.1
  | [a], y, _, hl, _, hB, hy => by
      obtain ⟨z, hz, hzB⟩ := hB
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      simp only [List.mem_singleton] at hz
      subst hz
      subst hl
      exact absurd hzB hy
  | a :: b :: Γ, y, hΓ, hl, hA, hB, hy => by
      have hadj : Adj a b := (List.isChain_cons_cons.mp hΓ.2).1
      have hΓ' : IsWalk (b :: Γ) := ⟨List.cons_ne_nil _ _, (List.isChain_cons_cons.mp hΓ.2).2⟩
      have hl' : (b :: Γ).getLast? = some y := by
        rw [← hl, List.getLast?_cons_cons]
      have hA' : ∀ z ∈ b :: Γ, z ∈ A := fun z hz => hA z (List.mem_cons_of_mem _ hz)
      by_cases hB' : ∃ z ∈ b :: Γ, z ∈ B
      · exact reduction_exists_last_exit hΓ' hl' hA' hB' hy
      · simp only [not_exists, not_and] at hB'
        have haB : a ∈ B := by
          obtain ⟨z, hz, hzB⟩ := hB
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hzB
          · exact absurd hzB (hB' z hz)
        refine ⟨a, b, haB, hB' b List.mem_cons_self, hadj, ?_⟩
        rw [containsPath_iff_walk]
        exact ⟨b :: Γ, hΓ', rfl, hl', fun z hz => ⟨hA' z hz, hB' z hz⟩⟩

/-- **Theorem 2.13, Case 2** (`|v| ≤ K + 10`). Let `w` be a site of `S_{K+19}` nearest to `v`
(at distance `K + 19 - |v|`), and open every site of `B_{K+21}` except the sites of `S_{K+19}`
other than `w`. Then `w` is p-pivotal, and the main case applies at `w`. -/
private lemma reduction_case2 (hd : 2 ≤ d) (E0 : Set (Site d) → Set (Site d)) (rE : ℕ)
    (hE : HasRange E0 rE) (m : ℕ) (ωg : Set (Site d)) (hg : IsGadget E0 rE m ωg) (K : ℕ)
    (hK : CLProperty d (max (2 * d + 1) (max (m + 13) 20)) K)
    (hKρ : max (2 * d + 1) (max (m + 13) 20) + 1 ≤ K)
    (L : ℕ) (hL : 100 * (3 * K + 100) ≤ L) (ω α : Set (Site d)) (v : Site d)
    (hpiv : PPivotal E0 L ω α v) (hα : α ∩ ball v (3 * (K : ℤ) + 100) = ∅)
    (hv : norm1 v ≤ (K : ℤ) + 10) :
    ∃ (ω'' : Set (Site d)) (c : Site d),
      (∀ x, x ∉ ball v (3 * (K : ℤ) + 100) → (x ∈ ω'' ↔ x ∈ ω)) ∧
      c ∈ ball v (3 * (K : ℤ) + 100) ∧ SPivotal E0 L ω'' α c := by
  have hm : rE < m := hg.1
  have hKm : m + 14 ≤ K :=
    le_trans (Nat.succ_le_succ (le_trans (le_max_left _ _) (le_max_right _ _))) hKρ
  have hLK : K * 300 + 10000 ≤ L := by omega
  have hv0 := norm1_nonneg v
  have h0v : dist1 (0 : Site d) v = norm1 v := by rw [dist1_comm, dist1_zero_right]
  -- `α` is far from `v`
  have hαv : ∀ a ∈ α, 3 * (K : ℤ) + 100 < dist1 a v := by
    intro a ha
    by_contra h
    have hmem : a ∈ α ∩ ball v (3 * (K : ℤ) + 100) := ⟨ha, not_lt.mp h⟩
    rw [hα] at hmem
    exact hmem
  -- a site `w = f t ∈ S_{K+19}` nearest to `v`, with an inner and an outer neighbour
  obtain ⟨f, hfn, hfd, hf0⟩ := reduction_exists_ray (d := d) (by omega) v
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = (K : ℤ) + 19 - norm1 v := ⟨_, rfl⟩
  have hw : norm1 (f t) = (K : ℤ) + 19 := by
    rw [hfn t (by omega)]
    omega
  have hwm : norm1 (f (t - 1)) = (K : ℤ) + 18 := by
    rw [hfn _ (by omega)]
    omega
  have hwp : norm1 (f (t + 1)) = (K : ℤ) + 20 := by
    rw [hfn _ (by omega)]
    omega
  have hwv : dist1 (f t) v = t := by
    rw [← hf0, hfd, sub_zero, abs_of_nonneg (by omega)]
  have hadj1 : Adj (f (t - 1)) (f t) := by
    unfold Adj
    rw [hfd, show t - 1 - t = -1 by ring]
    norm_num
  have hadj2 : Adj (f t) (f (t + 1)) := by
    unfold Adj
    rw [hfd, show t - (t + 1) = -1 by ring]
    norm_num
  -- the region `Ω = B_{K+21}`, which no activated enhancement reads or writes
  have hαΩ : ∀ a ∈ α, ∀ x ∈ ball (0 : Site d) ((K : ℤ) + 21), (rE : ℤ) < dist1 x a := by
    intro a ha x hx
    have h1 := hαv a ha
    have h2 : dist1 x 0 ≤ (K : ℤ) + 21 := hx
    have h3 := dist1_triangle a x v
    have h4 := dist1_triangle x 0 v
    rw [dist1_comm a x] at h3
    rw [h0v] at h4
    linarith
  obtain ⟨Y, hYΩ, hY⟩ := locality E0 rE hE ω α (ball (0 : Site d) ((K : ℤ) + 21)) hαΩ
  have hYn : ∀ x ∈ Y, x ∉ ball (0 : Site d) ((K : ℤ) + 21) :=
    fun x hx hxΩ => Set.disjoint_left.mp hYΩ hx hxΩ
  have hvΩ : v ∈ ball (0 : Site d) ((K : ℤ) + 21) := by
    rw [mem_ball, dist1_zero_right]
    omega
  have hwΩ : f t ∈ ball (0 : Site d) ((K : ℤ) + 21) := by
    rw [mem_ball, dist1_zero_right]
    omega
  -- the modified configuration `ω₁`
  set ω₁ : Set (Site d) := (ω \ ball 0 ((K : ℤ) + 21)) ∪
    (ball 0 ((K : ℤ) + 21) \ sphere 0 ((K : ℤ) + 19)) ∪ {f t} with hω₁
  have hmem₁ : ∀ z : Site d, dist1 z 0 ≤ (K : ℤ) + 21 → dist1 z 0 ≠ (K : ℤ) + 19 → z ∈ ω₁ :=
    fun z h1 h2 => Or.inl (Or.inr ⟨h1, h2⟩)
  have hwω₁ : f t ∈ ω₁ := Or.inr rfl
  have hagree₁ : ∀ x, x ∉ ball (0 : Site d) ((K : ℤ) + 21) → (x ∈ ω₁ ↔ x ∈ ω) := by
    intro x hx
    simp only [hω₁, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ((⟨h, -⟩ | ⟨h, -⟩) | rfl)
      · exact h
      · exact absurd h hx
      · exact absurd hwΩ hx
    · intro h
      exact Or.inl (Or.inl ⟨h, hx⟩)
  have hEω₁ : enhanced E0 ω₁ α = ω₁ ∪ Y := (hY ω₁ hagree₁).1
  -- `w` is p-pivotal in `(ω₁, α)`
  have hpiv₁ : PPivotal E0 L ω₁ α (f t) := by
    constructor
    · rw [Set.insert_eq_of_mem hwω₁, hEω₁]
      obtain ⟨y, hyL, hpath⟩ := hpiv.1
      have hagv : ∀ x, x ∉ ball (0 : Site d) ((K : ℤ) + 21) → (x ∈ insert v ω ↔ x ∈ ω) := by
        intro x hx
        rw [Set.mem_insert_iff]
        constructor
        · rintro (rfl | h)
          · exact absurd hvΩ hx
          · exact h
        · exact Or.inr
      rw [(hY _ hagv).1] at hpath
      have hyn : dist1 y 0 = L := hyL
      obtain ⟨Γ, hΓ, hΓh, hΓl, hΓA⟩ := hpath
      have h0Ω : (0 : Site d) ∈ ball (0 : Site d) ((K : ℤ) + 21) := by
        rw [mem_ball, dist1_self]
        omega
      have hyΩ : y ∉ ball (0 : Site d) ((K : ℤ) + 21) := by
        rw [mem_ball, hyn]
        omega
      obtain ⟨x', x'', hx', hx'', hadj, hpath'⟩ :=
        reduction_exists_last_exit hΓ.1 hΓl hΓA ⟨0, List.mem_of_mem_head? hΓh, h0Ω⟩ hyΩ
      have hx'S : dist1 x' 0 = (K : ℤ) + 21 := by
        have h1 : dist1 x' 0 ≤ (K : ℤ) + 21 := hx'
        have h2 : ¬ dist1 x'' 0 ≤ (K : ℤ) + 21 := hx''
        rcases adj_layer hadj 0 with h | h <;> omega
      have hsub1 : (insert v ω ∪ Y) \ ball (0 : Site d) ((K : ℤ) + 21) ⊆ ω₁ ∪ Y := by
        rintro z ⟨hz, hzΩ⟩
        rcases hz with hz | hz
        · rcases (Set.mem_insert_iff.mp hz) with rfl | hz
          · exact absurd hvΩ hzΩ
          · exact Or.inl ((hagree₁ z hzΩ).mpr hz)
        · exact Or.inr hz
      have hpath'' := hpath'.mono hsub1
      have p1 : ContainsPath ω₁ 0 (f (t - 1)) := by
        refine (siteConnected_ball 0 ((K : ℤ) + 18) 0 ?_ (f (t - 1)) ?_).mono ?_
        · rw [mem_ball, dist1_self]
          omega
        · rw [mem_ball, dist1_zero_right]
          omega
        · intro z hz
          have hz' : dist1 z 0 ≤ (K : ℤ) + 18 := hz
          exact hmem₁ z (by omega) (by omega)
      have p2 : ContainsPath ω₁ (f (t - 1)) (f t) :=
        containsPath_of_adj (hmem₁ _ (by rw [dist1_zero_right]; omega)
          (by rw [dist1_zero_right]; omega)) hwω₁ hadj1
      have p3 : ContainsPath ω₁ (f t) (f (t + 1)) :=
        containsPath_of_adj hwω₁ (hmem₁ _ (by rw [dist1_zero_right]; omega)
          (by rw [dist1_zero_right]; omega)) hadj2
      have p4 : ContainsPath ω₁ (f (t + 1)) x' := by
        rw [dist1_zero_right] at hx'S
        refine (two_layers_connected hd ((K : ℤ) + 20) (by omega) (f (t + 1)) (Or.inl hwp) x'
          (Or.inr (by omega))).mono ?_
        intro z hz
        have hz' : norm1 z = (K : ℤ) + 20 ∨ norm1 z = (K : ℤ) + 20 + 1 := hz
        exact hmem₁ z (by rw [dist1_zero_right]; omega) (by rw [dist1_zero_right]; omega)
      have hx'ω₁ : x' ∈ ω₁ := hmem₁ x' (by omega) (by omega)
      have p5 : ContainsPath (ω₁ ∪ Y) x' y :=
        (containsPath_of_adj (Or.inl hx'ω₁) hpath''.mem_left hadj).trans hpath''
      exact ⟨y, hyL, ((((p1.trans p2).trans p3).trans p4).mono Set.subset_union_left).trans p5⟩
    · rintro ⟨y, hyL, hpath⟩
      have hagw : ∀ x, x ∉ ball (0 : Site d) ((K : ℤ) + 21) → (x ∈ ω₁ \ {f t} ↔ x ∈ ω) := by
        intro x hx
        rw [Set.mem_sdiff, Set.mem_singleton_iff, hagree₁ x hx]
        constructor
        · exact And.left
        · intro h
          exact ⟨h, fun hxw => hx (hxw ▸ hwΩ)⟩
      rw [(hY _ hagw).1] at hpath
      obtain ⟨Q, hQ, hQh, hQl, hQA⟩ := hpath
      have hyn : dist1 y 0 = L := hyL
      obtain ⟨z, hzQ, hz⟩ := hQ.1.exists_layer hQh hQl 0 (s := (K : ℤ) + 19) (by
        rw [dist1_self, hyn]
        constructor <;> omega)
      have hzΩ : z ∈ ball (0 : Site d) ((K : ℤ) + 21) := by
        rw [mem_ball]
        omega
      rcases hQA z hzQ with ⟨hz1, hzw⟩ | hzY
      · rcases hz1 with (⟨-, hzΩ'⟩ | ⟨-, hzS⟩) | hzw'
        · exact hzΩ' hzΩ
        · exact hzS hz
        · exact hzw hzw'
      · exact hYn z hzY hzΩ
  -- the main case at `w`
  have hαw : α ∩ ball (f t) ((K : ℤ) + rE) = ∅ := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro ha haw
    have h1 := hαv a ha
    have h2 : dist1 a (f t) ≤ (K : ℤ) + rE := haw
    have h3 := dist1_triangle a (f t) v
    omega
  obtain ⟨ω'', c, hagree'', hc, hsp⟩ := main_case hd E0 rE hE m ωg hg K hK hKρ L ω₁ α (f t)
    hpiv₁ (by omega) (by omega) hαw
  refine ⟨ω'', c, ?_, ?_, hsp⟩
  · intro x hx
    have h1 : 3 * (K : ℤ) + 100 < dist1 x v := not_le.mp hx
    have hxw : x ∉ ball (f t) (K : ℤ) := by
      intro h
      have h2 : dist1 x (f t) ≤ K := h
      have h3 := dist1_triangle x (f t) v
      omega
    have hxΩ : x ∉ ball (0 : Site d) ((K : ℤ) + 21) := by
      intro h
      have h2 : dist1 x 0 ≤ (K : ℤ) + 21 := h
      have h3 := dist1_triangle x 0 v
      rw [h0v] at h3
      omega
    rw [hagree'' x hxw, hagree₁ x hxΩ]
  · have h2 : dist1 c (f t) ≤ K := hc
    have h3 := dist1_triangle c (f t) v
    rw [mem_ball]
    omega

/-- **Theorem 2.13.** Let `d ≥ 2` and assume CL(d). Then Claim 5 holds for every essential
enhancement `E0` of site percolation on `ℤ^d`. -/
theorem claim5_of_CL (hd : 2 ≤ d) (hCL : CornerLemma d) (E0 : Set (Site d) → Set (Site d))
    (hE : IsEnhancement E0) (hess : IsEssential E0) : Claim5 E0 := by
  obtain ⟨rE, hrE⟩ := hE
  obtain ⟨m, ωg, hg⟩ := gadget hd E0 rE hrE hess
  have hm : rE < m := hg.1
  obtain ⟨K₀, hK₀⟩ := hCL (max (2 * d + 1) (max (m + 13) 20))
    (le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _)))
  obtain ⟨K, hK, hKρ⟩ : ∃ K : ℕ, CLProperty d (max (2 * d + 1) (max (m + 13) 20)) K ∧
      max (2 * d + 1) (max (m + 13) 20) + 1 ≤ K :=
    ⟨max K₀ (max (2 * d + 1) (max (m + 13) 20) + 1),
      reduction_clProperty_mono hK₀ (le_max_left _ _), le_max_right _ _⟩
  have hKm : m + 14 ≤ K :=
    le_trans (Nat.succ_le_succ (le_trans (le_max_left _ _) (le_max_right _ _))) hKρ
  refine ⟨100 * (3 * K + 100), 3 * K + 100, ?_⟩
  intro L hL ω α v hpiv hα
  have hR : (((3 * K + 100 : ℕ)) : ℤ) = 3 * (K : ℤ) + 100 := by push_cast; ring
  rw [hR] at hα ⊢
  suffices h : ∃ (ω'' : Set (Site d)) (c : Site d),
      (∀ x, x ∉ ball v (3 * (K : ℤ) + 100) → (x ∈ ω'' ↔ x ∈ ω)) ∧
      c ∈ ball v (3 * (K : ℤ) + 100) ∧ SPivotal E0 L ω'' α c by
    obtain ⟨ω'', c, h1, h2, h3⟩ := h
    exact ⟨ω'', α, fun x hx => ⟨h1 x hx, Iff.rfl⟩, c, h2, h3⟩
  by_cases h3 : (L : ℤ) - K - 10 ≤ norm1 v
  · -- Case 3
    exact case3 hd E0 rE hrE m ωg hg K hK hKρ L hL ω α v hpiv hα h3
  by_cases h2 : norm1 v ≤ (K : ℤ) + 10
  · -- Case 2
    exact reduction_case2 hd E0 rE hrE m ωg hg K hK hKρ L hL ω α v hpiv hα h2
  -- Case 1
  have hsub : ball v (K : ℤ) ⊆ ball v (3 * (K : ℤ) + 100) := ball_mono (by omega)
  have hαK : α ∩ ball v ((K : ℤ) + rE) = ∅ := by
    apply Set.eq_empty_of_subset_empty
    rw [← hα]
    exact Set.inter_subset_inter_right _ (ball_mono (by omega))
  obtain ⟨ω'', c, hagree, hc, hsp⟩ := main_case hd E0 rE hrE m ωg hg K hK hKρ L ω α v hpiv
    (by omega) (by omega) hαK
  exact ⟨ω'', c, fun x hx => hagree x (fun h => hx (hsub h)), hsub hc, hsp⟩

end BBR
