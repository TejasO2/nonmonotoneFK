import BBRAG.Defs

/-!
# The modification-map inequality `E N_s ≥ g E N_p` ([BBR, (2)])

A finite-to-one map from (state, p-pivotal site) to (modified state, s-pivotal site): each image
has at most `m · 4^m` preimages, and the weight changes by a factor at most
`(min(p, 1-p) · min(s, 1-s))^{-m}`.
-/

namespace BBR

variable {V : Type*} [DecidableEq V]

/-- Bernoulli weights are nonnegative. -/
private lemma wt_nonneg_of_le_one (Λ : Finset V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (η : Finset V) : 0 ≤ wt Λ p η :=
  Finset.prod_nonneg fun x _ => by split_ifs <;> linarith

/-- Changing a configuration only on a set `N` of at most `m` sites of the box decreases its
Bernoulli weight by a factor at most `min(p, 1-p)^m`. -/
private lemma wt_le_of_agree_off (Λ N : Finset V) (m : ℕ) (hN : N ⊆ Λ) (hNm : N.card ≤ m)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (η η' : Finset V)
    (hagree : ∀ x ∈ Λ, x ∉ N → (x ∈ η' ↔ x ∈ η)) :
    min p (1 - p) ^ m * wt Λ p η ≤ wt Λ p η' := by
  have e := Finset.prod_sdiff hN (f := fun x => if x ∈ η then p else 1 - p)
  have e' := Finset.prod_sdiff hN (f := fun x => if x ∈ η' then p else 1 - p)
  unfold wt
  rw [← e, ← e']
  have hrest : ∏ x ∈ Λ \ N, (if x ∈ η then p else 1 - p) =
      ∏ x ∈ Λ \ N, (if x ∈ η' then p else 1 - p) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Finset.mem_sdiff] at hx
    simp only [hagree x hx.1 hx.2]
  rw [hrest]
  have hc0 : 0 ≤ min p (1 - p) := le_min hp0.le (by linarith)
  have hc1 : min p (1 - p) ≤ 1 := (min_le_left _ _).trans hp1.le
  have hR : 0 ≤ ∏ x ∈ Λ \ N, (if x ∈ η' then p else 1 - p) :=
    Finset.prod_nonneg fun x _ => by split_ifs <;> linarith
  have h1 : ∏ x ∈ N, (if x ∈ η then p else 1 - p) ≤ 1 :=
    Finset.prod_le_one₀ (fun x _ => by split_ifs <;> linarith)
      (fun x _ => by split_ifs <;> linarith)
  have h2 : min p (1 - p) ^ m ≤ ∏ x ∈ N, (if x ∈ η' then p else 1 - p) := by
    calc min p (1 - p) ^ m ≤ min p (1 - p) ^ N.card := pow_le_pow_of_le_one hc0 hc1 hNm
      _ = ∏ _x ∈ N, min p (1 - p) := (Finset.prod_const _).symm
      _ ≤ ∏ x ∈ N, (if x ∈ η' then p else 1 - p) :=
        Finset.prod_le_prod₀ (fun _ _ => hc0) fun x _ => by
          split_ifs
          · exact min_le_left _ _
          · exact min_le_right _ _
  calc min p (1 - p) ^ m * ((∏ x ∈ Λ \ N, (if x ∈ η' then p else 1 - p)) *
        ∏ x ∈ N, (if x ∈ η then p else 1 - p))
      ≤ min p (1 - p) ^ m * ((∏ x ∈ Λ \ N, (if x ∈ η' then p else 1 - p)) * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hR) (pow_nonneg hc0 m)
    _ = (∏ x ∈ Λ \ N, (if x ∈ η' then p else 1 - p)) * min p (1 - p) ^ m := by ring
    _ ≤ (∏ x ∈ Λ \ N, (if x ∈ η' then p else 1 - p)) *
        ∏ x ∈ N, (if x ∈ η' then p else 1 - p) := mul_le_mul_of_nonneg_left h2 hR

/-- A subset of the box that agrees with `η'` on the box outside `N` is determined by its
intersection with `N`. -/
private lemma eq_of_inter_eq_of_agree_off (Λ N η₁ η₂ η' : Finset V) (h₁ : η₁ ⊆ Λ)
    (h₂ : η₂ ⊆ Λ) (ha₁ : ∀ x ∈ Λ, x ∉ N → (x ∈ η' ↔ x ∈ η₁))
    (ha₂ : ∀ x ∈ Λ, x ∉ N → (x ∈ η' ↔ x ∈ η₂)) (hN : η₁ ∩ N = η₂ ∩ N) : η₁ = η₂ := by
  ext x
  by_cases hxΛ : x ∈ Λ
  · by_cases hxN : x ∈ N
    · have hx := Finset.ext_iff.1 hN x
      simp only [Finset.mem_inter, hxN, and_true] at hx
      exact hx
    · rw [← ha₁ x hxΛ hxN, ← ha₂ x hxΛ hxN]
  · exact ⟨fun h => absurd (h₁ h) hxΛ, fun h => absurd (h₂ h) hxΛ⟩

/-- The fibre bound: if `T` moves the triple `(v, η, ζ)` to a triple `(w, η', ζ')` with `w` near
`v` and `(η', ζ') = (η, ζ)` on the box outside `near v`, then every triple `b` has at most
`m · 4^m` preimages under `T` (`v` is near `w`, and `(η, ζ)` is determined by its restriction to
`near v`). -/
private lemma card_fibre_le_of_agree_off (Λ : Finset V) (near : V → Finset V) (m : ℕ)
    (hnsub : ∀ v ∈ Λ, near v ⊆ Λ) (hnear : ∀ v ∈ Λ, (near v).card ≤ m)
    (hsymm : ∀ v ∈ Λ, ∀ w ∈ Λ, w ∈ near v → v ∈ near w)
    (A : Finset (V × Finset V × Finset V)) (hA : ∀ a ∈ A, a.1 ∈ Λ ∧ a.2.1 ⊆ Λ ∧ a.2.2 ⊆ Λ)
    (T : V × Finset V × Finset V → V × Finset V × Finset V)
    (hT : ∀ a ∈ A, (T a).1 ∈ near a.1 ∧ ∀ x ∈ Λ, x ∉ near a.1 →
      ((x ∈ (T a).2.1 ↔ x ∈ a.2.1) ∧ (x ∈ (T a).2.2 ↔ x ∈ a.2.2)))
    (b : V × Finset V × Finset V) (hb : b.1 ∈ Λ) :
    (A.filter (fun a => T a = b)).card ≤ m * 4 ^ m := by
  obtain ⟨w, η', ζ'⟩ := b
  have h1 : (A.filter (fun a => T a = (w, η', ζ'))).card ≤
      ((near w).biUnion fun v => {v} ×ˢ ((near v).powerset ×ˢ (near v).powerset)).card := by
    apply Finset.card_le_card_of_injOn (fun a => (a.1, a.2.1 ∩ near a.1, a.2.2 ∩ near a.1))
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_filter] at ha
      obtain ⟨haA, hTa⟩ := ha
      have hw : w ∈ near a.1 := by
        have := (hT a haA).1
        rw [hTa] at this
        exact this
      have hv : a.1 ∈ near w := hsymm a.1 (hA a haA).1 w hb hw
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨a.1, hv, ?_⟩
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_powerset]
      exact ⟨trivial, Finset.inter_subset_right, Finset.inter_subset_right⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
      obtain ⟨v₁, η₁, ζ₁⟩ := a₁
      obtain ⟨v₂, η₂, ζ₂⟩ := a₂
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, hη, hζ⟩ := heq
      have hT₁ := (hT _ ha₁.1).2
      have hT₂ := (hT _ ha₂.1).2
      rw [ha₁.2] at hT₁
      rw [ha₂.2] at hT₂
      have hA₁ := hA _ ha₁.1
      have hA₂ := hA _ ha₂.1
      simp only at hT₁ hT₂ hA₁ hA₂
      rw [eq_of_inter_eq_of_agree_off Λ _ η₁ η₂ η' hA₁.2.1 hA₂.2.1
          (fun x hx hxN => (hT₁ x hx hxN).1) (fun x hx hxN => (hT₂ x hx hxN).1) hη,
        eq_of_inter_eq_of_agree_off Λ _ ζ₁ ζ₂ ζ' hA₁.2.2 hA₂.2.2
          (fun x hx hxN => (hT₁ x hx hxN).2) (fun x hx hxN => (hT₂ x hx hxN).2) hζ]
  have h2 : ((near w).biUnion fun v => {v} ×ˢ ((near v).powerset ×ˢ (near v).powerset)).card ≤
      m * 4 ^ m := by
    calc ((near w).biUnion fun v => {v} ×ˢ ((near v).powerset ×ˢ (near v).powerset)).card
        ≤ ∑ v ∈ near w, ({v} ×ˢ ((near v).powerset ×ˢ (near v).powerset)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ near w, 4 ^ m := by
        refine Finset.sum_le_sum fun v hv => ?_
        rw [Finset.card_product, Finset.card_product, Finset.card_singleton,
          Finset.card_powerset, one_mul, ← mul_pow]
        exact Nat.pow_le_pow_right (by norm_num) (hnear v (hnsub w hb hv))
      _ = (near w).card * 4 ^ m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m * 4 ^ m := Nat.mul_le_mul_right _ (hnear w hb)
  exact h1.trans h2

/-- For `0/1`-valued `a, b`, `max (a - b) 0` is the indicator of `a = 1 ∧ b = 0`. -/
private lemma max_sub_zero_eq_ite {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    max (a - b) 0 = if a = 1 ∧ b = 0 then 1 else 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem ENp_le_ENs (Λ : Finset V) (F : Finset V → Finset V → ℝ) (near : V → Finset V) (m : ℕ)
    (hF01 : ∀ η ζ, F η ζ = 0 ∨ F η ζ = 1) (hnsub : ∀ v ∈ Λ, near v ⊆ Λ)
    (hnear : ∀ v ∈ Λ, (near v).card ≤ m)
    (hsymm : ∀ v ∈ Λ, ∀ w ∈ Λ, w ∈ near v → v ∈ near w) (hmod : ModProp Λ F near)
    {p s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hs0 : 0 < s) (hs1 : s < 1) :
    (min p (1 - p) * min s (1 - s)) ^ m * ENp Λ F p s ≤ ((m : ℝ) * 4 ^ m) * ENs Λ F p s := by
  -- triples (site, open configuration, activation configuration) of the box
  obtain ⟨U, hU⟩ : ∃ U : Finset (V × Finset V × Finset V),
      U = Λ ×ˢ (Λ.powerset ×ˢ Λ.powerset) := ⟨_, rfl⟩
  have hmemU : ∀ a : V × Finset V × Finset V, a ∈ U ↔ a.1 ∈ Λ ∧ a.2.1 ⊆ Λ ∧ a.2.2 ⊆ Λ := by
    intro a
    rw [hU, Finset.mem_product, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
  -- the summand of `ENs`
  obtain ⟨g, hg⟩ : ∃ g : V × Finset V × Finset V → ℝ, g = fun b =>
      max (F b.2.1 (insert b.1 b.2.2) - F b.2.1 (b.2.2.erase b.1)) 0 *
        wt Λ p b.2.1 * wt Λ s b.2.2 := ⟨_, rfl⟩
  have hENp : ENp Λ F p s = ∑ a ∈ U,
      max (F (insert a.1 a.2.1) a.2.2 - F (a.2.1.erase a.1) a.2.2) 0 *
        wt Λ p a.2.1 * wt Λ s a.2.2 := by
    rw [hU, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_product]
  have hENs : ENs Λ F p s = ∑ b ∈ U, g b := by
    rw [hU, hg, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_product]
  -- the p-pivotal triples
  obtain ⟨A, hA⟩ : ∃ A : Finset (V × Finset V × Finset V), A = U.filter
      (fun a => F (insert a.1 a.2.1) a.2.2 = 1 ∧ F (a.2.1.erase a.1) a.2.2 = 0) := ⟨_, rfl⟩
  have hENpA : ∑ a ∈ U,
      max (F (insert a.1 a.2.1) a.2.2 - F (a.2.1.erase a.1) a.2.2) 0 *
        wt Λ p a.2.1 * wt Λ s a.2.2 = ∑ a ∈ A, wt Λ p a.2.1 * wt Λ s a.2.2 := by
    rw [hA, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [max_sub_zero_eq_ite (hF01 _ _) (hF01 _ _)]
    split_ifs <;> ring
  have hAU : ∀ a ∈ A, a ∈ U := fun a ha => by
    rw [hA] at ha
    exact (Finset.mem_filter.1 ha).1
  -- the modification map
  have hex : ∀ a : V × Finset V × Finset V, ∃ b : V × Finset V × Finset V, a ∈ A →
      (b.1 ∈ near a.1 ∧ b.2.1 ⊆ Λ ∧ b.2.2 ⊆ Λ ∧
        (∀ x ∈ Λ, x ∉ near a.1 → ((x ∈ b.2.1 ↔ x ∈ a.2.1) ∧ (x ∈ b.2.2 ↔ x ∈ a.2.2))) ∧
        F b.2.1 (insert b.1 b.2.2) = 1 ∧ F b.2.1 (b.2.2.erase b.1) = 0) := by
    intro a
    by_cases ha : a ∈ A
    · have haU := (hmemU a).1 (hAU a ha)
      rw [hA, Finset.mem_filter] at ha
      obtain ⟨η', hη', ζ', hζ', w, hw, hagree, hs1, hs0⟩ :=
        hmod a.2.1 (Finset.mem_powerset.2 haU.2.1) a.2.2 (Finset.mem_powerset.2 haU.2.2) a.1
          haU.1 ha.2.1 ha.2.2
      exact ⟨(w, η', ζ'), fun _ =>
        ⟨hw, Finset.mem_powerset.1 hη', Finset.mem_powerset.1 hζ', hagree, hs1, hs0⟩⟩
    · exact ⟨a, fun h => absurd h ha⟩
  choose T hT using hex
  have hTU : ∀ a ∈ A, T a ∈ U := by
    intro a ha
    obtain ⟨hw, hη', hζ', -, -, -⟩ := hT a ha
    exact (hmemU _).2 ⟨hnsub a.1 ((hmemU a).1 (hAU a ha)).1 hw, hη', hζ'⟩
  -- the weight comparison
  have hcmp : ∀ a ∈ A, (min p (1 - p) * min s (1 - s)) ^ m * (wt Λ p a.2.1 * wt Λ s a.2.2) ≤
      g (T a) := by
    intro a ha
    obtain ⟨-, -, -, hagree, hs1', hs0'⟩ := hT a ha
    have hv : a.1 ∈ Λ := ((hmemU a).1 (hAU a ha)).1
    rw [hg]
    simp only
    rw [hs1', hs0', sub_zero, max_eq_left zero_le_one, one_mul, mul_pow]
    have h1 := wt_le_of_agree_off Λ (near a.1) m (hnsub a.1 hv) (hnear a.1 hv) hp0 hp1 a.2.1
      (T a).2.1 (fun x hx hxN => (hagree x hx hxN).1)
    have h2 := wt_le_of_agree_off Λ (near a.1) m (hnsub a.1 hv) (hnear a.1 hv) hs0 hs1 a.2.2
      (T a).2.2 (fun x hx hxN => (hagree x hx hxN).2)
    calc min p (1 - p) ^ m * min s (1 - s) ^ m * (wt Λ p a.2.1 * wt Λ s a.2.2)
        = (min p (1 - p) ^ m * wt Λ p a.2.1) * (min s (1 - s) ^ m * wt Λ s a.2.2) := by ring
      _ ≤ wt Λ p (T a).2.1 * wt Λ s (T a).2.2 :=
        mul_le_mul h1 h2
          (mul_nonneg (pow_nonneg (le_min hs0.le (by linarith)) m)
            (wt_nonneg_of_le_one Λ hs0.le hs1.le _))
          (wt_nonneg_of_le_one Λ hp0.le hp1.le _)
  -- nonnegativity of the summands of `ENs`
  have hgnn : ∀ b, 0 ≤ g b := fun b => by
    rw [hg]
    exact mul_nonneg (mul_nonneg (le_max_right _ _) (wt_nonneg_of_le_one Λ hp0.le hp1.le _))
      (wt_nonneg_of_le_one Λ hs0.le hs1.le _)
  -- the fibre bound
  have hfib : ∀ b ∈ U, ((A.filter (fun a => T a = b)).card : ℝ) ≤ (m : ℝ) * 4 ^ m := by
    intro b hb
    have := card_fibre_le_of_agree_off Λ near m hnsub hnear hsymm A
      (fun a ha => (hmemU a).1 (hAU a ha)) T (fun a ha => ⟨(hT a ha).1, (hT a ha).2.2.2.1⟩) b
      ((hmemU b).1 hb).1
    exact_mod_cast this
  rw [hENp, hENs, hENpA, Finset.mul_sum]
  calc ∑ a ∈ A, (min p (1 - p) * min s (1 - s)) ^ m * (wt Λ p a.2.1 * wt Λ s a.2.2)
      ≤ ∑ a ∈ A, g (T a) := Finset.sum_le_sum hcmp
    _ = ∑ b ∈ U, ∑ a ∈ A with T a = b, g b := (Finset.sum_fiberwise_of_maps_to' hTU g).symm
    _ = ∑ b ∈ U, ((A.filter (fun a => T a = b)).card : ℝ) * g b := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ U, ((m : ℝ) * 4 ^ m) * g b :=
      Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_right (hfib b hb) (hgnn b)
    _ = ((m : ℝ) * 4 ^ m) * ∑ b ∈ U, g b := (Finset.mul_sum _ _ _).symm

end BBR
