import BBRAG.PolyDeriv
import BBRAG.PolyCount

/-!
# Comparison along curves ([AG, pp. 822–823])

Along `t ↦ (p + g₀ t, s - t)` with `g₀ ≤ g` the derivative `g₀ ∂_p τ - ∂_s τ` is `≤ 0` in both
sign cases of `∂_p τ`, so `τ` does not increase.
-/

namespace BBR

variable {V : Type*} [DecidableEq V]

/-- The expected number of s-pivotal sites is nonnegative for parameters in `[0, 1]`. -/
private lemma curve_ENs_nonneg (Λ : Finset V) (F : Finset V → Finset V → ℝ) {p s : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ ENs Λ F p s := by
  unfold ENs
  refine Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun η _ => Finset.sum_nonneg fun ζ _ => ?_
  exact mul_nonneg (mul_nonneg (le_max_right _ _) (wt_nonneg Λ hp0 hp1 η))
    (wt_nonneg Λ hs0 hs1 ζ)

/-- The expected number of p-pivotal sites is nonnegative for parameters in `[0, 1]`. -/
private lemma curve_ENp_nonneg (Λ : Finset V) (F : Finset V → Finset V → ℝ) {p s : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ ENp Λ F p s := by
  unfold ENp
  refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun η _ => Finset.sum_nonneg fun ζ _ => ?_
  exact mul_nonneg (mul_nonneg (le_max_right _ _) (wt_nonneg Λ hp0 hp1 η))
    (wt_nonneg Λ hs0 hs1 ζ)

/-- At every point `(p, s)` of the rectangle `[p₁, p₂] × [s₁, s₂]`, the derivative of `tauF` in
the direction `(g₀, -1)` is nonpositive. -/
private lemma curve_dir_deriv_nonpos (Λ : Finset V) (F : Finset V → Finset V → ℝ)
    (near : V → Finset V) (m : ℕ)
    (hF01 : ∀ η ζ, F η ζ = 0 ∨ F η ζ = 1)
    (hmono : ∀ η ζ ζ' : Finset V, ζ ⊆ ζ' → F η ζ ≤ F η ζ') (hnsub : ∀ v ∈ Λ, near v ⊆ Λ)
    (hnear : ∀ v ∈ Λ, (near v).card ≤ m)
    (hsymm : ∀ v ∈ Λ, ∀ w ∈ Λ, w ∈ near v → v ∈ near w) (hmod : ModProp Λ F near)
    {p₁ p₂ s₁ s₂ g₀ : ℝ} (hp₁ : 0 < p₁) (hp₂ : p₂ < 1) (hs₁ : 0 < s₁) (hs₂ : s₂ < 1)
    (hg₀ : 0 ≤ g₀) (hg : g₀ * ((m : ℝ) * 4 ^ m) ≤ (min p₁ (1 - p₂) * min s₁ (1 - s₂)) ^ m)
    {p s : ℝ} (hpl : p₁ ≤ p) (hpu : p ≤ p₂) (hsl : s₁ ≤ s) (hsu : s ≤ s₂) :
    g₀ * DpF Λ F p s + (-1) * DsF Λ F p s ≤ 0 := by
  have hp0 : 0 < p := lt_of_lt_of_le hp₁ hpl
  have hp1 : p < 1 := lt_of_le_of_lt hpu hp₂
  have hs0 : 0 < s := lt_of_lt_of_le hs₁ hsl
  have hs1 : s < 1 := lt_of_le_of_lt hsu hs₂
  have hDs : DsF Λ F p s = ENs Λ F p s := DsF_eq_ENs Λ F hmono p s
  have hDp : DpF Λ F p s ≤ ENp Λ F p s := DpF_le_ENp Λ F hp0.le hp1.le hs0.le hs1.le
  have hENs : 0 ≤ ENs Λ F p s := curve_ENs_nonneg Λ F hp0.le hp1.le hs0.le hs1.le
  have hENp : 0 ≤ ENp Λ F p s := curve_ENp_nonneg Λ F hp0.le hp1.le hs0.le hs1.le
  have hkey := ENp_le_ENs Λ F near m hF01 hnsub hnear hsymm hmod hp0 hp1 hs0 hs1
  -- the constant `min p₁ (1 - p₂) * min s₁ (1 - s₂)` bounds the local one from below
  have hc₀ : 0 ≤ min p₁ (1 - p₂) * min s₁ (1 - s₂) :=
    mul_nonneg (le_min hp₁.le (by linarith)) (le_min hs₁.le (by linarith))
  have hc : min p₁ (1 - p₂) * min s₁ (1 - s₂) ≤ min p (1 - p) * min s (1 - s) :=
    mul_le_mul (min_le_min hpl (by linarith)) (min_le_min hsl (by linarith))
      (le_min hs₁.le (by linarith)) (le_min hp0.le (by linarith))
  have hcm : (min p₁ (1 - p₂) * min s₁ (1 - s₂)) ^ m ≤ (min p (1 - p) * min s (1 - s)) ^ m :=
    pow_le_pow_left₀ hc₀ hc m
  -- `g₀ · E N_p ≤ E N_s`
  have hgE : g₀ * ENp Λ F p s ≤ ENs Λ F p s := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have h0 : ENp Λ F p s ≤ 0 := by
        simpa only [pow_zero, one_mul, Nat.cast_zero, zero_mul] using hkey
      have : g₀ * ENp Λ F p s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg₀ h0
      linarith
    · have hK : 0 < (m : ℝ) * 4 ^ m := mul_pos (Nat.cast_pos.2 hm) (by positivity)
      have h1 : ((m : ℝ) * 4 ^ m) * (g₀ * ENp Λ F p s) ≤ ((m : ℝ) * 4 ^ m) * ENs Λ F p s :=
        calc ((m : ℝ) * 4 ^ m) * (g₀ * ENp Λ F p s)
            = (g₀ * ((m : ℝ) * 4 ^ m)) * ENp Λ F p s := by ring
          _ ≤ (min p (1 - p) * min s (1 - s)) ^ m * ENp Λ F p s :=
            mul_le_mul_of_nonneg_right (le_trans hg hcm) hENp
          _ ≤ ((m : ℝ) * 4 ^ m) * ENs Λ F p s := hkey
      exact le_of_mul_le_mul_left h1 hK
  have hgD : g₀ * DpF Λ F p s ≤ g₀ * ENp Λ F p s := mul_le_mul_of_nonneg_left hDp hg₀
  rw [hDs]
  linarith

theorem tauF_curve_le (Λ : Finset V) (F : Finset V → Finset V → ℝ) (near : V → Finset V) (m : ℕ)
    (hF01 : ∀ η ζ, F η ζ = 0 ∨ F η ζ = 1)
    (hmono : ∀ η ζ ζ' : Finset V, ζ ⊆ ζ' → F η ζ ≤ F η ζ') (hnsub : ∀ v ∈ Λ, near v ⊆ Λ)
    (hnear : ∀ v ∈ Λ, (near v).card ≤ m)
    (hsymm : ∀ v ∈ Λ, ∀ w ∈ Λ, w ∈ near v → v ∈ near w) (hmod : ModProp Λ F near)
    {p₁ p₂ s₁ s₂ g₀ : ℝ} (hp₁ : 0 < p₁) (hp₂ : p₂ < 1) (hs₁ : 0 < s₁) (hs₂ : s₂ < 1)
    (hg₀ : 0 ≤ g₀) (hg : g₀ * ((m : ℝ) * 4 ^ m) ≤ (min p₁ (1 - p₂) * min s₁ (1 - s₂)) ^ m)
    {p s T : ℝ} (hp : p₁ ≤ p) (hs : s ≤ s₂) (hT : 0 ≤ T) (hpT : p + g₀ * T ≤ p₂)
    (hsT : s₁ ≤ s - T) :
    tauF Λ F (p + g₀ * T) (s - T) ≤ tauF Λ F p s := by
  -- `φ t = τ(p + g₀ t, s - t)` is antitone on `[0, T]`
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t => tauF Λ F (p + g₀ * t) (s + (-1) * t))
      (g₀ * DpF Λ F (p + g₀ * t) (s + (-1) * t) + (-1) * DsF Λ F (p + g₀ * t) (s + (-1) * t)) t :=
    fun t => hasDerivAt_tauF_line Λ F p s g₀ (-1) t
  have hanti : AntitoneOn (fun t => tauF Λ F (p + g₀ * t) (s + (-1) * t)) (Set.Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨ht0, htT⟩ := ht
      have h1 : 0 ≤ g₀ * t := mul_nonneg hg₀ ht0.le
      have h2 : g₀ * t ≤ g₀ * T := mul_le_mul_of_nonneg_left htT.le hg₀
      exact curve_dir_deriv_nonpos Λ F near m hF01 hmono hnsub hnear hsymm hmod hp₁ hp₂ hs₁ hs₂
        hg₀ hg (by linarith) (by linarith) (by linarith) (by linarith)
  have h := hanti (Set.left_mem_Icc.2 hT) (Set.right_mem_Icc.2 hT) hT
  have e1 : s + (-1) * T = s - T := by ring
  have e2 : p + g₀ * 0 = p := by ring
  have e3 : s + (-1) * (0 : ℝ) = s := by ring
  simp only [e1, e2, e3] at h
  exact h

end BBR
