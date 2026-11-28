import BBRAG.Claim4
import BBRAG.PolyCurve
import BBRAG.Box
import BBRAG.Measure

/-!
# The probabilistic step (Theorem 2.1) given `p_c < 1`

Claim 5 ⇒ Claim 4 ⇒ `E N_s ≥ g E N_p` ⇒ `∂_s τ_L ≥ g ∂_p τ_L` ⇒ comparison along curves ⇒
`τ_L(p, s) ≥ θ(p') > 0` for `p` close to `p_c` and `p' > p_c`, uniformly in `L` ⇒ `θ(p, s) > 0`.
The hypothesis `p_c < 1` keeps the comparison region away from `p = 1`.
-/

open MeasureTheory ProbabilityTheory unitInterval

namespace BBR

variable {d : ℕ}

/-- Above `p_c` the percolation probability is positive: `θ(p) = 0` would put `p` in the set whose
supremum is `p_c`. -/
private theorem theta0_pos_of_pcSite_lt {p : I} (hp : pcSite d < (p : ℝ)) : 0 < theta0 d p := by
  have h0 : 0 ≤ theta0 d p := ENNReal.toReal_nonneg
  rcases h0.lt_or_eq with h | h
  · exact h
  · have hbdd : BddAbove {x : ℝ | ∃ q : I, (q : ℝ) = x ∧ theta0 d q = 0} :=
      ⟨1, fun x ⟨q, hq, _⟩ => hq ▸ q.2.2⟩
    have hle : (p : ℝ) ≤ pcSite d := le_csSup hbdd ⟨p, rfl, h.symm⟩
    exact absurd hp (not_lt.2 hle)

/-- **The comparison in the box.** With Claim 4 for `E0` (constants `L₀, R`), `L ≥ L₀`, the box
`B_N(0)`, `N = L + 2 r_E + R`, and parameters satisfying the hypotheses of the curve comparison,
`τ_L(p + g₀ T, 0) ≤ τ_L(p, s)`. -/
private theorem tauF_shift_le (E0 : Set (Site d) → Set (Site d)) (rE : ℕ)
    (hE : HasRange E0 rE) (L₀ R : ℕ) (h4 : Claim4With E0 L₀ R) (L : ℕ) (hL : L₀ ≤ L)
    {p₁ p₂ s₁ s₂ g₀ : ℝ} (hp₁ : 0 < p₁) (hp₂ : p₂ < 1) (hs₁ : 0 < s₁) (hs₂ : s₂ < 1)
    (hg₀ : 0 ≤ g₀)
    (hg : g₀ * (((boxFin d R).card : ℝ) * 4 ^ (boxFin d R).card) ≤
      (min p₁ (1 - p₂) * min s₁ (1 - s₂)) ^ (boxFin d R).card)
    {p s T : ℝ} (hp : p₁ ≤ p) (hs : s ≤ s₂) (hT : 0 ≤ T) (hpT : p + g₀ * T ≤ p₂)
    (hsT : s₁ ≤ s - T) (hp0 : 0 ≤ p + g₀ * T) :
    tauF (boxFin d (L + 2 * rE + R)) (RLind E0 L) (p + g₀ * T) 0 ≤
      tauF (boxFin d (L + 2 * rE + R)) (RLind E0 L) p s := by
  have hcurve := tauF_curve_le (boxFin d (L + 2 * rE + R)) (RLind E0 L)
    (fun v => (boxFin d (L + 2 * rE + R)).filter (· ∈ ball v R)) (boxFin d R).card
    (RLind_01 E0 L) (RLind_mono E0 L) (fun v _ => Finset.filter_subset _ _)
    (fun v _ => near_card_le _ R v) (fun v hv w _ hw => near_symm _ R v w hw hv)
    (modProp_box E0 rE hE L₀ R h4 L _ hL le_rfl) hp₁ hp₂ hs₁ hs₂ hg₀ hg hp hs hT hpT hsT
  have hmono := tauF_mono_s (boxFin d (L + 2 * rE + R)) (RLind E0 L) (RLind_mono E0 L) hp0
    (by linarith) le_rfl (by linarith) (by linarith : s - T ≤ 1)
  exact hmono.trans hcurve

/-- **Theorem 2.1 when `p_c < 1`.** -/
theorem agStep_of_pcSite_lt_one (hpc : pcSite d < 1) : AGStep d := by
  intro E0 hE _ h5
  obtain ⟨rE, hrE⟩ := hE
  obtain ⟨L₀, R, h5⟩ := h5
  have h4 : Claim4With E0 L₀ R := claim4With_of_claim5 E0 L₀ R h5
  intro s hs
  rcases le_or_gt (pcSite d) 0 with hpc0 | hpc0
  · -- no `p ∈ I` lies below `p_c ≤ 0`
    exact ⟨pcSite d - 1, by linarith,
      fun p _ hp => absurd (lt_of_le_of_lt p.2.1 hp) (not_lt.2 hpc0)⟩
  -- the constants: `s₀ = min(s, 1/2)`, the window `[p_c/2, (1 + p_c)/2] × [s₀/2, s₀]`, `g₀`, `T`
  obtain ⟨s₀, hs₀⟩ : ∃ x : ℝ, x = min (s : ℝ) (1 / 2) := ⟨_, rfl⟩
  have hs₀pos : 0 < s₀ := hs₀ ▸ lt_min hs (by norm_num)
  have hs₀s : s₀ ≤ s := hs₀ ▸ min_le_left _ _
  have hs₀h : s₀ ≤ 1 / 2 := hs₀ ▸ min_le_right _ _
  obtain ⟨m, hm⟩ : ∃ k : ℕ, k = (boxFin d R).card := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ x : ℝ,
      x = min (pcSite d / 2) (1 - (1 + pcSite d) / 2) * min (s₀ / 2) (1 - s₀) := ⟨_, rfl⟩
  have hcpos : 0 < c := hc ▸ mul_pos (lt_min (by linarith) (by linarith))
    (lt_min (by linarith) (by linarith))
  have hden : 0 < (m : ℝ) * 4 ^ m + 1 := by positivity
  obtain ⟨g₀, hg₀⟩ : ∃ x : ℝ, x = c ^ m / ((m : ℝ) * 4 ^ m + 1) := ⟨_, rfl⟩
  have hg₀pos : 0 < g₀ := hg₀ ▸ div_pos (pow_pos hcpos m) hden
  have hg : g₀ * ((m : ℝ) * 4 ^ m) ≤ c ^ m := by
    have h1 : g₀ * ((m : ℝ) * 4 ^ m + 1) = c ^ m := by
      rw [hg₀]; field_simp
    nlinarith
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = min (s₀ / 2) ((1 - pcSite d) / (2 * g₀)) := ⟨_, rfl⟩
  have hTpos : 0 < T := hT ▸ lt_min (by linarith) (div_pos (by linarith) (by linarith))
  have hTs : T ≤ s₀ / 2 := hT ▸ min_le_left _ _
  have hgT : g₀ * T ≤ (1 - pcSite d) / 2 := by
    have h1 : T ≤ (1 - pcSite d) / (2 * g₀) := hT ▸ min_le_right _ _
    calc g₀ * T ≤ g₀ * ((1 - pcSite d) / (2 * g₀)) := mul_le_mul_of_nonneg_left h1 hg₀pos.le
      _ = (1 - pcSite d) / 2 := by field_simp
  have hgTpos : 0 < g₀ * T := mul_pos hg₀pos hTpos
  refine ⟨max (pcSite d / 2) (pcSite d - g₀ * T), max_lt (by linarith) (by linarith),
    fun p hp hppc => ?_⟩
  have hp₁ : pcSite d / 2 < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hp₂ : pcSite d - g₀ * T < p := lt_of_le_of_lt (le_max_right _ _) hp
  -- `p' = p + g₀ T ∈ (p_c, (1 + p_c)/2]`
  have hp'0 : 0 ≤ (p : ℝ) + g₀ * T := by linarith [p.2.1]
  have hp'1 : (p : ℝ) + g₀ * T ≤ 1 := by linarith
  obtain ⟨p', hp'⟩ : ∃ q : I, (q : ℝ) = (p : ℝ) + g₀ * T := ⟨⟨_, hp'0, hp'1⟩, rfl⟩
  have hθ : 0 < theta0 d p' := theta0_pos_of_pcSite_lt (by rw [hp']; linarith)
  refine lt_of_lt_of_le hθ (theta_ge_of_crossing E0 rE hrE p s _ L₀ fun L hL => ?_)
  have hN : L + 2 * rE ≤ L + 2 * rE + R := Nat.le_add_right _ _
  rw [jointLaw_crossing E0 rE hrE L _ hN p s]
  have hbox := tauF_shift_le E0 rE hrE L₀ R h4 L hL (p₁ := pcSite d / 2)
    (p₂ := (1 + pcSite d) / 2) (s₁ := s₀ / 2) (s₂ := s₀) (by linarith) (by linarith)
    (by linarith) (by linarith) hg₀pos.le (by rw [← hm, ← hc]; exact hg) (p := p) (s := s₀)
    hp₁.le le_rfl hTpos.le (by linarith) (by linarith) hp'0
  calc theta0 d p' ≤ (jointLaw d p' 0 {ωα | Crosses L (enhanced E0 ωα.1 ωα.2)}).toReal :=
        theta0_le_crossing E0 rE hrE L p'
    _ = tauF (boxFin d (L + 2 * rE + R)) (RLind E0 L) ((p : ℝ) + g₀ * T) 0 := by
        rw [jointLaw_crossing E0 rE hrE L _ hN p' 0, hp', Set.Icc.coe_zero]
    _ ≤ tauF (boxFin d (L + 2 * rE + R)) (RLind E0 L) p s₀ := hbox
    _ ≤ tauF (boxFin d (L + 2 * rE + R)) (RLind E0 L) p s :=
        tauF_mono_s _ _ (RLind_mono E0 L) p.2.1 p.2.2 hs₀pos.le hs₀s s.2.2

/-- **Theorem 1.1 with `p_c < 1` as the only hypothesis.** -/
theorem theorem_1_1_of_pcSite_lt_one (hd : 2 ≤ d) (hpc : pcSite d < 1)
    (E0 : Set (Site d) → Set (Site d)) (hE : IsEnhancement E0) (hess : IsEssential E0) :
    Conj1Conclusion E0 :=
  theorem_1_1 hd (agStep_of_pcSite_lt_one hpc) E0 hE hess

end BBR
