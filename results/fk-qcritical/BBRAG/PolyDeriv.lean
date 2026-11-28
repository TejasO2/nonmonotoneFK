import BBRAG.Defs

/-!
# The crossing polynomial: derivatives (Margulis–Russo), monotonicity in `s`, value at `s = 0`

The derivative of `p ↦ wt Λ p η` is `∑_{x ∈ Λ} ±∏_{y ∈ Λ \ {x}} (p or 1 - p)` (product rule).
Pairing `η` with `η △ {x}` and using `p + (1 - p) = 1` turns the `x`-term, summed against any
function `G` of the configuration, into `∑_η (G (η ∪ {x}) - G (η \ {x})) wt Λ p η`; this gives
the derivative of `tauF` along lines.
-/

namespace BBR

variable {V : Type*} [DecidableEq V]

theorem wt_nonneg (Λ : Finset V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η : Finset V) :
    0 ≤ wt Λ p η := by
  refine Finset.prod_nonneg fun x _ => ?_
  split_ifs
  · exact hp0
  · linarith

/-! ### The derivative of the weights -/

/-- The derivative in `p` of `wt Λ p η`. -/
private noncomputable def wtDeriv (Λ : Finset V) (p : ℝ) (η : Finset V) : ℝ :=
  ∑ x ∈ Λ, (∏ y ∈ Λ.erase x, if y ∈ η then p else 1 - p) * if x ∈ η then 1 else -1

private lemma hasDerivAt_wt_factor (x : V) (η : Finset V) (q : ℝ) :
    HasDerivAt (fun q : ℝ => if x ∈ η then q else 1 - q) (if x ∈ η then 1 else -1) q := by
  by_cases h : x ∈ η
  · simp only [h, ite_true]
    exact hasDerivAt_id' q
  · simp only [h, ite_false]
    exact (hasDerivAt_id' q).const_sub 1

private lemma hasDerivAt_wt (Λ η : Finset V) (q : ℝ) :
    HasDerivAt (fun q => wt Λ q η) (wtDeriv Λ q η) q := by
  have h := HasDerivAt.fun_finsetProd (u := Λ) (f := fun x q => if x ∈ η then q else 1 - q)
    (f' := fun x => if x ∈ η then 1 else -1) (x := q) fun x _ => hasDerivAt_wt_factor x η q
  simp only [smul_eq_mul] at h
  exact h

/-- Pairing `η` with `η △ {x}`: the `x`-term of the derivative of the weights, summed against `G`,
is the expected increment of `G` when `x` is switched on. -/
private lemma sum_mul_wtDeriv_term (Λ : Finset V) (G : Finset V → ℝ) (p : ℝ) {x : V}
    (hx : x ∉ Λ) :
    ∑ η ∈ (insert x Λ).powerset,
        G η * ((∏ y ∈ Λ, if y ∈ η then p else 1 - p) * if x ∈ η then 1 else -1) =
      ∑ η ∈ (insert x Λ).powerset, (G (insert x η) - G (η.erase x)) * wt (insert x Λ) p η := by
  rw [Finset.sum_powerset_insert hx, Finset.sum_powerset_insert hx, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun η hη => ?_
  have hxη : x ∉ η := fun h => hx (Finset.mem_powerset.mp hη h)
  have hxη' : x ∈ insert x η := Finset.mem_insert_self x η
  have hprod : (∏ y ∈ Λ, if y ∈ insert x η then p else 1 - p) =
      ∏ y ∈ Λ, if y ∈ η then p else 1 - p := by
    refine Finset.prod_congr rfl fun y hy => ?_
    have hyx : y ≠ x := fun h => hx (h ▸ hy)
    simp [Finset.mem_insert, hyx]
  have hw1 : wt (insert x Λ) p η = (1 - p) * ∏ y ∈ Λ, if y ∈ η then p else 1 - p := by
    rw [wt, Finset.prod_insert hx, ite_eq_right hxη]
  have hw2 : wt (insert x Λ) p (insert x η) = p * ∏ y ∈ Λ, if y ∈ η then p else 1 - p := by
    rw [wt, Finset.prod_insert hx, ite_eq_left hxη', hprod]
  rw [hw1, hw2, hprod, ite_eq_right hxη, ite_eq_left hxη', Finset.insert_idem,
    Finset.erase_insert hxη, Finset.erase_eq_of_notMem hxη]
  ring

private lemma sum_mul_wtDeriv (Λ : Finset V) (G : Finset V → ℝ) (p : ℝ) :
    ∑ η ∈ Λ.powerset, G η * wtDeriv Λ p η =
      ∑ x ∈ Λ, ∑ η ∈ Λ.powerset, (G (insert x η) - G (η.erase x)) * wt Λ p η := by
  simp only [wtDeriv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨Λ', hxΛ', rfl⟩ : ∃ Λ', x ∉ Λ' ∧ Λ = insert x Λ' :=
    ⟨Λ.erase x, Finset.notMem_erase x Λ, (Finset.insert_erase hx).symm⟩
  rw [Finset.erase_insert hxΛ']
  exact sum_mul_wtDeriv_term Λ' G p hxΛ'

private lemma sum_mul_wtDeriv_p (Λ : Finset V) (F : Finset V → Finset V → ℝ) (p s : ℝ) :
    ∑ η ∈ Λ.powerset, ∑ ζ ∈ Λ.powerset, F η ζ * wtDeriv Λ p η * wt Λ s ζ = DpF Λ F p s := by
  calc ∑ η ∈ Λ.powerset, ∑ ζ ∈ Λ.powerset, F η ζ * wtDeriv Λ p η * wt Λ s ζ
      = ∑ ζ ∈ Λ.powerset, (∑ η ∈ Λ.powerset, F η ζ * wtDeriv Λ p η) * wt Λ s ζ := by
        refine Finset.sum_comm.trans ?_
        simp only [Finset.sum_mul]
    _ = ∑ ζ ∈ Λ.powerset, (∑ v ∈ Λ, ∑ η ∈ Λ.powerset,
          (F (insert v η) ζ - F (η.erase v) ζ) * wt Λ p η) * wt Λ s ζ := by
        refine Finset.sum_congr rfl fun ζ _ => ?_
        rw [sum_mul_wtDeriv Λ (fun η => F η ζ) p]
    _ = DpF Λ F p s := by
        unfold DpF
        simp only [Finset.sum_mul]
        refine Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun v _ => ?_
        exact Finset.sum_comm

private lemma sum_mul_wtDeriv_s (Λ : Finset V) (F : Finset V → Finset V → ℝ) (p s : ℝ) :
    ∑ η ∈ Λ.powerset, ∑ ζ ∈ Λ.powerset, F η ζ * wt Λ p η * wtDeriv Λ s ζ = DsF Λ F p s := by
  calc ∑ η ∈ Λ.powerset, ∑ ζ ∈ Λ.powerset, F η ζ * wt Λ p η * wtDeriv Λ s ζ
      = ∑ η ∈ Λ.powerset, wt Λ p η * ∑ ζ ∈ Λ.powerset, F η ζ * wtDeriv Λ s ζ := by
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ζ _ => ?_
        ring
    _ = ∑ η ∈ Λ.powerset, wt Λ p η * ∑ w ∈ Λ, ∑ ζ ∈ Λ.powerset,
          (F η (insert w ζ) - F η (ζ.erase w)) * wt Λ s ζ := by
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [sum_mul_wtDeriv Λ (F η) s]
    _ = DsF Λ F p s := by
        unfold DsF
        refine Eq.trans ?_ Finset.sum_comm
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ζ _ => ?_
        ring

/-! ### The derivatives of `tauF` -/

/-- **Margulis–Russo along a line.** The derivative of `t ↦ tauF Λ F (p₀ + a t) (s₀ + b t)` is
`a · DpF + b · DsF`. -/
theorem hasDerivAt_tauF_line (Λ : Finset V) (F : Finset V → Finset V → ℝ) (p₀ s₀ a b t : ℝ) :
    HasDerivAt (fun t => tauF Λ F (p₀ + a * t) (s₀ + b * t))
      (a * DpF Λ F (p₀ + a * t) (s₀ + b * t) + b * DsF Λ F (p₀ + a * t) (s₀ + b * t)) t := by
  have hp : ∀ η, HasDerivAt (fun t => wt Λ (p₀ + a * t) η) (wtDeriv Λ (p₀ + a * t) η * a) t :=
    fun η => by
      have h := (hasDerivAt_wt Λ η (p₀ + a * t)).comp t ((hasDerivAt_const_mul a).const_add p₀)
      exact h
  have hs : ∀ ζ, HasDerivAt (fun t => wt Λ (s₀ + b * t) ζ) (wtDeriv Λ (s₀ + b * t) ζ * b) t :=
    fun ζ => by
      have h := (hasDerivAt_wt Λ ζ (s₀ + b * t)).comp t ((hasDerivAt_const_mul b).const_add s₀)
      exact h
  have h := HasDerivAt.fun_sum (u := Λ.powerset) fun η _ =>
    HasDerivAt.fun_sum (u := Λ.powerset) fun ζ _ => ((hp η).const_mul (F η ζ)).fun_mul (hs ζ)
  refine h.congr_deriv ?_
  rw [← sum_mul_wtDeriv_p Λ F, ← sum_mul_wtDeriv_s Λ F, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  ring

/-- For `F` increasing in `ζ`, the `s`-derivative is the expected number of s-pivotal sites. -/
theorem DsF_eq_ENs (Λ : Finset V) (F : Finset V → Finset V → ℝ)
    (hmono : ∀ η ζ ζ' : Finset V, ζ ⊆ ζ' → F η ζ ≤ F η ζ') (p s : ℝ) :
    DsF Λ F p s = ENs Λ F p s := by
  unfold DsF ENs
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun η _ =>
    Finset.sum_congr rfl fun ζ _ => ?_
  rw [max_eq_left (sub_nonneg.mpr (hmono η _ _
    ((Finset.erase_subset w ζ).trans (Finset.subset_insert w ζ))))]

/-- The `p`-derivative is at most the expected number of p-pivotal sites (`F` need not be
monotone in `η`). -/
theorem DpF_le_ENp (Λ : Finset V) (F : Finset V → Finset V → ℝ) {p s : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : DpF Λ F p s ≤ ENp Λ F p s := by
  unfold DpF ENp
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun η _ =>
    Finset.sum_le_sum fun ζ _ => ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (wt_nonneg Λ hp0 hp1 η)) (wt_nonneg Λ hs0 hs1 ζ)

private lemma ENs_nonneg (Λ : Finset V) (F : Finset V → Finset V → ℝ) {p s : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ ENs Λ F p s :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun η _ => Finset.sum_nonneg fun ζ _ =>
    mul_nonneg (mul_nonneg (le_max_right _ _) (wt_nonneg Λ hp0 hp1 η)) (wt_nonneg Λ hs0 hs1 ζ)

/-- For `F` increasing in `ζ`, `tauF` is non-decreasing in `s ∈ [0, 1]`. -/
theorem tauF_mono_s (Λ : Finset V) (F : Finset V → Finset V → ℝ)
    (hmono : ∀ η ζ ζ' : Finset V, ζ ⊆ ζ' → F η ζ ≤ F η ζ') {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {s s' : ℝ} (hs0 : 0 ≤ s) (hss' : s ≤ s') (hs'1 : s' ≤ 1) :
    tauF Λ F p s ≤ tauF Λ F p s' := by
  have hd : ∀ x, HasDerivAt (fun x => tauF Λ F p x) (DsF Λ F p x) x := by
    intro x
    have h := hasDerivAt_tauF_line Λ F p 0 0 1 x
    simp only [zero_mul, add_zero, one_mul, zero_add] at h
    exact h
  have hmon : MonotoneOn (fun x => tauF Λ F p x) (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [DsF_eq_ENs Λ F hmono]
    exact ENs_nonneg Λ F hp0 hp1 hx.1.le hx.2.le
  exact hmon ⟨hs0, hss'.trans hs'1⟩ ⟨hs0.trans hss', hs'1⟩ hss'

/-- At `s = 0` only `ζ = ∅` has positive weight. -/
theorem tauF_s_zero (Λ : Finset V) (F : Finset V → Finset V → ℝ) (p : ℝ) :
    tauF Λ F p 0 = ∑ η ∈ Λ.powerset, F η ∅ * wt Λ p η := by
  unfold tauF
  refine Finset.sum_congr rfl fun η _ => ?_
  have h0 : wt Λ 0 ∅ = 1 := by simp [wt]
  rw [Finset.sum_eq_single (∅ : Finset V), h0, mul_one]
  · intro ζ hζ hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have : wt Λ 0 ζ = 0 := Finset.prod_eq_zero (Finset.mem_powerset.mp hζ hx) (by simp [hx])
    rw [this, mul_zero]
  · intro h
    exact absurd (Finset.empty_mem_powerset Λ) h

end BBR
