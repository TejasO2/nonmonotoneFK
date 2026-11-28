import BBR.Basic
import BBR.Setting

/-!
# Lemma 4.5 (two-ball containment) and uniqueness of poles

Write `V` for the set of sites of `P`, ordered as in `P` (the pair `(V, ≺)` of §4.1).
-/

namespace BBR

variable {d : ℕ}

/-! ### First and last sites -/

/-- The first site of `P` in `D` lies in `D`. -/
private theorem isFirstIn_mem {P : List (Site d)} {D : Set (Site d)} {a : Site d}
    (h : IsFirstIn P D a) : a ∈ D := by
  obtain ⟨_, _, _, h, _⟩ := h
  exact h

/-- The last site of `P` in `D` lies in `D`. -/
private theorem isLastIn_mem {P : List (Site d)} {D : Set (Site d)} {g : Site d}
    (h : IsLastIn P D g) : g ∈ D := by
  obtain ⟨_, _, _, h, _⟩ := h
  exact h

/-- The first sites of `P` in `D₁` and in `D₂` coincide if each of them lies in the other set:
neither index can be smaller than the other. -/
private theorem isFirstIn_eq_of_mem {P : List (Site d)} {D₁ D₂ : Set (Site d)} {a₁ a₂ : Site d}
    (h₁ : IsFirstIn P D₁ a₁) (h₂ : IsFirstIn P D₂ a₂) (h₂₁ : a₂ ∈ D₁) (h₁₂ : a₁ ∈ D₂) :
    a₁ = a₂ := by
  obtain ⟨i, hi, rfl, -, hb₁⟩ := h₁
  obtain ⟨j, hj, rfl, -, hb₂⟩ := h₂
  rcases lt_trichotomy i j with h | rfl | h
  · exact absurd h₁₂ (hb₂ i h)
  · rfl
  · exact absurd h₂₁ (hb₁ j h)

/-- The last sites of `P` in `D₁` and in `D₂` coincide if each of them lies in the other set:
neither index can be larger than the other. -/
private theorem isLastIn_eq_of_mem {P : List (Site d)} {D₁ D₂ : Set (Site d)} {g₁ g₂ : Site d}
    (h₁ : IsLastIn P D₁ g₁) (h₂ : IsLastIn P D₂ g₂) (h₂₁ : g₂ ∈ D₁) (h₁₂ : g₁ ∈ D₂) :
    g₁ = g₂ := by
  obtain ⟨i, hi, rfl, -, hb₁⟩ := h₁
  obtain ⟨j, hj, rfl, -, hb₂⟩ := h₂
  rcases lt_trichotomy i j with h | rfl | h
  · exact absurd h₂₁ (hb₁ j hj h)
  · rfl
  · exact absurd h₁₂ (hb₂ i hi h)

/-- A set containing the apex and the partner contains the first and the last site. -/
private theorem ports_mem_of_mem {c π δ a g : Site d} {r : ℤ} {D : Set (Site d)}
    (h : (a = c + r • π ∧ g = c + (r - 1) • π + δ) ∨ (g = c + r • π ∧ a = c + (r - 1) • π + δ))
    (hC : c + r • π ∈ D) (hN : c + (r - 1) • π + δ ∈ D) : a ∈ D ∧ g ∈ D := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hC, hN⟩
  · exact ⟨hN, hC⟩

/-- If each of two corner-paired balls contains the apex and the partner of the other, then the
two balls have the same first site and the same last site. Hence the two apexes coincide, or the
apex of each ball is the partner of the other. -/
private theorem apex_eq_or_of_mem {P : List (Site d)} {c₁ c₂ : Site d} {r₁ r₂ : ℤ}
    {π₁ δ₁ π₂ δ₂ : Site d} (h₁ : CornerPairedWith P c₁ r₁ π₁ δ₁)
    (h₂ : CornerPairedWith P c₂ r₂ π₂ δ₂)
    (hC₂ : c₂ + r₂ • π₂ ∈ ball c₁ r₁) (hN₂ : c₂ + (r₂ - 1) • π₂ + δ₂ ∈ ball c₁ r₁)
    (hC₁ : c₁ + r₁ • π₁ ∈ ball c₂ r₂) (hN₁ : c₁ + (r₁ - 1) • π₁ + δ₁ ∈ ball c₂ r₂) :
    c₁ + r₁ • π₁ = c₂ + r₂ • π₂ ∨
      (c₁ + r₁ • π₁ = c₂ + (r₂ - 1) • π₂ + δ₂ ∧ c₂ + r₂ • π₂ = c₁ + (r₁ - 1) • π₁ + δ₁) := by
  obtain ⟨-, -, -, a₁, g₁, ha₁, hg₁, hp₁⟩ := h₁
  obtain ⟨-, -, -, a₂, g₂, ha₂, hg₂, hp₂⟩ := h₂
  obtain ⟨ha₂₁, hg₂₁⟩ := ports_mem_of_mem hp₂ hC₂ hN₂
  obtain ⟨ha₁₂, hg₁₂⟩ := ports_mem_of_mem hp₁ hC₁ hN₁
  have ha := isFirstIn_eq_of_mem ha₁ ha₂ ha₂₁ ha₁₂
  have hg := isLastIn_eq_of_mem hg₁ hg₂ hg₂₁ hg₁₂
  clear ha₁ hg₁ ha₂ hg₂ ha₂₁ hg₂₁ ha₁₂ hg₁₂
  rcases hp₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ha
  · exact Or.inr ⟨ha, hg.symm⟩
  · exact Or.inr ⟨hg, ha.symm⟩
  · exact Or.inl hg

/-! ### Unit vectors -/

/-- The coordinates of a unit vector are `0` or `±1`. -/
private theorem unitVec_apply {u : Site d} (hu : IsUnitVec u) (j : Fin d) :
    u j = 0 ∨ u j = 1 ∨ u j = -1 := by
  have h := abs_apply_le_norm1 u j
  rw [show norm1 u = 1 from hu] at h
  rcases abs_le.mp h with ⟨h1, h2⟩
  omega

/-- If `π ⊥ δ`, there is a coordinate where `π` vanishes and `δ` is `±1`. -/
private theorem exists_coord_of_orth {π δ : Site d} (hπ : IsUnitVec π) (hδ : IsUnitVec δ)
    (h : Orth π δ) : ∃ j, π j = 0 ∧ (δ j = 1 ∨ δ j = -1) := by
  obtain ⟨i, s, hs, rfl⟩ := (isUnitVec_iff π).1 hπ
  obtain ⟨j, s', hs', rfl⟩ := (isUnitVec_iff δ).1 hδ
  refine ⟨j, ?_, by rw [Pi.single_eq_same]; exact hs'⟩
  have hji : j ≠ i := by
    rintro rfl
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
    · exact h.1 rfl
    · exact h.2 (Pi.single_neg j 1)
    · exact h.2 (by rw [Pi.single_neg, neg_neg])
    · exact h.1 rfl
  exact Pi.single_eq_of_ne (M := fun _ => ℤ) hji s

/-- `|a u| = |a|` for a unit vector `u`. -/
private theorem norm1_smul_unitVec (a : ℤ) {u : Site d} (hu : IsUnitVec u) :
    norm1 (a • u) = |a| := by
  rw [norm1_smul, show norm1 u = 1 from hu, mul_one]

/-- `|a u + w| ≤ |a| + 1` for unit vectors `u, w`. -/
private theorem norm1_smul_add_le (a : ℤ) {u w : Site d} (hu : IsUnitVec u)
    (hw : IsUnitVec w) : norm1 (a • u + w) ≤ |a| + 1 := by
  have h := norm1_add_le (a • u) w
  rwa [norm1_smul_unitVec a hu, show norm1 w = 1 from hw] at h

/-- `|a u + b v| ≤ |a| + |b|` for unit vectors `u, v`. -/
private theorem norm1_smul_add_smul_le (a b : ℤ) {u v : Site d} (hu : IsUnitVec u)
    (hv : IsUnitVec v) : norm1 (a • u + b • v) ≤ |a| + |b| := by
  have h := norm1_add_le (a • u) (b • v)
  rwa [norm1_smul_unitVec a hu, norm1_smul_unitVec b hv] at h

/-- `|a u + b v + w| ≤ |a| + |b| + 1` for unit vectors `u, v, w`. -/
private theorem norm1_smul_add_smul_add_le (a b : ℤ) {u v w : Site d} (hu : IsUnitVec u)
    (hv : IsUnitVec v) (hw : IsUnitVec w) : norm1 (a • u + b • v + w) ≤ |a| + |b| + 1 := by
  have h := norm1_add_le (a • u + b • v) w
  have h' := norm1_smul_add_smul_le a b hu hv
  have hw' : norm1 w = 1 := hw
  linarith

/-- Membership in a ball, from the displacement to the centre. -/
private theorem mem_ball_of_sub_eq {x c y : Site d} {r : ℤ} (h : x - c = y)
    (hy : norm1 y ≤ r) : x ∈ ball c r := by
  rw [mem_ball, dist1, h]
  exact hy

/-- For `r ≥ 2` the apex `c + rπ` is never the partner `c + (r-1)π' + δ'` of a corner pair: at a
coordinate where `π'` vanishes and `δ'` is `±1`, the apex has coordinate `0` or `±r`. -/
private theorem apex_ne_partner {c π π' δ' : Site d} {r : ℤ} (hr : 2 ≤ r) (hπ : IsUnitVec π)
    (hπ' : IsUnitVec π') (hδ' : IsUnitVec δ') (ho : Orth π' δ') :
    c + r • π ≠ c + (r - 1) • π' + δ' := by
  intro h
  obtain ⟨j, hj, hδj⟩ := exists_coord_of_orth hπ' hδ' ho
  have hπj := unitVec_apply hπ j
  have hj' := congrFun h j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj, mul_zero, add_zero] at hj'
  rcases hπj with hπj | hπj | hπj <;> rcases hδj with hδj | hδj <;> rw [hπj, hδj] at hj' <;>
    omega

/-! ### The theorems -/

/-- **Lemma 4.5 (two-ball containment).** Let `B_1 = B_{r_1}(c_1)` and `B_2 = B_{r_2}(c_2)` be
corner-paired with `r_1, r_2 ≥ 2`, poles `π_1 ≠ π_2`, apexes `C_k = c_k + r_k π_k`. Then neither
(perpendicular) `π_1 ⊥ π_2` and `C_2 = C_1 + t(π_2 - π_1)` with `2 ≤ t ≤ min(r_1, r_2)`, nor
(antipodal) `π_2 = -π_1` and `C_1 = C_2 + t π_1` with `2 ≤ t ≤ min(r_1, r_2) + 1`. -/
theorem two_ball (P : List (Site d)) (c₁ c₂ : Site d) (r₁ r₂ : ℤ) (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂)
    (π₁ δ₁ π₂ δ₂ : Site d) (h₁ : CornerPairedWith P c₁ r₁ π₁ δ₁)
    (h₂ : CornerPairedWith P c₂ r₂ π₂ δ₂) (hne : π₁ ≠ π₂) (t : ℤ) :
    ¬ (Orth π₁ π₂ ∧ c₂ + r₂ • π₂ = c₁ + r₁ • π₁ + t • (π₂ - π₁) ∧ 2 ≤ t ∧ t ≤ min r₁ r₂) ∧
    ¬ (π₂ = -π₁ ∧ c₁ + r₁ • π₁ = c₂ + r₂ • π₂ + t • π₁ ∧ 2 ≤ t ∧ t ≤ min r₁ r₂ + 1) := by
  have hu₁ : IsUnitVec π₁ := h₁.1
  have hu₂ : IsUnitVec π₂ := h₂.1
  have hv₁ : IsUnitVec δ₁ := h₁.2.1
  have hv₂ : IsUnitVec δ₂ := h₂.2.1
  have ho₂ : Orth π₂ δ₂ := h₂.2.2.1
  constructor
  · -- the perpendicular situation
    rintro ⟨horth, hC, ht, htr⟩
    obtain ⟨htr₁, htr₂⟩ := le_min_iff.mp htr
    have hc₂ : c₂ = c₁ + r₁ • π₁ + t • (π₂ - π₁) - r₂ • π₂ := eq_sub_of_add_eq hC
    subst hc₂
    -- each ball contains the apex and the partner of the other
    have hC₂ : c₁ + r₁ • π₁ + t • (π₂ - π₁) - r₂ • π₂ + r₂ • π₂ ∈ ball c₁ r₁ := by
      refine mem_ball_of_sub_eq (y := (r₁ - t) • π₁ + t • π₂) (by module) ?_
      have h := norm1_smul_add_smul_le (r₁ - t) t hu₁ hu₂
      have e₁ : |r₁ - t| = r₁ - t := abs_of_nonneg (by linarith)
      have e₂ : |t| = t := abs_of_nonneg (by linarith)
      linarith
    have hN₂ : c₁ + r₁ • π₁ + t • (π₂ - π₁) - r₂ • π₂ + (r₂ - 1) • π₂ + δ₂ ∈ ball c₁ r₁ := by
      refine mem_ball_of_sub_eq (y := (r₁ - t) • π₁ + (t - 1) • π₂ + δ₂) (by module) ?_
      have h := norm1_smul_add_smul_add_le (r₁ - t) (t - 1) hu₁ hu₂ hv₂
      have e₁ : |r₁ - t| = r₁ - t := abs_of_nonneg (by linarith)
      have e₂ : |t - 1| = t - 1 := abs_of_nonneg (by linarith)
      linarith
    have hC₁ : c₁ + r₁ • π₁ ∈ ball (c₁ + r₁ • π₁ + t • (π₂ - π₁) - r₂ • π₂) r₂ := by
      refine mem_ball_of_sub_eq (y := t • π₁ + (r₂ - t) • π₂) (by module) ?_
      have h := norm1_smul_add_smul_le t (r₂ - t) hu₁ hu₂
      have e₁ : |t| = t := abs_of_nonneg (by linarith)
      have e₂ : |r₂ - t| = r₂ - t := abs_of_nonneg (by linarith)
      linarith
    have hN₁ : c₁ + (r₁ - 1) • π₁ + δ₁ ∈ ball (c₁ + r₁ • π₁ + t • (π₂ - π₁) - r₂ • π₂) r₂ := by
      refine mem_ball_of_sub_eq (y := (t - 1) • π₁ + (r₂ - t) • π₂ + δ₁) (by module) ?_
      have h := norm1_smul_add_smul_add_le (t - 1) (r₂ - t) hu₁ hu₂ hv₁
      have e₁ : |t - 1| = t - 1 := abs_of_nonneg (by linarith)
      have e₂ : |r₂ - t| = r₂ - t := abs_of_nonneg (by linarith)
      linarith
    rcases apex_eq_or_of_mem h₁ h₂ hC₂ hN₂ hC₁ hN₁ with hE | ⟨-, hB⟩
    · -- equal apexes: `t (π₂ - π₁) = 0`
      have h0 : t • (π₂ - π₁) = 0 := by linear_combination (norm := module) hE.symm
      rcases smul_eq_zero.mp h0 with h0 | h0
      · omega
      · exact hne (sub_eq_zero.mp h0).symm
    · -- `C₂ = N₁`: at a coordinate where `π₁` vanishes and `π₂ = ±1`, `δ₁` would be `±t`
      obtain ⟨j, hj₁, hj₂⟩ := exists_coord_of_orth hu₁ hu₂ horth
      have hδj := unitVec_apply hv₁ j
      have hBj := congrFun hB j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hj₁] at hBj
      rcases hj₂ with hj₂ | hj₂ <;> rcases hδj with hδj | hδj | hδj <;> rw [hj₂, hδj] at hBj <;>
        omega
  · -- the antipodal situation
    rintro ⟨hπ, hC, ht, htr⟩
    have htr₁ : t ≤ r₁ + 1 := by have := min_le_left r₁ r₂; omega
    have htr₂ : t ≤ r₂ + 1 := by have := min_le_right r₁ r₂; omega
    subst hπ
    have hc₁ : c₁ = c₂ + r₂ • -π₁ + t • π₁ - r₁ • π₁ := eq_sub_of_add_eq hC
    subst hc₁
    have hC₂ : c₂ + r₂ • -π₁ ∈ ball (c₂ + r₂ • -π₁ + t • π₁ - r₁ • π₁) r₁ := by
      refine mem_ball_of_sub_eq (y := (r₁ - t) • π₁) (by module) ?_
      rw [norm1_smul_unitVec _ hu₁]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hN₂ : c₂ + (r₂ - 1) • -π₁ + δ₂ ∈ ball (c₂ + r₂ • -π₁ + t • π₁ - r₁ • π₁) r₁ := by
      refine mem_ball_of_sub_eq (y := (r₁ - t + 1) • π₁ + δ₂) (by module) ?_
      have h := norm1_smul_add_le (r₁ - t + 1) hu₁ hv₂
      have e₁ : |r₁ - t + 1| = r₁ - t + 1 := abs_of_nonneg (by linarith)
      linarith
    have hC₁ : c₂ + r₂ • -π₁ + t • π₁ - r₁ • π₁ + r₁ • π₁ ∈ ball c₂ r₂ := by
      refine mem_ball_of_sub_eq (y := (t - r₂) • π₁) (by module) ?_
      rw [norm1_smul_unitVec _ hu₁]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hN₁ : c₂ + r₂ • -π₁ + t • π₁ - r₁ • π₁ + (r₁ - 1) • π₁ + δ₁ ∈ ball c₂ r₂ := by
      refine mem_ball_of_sub_eq (y := (r₂ + 1 - t) • -π₁ + δ₁) (by module) ?_
      have h := norm1_smul_add_le (r₂ + 1 - t) hu₁.neg hv₁
      have e₁ : |r₂ + 1 - t| = r₂ + 1 - t := abs_of_nonneg (by linarith)
      linarith
    rcases apex_eq_or_of_mem h₁ h₂ hC₂ hN₂ hC₁ hN₁ with hE | ⟨hA, -⟩
    · -- equal apexes: `t π₁ = 0`
      have h0 : t • π₁ = 0 := by linear_combination (norm := module) hE
      rcases smul_eq_zero.mp h0 with h0 | h0
      · omega
      · have h1 : norm1 π₁ = 1 := hu₁
        rw [h0, norm1_zero] at h1
        omega
    · -- `C₁ = N₂`: then `δ₂ = (t - 1) π₁`, so `t = 2` and `δ₂ = π₁ = -π₂`
      have hδ : δ₂ = (t - 1) • π₁ := by linear_combination (norm := module) hA.symm
      have h1 : norm1 δ₂ = 1 := hv₂
      rw [hδ, norm1_smul_unitVec _ hu₁, abs_of_nonneg (by linarith)] at h1
      have ht2 : t = 2 := by linarith
      apply ho₂.2
      rw [hδ, ht2, neg_neg]
      module

/-- For `r ≥ 2` the pole (and the partner offset) of a corner-paired ball is unique
(Definition 2.11(1)). -/
theorem pole_unique (P : List (Site d)) (c : Site d) (r : ℤ) (hr : 2 ≤ r) (π δ π' δ' : Site d)
    (h : CornerPairedWith P c r π δ) (h' : CornerPairedWith P c r π' δ') : π = π' ∧ δ = δ' := by
  obtain ⟨hπ, hδ, ho, a, g, ha, hg, hp⟩ := h
  obtain ⟨hπ', hδ', ho', a', g', ha', hg', hp'⟩ := h'
  have hae := isFirstIn_eq_of_mem ha ha' (isFirstIn_mem ha') (isFirstIn_mem ha)
  have hge := isLastIn_eq_of_mem hg hg' (isLastIn_mem hg') (isLastIn_mem hg)
  clear ha hg ha' hg'
  have hr0 : r ≠ 0 := by omega
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hππ : π = π' := smul_right_injective (Site d) hr0 (add_left_cancel hae)
    subst hππ
    exact ⟨rfl, add_left_cancel hge⟩
  · exact absurd hae (apex_ne_partner hr hπ hπ' hδ' ho')
  · exact absurd hge (apex_ne_partner hr hπ hπ' hδ' ho')
  · have hππ : π = π' := smul_right_injective (Site d) hr0 (add_left_cancel hge)
    subst hππ
    exact ⟨rfl, add_left_cancel hae⟩

/-- A ball whose first and last sites form a corner pair is corner-paired. -/
theorem cornerPaired_of_isCornerPair (P : List (Site d)) (c : Site d) (r : ℤ) (a g : Site d)
    (ha : IsFirstIn P (ball c r) a) (hg : IsLastIn P (ball c r) g) (hcp : IsCornerPair c r a g) :
    ∃ π δ, CornerPairedWith P c r π δ := by
  obtain ⟨π, δ, hπ, hδ, ho, h⟩ := hcp
  exact ⟨π, δ, hπ, hδ, ho, a, g, ha, hg, h⟩

end BBR
