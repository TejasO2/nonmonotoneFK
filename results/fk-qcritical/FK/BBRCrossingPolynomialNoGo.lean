import BBRAG.PolyCurve

/-!
# A one-site crossing-polynomial obstruction to a slope-one shortcut

The independent-OR event on one site has `tauF p s = p + s - p * s` and
satisfies every structural hypothesis of `BBR.tauF_curve_le`. Nevertheless,
a positive initial directional derivative with nonnegative `g` makes every
nontrivial curve comparison strictly increase, not decrease. An explicit
interior numerical instance falsifies the slope-one comparison. Only the
quantitative small-slope hypothesis of `tauF_curve_le` fails there. This is
a finite crossing-polynomial obstruction, not an infinite-volume
impossibility theorem.
-/

open scoped BigOperators

namespace FK.BBRCrossingNoGo

open BBR

/-- The indicator that the unique coordinate is present in at least one of
the two independent configurations. -/
noncomputable def orInd (η ζ : Finset Unit) : ℝ :=
  if () ∈ η ∨ () ∈ ζ then 1 else 0

lemma orInd_zero_or_one (η ζ : Finset Unit) : orInd η ζ = 0 ∨ orInd η ζ = 1 := by
  simp only [orInd]
  split_ifs <;> simp

lemma orInd_mono_activation (η ζ ζ' : Finset Unit) (h : ζ ⊆ ζ') :
    orInd η ζ ≤ orInd η ζ' := by
  by_cases hη : () ∈ η
  · simp [orInd, hη]
  by_cases hζ : () ∈ ζ
  · have hζ' : () ∈ ζ' := h hζ
    simp [orInd, hη, hζ, hζ']
  · have hnonneg : (0 : ℝ) ≤ if () ∈ ζ' then 1 else 0 := by
      split_ifs <;> norm_num
    simpa [orInd, hη, hζ] using hnonneg

/-- The one-site modification property for the OR event. No boundary
specificity is left implicit: after changing the unique coordinate, both
new configurations can be empty. -/
lemma orInd_modProp : ModProp {()} orInd (fun _ => {()}) := by
  intro η _ ζ _ v _ _ _
  refine ⟨∅, Finset.empty_mem_powerset _, ∅, Finset.empty_mem_powerset _,
    (), Finset.mem_singleton_self (), ?_, ?_, ?_⟩
  · intro x hx hx'
    have hxu : x = () := Subsingleton.elim _ _
    subst x
    simp at hx'
  · simp [orInd]
  · simp [orInd]

/-- The complete structural half of `BBR.tauF_curve_le` for the one-site
OR model, with near neighbourhood `{()}`, range bound `m = 1`, and the
given order of the six conjuncts matching that theorem. -/
theorem orInd_curve_structure :
    (∀ η ζ, orInd η ζ = 0 ∨ orInd η ζ = 1) ∧
      (∀ η ζ ζ' : Finset Unit, ζ ⊆ ζ' → orInd η ζ ≤ orInd η ζ') ∧
      (∀ _v : Unit, _v ∈ ({()} : Finset Unit) → ({()} : Finset Unit) ⊆ {()}) ∧
      (∀ _v : Unit, _v ∈ ({()} : Finset Unit) → ({()} : Finset Unit).card ≤ 1) ∧
      (∀ v : Unit, v ∈ ({()} : Finset Unit) → ∀ w : Unit, w ∈ ({()} : Finset Unit) →
        w ∈ ({()} : Finset Unit) → v ∈ ({()} : Finset Unit)) ∧
      ModProp {()} orInd (fun _ => {()}) := by
  refine ⟨orInd_zero_or_one, orInd_mono_activation, ?_, ?_, ?_, orInd_modProp⟩
  · intro v _
    exact Finset.Subset.rfl
  · intro v _
    simp
  · intro v _ w _ _
    simp

/-- Enumeration of the four states in the two independent one-site inputs. -/
lemma unit_singleton_powerset : ({()} : Finset Unit).powerset = {∅, {()}} := by decide

/-- The exact one-coordinate crossing polynomial. -/
theorem tauF_orInd (p s : ℝ) : tauF {()} orInd p s = p + s - p * s := by
  simp [tauF, wt, orInd, unit_singleton_powerset]
  ring

/-- The exact base derivative, computed from BBR's `DpF`, not merely by
informal differentiation of the closed form. -/
theorem DpF_orInd (p s : ℝ) : DpF {()} orInd p s = 1 - s := by
  simp [DpF, wt, orInd, unit_singleton_powerset]
  ring

/-- The exact activation derivative, computed from BBR's `DsF`. -/
theorem DsF_orInd (p s : ℝ) : DsF {()} orInd p s = 1 - p := by
  simp [DsF, wt, orInd, unit_singleton_powerset]
  ring

/-- No positive constant gives the directional derivative comparison
uniformly on the whole open parameter square.  Taking `p` sufficiently
close to one makes `DsF = 1-p` smaller than `g * DpF = g * (1-s)` at
`s = 1/2`. -/
theorem no_positive_uniform_directional_slope :
    ¬ ∃ g : ℝ, 0 < g ∧ ∀ p s : ℝ, 0 < p → p < 1 → 0 < s → s < 1 →
      g * DpF {()} orInd p s ≤ DsF {()} orInd p s := by
  rintro ⟨g, hg, hbound⟩
  let δ : ℝ := min (1 / 2) (g / 4)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδg : δ ≤ g / 4 := min_le_right _ _
  have hp0 : 0 < 1 - δ := by linarith
  have hp1 : 1 - δ < 1 := by linarith
  have hb := hbound (1 - δ) (1 / 2) hp0 hp1 (by norm_num) (by norm_num)
  rw [DpF_orInd, DsF_orInd] at hb
  have hb' : g / 2 ≤ δ := by
    calc g / 2 = g * (1 - (1 / 2 : ℝ)) := by ring
      _ ≤ 1 - (1 - δ) := hb
      _ = δ := by ring
  linarith

/-- Exact error in the curve comparison for the one-site OR polynomial. -/
theorem tauF_orInd_curve_sub (p s g T : ℝ) :
    tauF {()} orInd (p + g * T) (s - T) - tauF {()} orInd p s =
      T * (g * (1 - s) - (1 - p) + g * T) := by
  rw [tauF_orInd, tauF_orInd]
  ring

/-- Exact characterization of the antitone comparison for positive duration:
it holds precisely when the endpoint-average slope bracket is nonpositive.
The formula is valid for all real `p`, `s`, and `g`, since `tauF` is the
polynomial above. -/
theorem tauF_orInd_curve_le_iff_of_pos {p s g T : ℝ} (hT : 0 < T) :
    tauF {()} orInd (p + g * T) (s - T) ≤ tauF {()} orInd p s ↔
      g * (1 - s) - (1 - p) + g * T ≤ 0 := by
  rw [← sub_nonpos, tauF_orInd_curve_sub]
  constructor
  · intro hprod
    by_contra hbracket
    have hpos : 0 < g * (1 - s) - (1 - p) + g * T := lt_of_not_ge hbracket
    have := mul_pos hT hpos
    linarith
  · intro hbracket
    exact mul_nonpos_of_nonneg_of_nonpos hT.le hbracket

/-- If the initial directional derivative is positive and `g` is
nonnegative, every positive-duration endpoint strictly violates BBR's
antitone curve comparison. -/
theorem tauF_orInd_curve_strictly_increases {p s g T : ℝ}
    (hg : 0 ≤ g) (hT : 0 < T) (hderiv : 0 < g * (1 - s) - (1 - p)) :
    tauF {()} orInd p s < tauF {()} orInd (p + g * T) (s - T) := by
  have hquad : 0 < g * (1 - s) - (1 - p) + g * T := by
    have : 0 ≤ g * T := mul_nonneg hg hT.le
    linarith
  have hΔ : 0 < tauF {()} orInd (p + g * T) (s - T) - tauF {()} orInd p s := by
    rw [tauF_orInd_curve_sub]
    exact mul_pos hT hquad
  linarith

/-- In particular, a slope-one curve with `s < p` always strictly increases
over every positive duration. -/
theorem tauF_orInd_slope_one_strictly_increases {p s T : ℝ}
    (hs : s < p) (hT : 0 < T) :
    tauF {()} orInd p s < tauF {()} orInd (p + T) (s - T) := by
  simpa using tauF_orInd_curve_strictly_increases (p := p) (s := s)
    (g := 1) (T := T) (by norm_num) hT (by linarith)

/-- A completely interior counterexample to the unit-slope comparison:
`3/4 < 7/8`, `1/4 < 3/8 < 3/4 < 1/2`, and the new parameters
`7/8 < 15/16` and `1/4 ≤ 3/8`. -/
theorem orInd_interior_counterexample :
    tauF {()} orInd (3 / 4 : ℝ) (1 / 2 : ℝ) + 3 / 64 =
      tauF {()} orInd (3 / 4 + 1 * (1 / 8) : ℝ) (1 / 2 - 1 / 8 : ℝ) := by
  rw [tauF_orInd, tauF_orInd]
  norm_num

/-- The strict failure of the BBR antitone conclusion for these interior
parameters, not merely equality of two algebraic expressions. -/
theorem orInd_interior_not_curve_le :
    ¬ tauF {()} orInd (3 / 4 + 1 * (1 / 8) : ℝ) (1 / 2 - 1 / 8 : ℝ) ≤
      tauF {()} orInd (3 / 4 : ℝ) (1 / 2 : ℝ) := by
  rw [tauF_orInd, tauF_orInd]
  norm_num

/-- Every non-quantitative numerical premise of `BBR.tauF_curve_le` also
holds in the explicit counterexample.  The final `0 ≤ 1` is its `hg₀`
premise; the omitted slope bound is proved false immediately below. -/
theorem orInd_interior_window :
    (0 : ℝ) < 1 / 2 ∧ (15 / 16 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 4 ∧
      (3 / 4 : ℝ) < 1 ∧ 0 ≤ (1 : ℝ) ∧ (1 / 2 : ℝ) ≤ 3 / 4 ∧
      (1 / 2 : ℝ) ≤ 3 / 4 ∧ 0 ≤ (1 / 8 : ℝ) ∧
      (3 / 4 + 1 * (1 / 8) : ℝ) ≤ 15 / 16 ∧
      (1 / 4 : ℝ) ≤ 1 / 2 - 1 / 8 := by
  norm_num

/-- The failed numerical hypothesis is exactly the quantitative slope bound
in `BBR.tauF_curve_le`; all structural hypotheses were proved above. -/
theorem orInd_interior_slope_bound_false :
    ¬ ((1 : ℝ) * ((1 : ℝ) * 4 ^ 1) ≤
      (min (1 / 2 : ℝ) (1 - 15 / 16) * min (1 / 4 : ℝ) (1 - 3 / 4)) ^ 1) := by
  norm_num

/-- The explicit endpoints and their strict separation, stated without an
algebraic increment for audit and downstream use. -/
theorem orInd_tau_values :
    tauF {()} orInd (3 / 4 : ℝ) (1 / 2 : ℝ) = 7 / 8 ∧
      tauF {()} orInd (3 / 4 + 1 * (1 / 8) : ℝ) (1 / 2 - 1 / 8 : ℝ) = 59 / 64 ∧
      (7 / 8 : ℝ) < 59 / 64 := by
  constructor
  · rw [tauF_orInd]
    norm_num
  constructor
  · rw [tauF_orInd]
    norm_num
  · norm_num

end FK.BBRCrossingNoGo
