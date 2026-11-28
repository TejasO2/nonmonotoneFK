import FK.BBRProductOnePoint

/-!
# BBR enhancement cannot literally equal a nonhomogeneous FK product

The theorem is quantitative and completely general: if two Bernoulli product
rates differ, no finite-range BBR enhancement has those one-point marginals,
let alone the same whole law.  An explicit `q < 1` Proposition 4.2 upper
profile has rates `7/12` on its selected cycle coordinate and `2/3` on an
unselected coordinate.  Hence its product law is not a BBR enhanced law for
any choice of finite-range rule, base parameter or activation parameter.

This is an obstruction to literal representation, not to stochastic
comparison, duality, periodization, or other phase-window arguments.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical

namespace FK.BBRBridge

open BBR

/-- A literal BBR/product match is already impossible at one-point marginals
whenever two product rates differ. -/
theorem not_forall_enhancedOnePoint_eq_productOnePoint_of_ne {d : ℕ}
    (E0 : Set (Site d) → Set (Site d)) (rE : ℕ) (hE : HasRange E0 rE)
    (p s : unitInterval) (r : Site d → unitInterval) {x y : Site d}
    (hxy : r x ≠ r y) :
    ¬ ∀ z, enhancedOnePoint E0 p s z = productOnePoint r z := by
  intro hmatch
  have heq := enhancedOnePoint_eq E0 rE hE p s x y
  rw [hmatch x, hmatch y, productOnePoint_eq, productOnePoint_eq] at heq
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (r x).2.1, ENNReal.toReal_ofReal (r y).2.1] at hreal
  exact hxy (Subtype.ext hreal)

/-- No nonhomogeneous inhomogeneous Bernoulli product is literally the law of
any finite-range BBR enhancement. -/
theorem enhancedLaw_ne_prodBernoulli_of_ne {d : ℕ}
    (E0 : Set (Site d) → Set (Site d)) (rE : ℕ) (hE : HasRange E0 rE)
    (p s : unitInterval) (r : Site d → unitInterval) {x y : Site d}
    (hxy : r x ≠ r y) :
    enhancedLaw E0 p s ≠ PercLib.Probability.prodBernoulli r := by
  intro hlaw
  apply not_forall_enhancedOnePoint_eq_productOnePoint_of_ne
    E0 rE hE p s r hxy
  intro z
  exact enhancedOnePoint_eq_productOnePoint_of_law_eq E0 rE hE p s r hlaw z

/-- The same obstruction using BBR's packaged finite-range hypothesis. -/
theorem enhancedLaw_ne_prodBernoulli_of_isEnhancement_of_ne {d : ℕ}
    (E0 : Set (Site d) → Set (Site d)) (hE : IsEnhancement E0)
    (p s : unitInterval) (r : Site d → unitInterval) {x y : Site d}
    (hxy : r x ≠ r y) :
    enhancedLaw E0 p s ≠ PercLib.Probability.prodBernoulli r := by
  obtain ⟨rE, hEr⟩ := hE
  exact enhancedLaw_ne_prodBernoulli_of_ne E0 rE hEr p s r hxy

/-! ### Explicit two-coordinate `q < 1` FK profile -/

/-- The `q < 1` branch at `p = q = 1/2`. -/
lemma example_fk_branch :
    (1 / 2 : ℝ) ≤ FK.Enhancement.fkPrime (1 / 2) (1 / 2) := by
  norm_num [FK.Enhancement.fkPrime]

/-- Proposition 4.2's upper weights at `p = q = 1/2`, `m = 1`, with the
single selected cycle coordinate `0` and no selected star coordinates. -/
noncomputable def exampleUpperRates : Site 2 → unitInterval :=
  FK.Phases.upperWeights (∅ : Set (Site 2)) {0} 0 1
    (p := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)

/-- The first-coordinate unit vector is nonzero on `Z²`. -/
lemma e1_ne_zero_two : (e1 : Site 2) ≠ 0 := by
  intro h
  have h0 := congrFun h (0 : Fin 2)
  norm_num [BBR.e1] at h0

/-- The selected cycle coordinate has upper-product rate `7/12`. -/
theorem coe_exampleUpperRates_zero : (exampleUpperRates 0 : ℝ) = 7 / 12 := by
  change FK.Phases.upperWeightsReal (∅ : Set (Site 2)) {0} 0 1
    (1 / 2 : ℝ) (1 / 2 : ℝ) 0 = 7 / 12
  rw [FK.Phases.upperWeightsReal_of_le example_fk_branch]
  simp only [Set.mem_singleton_iff, ↓reduceIte]
  rw [FK.Enhancement.pathEnhancement_of_le example_fk_branch]
  norm_num [FK.Enhancement.fkPrime]

/-- The unselected coordinate `e1` retains the base upper rate `2/3`. -/
theorem coe_exampleUpperRates_e1 : (exampleUpperRates e1 : ℝ) = 2 / 3 := by
  change FK.Phases.upperWeightsReal (∅ : Set (Site 2)) {0} 0 1
    (1 / 2 : ℝ) (1 / 2 : ℝ) e1 = 2 / 3
  rw [FK.Phases.upperWeightsReal_of_le example_fk_branch]
  simp only [Set.mem_singleton_iff, e1_ne_zero_two, ↓reduceIte, sub_zero]
  norm_num [FK.Enhancement.fkPrime]

/-- The two explicit rates are different as unit-interval values. -/
theorem exampleUpperRates_zero_ne_e1 : exampleUpperRates 0 ≠ exampleUpperRates e1 := by
  intro h
  have hreal := congrArg (fun r : unitInterval ↦ (r : ℝ)) h
  rw [coe_exampleUpperRates_zero, coe_exampleUpperRates_e1] at hreal
  norm_num at hreal

/-- The configured two-class FK upper product is not literally a BBR enhanced
law, for every finite-range rule and every BBR base/activation parameter. -/
theorem exampleUpperRates_no_literal_BBR_enhancement
    (E0 : Set (Site 2) → Set (Site 2)) (hE : IsEnhancement E0)
    (p s : unitInterval) :
    enhancedLaw E0 p s ≠ PercLib.Probability.prodBernoulli exampleUpperRates := by
  exact enhancedLaw_ne_prodBernoulli_of_isEnhancement_of_ne
    E0 hE p s exampleUpperRates exampleUpperRates_zero_ne_e1

/-- Indeed even the one-site marginal equations cannot all hold. -/
theorem exampleUpperRates_no_BBR_onePoint_match
    (E0 : Set (Site 2) → Set (Site 2)) (rE : ℕ) (hE : HasRange E0 rE)
    (p s : unitInterval) :
    ¬ ∀ z, enhancedOnePoint E0 p s z = productOnePoint exampleUpperRates z := by
  exact not_forall_enhancedOnePoint_eq_productOnePoint_of_ne
    E0 rE hE p s exampleUpperRates exampleUpperRates_zero_ne_e1

end FK.BBRBridge
