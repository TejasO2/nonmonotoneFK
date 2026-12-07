import FK.AGShift

/-! # Literature input: Aizenman–Grimmett essential enhancement

Conjecture 1 of Balister–Bollobás–Riordan (2014), itself the correct
probabilistic part of Aizenman–Grimmett (1991).  Valid special cases are BBR
Theorems 2–3; Tomar (2026) resolves $Z^d$ site percolation.  In particular,
no false path-rewriting lemma is assumed.
-/

open Classical
open Set MeasureTheory ProbabilityTheory
open CurvatureVariance.Infra.Percolation
open scoped unitInterval

namespace FK.Literature

universe u

/-- Thinning-side strict critical point shift on a real coordinate product
configuration and increasing event `A`. -/
def AGStrictShift {E : Type u} [Countable E]
    (A : Set (E → Bool)) (pc : ℝ) (Ee : Set E) : Prop :=
  FK.AGShift.DeactivationShift A pc Ee

/-- Activation-side form: every positive activation rate has a base window to
the left of `pc` in which enhanced product law percolates almost surely. -/
def AGStrictActivationShift {E : Type u} [Countable E]
    (A : Set (E → Bool)) (pc : ℝ) (Ee : Set E) : Prop :=
  FK.AGShift.ActivationShift A pc Ee

/-- The positive-probability form printed as BBR's Conjecture 1. -/
def AGPositiveProbabilityStrictShift {E : Type u} [Countable E]
    (A : Set (E → Bool)) (pc : ℝ) (Ee : Set E) : Prop :=
  ∀ (s : ℝ) (_hs0 : 0 < s) (_hs1 : s ≤ 1),
    ∃ π : ℝ, π < pc ∧
      ∀ (p : ℝ) (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1), π < p → p < pc →
        0 < ((FKLimit.bernoulliProduct (FK.AGShift.actProfile Ee p s)) :
          Measure (E → Bool)) A

/-- Non-vacuity bridge between full percolation and BBR's weak positive form. -/
theorem AGPositiveProbabilityStrictShift.of_activation {E : Type u} [Countable E]
    (A : Set (E → Bool)) (pc : ℝ) (Ee : Set E)
    (h : AGStrictActivationShift A pc Ee) : AGPositiveProbabilityStrictShift A pc Ee := by
  intro s hs0 hs1
  obtain ⟨π, hπ, hper⟩ := h s hs0 hs1
  refine ⟨π, hπ, fun p hp0 hp1 hpπ hppc => ?_⟩
  rw [hper p hp0 hp1 hpπ hppc]
  norm_num

/-- Reals are normalized genuinely rather than an abstract named critical law. -/
theorem ag_activationProfile_is_actual
    (a s : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ e : Fin 1, (FK.AGShift.actProfile (∅ : Set (Fin 1)) a s e : ℝ) = a := by
  intro e
  rw [FK.AGShift.coe_actProfile ha0 ha1 hs0 hs1]
  simp [FK.AGShift.actWeight]

/-- The proposition has the precise trusted side effect already built into the
repository, without relying on `hAG`. -/
theorem upperWindow_of_AGStrictShift_q_lt_one {E : Type u} [Countable E]
    (A : Set (E → Bool)) (pc : ℝ) (Eb Ee : Set E) (n m : ℕ)
    (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (hpc0 : 0 < pc) (hpc1 : pc < 1)
    (hA : IsUpperSet A) (hmeas : MeasurableSet A)
    (h : AGStrictShift A pc Ee) : FK.EssentialWindow.UpperWindow A pc Eb Ee n m q hq := by
  exact FK.AGShift.upperWindow_of_deactivationShift_q_lt_one Eb Ee n m q hq hq1
    hA hmeas h hpc0 hpc1

/-- The activation-side trusted side effect. -/
theorem lowerWindow_of_AGStrictActivationShift_q_lt_one {E : Type u} [Countable E]
    (A : Set (E → Bool)) (pc : ℝ) (Eb Ee : Set E) (n m : ℕ)
    (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (hpc0 : 0 < pc) (hpc1 : pc < 1)
    (hA : IsUpperSet A) (hmeas : MeasurableSet A)
    (h : AGStrictActivationShift A pc Eb) : FK.EssentialWindow.LowerWindow A pc Eb Ee n m q hq := by
  exact FK.AGShift.lowerWindow_of_activationShift_q_lt_one Eb Ee n m q hq hq1
    hA hmeas h hpc0 hpc1

end FK.Literature

#print axioms FK.Literature.upperWindow_of_AGStrictShift_q_lt_one
#print axioms FK.Literature.lowerWindow_of_AGStrictActivationShift_q_lt_one
