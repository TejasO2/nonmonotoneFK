import FK.AGTree.TwoRateCorner

/-!
# Finite-level iteration for the two-rate tree

This file identifies the actual class extinction probabilities with the least
nonnegative fixed point of the explicit two-type offspring generating map.
Equivalently, the actual class survival probabilities are the greatest fixed
point, in the unit square, of the survival recursion.  The finite-level root
recursion is included as well.  These are fixed-point characterizations, not a
claim that the zero fixed point is unique in a supercritical regime.
-/

namespace Ultra
namespace TwoRateIteration

open V MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Topology

/-- The probability that a canonical vertex of class `j` reaches forward level `n`. -/
noncomputable def levelSurvival (r : Fin 2 → unitInterval) (n : ℕ) : Fin 2 → ℝ :=
  fun j => pr r {ω | Fwd ω (rep j) n}

/-- The probability that the root reaches forward level `n`. -/
noncomputable def rootSurvival (r : Fin 2 → unitInterval) (n : ℕ) : ℝ :=
  pr r {ω | Fwd ω V.root n}

/-- The probability that a canonical class-`j` vertex fails to reach level `n`. -/
noncomputable def levelExtinction (r : Fin 2 → unitInterval) (n : ℕ) : Fin 2 → ℝ :=
  fun j => 1 - levelSurvival r n j

/-- The probability that the root fails to reach forward level `n`. -/
noncomputable def rootExtinction (r : Fin 2 → unitInterval) (n : ℕ) : ℝ :=
  1 - rootSurvival r n

/-- The actual infinite-time class extinction probabilities. -/
noncomputable def clusterExtinction (r : Fin 2 → unitInterval) : Fin 2 → ℝ :=
  fun j => 1 - pr r {ω | Cluster ω (rep j)}

/-- The one-step two-type survival map. -/
def survivalStep (r : Fin 2 → unitInterval) (e : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![1 - (1 - (r 0 : ℝ) * e 0) ^ 2 * (1 - (r 1 : ℝ) * e 1) ^ 2,
    1 - (1 - (r 0 : ℝ) * e 0) ^ 3 * (1 - (r 1 : ℝ) * e 1)]

/-- The one-step two-type offspring generating map, evaluated at extinction
probabilities. -/
def extinctionStep (r : Fin 2 → unitInterval) (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(1 - (r 0 : ℝ) + (r 0 : ℝ) * q 0) ^ 2 *
      (1 - (r 1 : ℝ) + (r 1 : ℝ) * q 1) ^ 2,
    (1 - (r 0 : ℝ) + (r 0 : ℝ) * q 0) ^ 3 *
      (1 - (r 1 : ℝ) + (r 1 : ℝ) * q 1)]

/-- A fixed point of the survival recursion. -/
def SurvivalFixed (r : Fin 2 → unitInterval) (e : Fin 2 → ℝ) : Prop :=
  survivalStep r e = e

/-- A fixed point of the offspring generating map. -/
def ExtinctionFixed (r : Fin 2 → unitInterval) (q : Fin 2 → ℝ) : Prop :=
  extinctionStep r q = q

@[simp] lemma survivalStep_zero (r : Fin 2 → unitInterval) (e : Fin 2 → ℝ) :
    survivalStep r e 0 =
      1 - (1 - (r 0 : ℝ) * e 0) ^ 2 * (1 - (r 1 : ℝ) * e 1) ^ 2 := rfl

@[simp] lemma survivalStep_one (r : Fin 2 → unitInterval) (e : Fin 2 → ℝ) :
    survivalStep r e 1 =
      1 - (1 - (r 0 : ℝ) * e 0) ^ 3 * (1 - (r 1 : ℝ) * e 1) := rfl

@[simp] lemma extinctionStep_zero (r : Fin 2 → unitInterval) (q : Fin 2 → ℝ) :
    extinctionStep r q 0 =
      (1 - (r 0 : ℝ) + (r 0 : ℝ) * q 0) ^ 2 *
        (1 - (r 1 : ℝ) + (r 1 : ℝ) * q 1) ^ 2 := rfl

@[simp] lemma extinctionStep_one (r : Fin 2 → unitInterval) (q : Fin 2 → ℝ) :
    extinctionStep r q 1 =
      (1 - (r 0 : ℝ) + (r 0 : ℝ) * q 0) ^ 3 *
        (1 - (r 1 : ℝ) + (r 1 : ℝ) * q 1) := rfl

/-- Exact one-step branching recursion at an arbitrary vertex. -/
lemma pr_fwd_succ_eq (r : Fin 2 → unitInterval) (u : V) (n : ℕ) :
    pr r {ω | Fwd ω u (n + 1)} =
      1 - ∏ a ∈ (Finset.univ.filter (fun a : A => u.Valid a)),
        (1 - (r (acls a) : ℝ) * pr r {ω | Fwd ω (childOf u a) n}) := by
  classical
  have hcompl : pr r {ω | Fwd ω u (n + 1)} = 1 - pr r {ω | ¬ Fwd ω u (n + 1)} := by
    have h := pr_compl_eq r {ω : G.edgeSet → Bool | Fwd ω u (n + 1)}
      (measurableSet_fwd u (n + 1))
    have hset : ({ω : G.edgeSet → Bool | Fwd ω u (n + 1)})ᶜ =
        {ω | ¬ Fwd ω u (n + 1)} := rfl
    rw [hset] at h
    linarith
  rw [hcompl, measure_notFwd_succ]
  congr 1
  have hconv : (∏ a : A, (if h : u.Valid a then
      1 - (r (acls a) : ℝ) * pr r {ω | Fwd ω (u.snoc a h) n} else 1)) =
      ∏ a : A, (if h : u.Valid a then
        1 - (r (acls a) : ℝ) * pr r {ω | Fwd ω (childOf u a) n} else 1) := by
    refine Finset.prod_congr rfl (fun a _ => ?_)
    by_cases hv : u.Valid a
    · rw [dif_pos hv, dif_pos hv, childOf_eq hv]
    · rw [dif_neg hv, dif_neg hv]
  rw [hconv]
  exact (Finset.prod_filter (s := (Finset.univ : Finset A)) (p := fun a : A => u.Valid a)
    (f := fun a : A => 1 - (r (acls a) : ℝ) *
      pr r {ω | Fwd ω (childOf u a) n})).symm

/-- Finite-level class dependence in the one-step recursion. -/
lemma levelSurvival_succ_rep (r : Fin 2 → unitInterval) (n : ℕ) (c : Fin 2) :
    levelSurvival r (n + 1) c =
      1 - ∏ a ∈ (Finset.univ.filter (fun a : A => (rep c).Valid a)),
        (1 - (r (acls a) : ℝ) * levelSurvival r n (acls a)) := by
  classical
  unfold levelSurvival
  rw [pr_fwd_succ_eq]
  congr 1
  refine Finset.prod_congr rfl (fun a ha => ?_)
  have hv : (rep c).Valid a := (Finset.mem_filter.1 ha).2
  rw [pr_fwd_class r n (childOf (rep c) a) (rep (acls a)) (acls a)]
  · rw [childOf_eq hv]
    exact vclass_snoc (rep c) a hv
  · exact vclass_rep (acls a)

/-- The level-zero survival probability is one. -/
@[simp] lemma levelSurvival_zero (r : Fin 2 → unitInterval) (j : Fin 2) :
    levelSurvival r 0 j = 1 := by
  exact pr_fwd_zero r (rep j)

/-- The level-zero root survival probability is one. -/
@[simp] lemma rootSurvival_zero (r : Fin 2 → unitInterval) : rootSurvival r 0 = 1 := by
  exact pr_fwd_zero r V.root

/-- The first finite-level class recursion, with offspring counts `(2,2)`. -/
lemma levelSurvival_succ_zero (r : Fin 2 → unitInterval) (n : ℕ) :
    levelSurvival r (n + 1) 0 = survivalStep r (levelSurvival r n) 0 := by
  have h := levelSurvival_succ_rep r n 0
  have h2 := prod_class_const (Finset.univ.filter (fun a : A => (rep 0).Valid a))
    (fun j : Fin 2 => 1 - (r j : ℝ) * levelSurvival r n j)
  have h1 : (∏ a ∈ (Finset.univ.filter (fun a : A => (rep 0).Valid a)),
      (1 - (r (acls a) : ℝ) * levelSurvival r n (acls a))) =
      ∏ a ∈ (Finset.univ.filter (fun a : A => (rep 0).Valid a)),
        (fun j : Fin 2 => 1 - (r j : ℝ) * levelSurvival r n j) (acls a) :=
    Finset.prod_congr rfl (fun a _ => rfl)
  rw [h1, h2, Finset.filter_filter, Finset.filter_filter,
    valid_class_zero_card_zero (vclass_rep 0), valid_class_zero_card_one (vclass_rep 0)] at h
  exact h

/-- The second finite-level class recursion, with offspring counts `(3,1)`. -/
lemma levelSurvival_succ_one (r : Fin 2 → unitInterval) (n : ℕ) :
    levelSurvival r (n + 1) 1 = survivalStep r (levelSurvival r n) 1 := by
  have h := levelSurvival_succ_rep r n 1
  have h2 := prod_class_const (Finset.univ.filter (fun a : A => (rep 1).Valid a))
    (fun j : Fin 2 => 1 - (r j : ℝ) * levelSurvival r n j)
  have h1 : (∏ a ∈ (Finset.univ.filter (fun a : A => (rep 1).Valid a)),
      (1 - (r (acls a) : ℝ) * levelSurvival r n (acls a))) =
      ∏ a ∈ (Finset.univ.filter (fun a : A => (rep 1).Valid a)),
        (fun j : Fin 2 => 1 - (r j : ℝ) * levelSurvival r n j) (acls a) :=
    Finset.prod_congr rfl (fun a _ => rfl)
  rw [h1, h2, Finset.filter_filter, Finset.filter_filter,
    valid_class_one_card_zero (vclass_rep 1), valid_class_one_card_one (vclass_rep 1)] at h
  simpa using h

/-- Vector form of the exact finite-level class recursion. -/
theorem levelSurvival_succ (r : Fin 2 → unitInterval) (n : ℕ) :
    levelSurvival r (n + 1) = survivalStep r (levelSurvival r n) := by
  funext j
  fin_cases j
  · exact levelSurvival_succ_zero r n
  · exact levelSurvival_succ_one r n

/-- The root has three base and two activation children, so its finite-level
recursion has exponents `3` and `2`. -/
theorem rootSurvival_succ (r : Fin 2 → unitInterval) (n : ℕ) :
    rootSurvival r (n + 1) =
      1 - (1 - (r 0 : ℝ) * levelSurvival r n 0) ^ 3 *
        (1 - (r 1 : ℝ) * levelSurvival r n 1) ^ 2 := by
  classical
  have h : rootSurvival r (n + 1) =
      1 - ∏ a ∈ (Finset.univ.filter (fun a : A => V.root.Valid a)),
        (1 - (r (acls a) : ℝ) * levelSurvival r n (acls a)) := by
    unfold rootSurvival
    rw [pr_fwd_succ_eq]
    congr 1
    refine Finset.prod_congr rfl (fun a ha => ?_)
    have hv : V.root.Valid a := (Finset.mem_filter.1 ha).2
    have heq : pr r {ω | Fwd ω (childOf V.root a) n} =
        levelSurvival r n (acls a) := by
      rw [childOf_eq hv]
      exact pr_fwd_class r n (V.root.snoc a hv) (rep (acls a)) (acls a)
        (vclass_snoc V.root a hv) (vclass_rep (acls a))
    rw [heq]
  have h2 := prod_class_const (Finset.univ.filter (fun a : A => V.root.Valid a))
    (fun j : Fin 2 => 1 - (r j : ℝ) * levelSurvival r n j)
  have h1 : (∏ a ∈ (Finset.univ.filter (fun a : A => V.root.Valid a)),
      (1 - (r (acls a) : ℝ) * levelSurvival r n (acls a))) =
      ∏ a ∈ (Finset.univ.filter (fun a : A => V.root.Valid a)),
        (fun j : Fin 2 => 1 - (r j : ℝ) * levelSurvival r n j) (acls a) :=
    Finset.prod_congr rfl (fun a _ => rfl)
  rw [h1, h2, Finset.filter_filter, Finset.filter_filter,
    card_valid_root (0 : Fin 2), card_valid_root (1 : Fin 2), dcount_zero, dcount_one] at h
  exact h

/-- Vector form of the exact finite-level extinction recursion. -/
theorem levelExtinction_succ (r : Fin 2 → unitInterval) (n : ℕ) :
    levelExtinction r (n + 1) = extinctionStep r (levelExtinction r n) := by
  funext j
  fin_cases j
  · change 1 - levelSurvival r (n + 1) 0 =
      (1 - (r 0 : ℝ) + (r 0 : ℝ) * (1 - levelSurvival r n 0)) ^ 2 *
        (1 - (r 1 : ℝ) + (r 1 : ℝ) * (1 - levelSurvival r n 1)) ^ 2
    rw [levelSurvival_succ_zero]
    simp only [survivalStep_zero]
    ring
  · change 1 - levelSurvival r (n + 1) 1 =
      (1 - (r 0 : ℝ) + (r 0 : ℝ) * (1 - levelSurvival r n 0)) ^ 3 *
        (1 - (r 1 : ℝ) + (r 1 : ℝ) * (1 - levelSurvival r n 1))
    rw [levelSurvival_succ_one]
    simp only [survivalStep_one]
    ring

/-- The finite-level extinction probabilities are precisely the iterates of the
offspring generating map started at the zero vector. -/
theorem levelExtinction_eq_iterate (r : Fin 2 → unitInterval) (n : ℕ) :
    levelExtinction r n = (extinctionStep r)^[n] (fun _ => 0) := by
  induction n with
  | zero =>
      funext j
      change 1 - levelSurvival r 0 j = 0
      rw [levelSurvival_zero]
      norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih, levelExtinction_succ]

/-- Exact root extinction recursion in terms of the two class values. -/
theorem rootExtinction_succ (r : Fin 2 → unitInterval) (n : ℕ) :
    rootExtinction r (n + 1) =
      (1 - (r 0 : ℝ) + (r 0 : ℝ) * levelExtinction r n 0) ^ 3 *
        (1 - (r 1 : ℝ) + (r 1 : ℝ) * levelExtinction r n 1) ^ 2 := by
  unfold rootExtinction
  rw [rootSurvival_succ]
  dsimp only [levelExtinction]
  ring

@[simp] lemma levelExtinction_zero (r : Fin 2 → unitInterval) (j : Fin 2) :
    levelExtinction r 0 j = 0 := by simp [levelExtinction]

@[simp] lemma rootExtinction_zero (r : Fin 2 → unitInterval) : rootExtinction r 0 = 0 := by
  simp [rootExtinction]

lemma levelSurvival_nonneg (r : Fin 2 → unitInterval) (n : ℕ) (j : Fin 2) :
    0 ≤ levelSurvival r n j := pr_nonneg r _

lemma levelSurvival_le_one (r : Fin 2 → unitInterval) (n : ℕ) (j : Fin 2) :
    levelSurvival r n j ≤ 1 := pr_le_one r _

lemma levelExtinction_nonneg (r : Fin 2 → unitInterval) (n : ℕ) (j : Fin 2) :
    0 ≤ levelExtinction r n j := by
  unfold levelExtinction
  linarith [levelSurvival_le_one r n j]

lemma levelExtinction_le_one (r : Fin 2 → unitInterval) (n : ℕ) (j : Fin 2) :
    levelExtinction r n j ≤ 1 := by
  unfold levelExtinction
  linarith [levelSurvival_nonneg r n j]

lemma rootExtinction_nonneg (r : Fin 2 → unitInterval) (n : ℕ) :
    0 ≤ rootExtinction r n := by
  unfold rootExtinction rootSurvival
  linarith [pr_le_one r {ω : G.edgeSet → Bool | Fwd ω V.root n}]

lemma rootExtinction_le_one (r : Fin 2 → unitInterval) (n : ℕ) :
    rootExtinction r n ≤ 1 := by
  unfold rootExtinction rootSurvival
  linarith [pr_nonneg r {ω : G.edgeSet → Bool | Fwd ω V.root n}]

lemma levelSurvival_succ_le (r : Fin 2 → unitInterval) (n : ℕ) (j : Fin 2) :
    levelSurvival r (n + 1) j ≤ levelSurvival r n j := by
  apply pr_mono
  intro ω hω
  exact Fwd.mono (Nat.le_succ n) hω

lemma rootSurvival_succ_le (r : Fin 2 → unitInterval) (n : ℕ) :
    rootSurvival r (n + 1) ≤ rootSurvival r n := by
  apply pr_mono
  intro ω hω
  exact Fwd.mono (Nat.le_succ n) hω

/-- Finite-level class survival is antitone in the level. -/
theorem levelSurvival_antitone (r : Fin 2 → unitInterval) (j : Fin 2) :
    Antitone (fun n => levelSurvival r n j) :=
  antitone_nat_of_succ_le (fun n => levelSurvival_succ_le r n j)

/-- Finite-level root survival is antitone in the level. -/
theorem rootSurvival_antitone (r : Fin 2 → unitInterval) :
    Antitone (rootSurvival r) :=
  antitone_nat_of_succ_le (fun n => rootSurvival_succ_le r n)

/-- Finite-level class extinction is monotone in the level. -/
theorem levelExtinction_monotone (r : Fin 2 → unitInterval) (j : Fin 2) :
    Monotone (fun n => levelExtinction r n j) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold levelExtinction
  linarith [levelSurvival_succ_le r n j]

/-- Finite-level root extinction is monotone in the level. -/
theorem rootExtinction_monotone (r : Fin 2 → unitInterval) :
    Monotone (rootExtinction r) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold rootExtinction
  linarith [rootSurvival_succ_le r n]

/-- The finite-level class survival probabilities converge to the actual
infinite-cluster probabilities. -/
theorem levelSurvival_tendsto (r : Fin 2 → unitInterval) (j : Fin 2) :
    Tendsto (fun n => levelSurvival r n j) atTop
      (𝓝 (pr r {ω | Cluster ω (rep j)})) :=
  pr_cluster_tendsto r (rep j)

/-- The finite-level class extinction probabilities converge to actual extinction. -/
theorem levelExtinction_tendsto (r : Fin 2 → unitInterval) (j : Fin 2) :
    Tendsto (fun n => levelExtinction r n j) atTop (𝓝 (clusterExtinction r j)) := by
  exact tendsto_const_nhds.sub (levelSurvival_tendsto r j)

/-- The finite-level root extinction probabilities converge to actual root extinction. -/
theorem rootExtinction_tendsto (r : Fin 2 → unitInterval) :
    Tendsto (rootExtinction r) atTop
      (𝓝 (1 - pr r {ω | Cluster ω V.root})) := by
  exact tendsto_const_nhds.sub (pr_cluster_tendsto r V.root)

/-- Monotonicity of the two-type offspring generating map on nonnegative vectors. -/
lemma extinctionStep_mono (r : Fin 2 → unitInterval) {q q' : Fin 2 → ℝ}
    (hq : ∀ j, 0 ≤ q j) (hq' : ∀ j, 0 ≤ q' j) (hqq' : ∀ j, q j ≤ q' j) :
    ∀ j, extinctionStep r q j ≤ extinctionStep r q' j := by
  have hb0 : (0 : ℝ) ≤ (r 0 : ℝ) := unitInterval.nonneg _
  have hs0 : (0 : ℝ) ≤ (r 1 : ℝ) := unitInterval.nonneg _
  have hb1 : (r 0 : ℝ) ≤ 1 := unitInterval.le_one _
  have hs1 : (r 1 : ℝ) ≤ 1 := unitInterval.le_one _
  have hxq : 0 ≤ 1 - (r 0 : ℝ) + (r 0 : ℝ) * q 0 := by
    have := hq 0
    nlinarith [mul_nonneg hb0 (hq 0)]
  have hyq : 0 ≤ 1 - (r 1 : ℝ) + (r 1 : ℝ) * q 1 := by
    have := hq 1
    nlinarith [mul_nonneg hs0 (hq 1)]
  have hxq' : 0 ≤ 1 - (r 0 : ℝ) + (r 0 : ℝ) * q' 0 := by
    have := hq' 0
    nlinarith [mul_nonneg hb0 (hq' 0)]
  have hyq' : 0 ≤ 1 - (r 1 : ℝ) + (r 1 : ℝ) * q' 1 := by
    have := hq' 1
    nlinarith [mul_nonneg hs0 (hq' 1)]
  have hx : 1 - (r 0 : ℝ) + (r 0 : ℝ) * q 0 ≤
      1 - (r 0 : ℝ) + (r 0 : ℝ) * q' 0 := by
    nlinarith [mul_le_mul_of_nonneg_left (hqq' 0) hb0]
  have hy : 1 - (r 1 : ℝ) + (r 1 : ℝ) * q 1 ≤
      1 - (r 1 : ℝ) + (r 1 : ℝ) * q' 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (hqq' 1) hs0]
  intro j
  fin_cases j
  · simp only [extinctionStep_zero]
    have hx2 : (1 - (r 0 : ℝ) + (r 0 : ℝ) * q 0) ^ 2 ≤
        (1 - (r 0 : ℝ) + (r 0 : ℝ) * q' 0) ^ 2 := by gcongr
    have hy2 : (1 - (r 1 : ℝ) + (r 1 : ℝ) * q 1) ^ 2 ≤
        (1 - (r 1 : ℝ) + (r 1 : ℝ) * q' 1) ^ 2 := by gcongr
    exact mul_le_mul hx2 hy2 (by positivity) (by positivity)
  · simp only [extinctionStep_one]
    have hx3 : (1 - (r 0 : ℝ) + (r 0 : ℝ) * q 0) ^ 3 ≤
        (1 - (r 0 : ℝ) + (r 0 : ℝ) * q' 0) ^ 3 := by gcongr
    have hy1 : 1 - (r 1 : ℝ) + (r 1 : ℝ) * q 1 ≤
        1 - (r 1 : ℝ) + (r 1 : ℝ) * q' 1 := hy
    exact mul_le_mul hx3 hy1 hyq (by positivity)

/-- Every nonnegative extinction fixed point dominates every finite-level
extinction probability. -/
theorem levelExtinction_le_of_fixed (r : Fin 2 → unitInterval) (q : Fin 2 → ℝ)
    (hq : ∀ j, 0 ≤ q j) (hfixed : ExtinctionFixed r q) :
    ∀ n j, levelExtinction r n j ≤ q j := by
  intro n
  induction n with
  | zero =>
      intro j
      rw [levelExtinction_zero]
      exact hq j
  | succ n ih =>
      rw [levelExtinction_succ]
      have hmono := extinctionStep_mono r
        (fun j => levelExtinction_nonneg r n j) hq (fun j => ih j)
      intro j
      rw [hfixed] at hmono
      exact hmono j

/-- The actual infinite-time class extinction vector is a fixed point of the
explicit offspring generating map. -/
theorem clusterExtinction_fixed (r : Fin 2 → unitInterval) :
    ExtinctionFixed r (clusterExtinction r) := by
  have h0 := cluster_fixed_zero r
  have h1 := cluster_fixed_one r
  funext j
  fin_cases j
  · change (1 - (r 0 : ℝ) + (r 0 : ℝ) *
      (1 - pr r {ω | Cluster ω (rep 0)})) ^ 2 *
      (1 - (r 1 : ℝ) + (r 1 : ℝ) *
        (1 - pr r {ω | Cluster ω (rep 1)})) ^ 2 =
      1 - pr r {ω | Cluster ω (rep 0)}
    have he0 : 1 - (r 0 : ℝ) + (r 0 : ℝ) *
        (1 - pr r {ω | Cluster ω (rep 0)}) =
        1 - (r 0 : ℝ) * pr r {ω | Cluster ω (rep 0)} := by ring
    have he1 : 1 - (r 1 : ℝ) + (r 1 : ℝ) *
        (1 - pr r {ω | Cluster ω (rep 1)}) =
        1 - (r 1 : ℝ) * pr r {ω | Cluster ω (rep 1)} := by ring
    rw [he0, he1]
    linarith
  · change (1 - (r 0 : ℝ) + (r 0 : ℝ) *
      (1 - pr r {ω | Cluster ω (rep 0)})) ^ 3 *
      (1 - (r 1 : ℝ) + (r 1 : ℝ) *
        (1 - pr r {ω | Cluster ω (rep 1)})) =
      1 - pr r {ω | Cluster ω (rep 1)}
    have he0 : 1 - (r 0 : ℝ) + (r 0 : ℝ) *
        (1 - pr r {ω | Cluster ω (rep 0)}) =
        1 - (r 0 : ℝ) * pr r {ω | Cluster ω (rep 0)} := by ring
    have he1 : 1 - (r 1 : ℝ) + (r 1 : ℝ) *
        (1 - pr r {ω | Cluster ω (rep 1)}) =
        1 - (r 1 : ℝ) * pr r {ω | Cluster ω (rep 1)} := by ring
    rw [he0, he1]
    linarith

/-- The infinite-time root survival equation, with the two actual class
survival probabilities on the right. -/
theorem rootSurvival_fixed (r : Fin 2 → unitInterval) :
    pr r {ω | Cluster ω V.root} =
      1 - (1 - (r 0 : ℝ) * pr r {ω | Cluster ω (rep 0)}) ^ 3 *
        (1 - (r 1 : ℝ) * pr r {ω | Cluster ω (rep 1)}) ^ 2 := by
  classical
  have h : pr r {ω | Cluster ω V.root} =
      1 - ∏ a ∈ (Finset.univ.filter (fun a : A => V.root.Valid a)),
        (1 - (r (acls a) : ℝ) * pr r {ω | Cluster ω (rep (acls a))}) := by
    rw [cluster_fixed]
    congr 1
    refine Finset.prod_congr rfl (fun a ha => ?_)
    have hv : V.root.Valid a := (Finset.mem_filter.1 ha).2
    have heq : pr r {ω | Cluster ω (childOf V.root a)} =
        pr r {ω | Cluster ω (rep (acls a))} := by
      rw [childOf_eq hv]
      exact pr_cluster_class r (V.root.snoc a hv) (rep (acls a)) (acls a)
        (vclass_snoc V.root a hv) (vclass_rep (acls a))
    rw [heq]
  have h2 := prod_class_const (Finset.univ.filter (fun a : A => V.root.Valid a))
    (fun j : Fin 2 => 1 - (r j : ℝ) * pr r {ω | Cluster ω (rep j)})
  have h1 : (∏ a ∈ (Finset.univ.filter (fun a : A => V.root.Valid a)),
      (1 - (r (acls a) : ℝ) * pr r {ω | Cluster ω (rep (acls a))})) =
      ∏ a ∈ (Finset.univ.filter (fun a : A => V.root.Valid a)),
        (fun j : Fin 2 => 1 - (r j : ℝ) * pr r {ω | Cluster ω (rep j)}) (acls a) :=
    Finset.prod_congr rfl (fun a _ => rfl)
  rw [h1, h2, Finset.filter_filter, Finset.filter_filter,
    card_valid_root (0 : Fin 2), card_valid_root (1 : Fin 2), dcount_zero, dcount_one] at h
  exact h

/-- Actual root extinction is the root image of the actual class extinction vector. -/
theorem rootExtinction_fixed (r : Fin 2 → unitInterval) :
    1 - pr r {ω | Cluster ω V.root} =
      (1 - (r 0 : ℝ) + (r 0 : ℝ) * clusterExtinction r 0) ^ 3 *
        (1 - (r 1 : ℝ) + (r 1 : ℝ) * clusterExtinction r 1) ^ 2 := by
  rw [rootSurvival_fixed]
  dsimp only [clusterExtinction]
  ring

/-- **Minimal extinction fixed point.**  The actual class extinction vector is
below every nonnegative fixed point of the offspring generating map. -/
theorem clusterExtinction_isLeast (r : Fin 2 → unitInterval) (q : Fin 2 → ℝ)
    (hq : ∀ j, 0 ≤ q j) (hfixed : ExtinctionFixed r q) (j : Fin 2) :
    clusterExtinction r j ≤ q j := by
  apply le_of_tendsto (levelExtinction_tendsto r j)
  exact Filter.Eventually.of_forall (fun n => levelExtinction_le_of_fixed r q hq hfixed n j)

/-- A survival fixed point in the unit square gives an extinction fixed point
by coordinatewise complementation. -/
lemma extinctionFixed_of_survivalFixed (r : Fin 2 → unitInterval) (e : Fin 2 → ℝ)
    (hfixed : SurvivalFixed r e) : ExtinctionFixed r (fun j => 1 - e j) := by
  have h0 := congrFun hfixed 0
  have h1 := congrFun hfixed 1
  simp only [survivalStep_zero] at h0
  simp only [survivalStep_one] at h1
  funext j
  fin_cases j
  · change (1 - (r 0 : ℝ) + (r 0 : ℝ) * (1 - e 0)) ^ 2 *
      (1 - (r 1 : ℝ) + (r 1 : ℝ) * (1 - e 1)) ^ 2 = 1 - e 0
    have he0 : 1 - (r 0 : ℝ) + (r 0 : ℝ) * (1 - e 0) =
        1 - (r 0 : ℝ) * e 0 := by ring
    have he1 : 1 - (r 1 : ℝ) + (r 1 : ℝ) * (1 - e 1) =
        1 - (r 1 : ℝ) * e 1 := by ring
    rw [he0, he1]
    linarith
  · change (1 - (r 0 : ℝ) + (r 0 : ℝ) * (1 - e 0)) ^ 3 *
      (1 - (r 1 : ℝ) + (r 1 : ℝ) * (1 - e 1)) = 1 - e 1
    have he0 : 1 - (r 0 : ℝ) + (r 0 : ℝ) * (1 - e 0) =
        1 - (r 0 : ℝ) * e 0 := by ring
    have he1 : 1 - (r 1 : ℝ) + (r 1 : ℝ) * (1 - e 1) =
        1 - (r 1 : ℝ) * e 1 := by ring
    rw [he0, he1]
    linarith

/-- **Maximal survival fixed point.**  Every survival fixed point in the unit
square is below the actual class survival vector. -/
theorem clusterSurvival_isGreatest (r : Fin 2 → unitInterval) (e : Fin 2 → ℝ)
    (he1 : ∀ j, e j ≤ 1) (hfixed : SurvivalFixed r e) (j : Fin 2) :
    e j ≤ pr r {ω | Cluster ω (rep j)} := by
  let q : Fin 2 → ℝ := fun k => 1 - e k
  have hq : ∀ k, 0 ≤ q k := fun k => sub_nonneg.2 (he1 k)
  have hqfix : ExtinctionFixed r q := extinctionFixed_of_survivalFixed r e hfixed
  have hle := clusterExtinction_isLeast r q hq hqfix j
  change 1 - pr r {ω | Cluster ω (rep j)} ≤ 1 - e j at hle
  linarith

end TwoRateIteration
end Ultra

#print axioms Ultra.TwoRateIteration.levelSurvival_succ
#print axioms Ultra.TwoRateIteration.rootSurvival_succ
#print axioms Ultra.TwoRateIteration.levelExtinction_succ
#print axioms Ultra.TwoRateIteration.rootExtinction_succ
#print axioms Ultra.TwoRateIteration.levelExtinction_eq_iterate
#print axioms Ultra.TwoRateIteration.levelExtinction_monotone
#print axioms Ultra.TwoRateIteration.levelExtinction_tendsto
#print axioms Ultra.TwoRateIteration.clusterExtinction_fixed
#print axioms Ultra.TwoRateIteration.levelExtinction_le_of_fixed
#print axioms Ultra.TwoRateIteration.clusterExtinction_isLeast
#print axioms Ultra.TwoRateIteration.rootSurvival_fixed
#print axioms Ultra.TwoRateIteration.rootExtinction_fixed
#print axioms Ultra.TwoRateIteration.clusterSurvival_isGreatest
