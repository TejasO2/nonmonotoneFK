import FK.AlternatingZeroOne

/-!
# Finite-level iteration and fixed points on the alternating tree

The actual class extinction probabilities are the least fixed point of the
alternating two-type offspring generating map.  The main additional result is
uniqueness of every nonzero survival fixed point in the unit square, and hence
an exact classification of the survival fixed-point set by zero and the actual
survival vector.
-/

namespace Ultra
namespace AlternatingIteration

open V MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

/-- Probability that a canonical class-`j` vertex reaches alternating depth `n`. -/
noncomputable def levelSurvival (r : Fin 2 → unitInterval) (n : ℕ) : Fin 2 → ℝ :=
  fun j => pr r {ω | AltFwd ω (rep j) n}

/-- Probability that the root reaches alternating depth `n`. -/
noncomputable def rootSurvival (r : Fin 2 → unitInterval) (n : ℕ) : ℝ :=
  pr r {ω | AltFwd ω V.root n}

/-- Finite-depth class failure probabilities. -/
noncomputable def levelExtinction (r : Fin 2 → unitInterval) (n : ℕ) : Fin 2 → ℝ :=
  fun j => 1 - levelSurvival r n j

/-- The actual infinite alternating-cluster class survival probabilities. -/
noncomputable def clusterSurvival (r : Fin 2 → unitInterval) : Fin 2 → ℝ :=
  fun j => pr r {ω | AltCluster ω (rep j)}

/-- The actual infinite alternating-cluster class failure probabilities. -/
noncomputable def clusterExtinction (r : Fin 2 → unitInterval) : Fin 2 → ℝ :=
  fun j => 1 - clusterSurvival r j

/-- Survival recursion: class zero has two class-one children and class one has
three class-zero children. -/
def survivalStep (r : Fin 2 → unitInterval) (e : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![1 - (1 - (r 1 : ℝ) * e 1) ^ 2,
    1 - (1 - (r 0 : ℝ) * e 0) ^ 3]

/-- The alternating two-type offspring generating map. -/
def extinctionStep (r : Fin 2 → unitInterval) (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(1 - (r 1 : ℝ) + (r 1 : ℝ) * q 1) ^ 2,
    (1 - (r 0 : ℝ) + (r 0 : ℝ) * q 0) ^ 3]

/-- A fixed point of the alternating survival recursion. -/
def SurvivalFixed (r : Fin 2 → unitInterval) (e : Fin 2 → ℝ) : Prop :=
  survivalStep r e = e

/-- A fixed point of the alternating offspring generating map. -/
def ExtinctionFixed (r : Fin 2 → unitInterval) (q : Fin 2 → ℝ) : Prop :=
  extinctionStep r q = q

@[simp] lemma survivalStep_zero (r : Fin 2 → unitInterval) (e : Fin 2 → ℝ) :
    survivalStep r e 0 = 1 - (1 - (r 1 : ℝ) * e 1) ^ 2 := rfl

@[simp] lemma survivalStep_one (r : Fin 2 → unitInterval) (e : Fin 2 → ℝ) :
    survivalStep r e 1 = 1 - (1 - (r 0 : ℝ) * e 0) ^ 3 := rfl

@[simp] lemma extinctionStep_zero (r : Fin 2 → unitInterval) (q : Fin 2 → ℝ) :
    extinctionStep r q 0 = (1 - (r 1 : ℝ) + (r 1 : ℝ) * q 1) ^ 2 := rfl

@[simp] lemma extinctionStep_one (r : Fin 2 → unitInterval) (q : Fin 2 → ℝ) :
    extinctionStep r q 1 = (1 - (r 0 : ℝ) + (r 0 : ℝ) * q 0) ^ 3 := rfl

@[simp] lemma levelSurvival_zero (r : Fin 2 → unitInterval) (j : Fin 2) :
    levelSurvival r 0 j = 1 := by
  exact pr_altFwd_zero r (rep j)

@[simp] lemma rootSurvival_zero (r : Fin 2 → unitInterval) :
    rootSurvival r 0 = 1 := by
  exact pr_altFwd_zero r V.root

/-- Vector form of the exact finite-level class recursion. -/
theorem levelSurvival_succ (r : Fin 2 → unitInterval) (n : ℕ) :
    levelSurvival r (n + 1) = survivalStep r (levelSurvival r n) := by
  funext j
  fin_cases j
  · exact pr_altFwd_succ_zero r n
  · exact pr_altFwd_succ_one r n

/-- The root has the same three class-zero children as a class-one parent. -/
theorem rootSurvival_succ (r : Fin 2 → unitInterval) (n : ℕ) :
    rootSurvival r (n + 1) = 1 - (1 - (r 0 : ℝ) * levelSurvival r n 0) ^ 3 := by
  exact pr_altFwd_succ_root r n

/-- Finite-level failure probabilities satisfy the offspring generating map. -/
theorem levelExtinction_succ (r : Fin 2 → unitInterval) (n : ℕ) :
    levelExtinction r (n + 1) = extinctionStep r (levelExtinction r n) := by
  funext j
  fin_cases j
  · change 1 - levelSurvival r (n + 1) 0 =
      (1 - (r 1 : ℝ) + (r 1 : ℝ) * (1 - levelSurvival r n 1)) ^ 2
    rw [levelSurvival_succ]
    simp only [survivalStep_zero]
    ring
  · change 1 - levelSurvival r (n + 1) 1 =
      (1 - (r 0 : ℝ) + (r 0 : ℝ) * (1 - levelSurvival r n 0)) ^ 3
    rw [levelSurvival_succ]
    simp only [survivalStep_one]
    ring

/-- The finite-level failure vector is precisely the `n`th generating-map
iterate from zero. -/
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

@[simp] lemma levelExtinction_zero (r : Fin 2 → unitInterval) (j : Fin 2) :
    levelExtinction r 0 j = 0 := by simp [levelExtinction]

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

lemma levelSurvival_succ_le (r : Fin 2 → unitInterval) (n : ℕ) (j : Fin 2) :
    levelSurvival r (n + 1) j ≤ levelSurvival r n j := by
  apply pr_mono
  intro ω hω
  exact (altFwd_iff_fwd_altConfig ω (rep j) n).2
    (Fwd.mono (Nat.le_succ n) ((altFwd_iff_fwd_altConfig ω (rep j) (n + 1)).1 hω))

/-- Finite-level class survival decreases with depth. -/
theorem levelSurvival_antitone (r : Fin 2 → unitInterval) (j : Fin 2) :
    Antitone (fun n => levelSurvival r n j) :=
  antitone_nat_of_succ_le (fun n => levelSurvival_succ_le r n j)

/-- Finite-level class failure increases with depth. -/
theorem levelExtinction_monotone (r : Fin 2 → unitInterval) (j : Fin 2) :
    Monotone (fun n => levelExtinction r n j) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold levelExtinction
  linarith [levelSurvival_succ_le r n j]

/-- The horizon probabilities converge to the actual infinite-cluster law. -/
theorem levelSurvival_tendsto (r : Fin 2 → unitInterval) (j : Fin 2) :
    Tendsto (fun n => levelSurvival r n j) atTop (𝓝 (clusterSurvival r j)) :=
  pr_altCluster_tendsto r (rep j)

/-- Finite-level failure converges to actual infinite-time failure. -/
theorem levelExtinction_tendsto (r : Fin 2 → unitInterval) (j : Fin 2) :
    Tendsto (fun n => levelExtinction r n j) atTop (𝓝 (clusterExtinction r j)) := by
  exact tendsto_const_nhds.sub (levelSurvival_tendsto r j)

/-- Monotonicity of the alternating offspring generating map on nonnegative
vectors. -/
lemma extinctionStep_mono (r : Fin 2 → unitInterval) {q q' : Fin 2 → ℝ}
    (hq : ∀ j, 0 ≤ q j) (_hq' : ∀ j, 0 ≤ q' j) (hqq' : ∀ j, q j ≤ q' j) :
    ∀ j, extinctionStep r q j ≤ extinctionStep r q' j := by
  have hp0 : (0 : ℝ) ≤ (r 0 : ℝ) := unitInterval.nonneg _
  have hs0 : (0 : ℝ) ≤ (r 1 : ℝ) := unitInterval.nonneg _
  have h1 : 1 - (r 1 : ℝ) + (r 1 : ℝ) * q 1 ≤
      1 - (r 1 : ℝ) + (r 1 : ℝ) * q' 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (hqq' 1) hs0]
  have h0 : 1 - (r 0 : ℝ) + (r 0 : ℝ) * q 0 ≤
      1 - (r 0 : ℝ) + (r 0 : ℝ) * q' 0 := by
    nlinarith [mul_le_mul_of_nonneg_left (hqq' 0) hp0]
  intro j
  fin_cases j
  · change (1 - (r 1 : ℝ) + (r 1 : ℝ) * q 1) ^ 2 ≤
      (1 - (r 1 : ℝ) + (r 1 : ℝ) * q' 1) ^ 2
    apply pow_le_pow_left₀ _ h1
    exact add_nonneg (sub_nonneg.2 (unitInterval.le_one _))
      (mul_nonneg hs0 (hq 1))
  · change (1 - (r 0 : ℝ) + (r 0 : ℝ) * q 0) ^ 3 ≤
      (1 - (r 0 : ℝ) + (r 0 : ℝ) * q' 0) ^ 3
    apply pow_le_pow_left₀ _ h0
    exact add_nonneg (sub_nonneg.2 (unitInterval.le_one _))
      (mul_nonneg hp0 (hq 0))

/-- Every nonnegative failure fixed point dominates every finite-level failure
probability. -/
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

/-- Actual infinite-time class failure is a generating-map fixed point. -/
theorem clusterExtinction_fixed (r : Fin 2 → unitInterval) :
    ExtinctionFixed r (clusterExtinction r) := by
  have h0 := altCluster_fixed_zero r
  have h1 := altCluster_fixed_one r
  funext j
  fin_cases j
  · change (1 - (r 1 : ℝ) + (r 1 : ℝ) *
      (1 - pr r {ω | AltCluster ω (rep 1)})) ^ 2 =
      1 - pr r {ω | AltCluster ω (rep 0)}
    have he : 1 - (r 1 : ℝ) + (r 1 : ℝ) *
        (1 - pr r {ω | AltCluster ω (rep 1)}) =
        1 - (r 1 : ℝ) * pr r {ω | AltCluster ω (rep 1)} := by ring
    rw [he]
    linarith
  · change (1 - (r 0 : ℝ) + (r 0 : ℝ) *
      (1 - pr r {ω | AltCluster ω (rep 0)})) ^ 3 =
      1 - pr r {ω | AltCluster ω (rep 1)}
    have he : 1 - (r 0 : ℝ) + (r 0 : ℝ) *
        (1 - pr r {ω | AltCluster ω (rep 0)}) =
        1 - (r 0 : ℝ) * pr r {ω | AltCluster ω (rep 0)} := by ring
    rw [he]
    linarith

/-- **Least failure fixed point.** -/
theorem clusterExtinction_isLeast (r : Fin 2 → unitInterval) (q : Fin 2 → ℝ)
    (hq : ∀ j, 0 ≤ q j) (hfixed : ExtinctionFixed r q) (j : Fin 2) :
    clusterExtinction r j ≤ q j := by
  apply le_of_tendsto (levelExtinction_tendsto r j)
  exact Filter.Eventually.of_forall
    (fun n => levelExtinction_le_of_fixed r q hq hfixed n j)

/-- Complementation turns a survival fixed point into a failure fixed point. -/
lemma extinctionFixed_of_survivalFixed (r : Fin 2 → unitInterval) (e : Fin 2 → ℝ)
    (hfixed : SurvivalFixed r e) : ExtinctionFixed r (fun j => 1 - e j) := by
  have h0 := congrFun hfixed 0
  have h1 := congrFun hfixed 1
  simp only [survivalStep_zero] at h0
  simp only [survivalStep_one] at h1
  funext j
  fin_cases j
  · change (1 - (r 1 : ℝ) + (r 1 : ℝ) * (1 - e 1)) ^ 2 = 1 - e 0
    have he : 1 - (r 1 : ℝ) + (r 1 : ℝ) * (1 - e 1) =
        1 - (r 1 : ℝ) * e 1 := by ring
    rw [he]
    linarith
  · change (1 - (r 0 : ℝ) + (r 0 : ℝ) * (1 - e 0)) ^ 3 = 1 - e 1
    have he : 1 - (r 0 : ℝ) + (r 0 : ℝ) * (1 - e 0) =
        1 - (r 0 : ℝ) * e 0 := by ring
    rw [he]
    linarith

/-- **Greatest survival fixed point** among vectors bounded above by one. -/
theorem clusterSurvival_isGreatest (r : Fin 2 → unitInterval) (e : Fin 2 → ℝ)
    (he1 : ∀ j, e j ≤ 1) (hfixed : SurvivalFixed r e) (j : Fin 2) :
    e j ≤ clusterSurvival r j := by
  let q : Fin 2 → ℝ := fun k => 1 - e k
  have hq : ∀ k, 0 ≤ q k := fun k => sub_nonneg.2 (he1 k)
  have hqfix : ExtinctionFixed r q := extinctionFixed_of_survivalFixed r e hfixed
  have hle := clusterExtinction_isLeast r q hq hqfix j
  change 1 - clusterSurvival r j ≤ 1 - e j at hle
  linarith

/-- The actual survival vector is a fixed point. -/
theorem clusterSurvival_fixed (r : Fin 2 → unitInterval) :
    SurvivalFixed r (clusterSurvival r) := by
  funext j
  fin_cases j
  · change 1 - (1 - (r 1 : ℝ) * pr r {ω | AltCluster ω (rep 1)}) ^ 2 =
      pr r {ω | AltCluster ω (rep 0)}
    exact (altCluster_fixed_zero r).symm
  · change 1 - (1 - (r 0 : ℝ) * pr r {ω | AltCluster ω (rep 0)}) ^ 3 =
      pr r {ω | AltCluster ω (rep 1)}
    exact (altCluster_fixed_one r).symm

/-- The scalar generating-function composition obtained by eliminating the
class-one failure probability. -/
def scalarExtinction (p s t : ℝ) : ℝ :=
  (1 - s + s * (1 - p + p * t) ^ 3) ^ 2

lemma strictConvexOn_affine_pow {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p)
    {n : ℕ} (hn : 2 ≤ n) :
    StrictConvexOn ℝ (Set.Ici 0) (fun x => (a + p * x) ^ n) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy hxy u v hu hv huv
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hax : 0 ≤ a + p * x := by positivity
  have hay : 0 ≤ a + p * y := by positivity
  have hne : a + p * x ≠ a + p * y := by
    intro h
    apply hxy
    nlinarith
  have h := (strictConvexOn_pow hn).2 hax hay hne hu hv huv
  have hbase : a + p * (u • x + v • y) = u • (a + p * x) + v • (a + p * y) := by
    simp only [smul_eq_mul]
    linear_combination (-a) * huv
  change (a + p * (u • x + v • y)) ^ n < u • (a + p * x) ^ n + v • (a + p * y) ^ n
  rw [hbase]
  exact h

lemma strictMonoOn_affine_pow {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p)
    {n : ℕ} (hn : 0 < n) :
    StrictMonoOn (fun x => (a + p * x) ^ n) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hax : 0 ≤ a + p * x := by positivity
  apply pow_lt_pow_left₀ _ hax (by omega)
  nlinarith

/-- Strict convexity is preserved by a strictly increasing strictly convex
outer map on the nonnegative line. -/
lemma strictConvexOn_comp_nonneg {f g : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    (hfmono : StrictMonoOn f (Set.Ici 0))
    (hg : StrictConvexOn ℝ (Set.Ici 0) g)
    (hgmono : StrictMonoOn g (Set.Ici 0))
    (hg0 : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ g x) :
    StrictConvexOn ℝ (Set.Ici 0) (f ∘ g) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy hxy u v hu hv huv
  have hmem : u • x + v • y ∈ Set.Ici (0 : ℝ) :=
    (convex_Ici 0) hx hy hu.le hv.le huv
  have hgx : 0 ≤ g x := hg0 x hx
  have hgy : 0 ≤ g y := hg0 y hy
  have hgne : g x ≠ g y := by
    intro heq
    exact hxy (hgmono.injOn hx hy heq)
  have hinner := hg.2 hx hy hxy hu hv huv
  have hcomb : 0 ≤ u • g x + v • g y := by positivity
  have houter : f (g (u • x + v • y)) < f (u • g x + v • g y) :=
    hfmono (hg0 _ hmem) hcomb hinner
  have hstrict := hf.2 hgx hgy hgne hu hv huv
  exact houter.trans hstrict

lemma scalarExtinction_strictConvex {p s : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) :
    StrictConvexOn ℝ (Set.Ici 0) (scalarExtinction p s) := by
  have hg := strictConvexOn_affine_pow (a := 1 - p) (p := p)
    (by linarith) hp (n := 3) (by norm_num)
  have hf := strictConvexOn_affine_pow (a := 1 - s) (p := s)
    (by linarith) hs (n := 2) (by norm_num)
  have hgm := strictMonoOn_affine_pow (a := 1 - p) (p := p)
    (by linarith) hp (n := 3) (by norm_num)
  have hfm := strictMonoOn_affine_pow (a := 1 - s) (p := s)
    (by linarith) hs (n := 2) (by norm_num)
  have hg0 : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ (1 - p + p * x) ^ 3 := by
    intro x hx
    apply pow_nonneg
    have hx0 : 0 ≤ x := hx
    nlinarith [mul_nonneg hp.le hx0]
  change StrictConvexOn ℝ (Set.Ici 0)
    (fun x => (1 - s + s * (1 - p + p * x) ^ 3) ^ 2)
  simpa only [Function.comp_def] using
    strictConvexOn_comp_nonneg hf hfm hg hgm hg0

@[simp] lemma scalarExtinction_one (p s : ℝ) : scalarExtinction p s 1 = 1 := by
  simp only [scalarExtinction]
  ring_nf

/-- The scalar failure equation has at most one fixed point below one. -/
theorem scalarExtinction_fixed_unique {p s x y : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx1 : x < 1) (hy1 : y < 1)
    (hx : scalarExtinction p s x = x) (hy : scalarExtinction p s y = y) : x = y := by
  have key : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x < 1 → y < 1 →
      scalarExtinction p s x = x → scalarExtinction p s y = y → x < y → False := by
    intro x y hx0 hy0 hx1 hy1 hx hy hxy
    let u : ℝ := (1 - y) / (1 - x)
    let v : ℝ := (y - x) / (1 - x)
    have hden : 0 < 1 - x := sub_pos.2 hx1
    have hu : 0 < u := div_pos (sub_pos.2 hy1) hden
    have hv : 0 < v := div_pos (sub_pos.2 hxy) hden
    have huv : u + v = 1 := by
      dsimp [u, v]
      field_simp [ne_of_gt hden] ; ring
    have hmem1 : (1 : ℝ) ∈ Set.Ici 0 := by norm_num
    have hne : x ≠ 1 := ne_of_lt hx1
    have hchord := (scalarExtinction_strictConvex hp hp1 hs hs1).2
      hx0 hmem1 hne hu hv huv
    have hcomb : u • x + v • (1 : ℝ) = y := by
      dsimp [u, v]
      simp only [mul_one]
      field_simp [ne_of_gt hden] ; ring
    rw [hcomb, hy, hx, scalarExtinction_one] at hchord
    simp only [smul_eq_mul, mul_one] at hchord
    rw [show u * x + v = y by
      dsimp [u, v]
      field_simp [ne_of_gt hden] ; ring] at hchord
    exact lt_irrefl y hchord
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · exact (key hx0 hy0 hx1 hy1 hx hy hxy).elim
  · exact hxy
  · exact (key hy0 hx0 hy1 hx1 hy hx hyx).elim

/-- Eliminate the second coordinate of any failure fixed point. -/
lemma scalarExtinction_eq_of_extinctionFixed {r : Fin 2 → unitInterval}
    {q : Fin 2 → ℝ} (hf : ExtinctionFixed r q) :
    scalarExtinction (r 0 : ℝ) (r 1 : ℝ) (q 0) = q 0 := by
  have h0 := congrFun hf 0
  have h1 := congrFun hf 1
  change (1 - (r 1 : ℝ) + (r 1 : ℝ) * q 1) ^ 2 = q 0 at h0
  change (1 - (r 0 : ℝ) + (r 0 : ℝ) * q 0) ^ 3 = q 1 at h1
  unfold scalarExtinction
  rw [h1]
  exact h0

/-- The actual root survival equation. -/
theorem rootSurvival_fixed (r : Fin 2 → unitInterval) :
    pr r {ω | AltCluster ω V.root} =
      1 - (1 - (r 0 : ℝ) * clusterSurvival r 0) ^ 3 := by
  rw [pr_altCluster_root]
  exact altCluster_fixed_one r

lemma clusterSurvival_nonneg (r : Fin 2 → unitInterval) (j : Fin 2) :
    0 ≤ clusterSurvival r j := pr_nonneg r _

lemma clusterSurvival_le_one (r : Fin 2 → unitInterval) (j : Fin 2) :
    clusterSurvival r j ≤ 1 := pr_le_one r _

lemma clusterExtinction_nonneg (r : Fin 2 → unitInterval) (j : Fin 2) :
    0 ≤ clusterExtinction r j :=
  sub_nonneg.2 (clusterSurvival_le_one r j)

lemma clusterSurvival_pos_of_supercritical (r : Fin 2 → unitInterval)
    (hsuper : 1 < 6 * (r 0 : ℝ) * (r 1 : ℝ)) (j : Fin 2) :
    0 < clusterSurvival r j :=
  altCluster_pos_of_one_lt_six_mul r hsuper (rep j)

lemma clusterExtinction_lt_one_of_supercritical (r : Fin 2 → unitInterval)
    (hsuper : 1 < 6 * (r 0 : ℝ) * (r 1 : ℝ)) (j : Fin 2) :
    clusterExtinction r j < 1 :=
  sub_lt_self 1 (clusterSurvival_pos_of_supercritical r hsuper j)

/-- There is only one nontrivial failure fixed point in the open unit square,
and it is the actual alternating-cluster failure vector. -/
theorem clusterExtinction_unique_of_supercritical (r : Fin 2 → unitInterval)
    (hsuper : 1 < 6 * (r 0 : ℝ) * (r 1 : ℝ)) (q : Fin 2 → ℝ)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j < 1) (hf : ExtinctionFixed r q) :
    q = clusterExtinction r := by
  have hp : 0 < (r 0 : ℝ) := by
    by_contra hn
    have hpz : (r 0 : ℝ) = 0 := le_antisymm (le_of_not_gt hn) (unitInterval.nonneg _)
    rw [hpz] at hsuper
    norm_num at hsuper
  have hs : 0 < (r 1 : ℝ) := by
    by_contra hn
    have hsz : (r 1 : ℝ) = 0 := le_antisymm (le_of_not_gt hn) (unitInterval.nonneg _)
    rw [hsz] at hsuper
    norm_num at hsuper
  have hqs := scalarExtinction_eq_of_extinctionFixed hf
  have has := scalarExtinction_eq_of_extinctionFixed (clusterExtinction_fixed r)
  have heq0 : q 0 = clusterExtinction r 0 :=
    scalarExtinction_fixed_unique hp (unitInterval.le_one _)
      hs (unitInterval.le_one _) (hq0 0) (clusterExtinction_nonneg r 0)
      (hq1 0) (clusterExtinction_lt_one_of_supercritical r hsuper 0) hqs has
  funext j
  fin_cases j
  · change q 0 = clusterExtinction r 0
    exact heq0
  · have hqeq := congrFun hf 1
    have haeq := congrFun (clusterExtinction_fixed r) 1
    change (1 - (r 0 : ℝ) + (r 0 : ℝ) * q 0) ^ 3 = q 1 at hqeq
    change (1 - (r 0 : ℝ) + (r 0 : ℝ) * clusterExtinction r 0) ^ 3 =
      clusterExtinction r 1 at haeq
    rw [heq0] at hqeq
    exact hqeq.symm.trans haeq

/-- In the supercritical regime, every strictly positive survival fixed point
in the unit square is the actual survival vector. -/
theorem clusterSurvival_unique_of_supercritical (r : Fin 2 → unitInterval)
    (hsuper : 1 < 6 * (r 0 : ℝ) * (r 1 : ℝ)) (e : Fin 2 → ℝ)
    (_he0 : ∀ j, 0 ≤ e j) (he1 : ∀ j, e j ≤ 1) (hf : SurvivalFixed r e)
    (hepos0 : 0 < e 0) (hepos1 : 0 < e 1) : e = clusterSurvival r := by
  let q : Fin 2 → ℝ := fun j => 1 - e j
  have hq0 : ∀ j, 0 ≤ q j := fun j => sub_nonneg.2 (he1 j)
  have hq1 : ∀ j, q j < 1 := by
    intro j
    fin_cases j
    · exact sub_lt_self 1 hepos0
    · exact sub_lt_self 1 hepos1
  have hqf : ExtinctionFixed r q := extinctionFixed_of_survivalFixed r e hf
  have huq := clusterExtinction_unique_of_supercritical r hsuper q hq0 hq1 hqf
  funext j
  have h := congrFun huq j
  change 1 - e j = 1 - clusterSurvival r j at h
  linarith

lemma survivalFixed_zero (r : Fin 2 → unitInterval) :
    SurvivalFixed r (fun _ => 0) := by
  funext j
  fin_cases j
  · change 1 - (1 - (r 1 : ℝ) * 0) ^ 2 = 0
    norm_num
  · change 1 - (1 - (r 0 : ℝ) * 0) ^ 3 = 0
    norm_num

/-- **Complete fixed-point classification.**  Every survival fixed point in
the unit square is either zero or the actual infinite-cluster probability.
This statement includes the subcritical, critical and supercritical regimes. -/
theorem survivalFixed_eq_zero_or_clusterSurvival (r : Fin 2 → unitInterval)
    (e : Fin 2 → ℝ) (he0 : ∀ j, 0 ≤ e j) (he1 : ∀ j, e j ≤ 1)
    (hf : SurvivalFixed r e) : e = (fun _ => 0) ∨ e = clusterSurvival r := by
  by_cases hz : e = (fun _ => 0)
  · exact Or.inl hz
  right
  have hfix0 := congrFun hf 0
  have hfix1 := congrFun hf 1
  change 1 - (1 - (r 1 : ℝ) * e 1) ^ 2 = e 0 at hfix0
  change 1 - (1 - (r 0 : ℝ) * e 0) ^ 3 = e 1 at hfix1
  have he0ne : e 0 ≠ 0 := by
    intro hzero
    apply hz
    funext j
    fin_cases j
    · change e 0 = 0
      exact hzero
    · change e 1 = 0
      rw [hzero] at hfix1
      norm_num at hfix1
      exact hfix1.symm
  have he1ne : e 1 ≠ 0 := by
    intro hzero
    rw [hzero] at hfix0
    norm_num at hfix0
    exact he0ne hfix0.symm
  have hepos0 : 0 < e 0 := lt_of_le_of_ne (he0 0) (Ne.symm he0ne)
  have hepos1 : 0 < e 1 := lt_of_le_of_ne (he0 1) (Ne.symm he1ne)
  have hsuper : 1 < 6 * (r 0 : ℝ) * (r 1 : ℝ) := by
    by_contra hn
    have hcrit : 6 * (r 0 : ℝ) * (r 1 : ℝ) ≤ 1 := le_of_not_gt hn
    have hzero := alt_survival_eq_zero_of_six_mul_le_one
      (p := (r 0 : ℝ)) (s := (r 1 : ℝ)) (x := e 0) (y := e 1)
      (unitInterval.nonneg _) (unitInterval.le_one _)
      (unitInterval.nonneg _) (unitInterval.le_one _)
      (he0 0) (he1 0) (he0 1) (he1 1) hfix0.symm hfix1.symm hcrit
    exact he0ne hzero.1
  exact clusterSurvival_unique_of_supercritical r hsuper e he0 he1 hf hepos0 hepos1

/-- Exact set form of the survival fixed-point classification. -/
theorem survivalFixed_unitSquare_eq_pair (r : Fin 2 → unitInterval) :
    {e : Fin 2 → ℝ | (∀ j, 0 ≤ e j) ∧ (∀ j, e j ≤ 1) ∧ SurvivalFixed r e} =
      {fun _ => 0, clusterSurvival r} := by
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨he0, he1, hf⟩
    exact survivalFixed_eq_zero_or_clusterSurvival r e he0 he1 hf
  · intro he
    rcases he with he | he
    · subst e
      exact ⟨fun _ => by norm_num, fun _ => by norm_num, survivalFixed_zero r⟩
    · subst e
      exact ⟨clusterSurvival_nonneg r, clusterSurvival_le_one r, clusterSurvival_fixed r⟩

/-- In the supercritical regime the two fixed points in the classification are
genuinely distinct. -/
theorem clusterSurvival_ne_zero_of_supercritical (r : Fin 2 → unitInterval)
    (hsuper : 1 < 6 * (r 0 : ℝ) * (r 1 : ℝ)) :
    clusterSurvival r ≠ (fun _ => 0) := by
  intro hzero
  have hpos := clusterSurvival_pos_of_supercritical r hsuper 0
  have h := congrFun hzero 0
  change pr r {ω | AltCluster ω (rep 0)} = 0 at h
  change 0 < pr r {ω | AltCluster ω (rep 0)} at hpos
  rw [h] at hpos
  exact lt_irrefl 0 hpos

/-- At and below the two-period mean threshold, actual class survival is zero. -/
theorem clusterSurvival_eq_zero_of_subcritical (r : Fin 2 → unitInterval)
    (hcrit : 6 * (r 0 : ℝ) * (r 1 : ℝ) ≤ 1) : clusterSurvival r = (fun _ => 0) := by
  funext j
  exact altCluster_prob_eq_zero_of_six_mul_le_one r hcrit (rep j)

/-- Hence the unit-square fixed-point set collapses to the zero singleton
throughout the subcritical and critical regime. -/
theorem survivalFixed_unitSquare_eq_singleton_of_subcritical (r : Fin 2 → unitInterval)
    (hcrit : 6 * (r 0 : ℝ) * (r 1 : ℝ) ≤ 1) :
    {e : Fin 2 → ℝ | (∀ j, 0 ≤ e j) ∧ (∀ j, e j ≤ 1) ∧ SurvivalFixed r e} =
      {fun _ => 0} := by
  rw [survivalFixed_unitSquare_eq_pair, clusterSurvival_eq_zero_of_subcritical r hcrit]
  simp

end AlternatingIteration
end Ultra

#print axioms Ultra.AlternatingIteration.levelSurvival_succ
#print axioms Ultra.AlternatingIteration.levelExtinction_eq_iterate
#print axioms Ultra.AlternatingIteration.levelExtinction_monotone
#print axioms Ultra.AlternatingIteration.clusterExtinction_fixed
#print axioms Ultra.AlternatingIteration.clusterExtinction_isLeast
#print axioms Ultra.AlternatingIteration.clusterSurvival_isGreatest
#print axioms Ultra.AlternatingIteration.clusterSurvival_fixed
#print axioms Ultra.AlternatingIteration.rootSurvival_fixed

#print axioms Ultra.AlternatingIteration.scalarExtinction_strictConvex
#print axioms Ultra.AlternatingIteration.scalarExtinction_fixed_unique
#print axioms Ultra.AlternatingIteration.clusterExtinction_unique_of_supercritical
#print axioms Ultra.AlternatingIteration.clusterSurvival_unique_of_supercritical
#print axioms Ultra.AlternatingIteration.survivalFixed_eq_zero_or_clusterSurvival
#print axioms Ultra.AlternatingIteration.survivalFixed_unitSquare_eq_pair
#print axioms Ultra.AlternatingIteration.clusterSurvival_ne_zero_of_supercritical
#print axioms Ultra.AlternatingIteration.clusterSurvival_eq_zero_of_subcritical
#print axioms Ultra.AlternatingIteration.survivalFixed_unitSquare_eq_singleton_of_subcritical
