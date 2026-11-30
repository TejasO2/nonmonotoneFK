import FK.ExplicitPeierls

/-!
# Peierls tail estimate with a forced finite axis

The usual shell union bound is applied only to shells larger than a forced
finite axis.  This makes the error a geometric-series tail and proves positive
site percolation whenever the shell-series ratio is merely less than one.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology unitInterval
open scoped ENNReal NNReal unitInterval Classical Topology

namespace FK.PeierlsTail

open CurvatureVariance.Infra.Percolation
open FK.ExplicitPeierls

noncomputable section

/-- The sites `0, e₁, …, N e₁` on the positive first coordinate axis. -/
def axisPoints (N : ℕ) : Finset (BBR.Site 2) :=
  (Finset.range (N + 1)).image fun k : ℕ => (k : ℤ) • (BBR.e1 : BBR.Site 2)

lemma axisPoint_injective :
    Function.Injective (fun k : ℕ => (k : ℤ) • (BBR.e1 : BBR.Site 2)) := by
  intro k l hkl
  have h := congrArg BBR.norm1 hkl
  rw [BBR.norm1_smul_e1 (by norm_num), BBR.norm1_smul_e1 (by norm_num)] at h
  simpa using h

@[simp] lemma axisPoints_card (N : ℕ) : (axisPoints N).card = N + 1 := by
  rw [axisPoints, Finset.card_image_of_injective _ axisPoint_injective,
    Finset.card_range]

lemma mem_axisPoints {N : ℕ} {x : BBR.Site 2} :
    x ∈ axisPoints N ↔ ∃ k : ℕ, k ≤ N ∧ x = (k : ℤ) • BBR.e1 := by
  simp only [axisPoints, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩

/-- The cylinder event that every site of `axisPoints N` is open. -/
def AxisOpen (N : ℕ) : Set (Set (BBR.Site 2)) :=
  {ω | ∀ x ∈ axisPoints N, x ∈ ω}

lemma prob_axisOpen (N : ℕ) (p : I) :
    BBR.sitePerc 2 p (AxisOpen N) = ENNReal.ofReal ((p : ℝ) ^ (N + 1)) := by
  have h := BBR.sitePerc_cyl (axisPoints N) (axisPoints N) (Subset.refl _) p
  have hset : AxisOpen N = {ω : Set (BBR.Site 2) |
      ∀ x ∈ axisPoints N, (x ∈ ω ↔ x ∈ axisPoints N)} := by
    ext ω
    constructor
    · intro hω x hx
      exact iff_of_true (hω x hx) hx
    · intro hω x hx
      exact (hω x hx).2 hx
  rw [hset, h]
  · congr 1
    calc
      BBR.wt (axisPoints N) (p : ℝ) (axisPoints N) =
          ∏ _x ∈ axisPoints N, (p : ℝ) := by
        apply Finset.prod_congr rfl
        intro x hx
        simp [hx]
      _ = (p : ℝ) ^ (N + 1) := by simp


/-- Once the axis through `N` is open, a finite origin cluster forces a closed
shell of size greater than `N`.  The union bound is consequently the shifted
geometric-series tail, with no approximation at a random contour. -/
theorem axis_finiteOriginCluster_prob_le (N : ℕ) (p : I) {r : ℝ}
    (hr : r = shellCoefficient 2 * (1 - (p : ℝ))) :
    BBR.sitePerc 2 p (AxisOpen N ∩ FiniteOriginCluster (d := 2)) ≤
      ∑' j : ℕ, ENNReal.ofReal
        (((j + N + 1 : ℕ) : ℝ) * r ^ (j + N + 1)) := by
  rw [hr]
  have hc := fun (x : BBR.Site 2) (n : ℕ) => BBR.conn2_count x n
  choose F hF hFc using hc
  set D : ℕ := 2 * 2 * (2 + 1) + 1
  set q : ℝ := 1 - (p : ℝ) with hq
  have hq0 : 0 ≤ q := by
    have hp := p.2.2
    simp only [hq]
    linarith
  let G : ℕ → ℕ → Finset (Finset (BBR.Site 2)) := fun n k =>
    (F (((k : ℤ) + 1) • (BBR.e1 : BBR.Site 2)) n).filter (fun S => S.card = n)
  let E : ℕ → Set (Set (BBR.Site 2)) := fun n =>
    ⋃ k ∈ Finset.range n, ⋃ S ∈ G n k, {ω | ∀ x ∈ S, x ∉ ω}
  have hsub : AxisOpen N ∩ FiniteOriginCluster (d := 2) ⊆
      ⋃ j : ℕ, E (j + N + 1) := by
    rintro ω ⟨haxis, h0, hfin⟩
    obtain ⟨S, hS, hconn, k, hk, hmem⟩ :=
      BBR.finite_cluster_shell (d := 2) (by norm_num) ω h0 hfin
    have hmem' : (((k + 1 : ℕ) : ℤ) • (BBR.e1 : BBR.Site 2)) ∈ S := by
      simpa only [Nat.cast_add, Nat.cast_one] using hmem
    have hNk : N < k + 1 := by
      by_contra! hle
      have hopen : (((k + 1 : ℕ) : ℤ) • (BBR.e1 : BBR.Site 2)) ∈ ω :=
        haxis _ (mem_axisPoints.2 ⟨k + 1, hle, rfl⟩)
      exact hS _ hmem' hopen
    have hNS : N < S.card := by omega
    simp only [E, Set.mem_iUnion]
    refine ⟨S.card - (N + 1), ?_⟩
    have heq : S.card - (N + 1) + N + 1 = S.card := by omega
    rw [heq]
    exact ⟨k, Finset.mem_range.2 hk, S,
      Finset.mem_filter.2 ⟨hF _ _ S hconn hmem rfl, rfl⟩, hS⟩
  have hE : ∀ n, BBR.sitePerc 2 p (E n) ≤
      ENNReal.ofReal ((n : ℝ) * (((D ^ 2 : ℕ) : ℝ) * q) ^ n) := by
    intro n
    calc BBR.sitePerc 2 p (E n)
        ≤ ∑ k ∈ Finset.range n, BBR.sitePerc 2 p (⋃ S ∈ G n k,
            {ω | ∀ x ∈ S, x ∉ ω}) := measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ∑ S ∈ G n k,
          BBR.sitePerc 2 p {ω | ∀ x ∈ S, x ∉ ω} := by
        gcongr with k hk
        exact measure_biUnion_finset_le _ _
      _ = ∑ k ∈ Finset.range n, ∑ S ∈ G n k, ENNReal.ofReal (q ^ n) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun S hS => ?_
        rw [prob_allClosed]
        simp only [G, Finset.mem_filter] at hS
        rw [hS.2]
      _ = ∑ k ∈ Finset.range n, ((G n k).card : ENNReal) *
          ENNReal.ofReal (q ^ n) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range n, ((D ^ (2 * n) : ℕ) : ENNReal) *
          ENNReal.ofReal (q ^ n) := by
        gcongr with k hk
        exact (Finset.card_filter_le _ _).trans (hFc _ _)
      _ = ENNReal.ofReal ((n : ℝ) * (((D ^ 2 : ℕ) : ℝ) * q) ^ n) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_pow,
          ENNReal.ofReal_mul (by positivity), ← Nat.cast_pow,
          ENNReal.ofReal_natCast, ← pow_mul]
  calc
    _ ≤ BBR.sitePerc 2 p (⋃ j : ℕ, E (j + N + 1)) := measure_mono hsub
    _ ≤ ∑' j : ℕ, BBR.sitePerc 2 p (E (j + N + 1)) := measure_iUnion_le _
    _ ≤ _ := by
      simpa only [shellCoefficient, D, q, Nat.cast_add, Nat.cast_one] using
        ENNReal.tsum_le_tsum (fun j => hE (j + N + 1))


/-- The real form of the shifted shell-series error. -/
noncomputable def realShellTail (r : ℝ) (N : ℕ) : ℝ :=
  ∑' j : ℕ, (((j + N + 1 : ℕ) : ℝ) * r ^ (j + N + 1))

/-- Exact closed form of the shifted `n*r^n` series. -/
lemma realShellTail_eq {r : ℝ} (hr : ‖r‖ < 1) (N : ℕ) :
    realShellTail r N =
      r ^ (N + 1) * (((N + 1 : ℕ) : ℝ) / (1 - r) + r / (1 - r) ^ 2) := by
  have h₁ := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h₂ := hasSum_geometric_of_norm_lt_one hr
  have h := (h₁.add (h₂.mul_left (((N + 1 : ℕ) : ℝ)))).mul_left (r ^ (N + 1))
  calc
    realShellTail r N = ∑' j : ℕ, r ^ (N + 1) *
        ((j : ℝ) * r ^ j + (((N + 1 : ℕ) : ℝ)) * r ^ j) := by
      apply tsum_congr
      intro j
      simp only [Nat.cast_add, Nat.cast_one, pow_add]
      ring
    _ = r ^ (N + 1) * (r / (1 - r) ^ 2 +
        (((N + 1 : ℕ) : ℝ)) * (1 - r)⁻¹) := h.tsum_eq
    _ = _ := by ring

/-- If `r < p`, the shell tail can be made smaller than the mass of the
forced axis of the same length. -/
lemma exists_realShellTail_lt {p r : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hr0 : 0 ≤ r) (hr : ‖r‖ < 1) (hrp : r < p) :
    ∃ N : ℕ, realShellTail r N < p ^ (N + 1) := by
  have hrlt : r < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr
  let a : ℝ := r / p
  have ha0 : 0 ≤ a := div_nonneg hr0 hp.le
  have ha1 : a < 1 := (div_lt_one hp).2 hrp
  have hpow : Tendsto (fun N : ℕ => a ^ (N + 1)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).comp
      (tendsto_add_atTop_nat 1)
    exact h
  have hself : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * a ^ (N + 1))
      atTop (𝓝 0) := by
    have h := (tendsto_self_mul_const_pow_of_lt_one ha0 ha1).comp
      (tendsto_add_atTop_nat 1)
    exact h
  have hlim : Tendsto (fun N : ℕ =>
      a ^ (N + 1) * (r / (1 - r) ^ 2) +
        (((N + 1 : ℕ) : ℝ) * a ^ (N + 1)) / (1 - r)) atTop (𝓝 0) := by
    simpa using (hpow.mul_const (r / (1 - r) ^ 2)).add
      (hself.div_const (1 - r))
  have hid : ∀ N : ℕ, realShellTail r N / p ^ (N + 1) =
      a ^ (N + 1) * (r / (1 - r) ^ 2) +
        (((N + 1 : ℕ) : ℝ) * a ^ (N + 1)) / (1 - r) := by
    intro N
    rw [realShellTail_eq hr]
    dsimp only [a]
    simp only [div_pow]
    have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp
    have hrne : 1 - r ≠ 0 := by linarith
    field_simp
    ring
  have htend : Tendsto (fun N : ℕ => realShellTail r N / p ^ (N + 1))
      atTop (𝓝 0) := by
    apply Tendsto.congr' (Eventually.of_forall fun N => (hid N).symm) hlim
  obtain ⟨N, hN⟩ := (htend.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).exists
  exact ⟨N, (div_lt_one (pow_pos hp (N + 1))).1 hN⟩

/-- **Positive site percolation from a shell-tail comparison.**  The original
Peierls proof subtracts the full shell series.  Here a positive-mass forced
axis leaves only its tail, and positivity follows whenever `r < p`. -/
theorem theta0_pos_of_shell_tail {p : I} {r : ℝ}
    (hr : r = shellCoefficient 2 * (1 - (p : ℝ)))
    (hp : 0 < (p : ℝ)) (hr0 : 0 ≤ r) (hrnorm : ‖r‖ < 1) (hrp : r < (p : ℝ)) :
    0 < BBR.theta0 2 p := by
  let _ : IsProbabilityMeasure (BBR.sitePerc 2 p) := by
    unfold BBR.sitePerc
    infer_instance
  obtain ⟨N, hN⟩ := exists_realShellTail_lt hp p.2.2 hr0 hrnorm hrp
  let bad : Set (Set (BBR.Site 2)) := AxisOpen N ∩ FiniteOriginCluster (d := 2)
  have hsplit : AxisOpen N ⊆ {ω | BBR.OriginInInfiniteCluster ω} ∪ bad := by
    intro ω haxis
    have h0 : (0 : BBR.Site 2) ∈ ω := by
      apply haxis
      exact mem_axisPoints.2 ⟨0, Nat.zero_le _, by simp⟩
    by_cases hinf : BBR.OriginInInfiniteCluster ω
    · exact Or.inl hinf
    · exact Or.inr ⟨haxis, h0, Set.not_infinite.1 hinf⟩
  have hle : ENNReal.ofReal ((p : ℝ) ^ (N + 1)) ≤
      BBR.sitePerc 2 p {ω | BBR.OriginInInfiniteCluster ω} +
        BBR.sitePerc 2 p bad := by
    rw [← prob_axisOpen]
    exact (measure_mono hsplit).trans (measure_union_le _ _)
  have hnonneg : ∀ j : ℕ, 0 ≤ (((j + N + 1 : ℕ) : ℝ) * r ^ (j + N + 1)) :=
    fun j => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)
  have hsum : Summable (fun j : ℕ =>
      (((j + N + 1 : ℕ) : ℝ) * r ^ (j + N + 1))) := by
    have h := (hasSum_coe_mul_geometric_of_norm_lt_one hrnorm).summable
    have hshift := (summable_nat_add_iff (N + 1)).2 h
    simpa only [Nat.add_assoc] using hshift
  have hbad : BBR.sitePerc 2 p bad ≤ ENNReal.ofReal (realShellTail r N) := by
    calc
      BBR.sitePerc 2 p bad ≤ ∑' j : ℕ, ENNReal.ofReal
          (((j + N + 1 : ℕ) : ℝ) * r ^ (j + N + 1)) :=
        axis_finiteOriginCluster_prob_le N p hr
      _ = ENNReal.ofReal (realShellTail r N) := by
        rw [realShellTail, ENNReal.ofReal_tsum_of_nonneg hnonneg hsum]
  have hμ : BBR.sitePerc 2 p {ω | BBR.OriginInInfiniteCluster ω} ≠ 0 := by
    intro hzero
    rw [hzero, zero_add] at hle
    have hle' := hle.trans hbad
    have hlt : ENNReal.ofReal (realShellTail r N) <
        ENNReal.ofReal ((p : ℝ) ^ (N + 1)) :=
      (ENNReal.ofReal_lt_ofReal_iff (pow_pos hp (N + 1))).2 hN
    exact (not_le_of_gt hlt) hle'
  exact ENNReal.toReal_pos hμ (measure_ne_top _ _)


/-- The repository's dimension-two shell count specializes the general theorem
to the explicit site window `169/170 < p`. -/
theorem theta0_pos_of_169_170_lt {p : I} (hp : 0 < (p : ℝ))
    (hwindow : (169 : ℝ) / 170 < (p : ℝ)) : 0 < BBR.theta0 2 p := by
  let r : ℝ := 169 * (1 - (p : ℝ))
  have hr : r = shellCoefficient 2 * (1 - (p : ℝ)) := by
    rw [shellCoefficient_two]
  have hr0 : 0 ≤ r := by
    dsimp only [r]
    exact mul_nonneg (by norm_num) (sub_nonneg.2 p.2.2)
  have hw : (169 : ℝ) < 170 * (p : ℝ) := by
    have h := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 170)).1 hwindow
    nlinarith
  have hrp : r < (p : ℝ) := by
    dsimp only [r]
    nlinarith
  have hrnorm : ‖r‖ < 1 := by
    have hrlt : r < 1 := hrp.trans_le p.2.2
    simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hrlt
  exact theta0_pos_of_shell_tail hr hp hr0 hrnorm hrp

/-- Ordinary square-lattice bond percolation has nonzero root probability at
`sqrtRate s` throughout the same explicit site window. -/
theorem bond_percolationProb_ne_zero_sqrtRate {s : I}
    (hs : 0 < (s : ℝ)) (hwindow : (169 : ℝ) / 170 < (s : ℝ)) :
    percolationProb FK.PlaneTopology.GridFrontier.gridGraph
      FK.SquareLatticeStar.origin (FK.OrdinaryExactOne.sqrtRate s) ≠ 0 := by
  have hθ := theta0_pos_of_169_170_lt hs hwindow
  have hle := ofReal_theta0_square_le_percolationProb
    (FK.OrdinaryExactOne.sqrtRate s)
  rw [FK.OrdinaryExactOne.squareRate_sqrtRate] at hle
  exact ((ENNReal.ofReal_pos.2 hθ).trans_le hle).ne'

/-- The actual ordinary square-lattice critical probability is bounded above
by `sqrtRate s` for every site rate strictly beyond `169/170`. -/
theorem grid_criticalProb_le_sqrtRate {s : I}
    (hs : 0 < (s : ℝ)) (hwindow : (169 : ℝ) / 170 < (s : ℝ)) :
    criticalProb FK.PlaneTopology.GridFrontier.gridGraph
      FK.SquareLatticeStar.origin ≤ (FK.OrdinaryExactOne.sqrtRate s : ℝ) :=
  FK.OrdinaryExactOne.criticalProb_le_of_percolationProb_ne_zero _
    FK.SquareLatticeStar.grid_connected _
    (bond_percolationProb_ne_zero_sqrtRate hs hwindow)

/-- Taking the proved open site window down to its endpoint gives the closed
upper-threshold estimate `p_c ≤ sqrt(169/170)`. -/
theorem grid_criticalProb_le_sqrt_169_170 :
    criticalProb FK.PlaneTopology.GridFrontier.gridGraph
      FK.SquareLatticeStar.origin ≤ Real.sqrt ((169 : ℝ) / 170) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let T : ℝ := Real.sqrt ((169 : ℝ) / 170)
  let b : ℝ := T + ε
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hb : T < b := by dsimp only [b]; linarith
  have hb0 : 0 < b := hT0.trans_lt hb
  by_cases hb1 : 1 ≤ b
  · exact FK.OrdinaryExactOne.grid_criticalProb_lt_one.le.trans hb1
  · have hb1' : b < 1 := lt_of_not_ge hb1
    have hb_sq : b ^ 2 < 1 := by nlinarith
    let s : I := ⟨b ^ 2, sq_nonneg b, hb_sq.le⟩
    have hs0 : 0 < (s : ℝ) := pow_pos hb0 2
    have hsw : (169 : ℝ) / 170 < (s : ℝ) := by
      change (169 : ℝ) / 170 < b ^ 2
      have hTs : T ^ 2 = (169 : ℝ) / 170 := by
        exact Real.sq_sqrt (by norm_num)
      nlinarith
    have hc := grid_criticalProb_le_sqrtRate hs0 hsw
    rw [FK.OrdinaryExactOne.coe_sqrtRate] at hc
    change criticalProb FK.PlaneTopology.GridFrontier.gridGraph
      FK.SquareLatticeStar.origin ≤ Real.sqrt (b ^ 2) at hc
    rw [Real.sqrt_sq hb0.le] at hc
    exact hc

/-- This is strictly stronger than the previous public explicit bond-rate
upper bound `sqrt(2703/2704)`. -/
theorem grid_criticalProb_lt_coe_explicitBondRate :
    criticalProb FK.PlaneTopology.GridFrontier.gridGraph
      FK.SquareLatticeStar.origin < (explicitBondRate : ℝ) := by
  rw [coe_explicitBondRate]
  exact grid_criticalProb_le_sqrt_169_170.trans_lt
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))

/-- In the interior of the new window the ordinary bond law has almost surely
exactly one infinite cluster. -/
theorem ae_globalExactlyOne_sqrtRate {s : I}
    (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1)
    (hwindow : (169 : ℝ) / 170 < (s : ℝ)) :
    ∀ᵐ ω ∂(percolation FK.PlaneTopology.GridFrontier.gridGraph
      (FK.OrdinaryExactOne.sqrtRate s)),
      FK.OrdinaryExactOne.GlobalExactlyOne
        FK.PlaneTopology.GridFrontier.gridGraph ω := by
  have hb0 : 0 < (FK.OrdinaryExactOne.sqrtRate s : ℝ) := by
    rw [FK.OrdinaryExactOne.coe_sqrtRate]
    exact Real.sqrt_pos.2 hs0
  have hb1 : (FK.OrdinaryExactOne.sqrtRate s : ℝ) < 1 := by
    rw [FK.OrdinaryExactOne.coe_sqrtRate]
    exact (Real.sqrt_lt s.2.1 (by norm_num)).2 (by nlinarith)
  exact FK.OrdinaryExactOne.ae_globalExactlyOne_of_percolationProb_ne_zero _ hb0 hb1
    (bond_percolationProb_ne_zero_sqrtRate hs0 hwindow)

end

end FK.PeierlsTail

#print axioms FK.PeierlsTail.axis_finiteOriginCluster_prob_le
#print axioms FK.PeierlsTail.realShellTail_eq
#print axioms FK.PeierlsTail.exists_realShellTail_lt
#print axioms FK.PeierlsTail.theta0_pos_of_shell_tail
#print axioms FK.PeierlsTail.theta0_pos_of_169_170_lt
#print axioms FK.PeierlsTail.bond_percolationProb_ne_zero_sqrtRate
#print axioms FK.PeierlsTail.grid_criticalProb_le_sqrtRate
#print axioms FK.PeierlsTail.grid_criticalProb_le_sqrt_169_170
#print axioms FK.PeierlsTail.grid_criticalProb_lt_coe_explicitBondRate
#print axioms FK.PeierlsTail.ae_globalExactlyOne_sqrtRate
