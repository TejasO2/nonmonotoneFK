import FK.PeierlsTail

/-!
# Forced-axis Peierls estimate with the axis mass retained

The shell union bound keeps the forced-axis event in each cylinder.  Independence
thus supplies the same axis-mass factor on both sides of the Peierls comparison.
After cancellation, positivity follows from convergence of the shell series alone.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology unitInterval
open scoped ENNReal NNReal unitInterval Classical Topology

namespace FK.PeierlsScaledAxis

open CurvatureVariance.Infra.Percolation
open FK.ExplicitPeierls
open FK.PeierlsTail

noncomputable section

/-- The joint forced-axis/all-closed-shell cylinder has the product probability
when the finite sets are disjoint, and is empty otherwise. -/
theorem prob_axisOpen_inter_allClosed (N : ℕ) (S : Finset (BBR.Site 2)) (p : I) :
    BBR.sitePerc 2 p (AxisOpen N ∩ {ω | ∀ x ∈ S, x ∉ ω}) ≤
      ENNReal.ofReal ((p : ℝ) ^ (N + 1) * (1 - (p : ℝ)) ^ S.card) := by
  classical
  by_cases hdis : Disjoint (axisPoints N) S
  · apply le_of_eq
    let Λ := axisPoints N ∪ S
    have haxis : axisPoints N ⊆ Λ := Finset.subset_union_left
    have hcyl : AxisOpen N ∩ {ω | ∀ x ∈ S, x ∉ ω} =
        {ω : Set (BBR.Site 2) | ∀ x ∈ Λ, (x ∈ ω ↔ x ∈ axisPoints N)} := by
      ext ω
      constructor
      · rintro ⟨hopen, hclosed⟩ x hx
        rw [Finset.mem_union] at hx
        constructor
        · intro hxω
          exact hx.resolve_right (fun hxS => hclosed x hxS hxω)
        · intro hxA
          exact hopen x hxA
      · intro hω
        constructor
        · intro x hxA
          exact (hω x (haxis hxA)).2 hxA
        · intro x hxS hxω
          have hxΛ : x ∈ Λ := Finset.mem_union.2 (Or.inr hxS)
          have hxA := (hω x hxΛ).1 hxω
          exact (Finset.disjoint_left.1 hdis hxA) hxS
    rw [hcyl, BBR.sitePerc_cyl Λ (axisPoints N) haxis p]
    congr 1
    have hSA : ∀ x ∈ S, x ∉ axisPoints N := by
      intro x hxS hxA
      exact (Finset.disjoint_left.1 hdis hxA) hxS
    calc
      BBR.wt Λ (p : ℝ) (axisPoints N) =
          (∏ _x ∈ axisPoints N, (p : ℝ)) *
            ∏ _x ∈ S, (1 - (p : ℝ)) := by
        rw [BBR.wt, Finset.prod_union hdis]
        congr 1
        · apply Finset.prod_congr rfl
          intro x hx
          simp [hx]
        · apply Finset.prod_congr rfl
          intro x hx
          simp [hSA x hx]
      _ = (p : ℝ) ^ (N + 1) * (1 - (p : ℝ)) ^ S.card := by
        simp [axisPoints_card]
  · have hempty : AxisOpen N ∩ {ω | ∀ x ∈ S, x ∉ ω} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro ω ⟨hopen, hclosed⟩
      rw [Finset.not_disjoint_iff] at hdis
      obtain ⟨x, hxA, hxS⟩ := hdis
      exact hclosed x hxS (hopen x hxA)
    rw [hempty, measure_empty]
    positivity


/-- The forced-axis finite-cluster error, with the common axis-mass factor kept
throughout the shell union bound. -/
theorem axis_finiteOriginCluster_prob_le_scaled (N : ℕ) (p : I) {r : ℝ}
    (hr : r = shellCoefficient 2 * (1 - (p : ℝ))) :
    BBR.sitePerc 2 p (AxisOpen N ∩ FiniteOriginCluster (d := 2)) ≤
      ENNReal.ofReal ((p : ℝ) ^ (N + 1)) *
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
    ⋃ k ∈ Finset.range n, ⋃ S ∈ G n k,
      AxisOpen N ∩ {ω | ∀ x ∈ S, x ∉ ω}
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
      Finset.mem_filter.2 ⟨hF _ _ S hconn hmem rfl, rfl⟩, haxis, hS⟩
  have hE : ∀ n, BBR.sitePerc 2 p (E n) ≤
      ENNReal.ofReal ((p : ℝ) ^ (N + 1)) *
        ENNReal.ofReal ((n : ℝ) * (((D ^ 2 : ℕ) : ℝ) * q) ^ n) := by
    intro n
    calc BBR.sitePerc 2 p (E n)
        ≤ ∑ k ∈ Finset.range n, BBR.sitePerc 2 p (⋃ S ∈ G n k,
            AxisOpen N ∩ {ω | ∀ x ∈ S, x ∉ ω}) := measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ∑ S ∈ G n k,
          BBR.sitePerc 2 p (AxisOpen N ∩ {ω | ∀ x ∈ S, x ∉ ω}) := by
        gcongr with k hk
        exact measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ∑ S ∈ G n k,
          ENNReal.ofReal ((p : ℝ) ^ (N + 1) * q ^ n) := by
        gcongr with k hk S hS
        have hS' : S.card = n := (Finset.mem_filter.1 hS).2
        simpa only [hS'] using prob_axisOpen_inter_allClosed N S p
      _ = ∑ k ∈ Finset.range n, ∑ S ∈ G n k,
          ENNReal.ofReal ((p : ℝ) ^ (N + 1)) * ENNReal.ofReal (q ^ n) := by
        apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro S hS
        rw [ENNReal.ofReal_mul (pow_nonneg p.2.1 _)]
      _ = ∑ k ∈ Finset.range n, ((G n k).card : ENNReal) *
          (ENNReal.ofReal ((p : ℝ) ^ (N + 1)) * ENNReal.ofReal (q ^ n)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range n, ((D ^ (2 * n) : ℕ) : ENNReal) *
          (ENNReal.ofReal ((p : ℝ) ^ (N + 1)) * ENNReal.ofReal (q ^ n)) := by
        gcongr with k hk
        exact (Finset.card_filter_le _ _).trans (hFc _ _)
      _ = ENNReal.ofReal ((p : ℝ) ^ (N + 1)) *
          ENNReal.ofReal ((n : ℝ) * (((D ^ 2 : ℕ) : ℝ) * q) ^ n) := by
        have hreal : (n : ℝ) * (((D ^ 2 : ℕ) : ℝ) * q) ^ n =
            ((D ^ (2 * n) : ℕ) : ℝ) * (n : ℝ) * q ^ n := by
          rw [mul_pow, Nat.cast_pow, ← pow_mul, ← Nat.cast_pow]
          ring
        rw [hreal, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq0,
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  calc
    _ ≤ BBR.sitePerc 2 p (⋃ j : ℕ, E (j + N + 1)) := measure_mono hsub
    _ ≤ ∑' j : ℕ, BBR.sitePerc 2 p (E (j + N + 1)) := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((p : ℝ) ^ (N + 1)) *
        ENNReal.ofReal (((j + N + 1 : ℕ) : ℝ) *
          (((D ^ 2 : ℕ) : ℝ) * q) ^ (j + N + 1)) :=
      ENNReal.tsum_le_tsum (fun j => hE (j + N + 1))
    _ = ENNReal.ofReal ((p : ℝ) ^ (N + 1)) *
        ∑' j : ℕ, ENNReal.ofReal (((j + N + 1 : ℕ) : ℝ) *
          (((D ^ 2 : ℕ) : ℝ) * q) ^ (j + N + 1)) := ENNReal.tsum_mul_left
    _ = _ := by
      simp only [shellCoefficient, D, q, Nat.cast_add, Nat.cast_one]


/-- Convergence of the shell series makes some shifted tail strictly less
than one; unlike the earlier comparison, no ratio `r < p` is needed. -/
lemma exists_realShellTail_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hrnorm : ‖r‖ < 1) :
    ∃ N : ℕ, realShellTail r N < 1 := by
  have hr1 : r < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hrnorm
  obtain ⟨N, hN⟩ := exists_realShellTail_lt (p := (1 : ℝ)) (r := r)
    zero_lt_one le_rfl hr0 hrnorm hr1
  exact ⟨N, by simpa using hN⟩

/-- **Positive site percolation from convergence of the shell series.**  The
forced-axis mass is retained on both sides and cancels in the real estimate. -/
theorem theta0_pos_of_scaled_shell_tail {p : I} {r : ℝ}
    (hr : r = shellCoefficient 2 * (1 - (p : ℝ)))
    (hp : 0 < (p : ℝ)) (hr0 : 0 ≤ r) (hrnorm : ‖r‖ < 1) :
    0 < BBR.theta0 2 p := by
  let _ : IsProbabilityMeasure (BBR.sitePerc 2 p) := by
    unfold BBR.sitePerc
    infer_instance
  obtain ⟨N, hN⟩ := exists_realShellTail_lt_one hr0 hrnorm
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
  have hbad : BBR.sitePerc 2 p bad ≤
      ENNReal.ofReal ((p : ℝ) ^ (N + 1)) * ENNReal.ofReal (realShellTail r N) := by
    calc
      BBR.sitePerc 2 p bad ≤ ENNReal.ofReal ((p : ℝ) ^ (N + 1)) *
          ∑' j : ℕ, ENNReal.ofReal
            (((j + N + 1 : ℕ) : ℝ) * r ^ (j + N + 1)) :=
        axis_finiteOriginCluster_prob_le_scaled N p hr
      _ = ENNReal.ofReal ((p : ℝ) ^ (N + 1)) * ENNReal.ofReal (realShellTail r N) := by
        rw [realShellTail, ENNReal.ofReal_tsum_of_nonneg hnonneg hsum]
  have htotal : ENNReal.ofReal ((p : ℝ) ^ (N + 1)) ≤
      BBR.sitePerc 2 p {ω | BBR.OriginInInfiniteCluster ω} +
        ENNReal.ofReal ((p : ℝ) ^ (N + 1)) * ENNReal.ofReal (realShellTail r N) :=
    hle.trans (add_le_add (le_refl _) hbad)
  have htail0 : 0 ≤ realShellTail r N :=
    tsum_nonneg hnonneg
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩) htotal
  rw [ENNReal.toReal_ofReal (pow_nonneg p.2.1 _),
    ENNReal.toReal_add (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg p.2.1 _),
    ENNReal.toReal_ofReal htail0] at hreal
  have hpPow : 0 < (p : ℝ) ^ (N + 1) := pow_pos hp _
  have hpositive : 0 < (p : ℝ) ^ (N + 1) * (1 - realShellTail r N) :=
    mul_pos hpPow (sub_pos.2 hN)
  dsimp only [BBR.theta0] at hreal ⊢
  nlinarith


/-- The repository's dimension-two shell count now gives the strictly wider
site window `168/169 < p`. -/
theorem theta0_pos_of_168_169_lt {p : I}
    (hwindow : (168 : ℝ) / 169 < (p : ℝ)) : 0 < BBR.theta0 2 p := by
  have hp : 0 < (p : ℝ) := (by norm_num : (0 : ℝ) < 168 / 169).trans hwindow
  let r : ℝ := 169 * (1 - (p : ℝ))
  have hr : r = shellCoefficient 2 * (1 - (p : ℝ)) := by
    rw [shellCoefficient_two]
  have hr0 : 0 ≤ r := by
    dsimp only [r]
    exact mul_nonneg (by norm_num) (sub_nonneg.2 p.2.2)
  have hw : (168 : ℝ) < 169 * (p : ℝ) := by
    have h := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 169)).1 hwindow
    nlinarith
  have hr1 : r < 1 := by
    dsimp only [r]
    nlinarith
  have hrnorm : ‖r‖ < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  exact theta0_pos_of_scaled_shell_tail hr hp hr0 hrnorm

/-- Ordinary bond root percolation is nonzero at `sqrtRate s` throughout the
new site window. -/
theorem bond_percolationProb_ne_zero_sqrtRate_168_169 {s : I}
    (hwindow : (168 : ℝ) / 169 < (s : ℝ)) :
    percolationProb FK.PlaneTopology.GridFrontier.gridGraph
      FK.SquareLatticeStar.origin (FK.OrdinaryExactOne.sqrtRate s) ≠ 0 := by
  have hθ := theta0_pos_of_168_169_lt hwindow
  have hle := ofReal_theta0_square_le_percolationProb
    (FK.OrdinaryExactOne.sqrtRate s)
  rw [FK.OrdinaryExactOne.squareRate_sqrtRate] at hle
  exact ((ENNReal.ofReal_pos.2 hθ).trans_le hle).ne'

/-- The critical probability is below every square-root rate strictly beyond
the new site endpoint. -/
theorem grid_criticalProb_le_sqrtRate_168_169 {s : I}
    (hwindow : (168 : ℝ) / 169 < (s : ℝ)) :
    criticalProb FK.PlaneTopology.GridFrontier.gridGraph
      FK.SquareLatticeStar.origin ≤ (FK.OrdinaryExactOne.sqrtRate s : ℝ) :=
  FK.OrdinaryExactOne.criticalProb_le_of_percolationProb_ne_zero _
    FK.SquareLatticeStar.grid_connected _
    (bond_percolationProb_ne_zero_sqrtRate_168_169 hwindow)

/-- Taking the open site window to its endpoint proves the closed upper bound
`p_c ≤ sqrt(168/169)`. -/
theorem grid_criticalProb_le_sqrt_168_169 :
    criticalProb FK.PlaneTopology.GridFrontier.gridGraph
      FK.SquareLatticeStar.origin ≤ Real.sqrt ((168 : ℝ) / 169) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let T : ℝ := Real.sqrt ((168 : ℝ) / 169)
  let b : ℝ := T + ε
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hb : T < b := by dsimp only [b]; linarith
  have hb0 : 0 < b := hT0.trans_lt hb
  by_cases hb1 : 1 ≤ b
  · exact FK.OrdinaryExactOne.grid_criticalProb_lt_one.le.trans hb1
  · have hb1' : b < 1 := lt_of_not_ge hb1
    have hb_sq : b ^ 2 < 1 := by nlinarith
    let s : I := ⟨b ^ 2, sq_nonneg b, hb_sq.le⟩
    have hsw : (168 : ℝ) / 169 < (s : ℝ) := by
      change (168 : ℝ) / 169 < b ^ 2
      have hTs : T ^ 2 = (168 : ℝ) / 169 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hc := grid_criticalProb_le_sqrtRate_168_169 hsw
    rw [FK.OrdinaryExactOne.coe_sqrtRate] at hc
    change criticalProb FK.PlaneTopology.GridFrontier.gridGraph
      FK.SquareLatticeStar.origin ≤ Real.sqrt (b ^ 2) at hc
    rw [Real.sqrt_sq hb0.le] at hc
    exact hc

/-- The new endpoint is strictly smaller than the preceding forced-axis
endpoint `sqrt(169/170)`. -/
theorem sqrt_168_169_lt_sqrt_169_170 :
    Real.sqrt ((168 : ℝ) / 169) < Real.sqrt ((169 : ℝ) / 170) :=
  Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The improved upper bound is also strict against the preceding endpoint. -/
theorem grid_criticalProb_lt_sqrt_169_170 :
    criticalProb FK.PlaneTopology.GridFrontier.gridGraph
      FK.SquareLatticeStar.origin < Real.sqrt ((169 : ℝ) / 170) :=
  grid_criticalProb_le_sqrt_168_169.trans_lt sqrt_168_169_lt_sqrt_169_170

/-- In the interior of the widened window the ordinary bond law has almost
surely exactly one infinite cluster. -/
theorem ae_globalExactlyOne_sqrtRate_168_169 {s : I}
    (hs1 : (s : ℝ) < 1) (hwindow : (168 : ℝ) / 169 < (s : ℝ)) :
    ∀ᵐ ω ∂(percolation FK.PlaneTopology.GridFrontier.gridGraph
      (FK.OrdinaryExactOne.sqrtRate s)),
      FK.OrdinaryExactOne.GlobalExactlyOne
        FK.PlaneTopology.GridFrontier.gridGraph ω := by
  have hs0 : 0 < (s : ℝ) := (by norm_num : (0 : ℝ) < 168 / 169).trans hwindow
  have hb0 : 0 < (FK.OrdinaryExactOne.sqrtRate s : ℝ) := by
    rw [FK.OrdinaryExactOne.coe_sqrtRate]
    exact Real.sqrt_pos.2 hs0
  have hb1 : (FK.OrdinaryExactOne.sqrtRate s : ℝ) < 1 := by
    rw [FK.OrdinaryExactOne.coe_sqrtRate]
    exact (Real.sqrt_lt s.2.1 (by norm_num)).2 (by nlinarith)
  exact FK.OrdinaryExactOne.ae_globalExactlyOne_of_percolationProb_ne_zero _ hb0 hb1
    (bond_percolationProb_ne_zero_sqrtRate_168_169 hwindow)

end

end FK.PeierlsScaledAxis

#print axioms FK.PeierlsScaledAxis.prob_axisOpen_inter_allClosed
#print axioms FK.PeierlsScaledAxis.axis_finiteOriginCluster_prob_le_scaled
#print axioms FK.PeierlsScaledAxis.exists_realShellTail_lt_one
#print axioms FK.PeierlsScaledAxis.theta0_pos_of_scaled_shell_tail
#print axioms FK.PeierlsScaledAxis.theta0_pos_of_168_169_lt
#print axioms FK.PeierlsScaledAxis.bond_percolationProb_ne_zero_sqrtRate_168_169
#print axioms FK.PeierlsScaledAxis.grid_criticalProb_le_sqrtRate_168_169
#print axioms FK.PeierlsScaledAxis.grid_criticalProb_le_sqrt_168_169
#print axioms FK.PeierlsScaledAxis.sqrt_168_169_lt_sqrt_169_170
#print axioms FK.PeierlsScaledAxis.grid_criticalProb_lt_sqrt_169_170
#print axioms FK.PeierlsScaledAxis.ae_globalExactlyOne_sqrtRate_168_169
