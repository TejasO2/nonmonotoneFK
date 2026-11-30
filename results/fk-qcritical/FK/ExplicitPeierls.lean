import FK.CoarseBondSite

/-!
# An explicit quantitative Peierls threshold for ordinary bond percolation

The public `BBRAG.Peierls` module gives an existential interior site rate and
`FK.CoarseBondSite` transports it to an existential interior bond rate.  This
module exposes the numerical content of the same finite-shell estimate: a real
lower bound for the site-percolation probability, a concrete rational site
rate at which it is positive, and an ENNReal lower bound for the actual
square-lattice ordinary-bond `percolationProb` at the corresponding square
root rate.  No criticality, RSW, or squarewide-crossing assertion is used.
-/

open Set MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal unitInterval

namespace FK.ExplicitPeierls

open CurvatureVariance.Infra.Percolation

noncomputable section

variable {d : ℕ}

/-- The event that the origin is open but has a finite open site cluster. -/
def FiniteOriginCluster : Set (Set (BBR.Site d)) :=
  {ω | (0 : BBR.Site d) ∈ ω ∧ {x | BBR.ContainsPath ω 0 x}.Finite}

/-- The shell-counting coefficient in the Peierls estimate. -/
def shellCoefficient (d : ℕ) : ℝ :=
  (((2 * d * (d + 1) + 1) ^ 2 : ℕ) : ℝ)

lemma prob_allClosed (S : Finset (BBR.Site d)) (p : I) :
    BBR.sitePerc d p {ω | ∀ x ∈ S, x ∉ ω} =
      ENNReal.ofReal ((1 - (p : ℝ)) ^ S.card) := by
  have h := BBR.sitePerc_cyl S ∅ (Finset.empty_subset S) p
  have hset : {ω : Set (BBR.Site d) | ∀ x ∈ S, x ∉ ω} =
      {ω | ∀ x ∈ S, (x ∈ ω ↔ x ∈ (∅ : Finset (BBR.Site d)))} := by
    ext ω
    simp
  rw [hset]
  rw [h]
  congr 1
  simp [BBR.wt]

lemma prob_originOpen (p : I) :
    BBR.sitePerc d p {ω | (0 : BBR.Site d) ∈ ω} = ENNReal.ofReal (p : ℝ) := by
  have h := BBR.sitePerc_cyl {(0 : BBR.Site d)} {0} (Finset.Subset.refl _) p
  have hset : {ω : Set (BBR.Site d) |
      ∀ x ∈ ({0} : Finset (BBR.Site d)),
        (x ∈ ω ↔ x ∈ ({0} : Finset (BBR.Site d)))} =
      {ω | (0 : BBR.Site d) ∈ ω} := by
    ext ω
    simp
  rw [← hset, h]
  congr 1
  simp [BBR.wt]

/-- The finite-shell union bound, stated as a public real-series estimate. -/
theorem finiteOriginCluster_prob_le (hd : 2 ≤ d) (p : I) :
    BBR.sitePerc d p (FiniteOriginCluster (d := d)) ≤
      ∑' n : ℕ, ENNReal.ofReal
        ((n : ℝ) * (shellCoefficient d * (1 - (p : ℝ))) ^ n) := by
  have hc := fun (x : BBR.Site d) (n : ℕ) => BBR.conn2_count x n
  choose F hF hFc using hc
  set D : ℕ := 2 * d * (d + 1) + 1
  set q : ℝ := 1 - (p : ℝ) with hq
  have hq0 : 0 ≤ q := by
    have hp := p.2.2
    simp only [hq]
    linarith
  let G : ℕ → ℕ → Finset (Finset (BBR.Site d)) := fun n k =>
    (F (((k : ℤ) + 1) • (BBR.e1 : BBR.Site d)) n).filter (fun S => S.card = n)
  let E : ℕ → Set (Set (BBR.Site d)) := fun n =>
    ⋃ k ∈ Finset.range n, ⋃ S ∈ G n k, {ω | ∀ x ∈ S, x ∉ ω}
  have hsub : FiniteOriginCluster (d := d) ⊆ ⋃ n, E n := by
    rintro ω ⟨h0, hfin⟩
    obtain ⟨S, hS, hconn, k, hk, hmem⟩ := BBR.finite_cluster_shell hd ω h0 hfin
    simp only [E, Set.mem_iUnion]
    exact ⟨S.card, k, Finset.mem_range.2 hk, S,
      Finset.mem_filter.2 ⟨hF _ _ S hconn hmem rfl, rfl⟩, hS⟩
  have hE : ∀ n, BBR.sitePerc d p (E n) ≤
      ENNReal.ofReal ((n : ℝ) * (((D ^ 2 : ℕ) : ℝ) * q) ^ n) := by
    intro n
    calc BBR.sitePerc d p (E n)
        ≤ ∑ k ∈ Finset.range n, BBR.sitePerc d p (⋃ S ∈ G n k,
            {ω | ∀ x ∈ S, x ∉ ω}) := measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ∑ S ∈ G n k,
          BBR.sitePerc d p {ω | ∀ x ∈ S, x ∉ ω} := by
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
    _ ≤ BBR.sitePerc d p (⋃ n, E n) := measure_mono hsub
    _ ≤ ∑' n, BBR.sitePerc d p (E n) := measure_iUnion_le _
    _ ≤ _ := by
      simpa only [shellCoefficient, D, q] using ENNReal.tsum_le_tsum hE

/-- **Quantitative Peierls lower bound.**  If `r` is the shell series ratio,
its sum can be subtracted from the probability that the origin is open. -/
theorem sub_shellSum_le_theta0 (hd : 2 ≤ d) (p : I) {r : ℝ}
    (hr : r = shellCoefficient d * (1 - (p : ℝ)))
    (hr0 : 0 ≤ r) (hr1 : ‖r‖ < 1) :
    (p : ℝ) - r / (1 - r) ^ 2 ≤ BBR.theta0 d p := by
  let _ : IsProbabilityMeasure (BBR.sitePerc d p) := by
    unfold BBR.sitePerc
    infer_instance
  have hsplit : {ω : Set (BBR.Site d) | (0 : BBR.Site d) ∈ ω} ⊆
      {ω | BBR.OriginInInfiniteCluster ω} ∪ FiniteOriginCluster := by
    intro ω h0
    by_cases hinf : BBR.OriginInInfiniteCluster ω
    · exact Or.inl hinf
    · exact Or.inr ⟨h0, Set.not_infinite.1 hinf⟩
  have hle : ENNReal.ofReal (p : ℝ) ≤
      BBR.sitePerc d p {ω | BBR.OriginInInfiniteCluster ω} +
        BBR.sitePerc d p FiniteOriginCluster := by
    rw [← prob_originOpen]
    exact (measure_mono hsplit).trans (measure_union_le _ _)
  have hsum : ∑' n : ℕ, ENNReal.ofReal ((n : ℝ) * r ^ n) =
      ENNReal.ofReal (r / (1 - r) ^ 2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0 n))
      (hasSum_coe_mul_geometric_of_norm_lt_one hr1).summable,
      tsum_coe_mul_geometric_of_norm_lt_one hr1]
  have hfinite : BBR.sitePerc d p FiniteOriginCluster ≤
      ENNReal.ofReal (r / (1 - r) ^ 2) := by
    have h := finiteOriginCluster_prob_le hd p
    rw [← hr, hsum] at h
    exact h
  have hleReal : (p : ℝ) ≤ BBR.theta0 d p +
      (BBR.sitePerc d p FiniteOriginCluster).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_ofReal p.2.1] at h
    exact h
  have hfiniteReal : (BBR.sitePerc d p FiniteOriginCluster).toReal ≤
      r / (1 - r) ^ 2 := by
    have h := ENNReal.toReal_mono (by simp) hfinite
    rw [ENNReal.toReal_ofReal (div_nonneg hr0 (sq_nonneg _))] at h
    exact h
  dsimp only [BBR.theta0] at hleReal ⊢
  linarith

/-- A concrete rational site rate at distance `1/2704` from one. -/
def explicitSiteRate : I := ⟨2703 / 2704, by norm_num, by norm_num⟩

@[simp] lemma coe_explicitSiteRate : (explicitSiteRate : ℝ) = 2703 / 2704 := rfl

lemma shellCoefficient_two : shellCoefficient 2 = 169 := by
  norm_num [shellCoefficient]

/-- The exact numerical lower bound at `2703/2704`. -/
theorem explicit_site_theta_lower :
    (564911 / 608400 : ℝ) ≤ BBR.theta0 2 explicitSiteRate := by
  have h := sub_shellSum_le_theta0 (d := 2) (by norm_num) explicitSiteRate
    (r := (1 / 16 : ℝ)) (by norm_num [shellCoefficient_two, explicitSiteRate])
    (by norm_num) (by norm_num [Real.norm_eq_abs])
  norm_num [explicitSiteRate] at h
  exact h

theorem explicit_site_theta_pos : 0 < BBR.theta0 2 explicitSiteRate :=
  lt_of_lt_of_le (by norm_num) explicit_site_theta_lower

/-- The outgoing two-bond block transfers the *value* of site percolation,
not merely its nonzeroness, to the actual ordinary-bond root event. -/
theorem ofReal_theta0_square_le_percolationProb (p : I) :
    ENNReal.ofReal (BBR.theta0 2 (FK.OrdinaryExactOne.squareRate p)) ≤
      percolationProb FK.PlaneTopology.GridFrontier.gridGraph
        FK.SquareLatticeStar.origin p := by
  let _ : IsProbabilityMeasure
      (BBR.sitePerc 2 (FK.OrdinaryExactOne.squareRate p)) := by
    unfold BBR.sitePerc
    infer_instance
  have hm : Measurable (fun ω => openSet (FK.OrdinaryExactOne.activeConfig ω)) :=
    measurable_openSet.comp FK.OrdinaryExactOne.measurable_activeConfig
  have hle : BBR.sitePerc 2 (FK.OrdinaryExactOne.squareRate p)
      {ω | BBR.OriginInInfiniteCluster ω} ≤
      percolation FK.PlaneTopology.GridFrontier.gridGraph p
        {ω | {x | OpenConnected FK.PlaneTopology.GridFrontier.gridGraph ω
          Set.univ FK.SquareLatticeStar.origin x}.Infinite} := by
    rw [← FK.OrdinaryExactOne.map_activeSet p,
      Measure.map_apply hm FK.SquareLatticeStar.measurableSet_originInfinite]
    exact measure_mono fun _ hω =>
      FK.OrdinaryExactOne.infinite_openCluster_of_originInfinite hω
  calc
    ENNReal.ofReal (BBR.theta0 2 (FK.OrdinaryExactOne.squareRate p)) =
        BBR.sitePerc 2 (FK.OrdinaryExactOne.squareRate p)
          {ω | BBR.OriginInInfiniteCluster ω} := by
      rw [BBR.theta0, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := hle
    _ = percolationProb FK.PlaneTopology.GridFrontier.gridGraph
        FK.SquareLatticeStar.origin p := (percolationProb_eq p).symm

/-- The ordinary bond rate corresponding to the explicit site rate. -/
def explicitBondRate : I := FK.OrdinaryExactOne.sqrtRate explicitSiteRate

@[simp] lemma coe_explicitBondRate :
    (explicitBondRate : ℝ) = Real.sqrt (2703 / 2704) := by
  rfl

lemma explicitBondRate_pos : 0 < (explicitBondRate : ℝ) := by
  rw [coe_explicitBondRate]
  exact Real.sqrt_pos.mpr (by norm_num)

lemma explicitBondRate_lt_one : (explicitBondRate : ℝ) < 1 := by
  rw [coe_explicitBondRate]
  apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
  norm_num

/-- **Explicit quantitative ordinary-bond supercriticality.**  The root
percolation probability is bounded below by the same positive constant at the
square root of `2703/2704`. -/
theorem explicit_bond_percolationProb_lower :
    ENNReal.ofReal (564911 / 608400) ≤
      percolationProb FK.PlaneTopology.GridFrontier.gridGraph
        FK.SquareLatticeStar.origin explicitBondRate := by
  calc
    ENNReal.ofReal (564911 / 608400) ≤
        ENNReal.ofReal (BBR.theta0 2 explicitSiteRate) :=
      ENNReal.ofReal_le_ofReal explicit_site_theta_lower
    _ ≤ percolationProb FK.PlaneTopology.GridFrontier.gridGraph
        FK.SquareLatticeStar.origin explicitBondRate := by
      simpa only [explicitBondRate, FK.OrdinaryExactOne.squareRate_sqrtRate] using
        ofReal_theta0_square_le_percolationProb
          (FK.OrdinaryExactOne.sqrtRate explicitSiteRate)

theorem explicit_bond_percolationProb_ne_zero :
    percolationProb FK.PlaneTopology.GridFrontier.gridGraph
      FK.SquareLatticeStar.origin explicitBondRate ≠ 0 := by
  have hpos : 0 < ENNReal.ofReal (564911 / 608400) :=
    ENNReal.ofReal_pos.mpr (by norm_num)
  exact (hpos.trans_le explicit_bond_percolationProb_lower).ne'

/-- An exhibited real upper bound for the repository's square-lattice root
threshold. -/
theorem grid_criticalProb_le_explicitBondRate :
    criticalProb FK.PlaneTopology.GridFrontier.gridGraph
      FK.SquareLatticeStar.origin ≤ (explicitBondRate : ℝ) :=
  FK.OrdinaryExactOne.criticalProb_le_of_percolationProb_ne_zero _
    FK.SquareLatticeStar.grid_connected _ explicit_bond_percolationProb_ne_zero

/-- At the same exhibited rate, the actual ordinary bond configuration almost
surely has exactly one infinite cluster. -/
theorem ae_explicitBondRate_globalExactlyOne :
    ∀ᵐ ω ∂(percolation FK.PlaneTopology.GridFrontier.gridGraph explicitBondRate),
      FK.OrdinaryExactOne.GlobalExactlyOne
        FK.PlaneTopology.GridFrontier.gridGraph ω :=
  FK.OrdinaryExactOne.ae_globalExactlyOne_of_percolationProb_ne_zero
    explicitBondRate explicitBondRate_pos explicitBondRate_lt_one
    explicit_bond_percolationProb_ne_zero

end

end FK.ExplicitPeierls

#print axioms FK.ExplicitPeierls.sub_shellSum_le_theta0
#print axioms FK.ExplicitPeierls.explicit_site_theta_lower
#print axioms FK.ExplicitPeierls.ofReal_theta0_square_le_percolationProb
#print axioms FK.ExplicitPeierls.explicit_bond_percolationProb_lower
#print axioms FK.ExplicitPeierls.explicit_bond_percolationProb_ne_zero
#print axioms FK.ExplicitPeierls.grid_criticalProb_le_explicitBondRate
#print axioms FK.ExplicitPeierls.ae_explicitBondRate_globalExactlyOne
