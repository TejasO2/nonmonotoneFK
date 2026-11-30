import FK.PcSquareNineExponent

/-!
# A finite second joint-connection moment from the nine-block estimate

The one-point exponential bound in `PcSquareNineExponent` also controls ordered
pairs of connections from the origin. The probabilistic step is only
intersection monotonicity and the elementary inequality `min a b <= sqrt (a*b)`;
it uses neither independence nor FKG. The resulting second-moment series is
summable at the square root of the one-point geometric rate.
-/

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal unitInterval

namespace FK.PlaneTopology.OrdinaryPrimalSubcritical

namespace SquareNineSecondMoment

open FK.PlaneTopology.GridFrontier
open FK.Configuration FK.InfiniteVolume FK.SourceUniqueness FK.PlaneTopology
open CurvatureVariance.Infra.Percolation
open SquareNineExponent

/-- The event that both specified vertices are openly connected to the origin. -/
def gridPairConnectionEvent (x y : GridV) : Set (gridGraph.edgeSet → Bool) :=
  gridConnectionEvent x ∩ gridConnectionEvent y

/-- The ordered-pair joint-connection series, i.e. the raw second cluster
moment written as a sum of connection indicators. -/
noncomputable def gridSecondConnectionMoment
    (μ : Measure (gridGraph.edgeSet → Bool)) : ℝ :=
  ∑' xy : GridV × GridV,
    (μ (gridPairConnectionEvent xy.1 xy.2)).toReal

/-- The geometric rate for the joint two-point majorant. -/
noncomputable def nineBlockSecondDecay (p : unitInterval) : ℝ :=
  Real.sqrt (nineBlockDecay p)

/-- The actual open cluster at the grid origin. -/
def gridOriginCluster (ω : gridGraph.edgeSet → Bool) : Set GridV :=
  {x | ω ∈ gridConnectionEvent x}

/-- Extended cardinality of the actual open origin cluster. -/
noncomputable def gridOriginClusterSize (ω : gridGraph.edgeSet → Bool) : ℝ≥0∞ :=
  Measure.count (gridOriginCluster ω)

/-- The raw second moment of the extended open-cluster cardinality.  This is
an `ENNReal` integral, so an infinite cluster is never sent to cardinality zero. -/
noncomputable def gridExpectedSecondClusterSize
    (μ : Measure (gridGraph.edgeSet → Bool)) : ℝ≥0∞ :=
  ∫⁻ ω, (gridOriginClusterSize ω) ^ 2 ∂μ

/-- Intersection probability is bounded by the geometric mean of its two
marginal probabilities. No independence hypothesis is involved. -/
theorem measure_inter_toReal_le_sqrt_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A B : Set Ω) :
    (μ (A ∩ B)).toReal ≤ Real.sqrt ((μ A).toReal * (μ B).toReal) := by
  have hleft : (μ (A ∩ B)).toReal ≤ (μ A).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  have hright : (μ (A ∩ B)).toReal ≤ (μ B).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right)
  have hsq : ((μ (A ∩ B)).toReal) ^ 2 ≤ (μ A).toReal * (μ B).toReal := by
    rw [pow_two]
    exact mul_le_mul hleft hright (by positivity) (by positivity)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity : 0 ≤ (μ (A ∩ B)).toReal)] at hsqrt

lemma nineBlockPrefactor_nonneg (p : unitInterval) :
    0 ≤ nineBlockPrefactor p := by
  exact (by positivity : (0 : ℝ) ≤ 1).trans (le_max_left _ _)

lemma nineBlockSecondDecay_nonneg (p : unitInterval) :
    0 ≤ nineBlockSecondDecay p := by
  exact Real.sqrt_nonneg _

lemma nineBlockSecondDecay_lt_one {p : unitInterval}
    (hp : nineBlockRate p < 1) : nineBlockSecondDecay p < 1 := by
  have h := Real.sqrt_lt_sqrt (nineBlockDecay_nonneg p) (nineBlockDecay_lt_one hp)
  simpa only [nineBlockSecondDecay, Real.sqrt_one] using h

lemma real_sqrt_pow {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    Real.sqrt (a ^ n) = (Real.sqrt a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Real.sqrt_mul (pow_nonneg ha _), ih, pow_succ]

lemma measurableSet_gridConnectionEvent (x : GridV) :
    MeasurableSet (gridConnectionEvent x) := by
  exact measurableSet_openConnected _ _ _

lemma measurableSet_gridPairConnectionEvent (x y : GridV) :
    MeasurableSet (gridPairConnectionEvent x y) := by
  exact (measurableSet_gridConnectionEvent x).inter (measurableSet_gridConnectionEvent y)

/-- Counting the actual cluster is the sum of its connection indicators. -/
lemma gridOriginClusterSize_eq_tsum_indicator (ω : gridGraph.edgeSet → Bool) :
    gridOriginClusterSize ω = ∑' x : GridV,
      (gridConnectionEvent x).indicator 1 ω := by
  classical
  calc
    _ = ((gridOriginCluster ω).encard : ℝ≥0∞) :=
      Measure.count_apply (Set.to_countable _).measurableSet
    _ = ∑' _ : gridOriginCluster ω, (1 : ℝ≥0∞) :=
      (ENNReal.tsum_set_one _).symm
    _ = ∑' x : GridV, (gridOriginCluster ω).indicator 1 x :=
      tsum_subtype (gridOriginCluster ω) (1 : GridV → ℝ≥0∞)
    _ = _ := by
      apply tsum_congr
      intro x
      by_cases h : ω ∈ gridConnectionEvent x <;>
        simp [gridOriginCluster, Set.indicator, h]

/-- The ordered pair indicator sum is exactly the squared extended cluster
cardinality, including when that cardinality is infinite. -/
lemma tsum_pair_indicator_eq_gridOriginClusterSize_sq (ω : gridGraph.edgeSet → Bool) :
    (∑' xy : GridV × GridV,
      (gridPairConnectionEvent xy.1 xy.2).indicator 1 ω) =
        (gridOriginClusterSize ω) ^ 2 := by
  classical
  have hpair (x y : GridV) :
      (gridPairConnectionEvent x y).indicator
          (1 : (gridGraph.edgeSet → Bool) → ℝ≥0∞) ω =
        (gridConnectionEvent x).indicator
          (1 : (gridGraph.edgeSet → Bool) → ℝ≥0∞) ω *
          (gridConnectionEvent y).indicator
            (1 : (gridGraph.edgeSet → Bool) → ℝ≥0∞) ω := by
    by_cases hx : ω ∈ gridConnectionEvent x <;>
      by_cases hy : ω ∈ gridConnectionEvent y <;>
        simp [gridPairConnectionEvent, Set.indicator, hx, hy]
  calc
    _ = ∑' x : GridV, ∑' y : GridV,
        (gridPairConnectionEvent x y).indicator 1 ω :=
      ENNReal.tsum_prod
    _ = ∑' x : GridV, ∑' y : GridV,
        (gridConnectionEvent x).indicator 1 ω *
          (gridConnectionEvent y).indicator 1 ω := by
      apply tsum_congr
      intro x
      apply tsum_congr
      intro y
      exact hpair x y
    _ = ∑' x : GridV, (gridConnectionEvent x).indicator 1 ω *
        (∑' y : GridV, (gridConnectionEvent y).indicator 1 ω) := by
      apply tsum_congr
      intro x
      rw [ENNReal.tsum_mul_left]
    _ = (∑' x : GridV, (gridConnectionEvent x).indicator 1 ω) *
        (∑' y : GridV, (gridConnectionEvent y).indicator 1 ω) :=
      ENNReal.tsum_mul_right
    _ = _ := by
      rw [gridOriginClusterSize_eq_tsum_indicator, pow_two]

/-- Countable Tonelli identifies the joint-connection series with the actual
raw second moment of the open-cluster cardinality. -/
lemma tsum_measure_gridPairConnection_eq_expectedSecondClusterSize
    (μ : Measure (gridGraph.edgeSet → Bool)) :
    (∑' xy : GridV × GridV, μ (gridPairConnectionEvent xy.1 xy.2)) =
      gridExpectedSecondClusterSize μ := by
  calc
    _ = ∑' xy : GridV × GridV, ∫⁻ ω,
        (gridPairConnectionEvent xy.1 xy.2).indicator 1 ω ∂μ := by
      apply tsum_congr
      intro xy
      simpa only [Pi.one_apply] using
        (lintegral_indicator_one (μ := μ)
          (measurableSet_gridPairConnectionEvent xy.1 xy.2)).symm
    _ = ∫⁻ ω, ∑' xy : GridV × GridV,
        (gridPairConnectionEvent xy.1 xy.2).indicator 1 ω ∂μ := by
      symm
      apply lintegral_tsum
      intro xy
      exact (measurable_const.indicator
        (measurableSet_gridPairConnectionEvent xy.1 xy.2)).aemeasurable
    _ = _ := by
      unfold gridExpectedSecondClusterSize
      congr 1
      funext ω
      exact tsum_pair_indicator_eq_gridOriginClusterSize_sq ω

/-- Real-valued form of the Tonelli identification. -/
lemma gridExpectedSecondClusterSize_toReal_eq
    {μ : Measure (gridGraph.edgeSet → Bool)} [IsProbabilityMeasure μ] :
    (gridExpectedSecondClusterSize μ).toReal = gridSecondConnectionMoment μ := by
  rw [← tsum_measure_gridPairConnection_eq_expectedSecondClusterSize,
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  rfl

/-- Finiteness of the real ordered-pair series implies finiteness of the actual
extended second cluster moment. -/
lemma gridExpectedSecondClusterSize_ne_top_of_summable
    {μ : Measure (gridGraph.edgeSet → Bool)} [IsProbabilityMeasure μ]
    (hsum : Summable (fun xy : GridV × GridV =>
      (μ (gridPairConnectionEvent xy.1 xy.2)).toReal)) :
    gridExpectedSecondClusterSize μ ≠ ∞ := by
  rw [← tsum_measure_gridPairConnection_eq_expectedSecondClusterSize]
  have h := hsum.tsum_ofReal_ne_top
  simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using h

/-- Every pair of origin connections has the explicit square-root exponential
bound whenever its one-point probabilities are dominated by Bernoulli ones. -/
theorem grid_pair_toReal_le_exponential_of_le_bernoulli {p : unitInterval}
    {μ : Measure (gridGraph.edgeSet → Bool)} [IsProbabilityMeasure μ]
    (hp0 : 0 < (p : ℝ)) (hp : nineBlockRate p < 1)
    (hbound : ∀ x : GridV, μ (gridConnectionEvent x) ≤
      percolation gridGraph p (gridConnectionEvent x)) (x y : GridV) :
    (μ (gridPairConnectionEvent x y)).toReal ≤
      nineBlockPrefactor p * nineBlockSecondDecay p ^ (lvl x) *
        nineBlockSecondDecay p ^ (lvl y) := by
  have hx := grid_connection_toReal_le_exponential_of_le_bernoulli
    (μ := (⟨μ, inferInstance⟩ : ProbabilityMeasure (gridGraph.edgeSet → Bool)))
    hp0 hp hbound x
  have hy := grid_connection_toReal_le_exponential_of_le_bernoulli
    (μ := (⟨μ, inferInstance⟩ : ProbabilityMeasure (gridGraph.edgeSet → Bool)))
    hp0 hp hbound y
  have hroot := measure_inter_toReal_le_sqrt_mul μ
    (gridConnectionEvent x) (gridConnectionEvent y)
  have hK := nineBlockPrefactor_nonneg p
  have hρ := nineBlockDecay_nonneg p
  have hprod : (μ (gridConnectionEvent x)).toReal *
      (μ (gridConnectionEvent y)).toReal ≤
      (nineBlockPrefactor p * nineBlockDecay p ^ (lvl x)) *
        (nineBlockPrefactor p * nineBlockDecay p ^ (lvl y)) :=
    mul_le_mul hx hy ENNReal.toReal_nonneg
      (mul_nonneg hK (pow_nonneg hρ _))
  have heval : Real.sqrt
      ((nineBlockPrefactor p * nineBlockDecay p ^ (lvl x)) *
        (nineBlockPrefactor p * nineBlockDecay p ^ (lvl y))) =
      nineBlockPrefactor p * nineBlockSecondDecay p ^ (lvl x) *
        nineBlockSecondDecay p ^ (lvl y) := by
    calc
      _ = Real.sqrt ((nineBlockPrefactor p * nineBlockPrefactor p) *
          (nineBlockDecay p ^ (lvl x) * nineBlockDecay p ^ (lvl y))) := by
            congr 1
            ring
      _ = Real.sqrt (nineBlockPrefactor p * nineBlockPrefactor p) *
          Real.sqrt (nineBlockDecay p ^ (lvl x) * nineBlockDecay p ^ (lvl y)) :=
        Real.sqrt_mul (mul_nonneg hK hK) _
      _ = nineBlockPrefactor p *
          (Real.sqrt (nineBlockDecay p ^ (lvl x)) *
            Real.sqrt (nineBlockDecay p ^ (lvl y))) := by
        rw [Real.sqrt_mul_self hK, Real.sqrt_mul (pow_nonneg hρ _)]
      _ = _ := by
        simp only [real_sqrt_pow hρ, nineBlockSecondDecay]
        ring
  exact hroot.trans ((Real.sqrt_le_sqrt hprod).trans_eq heval)

/-- The joint majorant is summable over ordered pairs of lattice vertices. -/
lemma summable_nineBlockSecond_majorant {p : unitInterval}
    (hp : nineBlockRate p < 1) :
    Summable (fun xy : GridV × GridV =>
      nineBlockPrefactor p * nineBlockSecondDecay p ^ (lvl xy.1) *
        nineBlockSecondDecay p ^ (lvl xy.2)) := by
  have hσ0 := nineBlockSecondDecay_nonneg p
  have hgrid := summable_grid_pow_lvl hσ0 (nineBlockSecondDecay_lt_one hp)
  have hf : Summable (fun x : GridV =>
      nineBlockPrefactor p * nineBlockSecondDecay p ^ (lvl x)) := hgrid.mul_left _
  exact Summable.mul_of_nonneg
    (f := fun x : GridV => nineBlockPrefactor p * nineBlockSecondDecay p ^ (lvl x))
    (g := fun y : GridV => nineBlockSecondDecay p ^ (lvl y)) hf hgrid
    (fun x => mul_nonneg (nineBlockPrefactor_nonneg p) (pow_nonneg hσ0 _))
    (fun x => pow_nonneg hσ0 _)

/-- Ordered-pair origin-connection probabilities are summable for every
probability law with the Bernoulli one-point comparison. -/
theorem summable_grid_pairConnection_of_le_bernoulli {p : unitInterval}
    {μ : Measure (gridGraph.edgeSet → Bool)} [IsProbabilityMeasure μ]
    (hp0 : 0 < (p : ℝ)) (hp : nineBlockRate p < 1)
    (hbound : ∀ x : GridV, μ (gridConnectionEvent x) ≤
      percolation gridGraph p (gridConnectionEvent x)) :
    Summable (fun xy : GridV × GridV =>
      (μ (gridPairConnectionEvent xy.1 xy.2)).toReal) := by
  apply Summable.of_nonneg_of_le (fun xy => by positivity) ?_
    (summable_nineBlockSecond_majorant hp)
  intro xy
  exact grid_pair_toReal_le_exponential_of_le_bernoulli hp0 hp hbound xy.1 xy.2

/-- Exact product evaluation of the diamond-level lattice sum. -/
lemma tsum_grid_pow_lvl {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' x : GridV, ρ ^ (lvl x)) =
      (∑' z : ℤ, ρ ^ z.natAbs) * (∑' z : ℤ, ρ ^ z.natAbs) := by
  have hz := summable_pow_natAbs hρ0 hρ1
  have hprod : Summable (fun z : ℤ × ℤ =>
      ρ ^ z.1.natAbs * ρ ^ z.2.natAbs) :=
    hz.mul_of_nonneg hz (fun z => pow_nonneg hρ0 _) (fun z => pow_nonneg hρ0 _)
  have h := hz.tsum_mul_tsum hz hprod
  simpa only [lvl, pow_add] using h.symm

/-- The exact sum of the square-root geometric majorant. -/
lemma tsum_nineBlockSecond_majorant {p : unitInterval}
    (hp : nineBlockRate p < 1) :
    (∑' xy : GridV × GridV,
      nineBlockPrefactor p * nineBlockSecondDecay p ^ (lvl xy.1) *
        nineBlockSecondDecay p ^ (lvl xy.2)) =
      nineBlockPrefactor p *
        ((1 + nineBlockSecondDecay p) / (1 - nineBlockSecondDecay p)) ^ 4 := by
  have hσ0 := nineBlockSecondDecay_nonneg p
  have hσ1 := nineBlockSecondDecay_lt_one hp
  have hgrid := summable_grid_pow_lvl hσ0 hσ1
  have hf : Summable (fun x : GridV =>
      nineBlockPrefactor p * nineBlockSecondDecay p ^ (lvl x)) := hgrid.mul_left _
  have hmajor := summable_nineBlockSecond_majorant hp
  have hprod := hf.tsum_mul_tsum hgrid hmajor
  have hlattice := tsum_grid_pow_lvl hσ0 hσ1
  have hint := tsum_int_pow_natAbs hσ0 hσ1
  rw [hint] at hlattice
  calc
    _ = (∑' x : GridV, nineBlockPrefactor p * nineBlockSecondDecay p ^ (lvl x)) *
        (∑' y : GridV, nineBlockSecondDecay p ^ (lvl y)) := hprod.symm
    _ = (nineBlockPrefactor p * ∑' x : GridV, nineBlockSecondDecay p ^ (lvl x)) *
        (∑' y : GridV, nineBlockSecondDecay p ^ (lvl y)) := by rw [tsum_mul_left]
    _ = _ := by
      rw [hlattice]
      ring

/-- The second-moment series is bounded by its geometric majorant. -/
theorem gridSecondConnectionMoment_le_tsum_nineBlockSecondMajorant {p : unitInterval}
    {μ : Measure (gridGraph.edgeSet → Bool)} [IsProbabilityMeasure μ]
    (hp0 : 0 < (p : ℝ)) (hp : nineBlockRate p < 1)
    (hbound : ∀ x : GridV, μ (gridConnectionEvent x) ≤
      percolation gridGraph p (gridConnectionEvent x)) :
    gridSecondConnectionMoment μ ≤ ∑' xy : GridV × GridV,
      nineBlockPrefactor p * nineBlockSecondDecay p ^ (lvl xy.1) *
        nineBlockSecondDecay p ^ (lvl xy.2) := by
  unfold gridSecondConnectionMoment
  exact (summable_grid_pairConnection_of_le_bernoulli (μ := μ) hp0 hp hbound).tsum_le_tsum
    (fun xy => grid_pair_toReal_le_exponential_of_le_bernoulli
      (μ := μ) hp0 hp hbound xy.1 xy.2)
    (summable_nineBlockSecond_majorant (p := p) hp)

/-- Closed-form second joint-connection moment bound under a Bernoulli
one-point comparison. -/
theorem grid_secondConnectionMoment_le_closed_of_le_bernoulli {p : unitInterval}
    {μ : Measure (gridGraph.edgeSet → Bool)} [IsProbabilityMeasure μ]
    (hp0 : 0 < (p : ℝ)) (hp : nineBlockRate p < 1)
    (hbound : ∀ x : GridV, μ (gridConnectionEvent x) ≤
      percolation gridGraph p (gridConnectionEvent x)) :
    gridSecondConnectionMoment μ ≤
      nineBlockPrefactor p *
        ((1 + nineBlockSecondDecay p) / (1 - nineBlockSecondDecay p)) ^ 4 := by
  exact (gridSecondConnectionMoment_le_tsum_nineBlockSecondMajorant
    (μ := μ) hp0 hp hbound).trans_eq (tsum_nineBlockSecond_majorant (p := p) hp)

/-- The actual extended second cluster moment is finite under the Bernoulli
one-point comparison. -/
theorem gridExpectedSecondClusterSize_ne_top_of_le_bernoulli {p : unitInterval}
    {μ : Measure (gridGraph.edgeSet → Bool)} [IsProbabilityMeasure μ]
    (hp0 : 0 < (p : ℝ)) (hp : nineBlockRate p < 1)
    (hbound : ∀ x : GridV, μ (gridConnectionEvent x) ≤
      percolation gridGraph p (gridConnectionEvent x)) :
    gridExpectedSecondClusterSize μ ≠ ∞ := by
  exact gridExpectedSecondClusterSize_ne_top_of_summable
    (summable_grid_pairConnection_of_le_bernoulli hp0 hp hbound)

/-- Real bound for the actual raw second moment of the open-cluster size. -/
theorem gridExpectedSecondClusterSize_toReal_le_closed_of_le_bernoulli {p : unitInterval}
    {μ : Measure (gridGraph.edgeSet → Bool)} [IsProbabilityMeasure μ]
    (hp0 : 0 < (p : ℝ)) (hp : nineBlockRate p < 1)
    (hbound : ∀ x : GridV, μ (gridConnectionEvent x) ≤
      percolation gridGraph p (gridConnectionEvent x)) :
    (gridExpectedSecondClusterSize μ).toReal ≤
      nineBlockPrefactor p *
        ((1 + nineBlockSecondDecay p) / (1 - nineBlockSecondDecay p)) ^ 4 := by
  rw [gridExpectedSecondClusterSize_toReal_eq]
  exact grid_secondConnectionMoment_le_closed_of_le_bernoulli hp0 hp hbound

/-- Extended-nonnegative bound for the actual raw second cluster moment. -/
theorem gridExpectedSecondClusterSize_le_ofReal_closed_of_le_bernoulli {p : unitInterval}
    {μ : Measure (gridGraph.edgeSet → Bool)} [IsProbabilityMeasure μ]
    (hp0 : 0 < (p : ℝ)) (hp : nineBlockRate p < 1)
    (hbound : ∀ x : GridV, μ (gridConnectionEvent x) ≤
      percolation gridGraph p (gridConnectionEvent x)) :
    gridExpectedSecondClusterSize μ ≤ ENNReal.ofReal
      (nineBlockPrefactor p *
        ((1 + nineBlockSecondDecay p) / (1 - nineBlockSecondDecay p)) ^ 4) := by
  have hσ0 := nineBlockSecondDecay_nonneg p
  have hσ1 := nineBlockSecondDecay_lt_one hp
  have hratio : 0 ≤ (1 + nineBlockSecondDecay p) / (1 - nineBlockSecondDecay p) :=
    div_nonneg (by linarith) (by linarith)
  have hB : 0 ≤ nineBlockPrefactor p *
      ((1 + nineBlockSecondDecay p) / (1 - nineBlockSecondDecay p)) ^ 4 :=
    mul_nonneg (nineBlockPrefactor_nonneg p) (pow_nonneg hratio _)
  apply (ENNReal.toReal_le_toReal
    (gridExpectedSecondClusterSize_ne_top_of_le_bernoulli hp0 hp hbound)
    (by finiteness)).1
  simpa only [ENNReal.toReal_ofReal hB] using
    (gridExpectedSecondClusterSize_toReal_le_closed_of_le_bernoulli hp0 hp hbound)

/-- Ordinary Bernoulli percolation has a finite, explicitly bounded second
joint-connection moment in the strict nine-block window. -/
theorem summable_grid_pairConnection_bernoulli {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : nineBlockRate p < 1) :
    Summable (fun xy : GridV × GridV =>
      (percolation gridGraph p (gridPairConnectionEvent xy.1 xy.2)).toReal) := by
  exact summable_grid_pairConnection_of_le_bernoulli hp0 hp (fun x => le_rfl)

/-- Closed-form second-moment bound for ordinary Bernoulli percolation. -/
theorem grid_secondConnectionMoment_bernoulli_le_closed {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : nineBlockRate p < 1) :
    gridSecondConnectionMoment (percolation gridGraph p) ≤
      nineBlockPrefactor p *
        ((1 + nineBlockSecondDecay p) / (1 - nineBlockSecondDecay p)) ^ 4 := by
  exact grid_secondConnectionMoment_le_closed_of_le_bernoulli hp0 hp (fun x => le_rfl)

/-- Every actual source-FK law has summable ordered-pair origin connections in
the strict nine-block upper-rate window. -/
theorem summable_grid_pairConnection_sourceFKMeasure_of_squareNine
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hup9 : 11025 * (FK.Exploration.FKCoupling.upperRateNN q p : ℝ) ^ 9 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    Summable (fun xy : GridV × GridV =>
      ((μ : Measure (Configuration gridGraph.edgeSet))
        (gridPairConnectionEvent xy.1 xy.2)).toReal) := by
  let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
    (FK.Exploration.FKCoupling.upperRateNN q p)
    (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le)
  have hs0 : 0 < (s : ℝ) := by
    dsimp [s, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN]
    exact_mod_cast FK.Exploration.FKCoupling.upperRateNN_pos hp0
  have hs : nineBlockRate s < 1 := by
    simpa [s, nineBlockRate, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN] using hup9
  exact summable_grid_pairConnection_of_le_bernoulli (p := s) hs0 hs
    (fun x => sourceFKMeasure_connection_le_upper_bernoulli hq hp0 hp1 hμ x)

/-- Explicit second-moment bound for every actual source-FK law in the strict
nine-block upper-rate window. -/
theorem grid_secondConnectionMoment_sourceFKMeasure_le_closed
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hup9 : 11025 * (FK.Exploration.FKCoupling.upperRateNN q p : ℝ) ^ 9 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    gridSecondConnectionMoment (μ : Measure (Configuration gridGraph.edgeSet)) ≤
      let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
        (FK.Exploration.FKCoupling.upperRateNN q p)
        (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le)
      nineBlockPrefactor s *
        ((1 + nineBlockSecondDecay s) / (1 - nineBlockSecondDecay s)) ^ 4 := by
  let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
    (FK.Exploration.FKCoupling.upperRateNN q p)
    (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le)
  have hs0 : 0 < (s : ℝ) := by
    dsimp [s, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN]
    exact_mod_cast FK.Exploration.FKCoupling.upperRateNN_pos hp0
  have hs : nineBlockRate s < 1 := by
    simpa [s, nineBlockRate, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN] using hup9
  change _ ≤ nineBlockPrefactor s *
    ((1 + nineBlockSecondDecay s) / (1 - nineBlockSecondDecay s)) ^ 4
  exact grid_secondConnectionMoment_le_closed_of_le_bernoulli (p := s) hs0 hs
    (fun x => sourceFKMeasure_connection_le_upper_bernoulli hq hp0 hp1 hμ x)

/-- Every actual source-FK law has finite extended second open-cluster moment
in the strict nine-block upper-rate window. -/
theorem gridExpectedSecondClusterSize_sourceFKMeasure_ne_top
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hup9 : 11025 * (FK.Exploration.FKCoupling.upperRateNN q p : ℝ) ^ 9 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    gridExpectedSecondClusterSize (μ : Measure (Configuration gridGraph.edgeSet)) ≠ ∞ := by
  exact gridExpectedSecondClusterSize_ne_top_of_summable
    (summable_grid_pairConnection_sourceFKMeasure_of_squareNine hq hp0 hp1 hup9 hμ)

/-- Explicit real bound for the actual second open-cluster moment of every
source-FK law in the strict nine-block upper-rate window. -/
theorem gridExpectedSecondClusterSize_sourceFKMeasure_toReal_le_closed
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hup9 : 11025 * (FK.Exploration.FKCoupling.upperRateNN q p : ℝ) ^ 9 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    (gridExpectedSecondClusterSize
      (μ : Measure (Configuration gridGraph.edgeSet))).toReal ≤
      let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
        (FK.Exploration.FKCoupling.upperRateNN q p)
        (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le)
      nineBlockPrefactor s *
        ((1 + nineBlockSecondDecay s) / (1 - nineBlockSecondDecay s)) ^ 4 := by
  rw [gridExpectedSecondClusterSize_toReal_eq]
  exact grid_secondConnectionMoment_sourceFKMeasure_le_closed hq hp0 hp1 hup9 hμ

/-- Extended-nonnegative second open-cluster moment bound for every actual
source-FK law in the strict nine-block upper-rate window. -/
theorem gridExpectedSecondClusterSize_sourceFKMeasure_le_ofReal_closed
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hup9 : 11025 * (FK.Exploration.FKCoupling.upperRateNN q p : ℝ) ^ 9 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    gridExpectedSecondClusterSize (μ : Measure (Configuration gridGraph.edgeSet)) ≤
      let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
        (FK.Exploration.FKCoupling.upperRateNN q p)
        (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le)
      ENNReal.ofReal (nineBlockPrefactor s *
        ((1 + nineBlockSecondDecay s) / (1 - nineBlockSecondDecay s)) ^ 4) := by
  let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
    (FK.Exploration.FKCoupling.upperRateNN q p)
    (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le)
  have hs0 : 0 < (s : ℝ) := by
    dsimp [s, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN]
    exact_mod_cast FK.Exploration.FKCoupling.upperRateNN_pos hp0
  have hs : nineBlockRate s < 1 := by
    simpa [s, nineBlockRate, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN] using hup9
  change _ ≤ ENNReal.ofReal (nineBlockPrefactor s *
    ((1 + nineBlockSecondDecay s) / (1 - nineBlockSecondDecay s)) ^ 4)
  exact gridExpectedSecondClusterSize_le_ofReal_closed_of_le_bernoulli (p := s) hs0 hs
    (fun x => sourceFKMeasure_connection_le_upper_bernoulli hq hp0 hp1 hμ x)

/-- The explicit new parameter instance has summable ordered-pair connections
for every actual source-FK law. -/
theorem summable_grid_pairConnection_sourceFKMeasure_half_711_3289
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph)
      (q := (1 : NNReal) / 2) (by positivity)
      (p := (711 : NNReal) / 3289) (by
        rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 3289)]
        norm_num)) :
    Summable (fun xy : GridV × GridV =>
      ((μ : Measure (Configuration gridGraph.edgeSet))
        (gridPairConnectionEvent xy.1 xy.2)).toReal) := by
  exact summable_grid_pairConnection_sourceFKMeasure_of_squareNine
    (q := (1 : NNReal) / 2) (p := (711 : NNReal) / 3289)
    (by positivity) (by positivity) (by
      rw [div_lt_iff₀ (by norm_num : (0 : NNReal) < 3289)]
      norm_num) upperRateNN_squareNine_half_711_3289 hμ

/-- Closed-form second-moment bound at the explicit new parameter instance. -/
theorem grid_secondConnectionMoment_sourceFKMeasure_half_711_3289
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph)
      (q := (1 : NNReal) / 2) (by positivity)
      (p := (711 : NNReal) / 3289) (by
        rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 3289)]
        norm_num)) :
    gridSecondConnectionMoment (μ : Measure (Configuration gridGraph.edgeSet)) ≤
      let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
        (FK.Exploration.FKCoupling.upperRateNN ((1 : NNReal) / 2)
          ((711 : NNReal) / 3289))
        (FK.Exploration.FKCoupling.upperRateNN_le_one (q := (1 : NNReal) / 2)
          (p := (711 : NNReal) / 3289) (by positivity) (by
            rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 3289)]
            norm_num))
      nineBlockPrefactor s *
        ((1 + nineBlockSecondDecay s) / (1 - nineBlockSecondDecay s)) ^ 4 := by
  exact grid_secondConnectionMoment_sourceFKMeasure_le_closed
    (q := (1 : NNReal) / 2) (p := (711 : NNReal) / 3289)
    (by positivity) (by positivity) (by
      rw [div_lt_iff₀ (by norm_num : (0 : NNReal) < 3289)]
      norm_num) upperRateNN_squareNine_half_711_3289 hμ

/-- The explicit new parameter instance has finite actual second open-cluster
moment for every source-FK law. -/
theorem gridExpectedSecondClusterSize_sourceFKMeasure_half_711_3289_ne_top
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph)
      (q := (1 : NNReal) / 2) (by positivity)
      (p := (711 : NNReal) / 3289) (by
        rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 3289)]
        norm_num)) :
    gridExpectedSecondClusterSize
      (μ : Measure (Configuration gridGraph.edgeSet)) ≠ ∞ := by
  exact gridExpectedSecondClusterSize_ne_top_of_summable
    (summable_grid_pairConnection_sourceFKMeasure_half_711_3289 hμ)

end SquareNineSecondMoment
end FK.PlaneTopology.OrdinaryPrimalSubcritical

#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.measure_inter_toReal_le_sqrt_mul
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.gridOriginClusterSize_eq_tsum_indicator
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.tsum_pair_indicator_eq_gridOriginClusterSize_sq
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.tsum_measure_gridPairConnection_eq_expectedSecondClusterSize
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.gridExpectedSecondClusterSize_toReal_eq
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.gridExpectedSecondClusterSize_ne_top_of_summable
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.grid_pair_toReal_le_exponential_of_le_bernoulli
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.summable_nineBlockSecond_majorant
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.summable_grid_pairConnection_of_le_bernoulli
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.tsum_grid_pow_lvl
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.grid_secondConnectionMoment_le_closed_of_le_bernoulli
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.gridExpectedSecondClusterSize_ne_top_of_le_bernoulli
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.gridExpectedSecondClusterSize_toReal_le_closed_of_le_bernoulli
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.gridExpectedSecondClusterSize_le_ofReal_closed_of_le_bernoulli
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.summable_grid_pairConnection_bernoulli
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.grid_secondConnectionMoment_bernoulli_le_closed
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.summable_grid_pairConnection_sourceFKMeasure_of_squareNine
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.grid_secondConnectionMoment_sourceFKMeasure_le_closed
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.gridExpectedSecondClusterSize_sourceFKMeasure_ne_top
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.gridExpectedSecondClusterSize_sourceFKMeasure_toReal_le_closed
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.gridExpectedSecondClusterSize_sourceFKMeasure_le_ofReal_closed
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.summable_grid_pairConnection_sourceFKMeasure_half_711_3289
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.grid_secondConnectionMoment_sourceFKMeasure_half_711_3289
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineSecondMoment.gridExpectedSecondClusterSize_sourceFKMeasure_half_711_3289_ne_top
