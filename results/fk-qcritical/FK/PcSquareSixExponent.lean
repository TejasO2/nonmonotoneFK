import FK.PcSquareSix
import FK.ClassicalSubcriticalGt

/-!
# All-distance decay and finite susceptibility from the six-block estimate

The public `PcSquareSix` estimate only indexes distances `6*k+1`.  This module
fills in the other residue classes and sums the resulting connection bound over
the square lattice.  The source-law statements use the already proved upper
Bernoulli domination in the two non-Bernoulli regimes and the exact `q = 1`
identification; no new DLR or uniqueness assertion is made.
-/

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal unitInterval

namespace FK.PlaneTopology.OrdinaryPrimalSubcritical

open FK.PlaneTopology.GridFrontier
open FK.Configuration FK.InfiniteVolume FK.SourceUniqueness FK.PlaneTopology
open CurvatureVariance.Infra.Percolation

/-- The rate contracted by one six-step block. -/
noncomputable def sixBlockRate (p : unitInterval) : ℝ := 543 * (p : ℝ) ^ 6

/-- The per-distance geometric rate, as a real sixth root. -/
noncomputable def sixBlockDecay (p : unitInterval) : ℝ :=
  (sixBlockRate p) ^ ((6 : ℝ)⁻¹)

/-- The residue-independent prefactor.  The `max` also covers distance zero. -/
noncomputable def sixBlockPrefactor (p : unitInterval) : ℝ :=
  max 1 (4 * (p : ℝ) / sixBlockRate p)

lemma sixBlockRate_nonneg (p : unitInterval) : 0 ≤ sixBlockRate p := by
  exact mul_nonneg (by norm_num) (pow_nonneg p.2.1 6)

lemma sixBlockDecay_nonneg (p : unitInterval) : 0 ≤ sixBlockDecay p := by
  exact Real.rpow_nonneg (sixBlockRate_nonneg p) _

lemma sixBlockDecay_lt_one {p : unitInterval} (hp : sixBlockRate p < 1) :
    sixBlockDecay p < 1 := by
  exact Real.rpow_lt_one (sixBlockRate_nonneg p) hp (by norm_num)

lemma sixBlockRate_pos {p : unitInterval} (hp : 0 < (p : ℝ)) :
    0 < sixBlockRate p := by
  exact mul_pos (by norm_num) (pow_pos hp 6)

lemma sixBlockDecay_pos {p : unitInterval} (hp : 0 < (p : ℝ)) :
    0 < sixBlockDecay p := by
  exact Real.rpow_pos_of_pos (sixBlockRate_pos hp) _

lemma sixBlockDecay_pow_six (p : unitInterval) :
    sixBlockDecay p ^ 6 = sixBlockRate p := by
  exact Real.rpow_inv_natCast_pow (sixBlockRate_nonneg p) (by norm_num)

/-- Every positive distance is controlled by the preceding `6*k+1` block. -/
theorem grid_measure_armEvent_le_preceding_sixBlock (p : unitInterval)
    {n : ℕ} (hn : 1 ≤ n) :
    percolation gridGraph p (armEvent gridGraph FK.SquareLatticeStar.origin n) ≤
      (ENNReal.ofReal (p : ℝ) * 4) *
        ((543 : ENNReal) * (ENNReal.ofReal (p : ℝ)) ^ 6) ^ ((n - 1) / 6) := by
  have hnm : 6 * ((n - 1) / 6) + 1 ≤ n := by
    have hmod := Nat.mod_add_div (n - 1) 6
    have hpos := Nat.sub_add_cancel hn
    omega
  exact le_trans
    (measure_mono (armEvent_antitone FK.SquareLatticeStar.origin hnm))
    (grid_measure_armEvent_six_mul_add_one_le p ((n - 1) / 6))

/-- Real-probability form of the residue-uniform six-block bound. -/
theorem grid_measure_armEvent_toReal_le_preceding_sixBlock (p : unitInterval)
    {n : ℕ} (hn : 1 ≤ n) :
    (percolation gridGraph p
      (armEvent gridGraph FK.SquareLatticeStar.origin n)).toReal ≤
        ((p : ℝ) * 4) * (543 * (p : ℝ) ^ 6) ^ ((n - 1) / 6) := by
  have h := grid_measure_armEvent_le_preceding_sixBlock p hn
  have hrhs : ((ENNReal.ofReal (p : ℝ) * 4) *
      ((543 : ENNReal) * (ENNReal.ofReal (p : ℝ)) ^ 6) ^ ((n - 1) / 6)) ≠ ∞ := by
    finiteness
  have hreal := (ENNReal.toReal_le_toReal (measure_ne_top _ _) hrhs).2 h
  simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, p.2.1] using hreal

/-- Unit steps change the diamond level by at most one along a walk. -/
lemma lvl_le_lvl_add_walk_length {u v : GridV} (w : gridGraph.Walk u v) :
    lvl v ≤ lvl u + w.length := by
  induction w with
  | nil => simp
  | @cons a b c h w ih =>
      have hstep := lvl_adj h
      simp only [SimpleGraph.Walk.length_cons]
      omega

/-- Graph distance from the lattice origin dominates the diamond level. -/
lemma lvl_le_gridDist_origin (x : GridV) :
    lvl x ≤ gridGraph.dist FK.SquareLatticeStar.origin x := by
  obtain ⟨w, hw⟩ := FK.SquareLatticeStar.grid_connected.exists_walk_length_eq_dist
    FK.SquareLatticeStar.origin x
  have h := lvl_le_lvl_add_walk_length w
  rw [hw] at h
  simpa [FK.SquareLatticeStar.origin, lvl] using h

/-- The sixth-root rate gives an ordinary exponential bound at every distance,
including distance zero after enlarging the prefactor to at least one. -/
theorem grid_measure_armEvent_toReal_le_exponential {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : sixBlockRate p < 1) (n : ℕ) :
    (percolation gridGraph p
      (armEvent gridGraph FK.SquareLatticeStar.origin n)).toReal ≤
        sixBlockPrefactor p * sixBlockDecay p ^ n := by
  by_cases hn : n = 0
  · subst n
    simp only [armEvent_zero, measure_univ, ENNReal.toReal_one, pow_zero, mul_one]
    exact le_max_left _ _
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
    have hbase := grid_measure_armEvent_toReal_le_preceding_sixBlock p hn1
    let k : ℕ := (n - 1) / 6
    let j : ℕ := (n - 1) % 6
    have hdecomp : 6 * k + (j + 1) = n := by
      have hmod := Nat.mod_add_div (n - 1) 6
      have hsub := Nat.sub_add_cancel hn1
      dsimp [k, j]
      omega
    have hj : j + 1 ≤ 6 := by
      have := Nat.mod_lt (n - 1) (by norm_num : 0 < 6)
      dsimp [j]
      omega
    have hρ0 : 0 ≤ sixBlockDecay p := sixBlockDecay_nonneg p
    have hρ1 : sixBlockDecay p ≤ 1 := (sixBlockDecay_lt_one hp).le
    have hpow : sixBlockDecay p ^ 6 ≤ sixBlockDecay p ^ (j + 1) :=
      pow_le_pow_of_le_one hρ0 hρ1 hj
    have hnexp : sixBlockDecay p ^ n =
        sixBlockRate p ^ k * sixBlockDecay p ^ (j + 1) := by
      conv_lhs => rw [← hdecomp]
      rw [pow_add, pow_mul, sixBlockDecay_pow_six]
    have hpow' : sixBlockRate p ^ k * sixBlockRate p ≤
        sixBlockRate p ^ k * sixBlockDecay p ^ (j + 1) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sixBlockRate_nonneg p) k)
      simpa only [sixBlockDecay_pow_six] using hpow
    have hn_lower : sixBlockRate p ^ k * sixBlockRate p ≤ sixBlockDecay p ^ n := by
      rw [hnexp]
      exact hpow'
    have hrpos : 0 < sixBlockRate p := sixBlockRate_pos hp0
    have hfactor_nonneg : 0 ≤ 4 * (p : ℝ) / sixBlockRate p := by positivity
    calc
      (percolation gridGraph p
        (armEvent gridGraph FK.SquareLatticeStar.origin n)).toReal
          ≤ ((p : ℝ) * 4) * (543 * (p : ℝ) ^ 6) ^ ((n - 1) / 6) := hbase
      _ = (4 * (p : ℝ) / sixBlockRate p) *
          (sixBlockRate p ^ k * sixBlockRate p) := by
            dsimp [k, sixBlockRate]
            field_simp
      _ ≤ (4 * (p : ℝ) / sixBlockRate p) * sixBlockDecay p ^ n :=
        mul_le_mul_of_nonneg_left hn_lower hfactor_nonneg
      _ ≤ sixBlockPrefactor p * sixBlockDecay p ^ n := by
        exact mul_le_mul_of_nonneg_right (le_max_right _ _)
          (pow_nonneg hρ0 n)

/-- The event joining the origin to a specified lattice vertex. -/
def gridConnectionEvent (x : GridV) : Set (gridGraph.edgeSet → Bool) :=
  {ω | OpenConnected gridGraph ω Set.univ FK.SquareLatticeStar.origin x}

/-- A point-to-point connection at level `n` is contained in the arm at `n`. -/
lemma grid_openConnected_subset_armEvent (x : GridV) :
    gridConnectionEvent x ⊆ armEvent gridGraph FK.SquareLatticeStar.origin (lvl x) := by
  intro ω hω
  exact ⟨x, lvl_le_gridDist_origin x, hω⟩

/-- Point-to-point exponential decay in the ordinary Bernoulli model. -/
theorem grid_connection_toReal_le_exponential {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : sixBlockRate p < 1) (x : GridV) :
    (percolation gridGraph p (gridConnectionEvent x)).toReal ≤
      sixBlockPrefactor p * sixBlockDecay p ^ (lvl x) := by
  have hmono : percolation gridGraph p (gridConnectionEvent x) ≤
      percolation gridGraph p (armEvent gridGraph FK.SquareLatticeStar.origin (lvl x)) :=
    measure_mono (grid_openConnected_subset_armEvent x)
  have hreal := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (measure_ne_top _ _)).2 hmono
  exact hreal.trans (grid_measure_armEvent_toReal_le_exponential hp0 hp (lvl x))

lemma summable_pow_natAbs {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun z : ℤ => ρ ^ z.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using summable_geometric_of_lt_one hρ0 hρ1
  · simpa using summable_geometric_of_lt_one hρ0 hρ1

/-- The geometric majorant indexed by the diamond level is summable on `ℤ²`. -/
lemma summable_grid_pow_lvl {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun x : GridV => ρ ^ (lvl x)) := by
  have hz := summable_pow_natAbs hρ0 hρ1
  have hprod : Summable (fun x : GridV => ρ ^ x.1.natAbs * ρ ^ x.2.natAbs) := by
    refine (summable_prod_of_nonneg (f := fun x : GridV =>
      ρ ^ x.1.natAbs * ρ ^ x.2.natAbs) (by
        intro x
        exact mul_nonneg (pow_nonneg hρ0 x.1.natAbs) (pow_nonneg hρ0 x.2.natAbs))).2 ?_
    constructor
    · intro a
      exact hz.mul_left (ρ ^ a.natAbs)
    · have hright := hz.mul_right (∑' b : ℤ, ρ ^ b.natAbs)
      convert hright using 1
      ext a
      change (∑' y : ℤ, ρ ^ a.natAbs * ρ ^ y.natAbs) = _
      rw [tsum_mul_left]
  simpa only [lvl, pow_add] using hprod

lemma summable_sixBlock_majorant {p : unitInterval}
    (hp : sixBlockRate p < 1) :
    Summable (fun x : GridV => sixBlockPrefactor p * sixBlockDecay p ^ (lvl x)) :=
  (summable_grid_pow_lvl (sixBlockDecay_nonneg p) (sixBlockDecay_lt_one hp)).mul_left _

/-- The ordinary square-lattice susceptibility series is finite throughout the
strict six-block window. -/
theorem summable_grid_connection_bernoulli_of_squareSix {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : sixBlockRate p < 1) :
    Summable (fun x : GridV => (percolation gridGraph p
      (gridConnectionEvent x)).toReal) := by
  apply Summable.of_nonneg_of_le
    (fun x => by positivity) (fun x => grid_connection_toReal_le_exponential hp0 hp x)
    (summable_sixBlock_majorant hp)

/-- An explicit majorant for the total point-to-point susceptibility mass. -/
theorem grid_susceptibility_bernoulli_le {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : sixBlockRate p < 1) :
    (∑' x : GridV, (percolation gridGraph p (gridConnectionEvent x)).toReal) ≤
      sixBlockPrefactor p * (∑' z : ℤ, sixBlockDecay p ^ z.natAbs) *
        (∑' z : ℤ, sixBlockDecay p ^ z.natAbs) := by
  have hconn := summable_grid_connection_bernoulli_of_squareSix hp0 hp
  have hmajor := summable_sixBlock_majorant hp
  have hsum := hconn.tsum_le_tsum (fun x => grid_connection_toReal_le_exponential hp0 hp x)
    hmajor
  have heval : (∑' x : GridV, sixBlockPrefactor p * sixBlockDecay p ^ (lvl x)) =
      sixBlockPrefactor p * (∑' z : ℤ, sixBlockDecay p ^ z.natAbs) *
        (∑' z : ℤ, sixBlockDecay p ^ z.natAbs) := by
    rw [tsum_mul_left]
    have hρ0 := sixBlockDecay_nonneg p
    have hρ1 := sixBlockDecay_lt_one hp
    have hprod : Summable (fun x : GridV =>
        sixBlockDecay p ^ x.1.natAbs * sixBlockDecay p ^ x.2.natAbs) := by
      simpa only [lvl, pow_add] using summable_grid_pow_lvl hρ0 hρ1
    have hgrid : Summable (fun x : GridV => sixBlockDecay p ^ (lvl x)) :=
      summable_grid_pow_lvl hρ0 hρ1
    rw [show (∑' x : GridV, sixBlockDecay p ^ (lvl x)) =
        (∑' a : ℤ, ∑' b : ℤ, sixBlockDecay p ^ a.natAbs * sixBlockDecay p ^ b.natAbs) by
      simpa only [lvl, pow_add] using hprod.tsum_prod]
    simp only [tsum_mul_left]
    rw [tsum_mul_right]
    exact (mul_assoc _ _ _).symm
  exact hsum.trans_eq heval

/-- The pointwise exponential estimate transports across any inequality with
the upper Bernoulli connection probabilities. -/
theorem grid_connection_toReal_le_exponential_of_le_bernoulli {p : unitInterval}
    {μ : ProbabilityMeasure (gridGraph.edgeSet → Bool)}
    (hp0 : 0 < (p : ℝ)) (hp : sixBlockRate p < 1)
    (hbound : ∀ x : GridV, (μ : Measure (gridGraph.edgeSet → Bool))
      (gridConnectionEvent x) ≤ percolation gridGraph p (gridConnectionEvent x))
    (x : GridV) :
    ((μ : Measure (gridGraph.edgeSet → Bool)) (gridConnectionEvent x)).toReal ≤
      sixBlockPrefactor p * sixBlockDecay p ^ (lvl x) := by
  have hreal := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (measure_ne_top _ _)).2 (hbound x)
  exact hreal.trans (grid_connection_toReal_le_exponential hp0 hp x)

/-- Any actual probability law whose connection probabilities are bounded by
those of the upper Bernoulli model inherits finite susceptibility. -/
theorem summable_grid_connection_of_le_bernoulli {p : unitInterval}
    {μ : ProbabilityMeasure (gridGraph.edgeSet → Bool)}
    (hp0 : 0 < (p : ℝ)) (hp : sixBlockRate p < 1)
    (hbound : ∀ x : GridV, (μ : Measure (gridGraph.edgeSet → Bool))
      (gridConnectionEvent x) ≤ percolation gridGraph p (gridConnectionEvent x)) :
    Summable (fun x : GridV => ((μ : Measure (gridGraph.edgeSet → Bool))
      (gridConnectionEvent x)).toReal) := by
  apply Summable.of_nonneg_of_le (fun x => by positivity) ?_
    (summable_sixBlock_majorant hp)
  intro x
  exact grid_connection_toReal_le_exponential_of_le_bernoulli hp0 hp hbound x

/-- The literal ordinary upper Bernoulli law bounds every source-law
connection probability, uniformly for all positive `q` and interior `p`. -/
theorem sourceFKMeasure_connection_le_upper_bernoulli
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) (x : GridV) :
    (μ : Measure (Configuration gridGraph.edgeSet)) (gridConnectionEvent x) ≤
      percolation gridGraph (FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
        (FK.Exploration.FKCoupling.upperRateNN q p)
        (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le))
        (gridConnectionEvent x) := by
  rcases lt_trichotomy q 1 with hq1 | rfl | hq1
  · let e₀ : gridGraph.edgeSet := FK.SquareLatticeStar.axisDoubleRay.edge 0
    have hdom := FK.ClassicalSubcritical.globalBernoulli_dominates_sourceFKMeasure_q_lt_one
      hq hp0 hp1 hq1 e₀ hμ
    exact FK.EssentialWindow.measure_le_of_stochasticallyDominates hdom
      (measurableSet_openConnected _ _ _) (isUpperSet_openConnected _ _ _)
  · let B : ProbabilityMeasure (Configuration gridGraph.edgeSet) :=
      FK.InfiniteVolume.QOne.bernoulliConst (E := gridGraph.edgeSet) p hp1.le
    have hset := FK.ClassicalSubcritical.sourceFKMeasures_q_one_eq_bernoulliConst
      (G := gridGraph) hp1.le
    have hmem : μ ∈ ({B} : Set (ProbabilityMeasure (Configuration gridGraph.edgeSet))) := by
      rw [← hset]
      exact hμ
    have heq : μ = B := Set.mem_singleton_iff.mp hmem
    subst μ
    change percolation gridGraph (FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN p hp1.le)
      (gridConnectionEvent x) ≤ _
    simp only [FK.ClassicalSubcritical.upperRateNN_q_one hp1.le]
    exact le_rfl
  · let e₀ : gridGraph.edgeSet := FK.SquareLatticeStar.axisDoubleRay.edge 0
    have hdom := FK.ClassicalSubcriticalGt.globalUpper_dominates_sourceFKMeasures_of_one_lt_q
      hp0 hp1 hq1 e₀ hμ
    exact FK.EssentialWindow.measure_le_of_stochasticallyDominates hdom
      (measurableSet_openConnected _ _ _) (isUpperSet_openConnected _ _ _)

/-- Every actual source-FK connection probability has the explicit per-distance
exponential upper bound in the strict six-block window. -/
theorem grid_connection_sourceFKMeasure_toReal_le_exponential
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hup6 : 543 * (FK.Exploration.FKCoupling.upperRateNN q p : ℝ) ^ 6 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) (x : GridV) :
    ((μ : Measure (Configuration gridGraph.edgeSet)) (gridConnectionEvent x)).toReal ≤
      let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
        (FK.Exploration.FKCoupling.upperRateNN q p)
        (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le)
      sixBlockPrefactor s * sixBlockDecay s ^ (lvl x) := by
  let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
    (FK.Exploration.FKCoupling.upperRateNN q p)
    (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le)
  have hs0 : 0 < (s : ℝ) := by
    dsimp [s, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN]
    exact_mod_cast FK.Exploration.FKCoupling.upperRateNN_pos hp0
  have hs : sixBlockRate s < 1 := by
    simpa [s, sixBlockRate, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN] using hup6
  exact grid_connection_toReal_le_exponential_of_le_bernoulli (p := s) hs0 hs
    (fun y => sourceFKMeasure_connection_le_upper_bernoulli hq hp0 hp1 hμ y) x

/-- Every actual square-grid source-FK law has finite origin susceptibility in
the strict six-block upper-rate window.  For `q ≠ 1` this is transported via
the literal upper Bernoulli domination; at `q = 1` the source family is exactly
the Bernoulli product. -/
theorem summable_grid_connection_sourceFKMeasure_of_squareSix
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hup6 : 543 * (FK.Exploration.FKCoupling.upperRateNN q p : ℝ) ^ 6 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    Summable (fun x : GridV => ((μ : Measure (Configuration gridGraph.edgeSet))
      (gridConnectionEvent x)).toReal) := by
  let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
    (FK.Exploration.FKCoupling.upperRateNN q p)
    (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le)
  have hs0 : 0 < (s : ℝ) := by
    dsimp [s, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN]
    exact_mod_cast FK.Exploration.FKCoupling.upperRateNN_pos hp0
  have hs : sixBlockRate s < 1 := by
    simpa [s, sixBlockRate, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN] using hup6
  rcases lt_trichotomy q 1 with hq1 | rfl | hq1
  · apply summable_grid_connection_of_le_bernoulli (p := s) hs0 hs
    intro x
    let e₀ : gridGraph.edgeSet := FK.SquareLatticeStar.axisDoubleRay.edge 0
    have hdom := FK.ClassicalSubcritical.globalBernoulli_dominates_sourceFKMeasure_q_lt_one
      hq hp0 hp1 hq1 e₀ hμ
    exact FK.EssentialWindow.measure_le_of_stochasticallyDominates hdom
      (measurableSet_openConnected _ _ _) (isUpperSet_openConnected _ _ _)
  · let B : ProbabilityMeasure (Configuration gridGraph.edgeSet) :=
      FK.InfiniteVolume.QOne.bernoulliConst (E := gridGraph.edgeSet) p hp1.le
    have hset := FK.ClassicalSubcritical.sourceFKMeasures_q_one_eq_bernoulliConst
      (G := gridGraph) hp1.le
    have hmem : μ ∈ ({B} : Set (ProbabilityMeasure (Configuration gridGraph.edgeSet))) := by
      rw [← hset]
      exact hμ
    have heq : μ = B := Set.mem_singleton_iff.mp hmem
    subst μ
    let pI : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN p hp1.le
    have hp0I : 0 < (pI : ℝ) := by
      dsimp [pI, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN]
      exact_mod_cast hp0
    have hsI : sixBlockRate pI < 1 := by
      rw [FK.ClassicalSubcritical.upperRateNN_q_one hp1.le] at hup6
      simpa [pI, sixBlockRate, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN] using hup6
    change Summable (fun x : GridV =>
      (percolation gridGraph pI (gridConnectionEvent x)).toReal)
    exact summable_grid_connection_bernoulli_of_squareSix hp0I hsI
  · apply summable_grid_connection_of_le_bernoulli (p := s) hs0 hs
    intro x
    let e₀ : gridGraph.edgeSet := FK.SquareLatticeStar.axisDoubleRay.edge 0
    have hdom := FK.ClassicalSubcriticalGt.globalUpper_dominates_sourceFKMeasures_of_one_lt_q
      hp0 hp1 hq1 e₀ hμ
    exact FK.EssentialWindow.measure_le_of_stochasticallyDominates hdom
      (measurableSet_openConnected _ _ _) (isUpperSet_openConnected _ _ _)

/-- The same explicit geometric majorant bounds the total susceptibility of
every actual source-FK law in the six-block window. -/
theorem grid_susceptibility_sourceFKMeasure_le
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hup6 : 543 * (FK.Exploration.FKCoupling.upperRateNN q p : ℝ) ^ 6 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    (∑' x : GridV, ((μ : Measure (Configuration gridGraph.edgeSet))
      (gridConnectionEvent x)).toReal) ≤
      let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
        (FK.Exploration.FKCoupling.upperRateNN q p)
        (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le)
      sixBlockPrefactor s * (∑' z : ℤ, sixBlockDecay s ^ z.natAbs) *
        (∑' z : ℤ, sixBlockDecay s ^ z.natAbs) := by
  let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
    (FK.Exploration.FKCoupling.upperRateNN q p)
    (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le)
  have hs0 : 0 < (s : ℝ) := by
    dsimp [s, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN]
    exact_mod_cast FK.Exploration.FKCoupling.upperRateNN_pos hp0
  have hs : sixBlockRate s < 1 := by
    simpa [s, sixBlockRate, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN] using hup6
  have hsource := summable_grid_connection_sourceFKMeasure_of_squareSix hq hp0 hp1 hup6 hμ
  have hbernoulli := summable_grid_connection_bernoulli_of_squareSix (p := s) hs0 hs
  have hle : (∑' x : GridV, ((μ : Measure (Configuration gridGraph.edgeSet))
      (gridConnectionEvent x)).toReal) ≤
      ∑' x : GridV, (percolation gridGraph s (gridConnectionEvent x)).toReal := by
    apply hsource.tsum_le_tsum _ hbernoulli
    intro x
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2
      (sourceFKMeasure_connection_le_upper_bernoulli hq hp0 hp1 hμ x)
  exact hle.trans (grid_susceptibility_bernoulli_le hs0 hs)

end FK.PlaneTopology.OrdinaryPrimalSubcritical

#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.grid_measure_armEvent_le_preceding_sixBlock
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.grid_measure_armEvent_toReal_le_preceding_sixBlock
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.lvl_le_gridDist_origin
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.grid_measure_armEvent_toReal_le_exponential
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.grid_connection_toReal_le_exponential
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.summable_grid_pow_lvl
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.summable_grid_connection_bernoulli_of_squareSix
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.grid_susceptibility_bernoulli_le
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.sourceFKMeasure_connection_le_upper_bernoulli
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.grid_connection_sourceFKMeasure_toReal_le_exponential
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.summable_grid_connection_sourceFKMeasure_of_squareSix
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.grid_susceptibility_sourceFKMeasure_le
