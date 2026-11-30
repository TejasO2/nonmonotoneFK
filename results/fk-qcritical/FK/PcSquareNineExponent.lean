import FK.PcSquareNine
import FK.ClassicalSubcriticalGt

/-!
# All-distance decay and finite susceptibility from the nine-block estimate

The public `PcSquareNine` estimate only indexes distances `9*k+1`.  This module
fills in the other residue classes and sums the resulting connection bound over
the square lattice.  The source-law statements use the already proved upper
Bernoulli domination in the two non-Bernoulli regimes and the exact `q = 1`
identification; no new DLR or uniqueness assertion is made.
-/

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal unitInterval

namespace FK.PlaneTopology.OrdinaryPrimalSubcritical

/- The nine-block theory is nested to avoid collisions with the analogous
eight-block geometric and connection declarations when both modules are imported. -/
namespace SquareNineExponent

open FK.PlaneTopology.GridFrontier
open FK.Configuration FK.InfiniteVolume FK.SourceUniqueness FK.PlaneTopology
open CurvatureVariance.Infra.Percolation

/-- The rate contracted by one nine-step block. -/
noncomputable def nineBlockRate (p : unitInterval) : ℝ := 11025 * (p : ℝ) ^ 9

/-- The per-distance geometric rate, as a real ninth root. -/
noncomputable def nineBlockDecay (p : unitInterval) : ℝ :=
  (nineBlockRate p) ^ ((9 : ℝ)⁻¹)

/-- The residue-independent prefactor.  The `max` also covers distance zero. -/
noncomputable def nineBlockPrefactor (p : unitInterval) : ℝ :=
  max 1 (4 * (p : ℝ) / nineBlockRate p)

lemma nineBlockRate_nonneg (p : unitInterval) : 0 ≤ nineBlockRate p := by
  exact mul_nonneg (by norm_num) (pow_nonneg p.2.1 9)

lemma nineBlockDecay_nonneg (p : unitInterval) : 0 ≤ nineBlockDecay p := by
  exact Real.rpow_nonneg (nineBlockRate_nonneg p) _

lemma nineBlockDecay_lt_one {p : unitInterval} (hp : nineBlockRate p < 1) :
    nineBlockDecay p < 1 := by
  exact Real.rpow_lt_one (nineBlockRate_nonneg p) hp (by norm_num)

lemma nineBlockRate_pos {p : unitInterval} (hp : 0 < (p : ℝ)) :
    0 < nineBlockRate p := by
  exact mul_pos (by norm_num) (pow_pos hp 9)

lemma nineBlockDecay_pos {p : unitInterval} (hp : 0 < (p : ℝ)) :
    0 < nineBlockDecay p := by
  exact Real.rpow_pos_of_pos (nineBlockRate_pos hp) _

lemma nineBlockDecay_pow_nine (p : unitInterval) :
    nineBlockDecay p ^ 9 = nineBlockRate p := by
  exact Real.rpow_inv_natCast_pow (nineBlockRate_nonneg p) (by norm_num)

/-- Every positive distance is controlled by the preceding `9*k+1` block. -/
theorem grid_measure_armEvent_le_preceding_nineBlock (p : unitInterval)
    {n : ℕ} (hn : 1 ≤ n) :
    percolation gridGraph p (armEvent gridGraph FK.SquareLatticeStar.origin n) ≤
      (ENNReal.ofReal (p : ℝ) * 4) *
        ((11025 : ENNReal) * (ENNReal.ofReal (p : ℝ)) ^ 9) ^ ((n - 1) / 9) := by
  have hnm : 9 * ((n - 1) / 9) + 1 ≤ n := by
    have hmod := Nat.mod_add_div (n - 1) 9
    have hpos := Nat.sub_add_cancel hn
    omega
  exact le_trans
    (measure_mono (armEvent_antitone FK.SquareLatticeStar.origin hnm))
    (grid_measure_armEvent_nine_mul_add_one_le p ((n - 1) / 9))

/-- Real-probability form of the residue-uniform nine-block bound. -/
theorem grid_measure_armEvent_toReal_le_preceding_nineBlock (p : unitInterval)
    {n : ℕ} (hn : 1 ≤ n) :
    (percolation gridGraph p
      (armEvent gridGraph FK.SquareLatticeStar.origin n)).toReal ≤
        ((p : ℝ) * 4) * (11025 * (p : ℝ) ^ 9) ^ ((n - 1) / 9) := by
  have h := grid_measure_armEvent_le_preceding_nineBlock p hn
  have hrhs : ((ENNReal.ofReal (p : ℝ) * 4) *
      ((11025 : ENNReal) * (ENNReal.ofReal (p : ℝ)) ^ 9) ^ ((n - 1) / 9)) ≠ ∞ := by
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

/-- The ninth-root rate gives an ordinary exponential bound at every distance,
including distance zero after enlarging the prefactor to at least one. -/
theorem grid_measure_armEvent_toReal_le_exponential {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : nineBlockRate p < 1) (n : ℕ) :
    (percolation gridGraph p
      (armEvent gridGraph FK.SquareLatticeStar.origin n)).toReal ≤
        nineBlockPrefactor p * nineBlockDecay p ^ n := by
  by_cases hn : n = 0
  · subst n
    simp only [armEvent_zero, measure_univ, ENNReal.toReal_one, pow_zero, mul_one]
    exact le_max_left _ _
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
    have hbase := grid_measure_armEvent_toReal_le_preceding_nineBlock p hn1
    let k : ℕ := (n - 1) / 9
    let j : ℕ := (n - 1) % 9
    have hdecomp : 9 * k + (j + 1) = n := by
      have hmod := Nat.mod_add_div (n - 1) 9
      have hsub := Nat.sub_add_cancel hn1
      dsimp [k, j]
      omega
    have hj : j + 1 ≤ 9 := by
      have := Nat.mod_lt (n - 1) (by norm_num : 0 < 9)
      dsimp [j]
      omega
    have hρ0 : 0 ≤ nineBlockDecay p := nineBlockDecay_nonneg p
    have hρ1 : nineBlockDecay p ≤ 1 := (nineBlockDecay_lt_one hp).le
    have hpow : nineBlockDecay p ^ 9 ≤ nineBlockDecay p ^ (j + 1) :=
      pow_le_pow_of_le_one hρ0 hρ1 hj
    have hnexp : nineBlockDecay p ^ n =
        nineBlockRate p ^ k * nineBlockDecay p ^ (j + 1) := by
      conv_lhs => rw [← hdecomp]
      rw [pow_add, pow_mul, nineBlockDecay_pow_nine]
    have hpow' : nineBlockRate p ^ k * nineBlockRate p ≤
        nineBlockRate p ^ k * nineBlockDecay p ^ (j + 1) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (nineBlockRate_nonneg p) k)
      simpa only [nineBlockDecay_pow_nine] using hpow
    have hn_lower : nineBlockRate p ^ k * nineBlockRate p ≤ nineBlockDecay p ^ n := by
      rw [hnexp]
      exact hpow'
    have hrpos : 0 < nineBlockRate p := nineBlockRate_pos hp0
    have hfactor_nonneg : 0 ≤ 4 * (p : ℝ) / nineBlockRate p := by positivity
    calc
      (percolation gridGraph p
        (armEvent gridGraph FK.SquareLatticeStar.origin n)).toReal
          ≤ ((p : ℝ) * 4) * (11025 * (p : ℝ) ^ 9) ^ ((n - 1) / 9) := hbase
      _ = (4 * (p : ℝ) / nineBlockRate p) *
          (nineBlockRate p ^ k * nineBlockRate p) := by
            dsimp [k, nineBlockRate]
            field_simp
      _ ≤ (4 * (p : ℝ) / nineBlockRate p) * nineBlockDecay p ^ n :=
        mul_le_mul_of_nonneg_left hn_lower hfactor_nonneg
      _ ≤ nineBlockPrefactor p * nineBlockDecay p ^ n := by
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
    (hp0 : 0 < (p : ℝ)) (hp : nineBlockRate p < 1) (x : GridV) :
    (percolation gridGraph p (gridConnectionEvent x)).toReal ≤
      nineBlockPrefactor p * nineBlockDecay p ^ (lvl x) := by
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

/-- The two-sided integer geometric series has the usual closed form.  The
function argument to `HasSum.of_nat_of_neg` is explicit to keep elaboration
within default heartbeats. -/
lemma tsum_int_pow_natAbs {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' z : ℤ, ρ ^ z.natAbs) = (1 + ρ) / (1 - ρ) := by
  have hnat : HasSum (fun n : ℕ => ρ ^ n) ((1 - ρ)⁻¹) := by
    rw [← tsum_geometric_of_lt_one hρ0 hρ1]
    exact (summable_geometric_of_lt_one hρ0 hρ1).hasSum
  have hpos : HasSum (fun n : ℕ => ρ ^ (n : ℤ).natAbs) ((1 - ρ)⁻¹) := by
    simpa using hnat
  have hneg : HasSum (fun n : ℕ => ρ ^ (-(n : ℤ)).natAbs) ((1 - ρ)⁻¹) := by
    simpa using hnat
  have h := HasSum.of_nat_of_neg (f := fun z : ℤ => ρ ^ z.natAbs) hpos hneg
  rw [h.tsum_eq]
  simp only [Int.natAbs_zero, pow_zero]
  have hne : 1 - ρ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hρ1)
  field_simp [hne]
  ring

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

lemma summable_nineBlock_majorant {p : unitInterval}
    (hp : nineBlockRate p < 1) :
    Summable (fun x : GridV => nineBlockPrefactor p * nineBlockDecay p ^ (lvl x)) :=
  (summable_grid_pow_lvl (nineBlockDecay_nonneg p) (nineBlockDecay_lt_one hp)).mul_left _

/-- The ordinary square-lattice susceptibility series is finite throughout the
strict nine-block window. -/
theorem summable_grid_connection_bernoulli_of_squareNine {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : nineBlockRate p < 1) :
    Summable (fun x : GridV => (percolation gridGraph p
      (gridConnectionEvent x)).toReal) := by
  apply Summable.of_nonneg_of_le
    (fun x => by positivity) (fun x => grid_connection_toReal_le_exponential hp0 hp x)
    (summable_nineBlock_majorant hp)

/-- An explicit majorant for the total point-to-point susceptibility mass. -/
theorem grid_susceptibility_bernoulli_le {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : nineBlockRate p < 1) :
    (∑' x : GridV, (percolation gridGraph p (gridConnectionEvent x)).toReal) ≤
      nineBlockPrefactor p * (∑' z : ℤ, nineBlockDecay p ^ z.natAbs) *
        (∑' z : ℤ, nineBlockDecay p ^ z.natAbs) := by
  have hconn := summable_grid_connection_bernoulli_of_squareNine hp0 hp
  have hmajor := summable_nineBlock_majorant hp
  have hsum := hconn.tsum_le_tsum (fun x => grid_connection_toReal_le_exponential hp0 hp x)
    hmajor
  have heval : (∑' x : GridV, nineBlockPrefactor p * nineBlockDecay p ^ (lvl x)) =
      nineBlockPrefactor p * (∑' z : ℤ, nineBlockDecay p ^ z.natAbs) *
        (∑' z : ℤ, nineBlockDecay p ^ z.natAbs) := by
    rw [tsum_mul_left]
    have hρ0 := nineBlockDecay_nonneg p
    have hρ1 := nineBlockDecay_lt_one hp
    have hprod : Summable (fun x : GridV =>
        nineBlockDecay p ^ x.1.natAbs * nineBlockDecay p ^ x.2.natAbs) := by
      simpa only [lvl, pow_add] using summable_grid_pow_lvl hρ0 hρ1
    have hgrid : Summable (fun x : GridV => nineBlockDecay p ^ (lvl x)) :=
      summable_grid_pow_lvl hρ0 hρ1
    rw [show (∑' x : GridV, nineBlockDecay p ^ (lvl x)) =
        (∑' a : ℤ, ∑' b : ℤ, nineBlockDecay p ^ a.natAbs * nineBlockDecay p ^ b.natAbs) by
      simpa only [lvl, pow_add] using hprod.tsum_prod]
    simp only [tsum_mul_left]
    rw [tsum_mul_right]
    exact (mul_assoc _ _ _).symm
  exact hsum.trans_eq heval

/-- The pointwise exponential estimate transports across any inequality with
the upper Bernoulli connection probabilities. -/
theorem grid_connection_toReal_le_exponential_of_le_bernoulli {p : unitInterval}
    {μ : ProbabilityMeasure (gridGraph.edgeSet → Bool)}
    (hp0 : 0 < (p : ℝ)) (hp : nineBlockRate p < 1)
    (hbound : ∀ x : GridV, (μ : Measure (gridGraph.edgeSet → Bool))
      (gridConnectionEvent x) ≤ percolation gridGraph p (gridConnectionEvent x))
    (x : GridV) :
    ((μ : Measure (gridGraph.edgeSet → Bool)) (gridConnectionEvent x)).toReal ≤
      nineBlockPrefactor p * nineBlockDecay p ^ (lvl x) := by
  have hreal := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (measure_ne_top _ _)).2 (hbound x)
  exact hreal.trans (grid_connection_toReal_le_exponential hp0 hp x)

/-- Any actual probability law whose connection probabilities are bounded by
those of the upper Bernoulli model inherits finite susceptibility. -/
theorem summable_grid_connection_of_le_bernoulli {p : unitInterval}
    {μ : ProbabilityMeasure (gridGraph.edgeSet → Bool)}
    (hp0 : 0 < (p : ℝ)) (hp : nineBlockRate p < 1)
    (hbound : ∀ x : GridV, (μ : Measure (gridGraph.edgeSet → Bool))
      (gridConnectionEvent x) ≤ percolation gridGraph p (gridConnectionEvent x)) :
    Summable (fun x : GridV => ((μ : Measure (gridGraph.edgeSet → Bool))
      (gridConnectionEvent x)).toReal) := by
  apply Summable.of_nonneg_of_le (fun x => by positivity) ?_
    (summable_nineBlock_majorant hp)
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
exponential upper bound in the strict nine-block window. -/
theorem grid_connection_sourceFKMeasure_toReal_le_exponential_of_squareNine
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hup9 : 11025 * (FK.Exploration.FKCoupling.upperRateNN q p : ℝ) ^ 9 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) (x : GridV) :
    ((μ : Measure (Configuration gridGraph.edgeSet)) (gridConnectionEvent x)).toReal ≤
      let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
        (FK.Exploration.FKCoupling.upperRateNN q p)
        (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le)
      nineBlockPrefactor s * nineBlockDecay s ^ (lvl x) := by
  let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
    (FK.Exploration.FKCoupling.upperRateNN q p)
    (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le)
  have hs0 : 0 < (s : ℝ) := by
    dsimp [s, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN]
    exact_mod_cast FK.Exploration.FKCoupling.upperRateNN_pos hp0
  have hs : nineBlockRate s < 1 := by
    simpa [s, nineBlockRate, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN] using hup9
  exact grid_connection_toReal_le_exponential_of_le_bernoulli (p := s) hs0 hs
    (fun y => sourceFKMeasure_connection_le_upper_bernoulli hq hp0 hp1 hμ y) x

/-- Every actual square-grid source-FK law has finite origin susceptibility in
the strict nine-block upper-rate window.  For `q ≠ 1` this is transported via
the literal upper Bernoulli domination; at `q = 1` the source family is exactly
the Bernoulli product. -/
theorem summable_grid_connection_sourceFKMeasure_of_squareNine
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hup9 : 11025 * (FK.Exploration.FKCoupling.upperRateNN q p : ℝ) ^ 9 < 1)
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
  have hs : nineBlockRate s < 1 := by
    simpa [s, nineBlockRate, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN] using hup9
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
    have hsI : nineBlockRate pI < 1 := by
      rw [FK.ClassicalSubcritical.upperRateNN_q_one hp1.le] at hup9
      simpa [pI, nineBlockRate, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN] using hup9
    change Summable (fun x : GridV =>
      (percolation gridGraph pI (gridConnectionEvent x)).toReal)
    exact summable_grid_connection_bernoulli_of_squareNine hp0I hsI
  · apply summable_grid_connection_of_le_bernoulli (p := s) hs0 hs
    intro x
    let e₀ : gridGraph.edgeSet := FK.SquareLatticeStar.axisDoubleRay.edge 0
    have hdom := FK.ClassicalSubcriticalGt.globalUpper_dominates_sourceFKMeasures_of_one_lt_q
      hp0 hp1 hq1 e₀ hμ
    exact FK.EssentialWindow.measure_le_of_stochasticallyDominates hdom
      (measurableSet_openConnected _ _ _) (isUpperSet_openConnected _ _ _)

/-- The same explicit geometric majorant bounds the total susceptibility of
every actual source-FK law in the nine-block window. -/
theorem grid_susceptibility_sourceFKMeasure_le_of_squareNine
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hup9 : 11025 * (FK.Exploration.FKCoupling.upperRateNN q p : ℝ) ^ 9 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    (∑' x : GridV, ((μ : Measure (Configuration gridGraph.edgeSet))
      (gridConnectionEvent x)).toReal) ≤
      let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
        (FK.Exploration.FKCoupling.upperRateNN q p)
        (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le)
      nineBlockPrefactor s * (∑' z : ℤ, nineBlockDecay s ^ z.natAbs) *
        (∑' z : ℤ, nineBlockDecay s ^ z.natAbs) := by
  let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
    (FK.Exploration.FKCoupling.upperRateNN q p)
    (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le)
  have hs0 : 0 < (s : ℝ) := by
    dsimp [s, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN]
    exact_mod_cast FK.Exploration.FKCoupling.upperRateNN_pos hp0
  have hs : nineBlockRate s < 1 := by
    simpa [s, nineBlockRate, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN] using hup9
  have hsource := summable_grid_connection_sourceFKMeasure_of_squareNine hq hp0 hp1 hup9 hμ
  have hbernoulli := summable_grid_connection_bernoulli_of_squareNine (p := s) hs0 hs
  have hle : (∑' x : GridV, ((μ : Measure (Configuration gridGraph.edgeSet))
      (gridConnectionEvent x)).toReal) ≤
      ∑' x : GridV, (percolation gridGraph s (gridConnectionEvent x)).toReal := by
    apply hsource.tsum_le_tsum _ hbernoulli
    intro x
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2
      (sourceFKMeasure_connection_le_upper_bernoulli hq hp0 hp1 hμ x)
  exact hle.trans (grid_susceptibility_bernoulli_le hs0 hs)

/-- Closed-form evaluation of the nine-block Bernoulli susceptibility
majorant.  The product is the square of the factor `(1 + ρ) / (1 - ρ)`. -/
theorem grid_susceptibility_bernoulli_le_closed {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : nineBlockRate p < 1) :
    (∑' x : GridV, (percolation gridGraph p (gridConnectionEvent x)).toReal) ≤
      nineBlockPrefactor p *
        ((1 + nineBlockDecay p) / (1 - nineBlockDecay p)) *
        ((1 + nineBlockDecay p) / (1 - nineBlockDecay p)) := by
  have hgeom := tsum_int_pow_natAbs (nineBlockDecay_nonneg p)
    (nineBlockDecay_lt_one hp)
  simpa only [hgeom] using grid_susceptibility_bernoulli_le hp0 hp

/-- Closed-form susceptibility majorant for every actual source-FK law in the
strict nine-block upper-rate window. -/
theorem grid_susceptibility_sourceFKMeasure_le_closed
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hup9 : 11025 * (FK.Exploration.FKCoupling.upperRateNN q p : ℝ) ^ 9 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    (∑' x : GridV, ((μ : Measure (gridGraph.edgeSet → Bool))
      (gridConnectionEvent x)).toReal) ≤
      let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
        (FK.Exploration.FKCoupling.upperRateNN q p)
        (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le)
      nineBlockPrefactor s *
        ((1 + nineBlockDecay s) / (1 - nineBlockDecay s)) *
        ((1 + nineBlockDecay s) / (1 - nineBlockDecay s)) := by
  let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
    (FK.Exploration.FKCoupling.upperRateNN q p)
    (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le)
  have hs : nineBlockRate s < 1 := by
    simpa [s, nineBlockRate, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN] using hup9
  have hgeom := tsum_int_pow_natAbs (nineBlockDecay_nonneg s)
    (nineBlockDecay_lt_one hs)
  have hbound :=
    grid_susceptibility_sourceFKMeasure_le_of_squareNine hq hp0 hp1 hup9 hμ
  change _ ≤ nineBlockPrefactor s * (∑' z : ℤ, nineBlockDecay s ^ z.natAbs) *
    (∑' z : ℤ, nineBlockDecay s ^ z.natAbs) at hbound
  change _ ≤ nineBlockPrefactor s *
    ((1 + nineBlockDecay s) / (1 - nineBlockDecay s)) *
    ((1 + nineBlockDecay s) / (1 - nineBlockDecay s))
  rw [hgeom] at hbound
  exact hbound

/-- Exact upper-rate arithmetic at the new explicit parameter instance. -/
theorem coe_upperRateNN_half_711_3289 :
    ((FK.Exploration.FKCoupling.upperRateNN ((1 : NNReal) / 2)
      ((711 : NNReal) / 3289) : ℝ)) = 711 / 2000 := by
  rw [FK.ClassicalSubcritical.upperRateNN_eq_primeNN_of_q_lt_one
    (by positivity) (by positivity) (by
      rw [div_lt_iff₀ (by norm_num : (0 : NNReal) < 3289)]
      norm_num) (by norm_num)]
  rw [FK.Exploration.FKCoupling.coe_primeNN _ _ (by positivity) (by
    rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 3289)]
    norm_num)]
  norm_num [FK.prime]

/-- The nine-block input is nonvacuous at the accepted explicit rate. -/
theorem upperRateNN_squareNine_half_711_3289 :
    11025 * (FK.Exploration.FKCoupling.upperRateNN ((1 : NNReal) / 2)
      ((711 : NNReal) / 3289) : ℝ) ^ 9 < 1 := by
  rw [coe_upperRateNN_half_711_3289]
  norm_num

/-- The eight-block input fails at the same rate, so the nine-block source
summability applies strictly beyond the old theorem's hypotheses. -/
theorem upperRateNN_squareEight_fails_at_half_711_3289 :
    ¬ 4067 * (FK.Exploration.FKCoupling.upperRateNN ((1 : NNReal) / 2)
      ((711 : NNReal) / 3289) : ℝ) ^ 8 < 1 := by
  rw [coe_upperRateNN_half_711_3289]
  norm_num

/-- Every actual source-FK law at the explicit new parameter instance has
summable origin connection probabilities. -/
theorem summable_grid_connection_sourceFKMeasure_half_711_3289
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph)
      (q := (1 : NNReal) / 2) (by positivity)
      (p := (711 : NNReal) / 3289) (by
        rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 3289)]
        norm_num)) :
    Summable (fun x : GridV => ((μ : Measure (gridGraph.edgeSet → Bool))
      (gridConnectionEvent x)).toReal) := by
  refine summable_grid_connection_sourceFKMeasure_of_squareNine
    (q := (1 : NNReal) / 2) (p := (711 : NNReal) / 3289)
    (by positivity) (by positivity) (by
      rw [div_lt_iff₀ (by norm_num : (0 : NNReal) < 3289)]
      norm_num) upperRateNN_squareNine_half_711_3289 hμ

end SquareNineExponent
end FK.PlaneTopology.OrdinaryPrimalSubcritical

#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.grid_measure_armEvent_le_preceding_nineBlock
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.grid_measure_armEvent_toReal_le_preceding_nineBlock
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.lvl_le_gridDist_origin
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.grid_measure_armEvent_toReal_le_exponential
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.grid_connection_toReal_le_exponential
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.summable_grid_pow_lvl
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.summable_grid_connection_bernoulli_of_squareNine
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.grid_susceptibility_bernoulli_le
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.sourceFKMeasure_connection_le_upper_bernoulli
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.grid_connection_sourceFKMeasure_toReal_le_exponential_of_squareNine
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.summable_grid_connection_sourceFKMeasure_of_squareNine
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.grid_susceptibility_sourceFKMeasure_le_of_squareNine
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.nineBlockDecay_pow_nine
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.tsum_int_pow_natAbs
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.grid_susceptibility_bernoulli_le_closed
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.grid_susceptibility_sourceFKMeasure_le_closed
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.coe_upperRateNN_half_711_3289
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.upperRateNN_squareNine_half_711_3289
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.upperRateNN_squareEight_fails_at_half_711_3289
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareNineExponent.summable_grid_connection_sourceFKMeasure_half_711_3289
