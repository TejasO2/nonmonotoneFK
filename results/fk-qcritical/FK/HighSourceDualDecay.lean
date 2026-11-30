import FK.HighSourceDLRTransport
import FK.PcSquareEightExponent

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2

namespace FK.PlaneTopology.HighSourceDualDecay

open FK.InfiniteVolume
open FK.SourceUniqueness
open FK.Configuration
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.HighSourceDLRTransport
open FK.PlaneTopology.GeneralSourceHighWindow
open FK.PlaneTopology.OrdinaryPrimalSubcritical.SquareEightExponent
open CurvatureVariance.Infra.Percolation

noncomputable section

/-- The complementary rate satisfies the strict eight-block first-moment
window whenever it satisfies the ordinary four-neighbour window. -/
lemma eightBlockRate_complement_lt_one {r : NNReal} (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1) :
    eightBlockRate (σ (NestedFiniteAssembly.unitOfNN r hr₁.le)) < 1 := by
  let R : unitInterval := σ (NestedFiniteAssembly.unitOfNN r hr₁.le)
  have hR : (R : ℝ) = 1 - (r : ℝ) := by
    rfl
  have hrR : (r : ℝ) < 1 := by exact_mod_cast hr₁
  have hR0 : 0 ≤ (R : ℝ) := R.2.1
  have hRquarter : (R : ℝ) ≤ 1 / 4 := by
    rw [hR]
    linarith
  have hpow : (R : ℝ) ^ 8 ≤ (1 / 4 : ℝ) ^ 8 :=
    pow_le_pow_left₀ hR0 hRquarter 8
  change 4067 * (R : ℝ) ^ 8 < 1
  calc
    4067 * (R : ℝ) ^ 8 ≤ 4067 * (1 / 4 : ℝ) ^ 8 :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ < 1 := by norm_num

/-- The actual face-dual law of an arbitrary high source-FK member. -/
noncomputable def dualSourceLaw {q r : NNReal} (_hq : 0 < q) (_hr₁ : r < 1)
    (ν : ProbabilityMeasure (Configuration gridDual.edgeSet)) :
    ProbabilityMeasure (Configuration gridGraph.edgeSet) :=
  ProbabilityMeasure.map ν (dualMeasurableEquiv gridCrossEquiv)

/-- Connection events of the actual high-source dual are bounded by the
complementary Bernoulli product. -/
lemma dualSourceLaw_connection_le {q r : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    {ν : ProbabilityMeasure (Configuration gridDual.edgeSet)}
    (hν : ν ∈ SourceFKMeasures (G := gridDual) hq hr₁.le) (x : GridV) :
    ((dualSourceLaw hq hr₁ ν : ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
      Measure (Configuration gridGraph.edgeSet)) (gridConnectionEvent x) ≤
        percolation gridGraph (σ (NestedFiniteAssembly.unitOfNN r hr₁.le))
          (gridConnectionEvent x) := by
  have hdom := stochDom_dual_bernoulliComplement_sourceFKMeasure
    hq hq1 hr₀ hr₁ hν
  exact hdom (gridConnectionEvent x)
    (measurableSet_openConnected _ _ _) (isUpperSet_openConnected _ _ _)

/-- Arm events of the actual high-source dual have the same explicit
complementary Bernoulli bound. -/
lemma dualSourceLaw_arm_le {q r : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    {ν : ProbabilityMeasure (Configuration gridDual.edgeSet)}
    (hν : ν ∈ SourceFKMeasures (G := gridDual) hq hr₁.le) (n : ℕ) :
    ((dualSourceLaw hq hr₁ ν : ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
      Measure (Configuration gridGraph.edgeSet))
        (armEvent gridGraph FK.SquareLatticeStar.origin n) ≤
      percolation gridGraph (σ (NestedFiniteAssembly.unitOfNN r hr₁.le))
        (armEvent gridGraph FK.SquareLatticeStar.origin n) := by
  have hdom := stochDom_dual_bernoulliComplement_sourceFKMeasure
    hq hq1 hr₀ hr₁ hν
  exact hdom (armEvent gridGraph FK.SquareLatticeStar.origin n)
    (measurableSet_armEvent _ _) (isUpperSet_armEvent _ _)

/-- Every actual high-source dual has residue-uniform exponential two-point
 decay in the complementary four-neighbour first-moment window. -/
theorem dualSourceLaw_connection_toReal_le_exponential {q r : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1)
    {ν : ProbabilityMeasure (Configuration gridDual.edgeSet)}
    (hν : ν ∈ SourceFKMeasures (G := gridDual) hq hr₁.le) (x : GridV) :
    (((dualSourceLaw hq hr₁ ν : ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
      Measure (Configuration gridGraph.edgeSet)) (gridConnectionEvent x)).toReal ≤
      eightBlockPrefactor (σ (NestedFiniteAssembly.unitOfNN r hr₁.le)) *
        eightBlockDecay (σ (NestedFiniteAssembly.unitOfNN r hr₁.le)) ^ (lvl x) := by
  let R : unitInterval := σ (NestedFiniteAssembly.unitOfNN r hr₁.le)
  have hR : (R : ℝ) = 1 - (r : ℝ) := by rfl
  have hrR : (r : ℝ) < 1 := by exact_mod_cast hr₁
  have hR0 : 0 < (R : ℝ) := by rw [hR]; linarith
  exact grid_connection_toReal_le_exponential_of_le_bernoulli hR0
    (eightBlockRate_complement_lt_one hr₁ hdual)
    (fun y => dualSourceLaw_connection_le hq hq1 hr₀ hr₁ hν y) x

/-- Exact limit zero for the arm probabilities of every actual high-source
dual, with an explicit eight-block geometric majorant. -/
theorem tendsto_dualSourceLaw_arm_toReal {q r : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1)
    {ν : ProbabilityMeasure (Configuration gridDual.edgeSet)}
    (hν : ν ∈ SourceFKMeasures (G := gridDual) hq hr₁.le) :
    Tendsto (fun n =>
      (((dualSourceLaw hq hr₁ ν : ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
        Measure (Configuration gridGraph.edgeSet))
          (armEvent gridGraph FK.SquareLatticeStar.origin n)).toReal) atTop (𝓝 0) := by
  let R : unitInterval := σ (NestedFiniteAssembly.unitOfNN r hr₁.le)
  have hR : (R : ℝ) = 1 - (r : ℝ) := by rfl
  have hrR : (r : ℝ) < 1 := by exact_mod_cast hr₁
  have hR0 : 0 < (R : ℝ) := by rw [hR]; linarith
  have h8 : eightBlockRate R < 1 := eightBlockRate_complement_lt_one hr₁ hdual
  have hbound (n : ℕ) :
      (((dualSourceLaw hq hr₁ ν : ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
        Measure (Configuration gridGraph.edgeSet))
          (armEvent gridGraph FK.SquareLatticeStar.origin n)).toReal ≤
        eightBlockPrefactor R * eightBlockDecay R ^ n := by
    have hreal := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (measure_ne_top _ _)).2 (dualSourceLaw_arm_le hq hq1 hr₀ hr₁ hν n)
    exact hreal.trans (grid_measure_armEvent_toReal_le_exponential hR0 h8 n)
  have hmajor : Tendsto (fun n => eightBlockPrefactor R * eightBlockDecay R ^ n)
      atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (eightBlockDecay_nonneg R) (eightBlockDecay_lt_one h8)
    simpa using hpow.const_mul (eightBlockPrefactor R)
  exact squeeze_zero (fun n => by positivity) hbound hmajor

/-- Every actual high-source dual has finite origin susceptibility in the
strict complementary first-moment window. -/
theorem summable_dualSourceLaw_connection {q r : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1)
    {ν : ProbabilityMeasure (Configuration gridDual.edgeSet)}
    (hν : ν ∈ SourceFKMeasures (G := gridDual) hq hr₁.le) :
    Summable (fun x : GridV =>
      (((dualSourceLaw hq hr₁ ν : ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
        Measure (Configuration gridGraph.edgeSet)) (gridConnectionEvent x)).toReal) := by
  let R : unitInterval := σ (NestedFiniteAssembly.unitOfNN r hr₁.le)
  have hR : (R : ℝ) = 1 - (r : ℝ) := by rfl
  have hrR : (r : ℝ) < 1 := by exact_mod_cast hr₁
  have hR0 : 0 < (R : ℝ) := by rw [hR]; linarith
  exact summable_grid_connection_of_le_bernoulli hR0
    (eightBlockRate_complement_lt_one hr₁ hdual)
    (fun y => dualSourceLaw_connection_le hq hq1 hr₀ hr₁ hν y)

/-- The high-source dual susceptibility is bounded by the explicit squared
geometric-series factor from the eight-block estimate. -/
theorem dualSourceLaw_susceptibility_le_closed {q r : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1)
    {ν : ProbabilityMeasure (Configuration gridDual.edgeSet)}
    (hν : ν ∈ SourceFKMeasures (G := gridDual) hq hr₁.le) :
    (∑' x : GridV,
      (((dualSourceLaw hq hr₁ ν : ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
        Measure (Configuration gridGraph.edgeSet)) (gridConnectionEvent x)).toReal) ≤
      eightBlockPrefactor (σ (NestedFiniteAssembly.unitOfNN r hr₁.le)) *
        ((1 + eightBlockDecay (σ (NestedFiniteAssembly.unitOfNN r hr₁.le))) /
          (1 - eightBlockDecay (σ (NestedFiniteAssembly.unitOfNN r hr₁.le)))) *
        ((1 + eightBlockDecay (σ (NestedFiniteAssembly.unitOfNN r hr₁.le))) /
          (1 - eightBlockDecay (σ (NestedFiniteAssembly.unitOfNN r hr₁.le)))) := by
  let R : unitInterval := σ (NestedFiniteAssembly.unitOfNN r hr₁.le)
  have hR : (R : ℝ) = 1 - (r : ℝ) := by rfl
  have hrR : (r : ℝ) < 1 := by exact_mod_cast hr₁
  have hR0 : 0 < (R : ℝ) := by rw [hR]; linarith
  have h8 : eightBlockRate R < 1 := eightBlockRate_complement_lt_one hr₁ hdual
  have hsource := summable_dualSourceLaw_connection hq hq1 hr₀ hr₁ hdual hν
  have hbernoulli := summable_grid_connection_bernoulli_of_squareEight hR0 h8
  have hle : (∑' x : GridV,
      (((dualSourceLaw hq hr₁ ν : ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
        Measure (Configuration gridGraph.edgeSet)) (gridConnectionEvent x)).toReal) ≤
      ∑' x : GridV, (percolation gridGraph R (gridConnectionEvent x)).toReal := by
    apply hsource.tsum_le_tsum _ hbernoulli
    intro x
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2
      (dualSourceLaw_connection_le hq hq1 hr₀ hr₁ hν x)
  exact hle.trans (grid_susceptibility_bernoulli_le_closed hR0 h8)

end
end FK.PlaneTopology.HighSourceDualDecay

#print axioms FK.PlaneTopology.HighSourceDualDecay.eightBlockRate_complement_lt_one
#print axioms FK.PlaneTopology.HighSourceDualDecay.dualSourceLaw_connection_le
#print axioms FK.PlaneTopology.HighSourceDualDecay.dualSourceLaw_arm_le
#print axioms FK.PlaneTopology.HighSourceDualDecay.dualSourceLaw_connection_toReal_le_exponential
#print axioms FK.PlaneTopology.HighSourceDualDecay.tendsto_dualSourceLaw_arm_toReal
#print axioms FK.PlaneTopology.HighSourceDualDecay.summable_dualSourceLaw_connection
#print axioms FK.PlaneTopology.HighSourceDualDecay.dualSourceLaw_susceptibility_le_closed
