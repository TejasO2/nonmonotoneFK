import FK.SourceDualExactWindow
import FK.PeierlsScaledAxis

/-!
# The scaled-axis Peierls bound enlarges the all-source dual window

The old explicit source--dual window used `sqrt (169/170)`.  This module
replaces that endpoint by the strictly smaller proved upper bound
`sqrt (168/169)`.  A rational consequence is the single sufficient condition
`primeNN q p ≤ 1/339`.  At `q = 1/2`, `p = 1/677`, the prime rate is exactly
`1/339`; the old square-root hypothesis is false there, so this is a genuinely
new explicit point.  The conclusion remains only a phase statement for the
actual complementary dual pushforward, not a dual FK/DLR identification.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2

namespace FK.PlaneTopology.SourceDualScaledAxisWindow

open FK.InfiniteVolume
open FK.InfiniteVolume.NestedFiniteAssembly
open FK.InfiniteVolume.ConventionTransport
open FK.SourceUniqueness
open FK.Configuration
open FK.ClusterCover
open FK.Planar
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.OrdinaryExactOne
open CurvatureVariance.Infra.Percolation
open FK.PlaneTopology.SourceDualExactWindow

noncomputable section

/-- The all-source dual exact-one window with the improved scaled-axis
Peierls endpoint.  The two scalar inputs concern the ordinary prime upper
rate; no value of `criticalProb` is assumed. -/
theorem ae_globalExactlyOne_dual_sourceFKMeasure_of_prime_scaledAxis_window
    {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hprime3 : (FK.Exploration.FKCoupling.primeNN q p : ℝ) * 3 < 1)
    (hdualSqrt : Real.sqrt ((168 : ℝ) / 169) <
      1 - (FK.Exploration.FKCoupling.primeNN q p : ℝ))
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le) :
    ∀ᵐ η ∂(Measure.map (dualMeasurableEquiv gridCrossEquiv)
      (μ : Measure (Configuration gridGraph.edgeSet))),
      GlobalExactlyOne gridDual η := by
  let R : unitInterval := unitOfNN (FK.Exploration.FKCoupling.upperRateNN q p)
    (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp₁.le)
  have hupperPrime : FK.Exploration.FKCoupling.upperRateNN q p =
      FK.Exploration.FKCoupling.primeNN q p :=
    FK.ClassicalSubcritical.upperRateNN_eq_primeNN_of_q_lt_one hq hp₀ hp₁ hq1
  have hR3 : (R : ℝ) * 3 < 1 := by
    simpa only [R, unitOfNN, hupperPrime] using hprime3
  have hzero : percolationProb gridGraph FK.SquareLatticeStar.origin R = 0 :=
    OrdinaryPrimalSubcritical.ordinary_nonpercolating_of_nonbacktracking hR3
  have hdualRoot : percolationProb gridDual FK.SquareLatticeStar.origin (σ R) ≠ 0 := by
    apply FK.ReferenceBaseline.percolationProb_ne_zero_of_criticalProb_lt
      gridDual FK.SquareLatticeStar.origin
    have hpc := FK.PeierlsScaledAxis.grid_criticalProb_le_sqrt_168_169
    change criticalProb gridGraph FK.SquareLatticeStar.origin < (σ R : ℝ)
    rw [unitInterval.coe_symm_eq]
    exact hpc.trans_lt (by simpa only [R, unitOfNN, hupperPrime] using hdualSqrt)
  exact ae_globalExactlyOne_dual_sourceFKMeasure_of_upper_phases
    hq hq1 hp₀ hp₁ hzero hdualRoot hμ

/-- The rational separator between the old and new square-root windows. -/
theorem sqrt_168_169_lt_338_339 :
    Real.sqrt ((168 : ℝ) / 169) < (338 : ℝ) / 339 := by
  apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 338 / 339)).2
  norm_num

/-- A one-inequality explicit all-source dual phase window.  In particular,
the nonbacktracking inequality is automatic when `primeNN q p ≤ 1/339`. -/
theorem ae_globalExactlyOne_dual_sourceFKMeasure_of_prime_le_one_div_339
    {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hprime : (FK.Exploration.FKCoupling.primeNN q p : ℝ) ≤ 1 / 339)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le) :
    ∀ᵐ η ∂(Measure.map (dualMeasurableEquiv gridCrossEquiv)
      (μ : Measure (Configuration gridGraph.edgeSet))),
      GlobalExactlyOne gridDual η := by
  apply ae_globalExactlyOne_dual_sourceFKMeasure_of_prime_scaledAxis_window
    hq hq1 hp₀ hp₁ ?_ ?_ hμ
  · calc
      (FK.Exploration.FKCoupling.primeNN q p : ℝ) * 3 ≤ (1 / 339 : ℝ) * 3 :=
        mul_le_mul_of_nonneg_right hprime (by norm_num)
      _ < 1 := by norm_num
  · have hcomp : (338 : ℝ) / 339 ≤
        1 - (FK.Exploration.FKCoupling.primeNN q p : ℝ) := by
      nlinarith
    exact sqrt_168_169_lt_338_339.trans_le hcomp

private lemma threeHundredThirtyEight_div_threeHundredThirtyNine_le_one :
    (338 : NNReal) / 339 ≤ 1 := by
  rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 339)]
  norm_num

/-- An explicit ordinary bond rate beyond the improved Peierls threshold has
nonzero dual-grid root percolation. -/
theorem gridDual_percolationProb_ne_zero_338_339 :
    percolationProb gridDual FK.SquareLatticeStar.origin
      (unitOfNN ((338 : NNReal) / 339)
        threeHundredThirtyEight_div_threeHundredThirtyNine_le_one) ≠ 0 := by
  apply FK.ReferenceBaseline.percolationProb_ne_zero_of_criticalProb_lt
    gridDual FK.SquareLatticeStar.origin
  have hpc := FK.PeierlsScaledAxis.grid_criticalProb_le_sqrt_168_169
  change criticalProb gridGraph FK.SquareLatticeStar.origin <
    ((unitOfNN ((338 : NNReal) / 339)
      threeHundredThirtyEight_div_threeHundredThirtyNine_le_one : unitInterval) : ℝ)
  exact hpc.trans_lt sqrt_168_169_lt_338_339

/-- The prime-rate formula on the `q = 1/2` line. -/
lemma coe_primeNN_half {p : NNReal} (hp : p ≤ 1) :
    (FK.Exploration.FKCoupling.primeNN ((1 : NNReal) / 2) p : ℝ) =
      2 * (p : ℝ) / (1 + (p : ℝ)) := by
  rw [FK.Exploration.FKCoupling.coe_primeNN _ _ (by positivity) hp]
  norm_num [FK.prime]
  have h₂ : (1 : ℝ) + (p : ℝ) ≠ 0 := by positivity
  rw [show (p : ℝ) + (1 : ℝ) / 2 * (1 - (p : ℝ)) = (1 + (p : ℝ)) / 2 by ring]
  field_simp [h₂]

private lemma one_div_sixHundredSeventySeven_le_one :
    (1 : NNReal) / 677 ≤ 1 := by
  rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 677)]
  norm_num

/-- On the `q = 1/2` line, `p ≤ 1/677` implies the rational dual-window
condition.  The algebra is exact at the endpoint. -/
lemma prime_le_one_div_339_half_of_le {p : NNReal}
    (hp : p ≤ (1 : NNReal) / 677) :
    (FK.Exploration.FKCoupling.primeNN ((1 : NNReal) / 2) p : ℝ) ≤ 1 / 339 := by
  have hp₁ : p ≤ 1 := hp.trans one_div_sixHundredSeventySeven_le_one
  rw [coe_primeNN_half hp₁]
  have hpR : (p : ℝ) ≤ (1 : ℝ) / 677 := by exact_mod_cast hp
  have hden : (0 : ℝ) < 1 + (p : ℝ) := by positivity
  apply (div_le_iff₀ hden).2
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
  norm_num at hpR ⊢
  nlinarith

/-- At `q = 1/2`, `p = 1/677`, the prime rate is exactly `1/339`. -/
lemma coe_primeNN_half_sixHundredSeventySeventh :
    ((FK.Exploration.FKCoupling.primeNN ((1 : NNReal) / 2)
      ((1 : NNReal) / 677) : NNReal) : ℝ) = 1 / 339 := by
  rw [FK.Exploration.FKCoupling.coe_primeNN _ _ (by positivity)
    one_div_sixHundredSeventySeven_le_one]
  norm_num [FK.prime]

/-- The primal nonbacktracking inequality at the new explicit point. -/
lemma prime3_half_sixHundredSeventySeventh :
    ((FK.Exploration.FKCoupling.primeNN ((1 : NNReal) / 2)
      ((1 : NNReal) / 677) : NNReal) : ℝ) * 3 < 1 := by
  rw [coe_primeNN_half_sixHundredSeventySeventh]
  norm_num

/-- The new point satisfies the rational form of the enlarged window. -/
lemma prime_le_one_div_339_half_sixHundredSeventySeventh :
    ((FK.Exploration.FKCoupling.primeNN ((1 : NNReal) / 2)
      ((1 : NNReal) / 677) : NNReal) : ℝ) ≤ 1 / 339 := by
  rw [coe_primeNN_half_sixHundredSeventySeventh]

/-- The preceding public window does not apply at the new explicit point:
its `sqrt (169/170)` hypothesis is false, not merely unproved. -/
theorem old_sqrt_window_fails_half_sixHundredSeventySeventh :
    ¬ Real.sqrt ((169 : ℝ) / 170) <
      1 - ((FK.Exploration.FKCoupling.primeNN ((1 : NNReal) / 2)
        ((1 : NNReal) / 677) : NNReal) : ℝ) := by
  rw [coe_primeNN_half_sixHundredSeventySeventh]
  intro h
  have hs := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 - 1 / 339)).1 h
  norm_num at hs

/-- The whole closed explicit interval on the `q = 1/2` line.  For every
`0 < p ≤ 1/677`, the total source FK family is a singleton, its primal law is
nonpercolating, and its actual complementary dual has exactly one infinite
open cluster almost surely.  The endpoint is included. -/
theorem squareGrid_sourceFKMeasures_half_of_le_sixHundredSeventySeventh
    {p : NNReal} (hp₀ : 0 < p) (hp : p ≤ (1 : NNReal) / 677) :
    ∃ μ₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) (q := (1 : NNReal) / 2) (by norm_num)
        (p := p) (hp.trans one_div_sixHundredSeventySeven_le_one) = {μ₀} ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      (∀ᵐ η ∂(Measure.map (dualMeasurableEquiv gridCrossEquiv)
        (μ₀ : Measure (Configuration gridGraph.edgeSet))),
        GlobalExactlyOne gridDual η) := by
  have h677 : (1 : NNReal) / 677 < 1 := by
    rw [div_lt_iff₀ (by norm_num : (0 : NNReal) < 677)]
    norm_num
  have hp₁ : p < 1 := hp.trans_lt h677
  have hprime := prime_le_one_div_339_half_of_le hp
  have hprime3 :
      (FK.Exploration.FKCoupling.primeNN ((1 : NNReal) / 2) p : ℝ) * 3 < 1 := by
    calc
      (FK.Exploration.FKCoupling.primeNN ((1 : NNReal) / 2) p : ℝ) * 3 ≤
          (1 / 339 : ℝ) * 3 := mul_le_mul_of_nonneg_right hprime (by norm_num)
      _ < 1 := by norm_num
  obtain ⟨μ₀, hset, hnp, _⟩ :=
    OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_q_lt_one_nonbacktracking
      (q := (1 : NNReal) / 2) (p := p)
      (by norm_num) (by norm_num) hp₀ hp₁ hprime3
  have hmem : μ₀ ∈ SourceFKMeasures (G := gridGraph)
      (q := (1 : NNReal) / 2) (by norm_num)
      (p := p) (hp.trans one_div_sixHundredSeventySeven_le_one) := by
    rw [hset]
    exact Set.mem_singleton μ₀
  refine ⟨μ₀, hset, hnp, ?_⟩
  exact ae_globalExactlyOne_dual_sourceFKMeasure_of_prime_le_one_div_339
    (by norm_num) (by norm_num) hp₀ hp₁ hprime hmem

/-- Explicit nonvacuity strictly beyond the preceding square-root window.
The total source FK family is a singleton, its primal law is nonpercolating,
and its actual complementary face-dual pushforward has exactly one infinite
open cluster almost surely.  No dual FK/DLR identification is asserted. -/
theorem squareGrid_sourceFKMeasures_half_sixHundredSeventySeventh :
    ∃ μ₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) (q := (1 : NNReal) / 2) (by norm_num)
        (p := (1 : NNReal) / 677) one_div_sixHundredSeventySeven_le_one = {μ₀} ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      (∀ᵐ η ∂(Measure.map (dualMeasurableEquiv gridCrossEquiv)
        (μ₀ : Measure (Configuration gridGraph.edgeSet))),
        GlobalExactlyOne gridDual η) := by
  obtain ⟨μ₀, hset, hnp, _⟩ :=
    OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_q_lt_one_nonbacktracking
      (q := (1 : NNReal) / 2) (p := (1 : NNReal) / 677)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      prime3_half_sixHundredSeventySeventh
  have hmem : μ₀ ∈ SourceFKMeasures (G := gridGraph)
      (q := (1 : NNReal) / 2) (by norm_num)
      (p := (1 : NNReal) / 677) one_div_sixHundredSeventySeven_le_one := by
    rw [hset]
    exact Set.mem_singleton μ₀
  refine ⟨μ₀, hset, hnp, ?_⟩
  exact ae_globalExactlyOne_dual_sourceFKMeasure_of_prime_le_one_div_339
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    prime_le_one_div_339_half_sixHundredSeventySeventh hmem

end

end FK.PlaneTopology.SourceDualScaledAxisWindow

#print axioms FK.PlaneTopology.SourceDualScaledAxisWindow.ae_globalExactlyOne_dual_sourceFKMeasure_of_prime_scaledAxis_window
#print axioms FK.PlaneTopology.SourceDualScaledAxisWindow.sqrt_168_169_lt_338_339
#print axioms FK.PlaneTopology.SourceDualScaledAxisWindow.ae_globalExactlyOne_dual_sourceFKMeasure_of_prime_le_one_div_339
#print axioms FK.PlaneTopology.SourceDualScaledAxisWindow.gridDual_percolationProb_ne_zero_338_339
#print axioms FK.PlaneTopology.SourceDualScaledAxisWindow.coe_primeNN_half
#print axioms FK.PlaneTopology.SourceDualScaledAxisWindow.prime_le_one_div_339_half_of_le
#print axioms FK.PlaneTopology.SourceDualScaledAxisWindow.coe_primeNN_half_sixHundredSeventySeventh
#print axioms FK.PlaneTopology.SourceDualScaledAxisWindow.prime3_half_sixHundredSeventySeventh
#print axioms FK.PlaneTopology.SourceDualScaledAxisWindow.prime_le_one_div_339_half_sixHundredSeventySeventh
#print axioms FK.PlaneTopology.SourceDualScaledAxisWindow.old_sqrt_window_fails_half_sixHundredSeventySeventh
#print axioms FK.PlaneTopology.SourceDualScaledAxisWindow.squareGrid_sourceFKMeasures_half_of_le_sixHundredSeventySeventh
#print axioms FK.PlaneTopology.SourceDualScaledAxisWindow.squareGrid_sourceFKMeasures_half_sixHundredSeventySeventh
