import FK.SourceTheorem19
import FK.Literature.HarrisKesten

/-!
# Ordinary square-grid critical source assembly

The proved source Theorem 1.9 accepts either strict subcriticality of its
literal homogeneous upper product, or vanishing of its one-root percolation
probability at the critical endpoint. This file instantiates those two inputs
with Kesten's exact critical value and Harris' critical nonpercolation on the
actual square grid. The conclusion concerns the whole arbitrary-exhaustion
`SourceFKMeasures` family and every compatible all-region source-DLR class.

No enhanced phase, AG shift, Theorem 1.10 radius, or Theorem 1.11 conclusion is
asserted here.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology

namespace FK.CriticalSourceAssembly

open FK.InfiniteVolume
open FK.InfiniteVolume.NestedFiniteAssembly
open FK.SourceUniqueness
open FK.SourceRegions
open FK.Adaptive.NestedSumGeometry
open FK.Exploration.FKCoupling
open FK.PlaneTopology.GridFrontier
open FK.OrdinarySelfDualCrossing
open CurvatureVariance.Infra.Percolation

noncomputable section

/-- A real equality to `1/2`, converted to the actual `unitInterval` rate used
by the square-grid Harris input. -/
lemma upperRate_unit_eq_halfRate {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (hup : (upperRateNN q p : ℝ) = 1 / 2) :
    unitOfNN (upperRateNN q p) (upperRateNN_le_one hq hp) = halfRate := by
  apply Subtype.ext
  exact hup

/-- **Strict ordinary square-grid phase, source-family form.** Kesten is used
only to rewrite the critical value; all measure-theoretic and finite-coupling
steps are the already proved arbitrary-nesting source theorem. -/
theorem source_subcritical_of_upperRate_lt_half
    (hKesten : FK.Literature.KestenCriticalProbability)
    {q p : NNReal} (hq : 0 < q) (hp1 : p < 1)
    (hup : (upperRateNN q p : ℝ) < 1 / 2) :
    ∃ μ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) hq hp1.le = {μ} ∧
      (∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      ∀ Φ : SourceConvention gridGraph hq hp1.le, IsSourceGeometry Φ →
        SourceDLRMeasures Φ = {μ} := by
  apply sourceFKMeasures_singleton_and_freeCoherent_of_lt_criticalProb
    FK.SquareLatticeStar.grid_connected hq hp1
  rwa [hKesten]

/-- **Zero-`θ` critical endpoint, source-family form.** The only external
probabilistic premise is the explicitly named Harris proposition. -/
theorem source_critical_of_upperRate_eq_half
    (hHarris : FK.Literature.HarrisCriticalNonpercolation)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (hup : (upperRateNN q p : ℝ) = 1 / 2) :
    ∃ μ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) hq hp = {μ} ∧
      (∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      ∀ Φ : SourceConvention gridGraph hq hp, IsSourceGeometry Φ →
        SourceDLRMeasures Φ = {μ} := by
  apply sourceFKMeasures_singleton_and_freeCoherent_of_zero_percolationProb_upper_all
    FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin hq hp
  rw [upperRate_unit_eq_halfRate hq hp hup]
  exact hHarris

/-- Closed ordinary phase `upperRateNN q p ≤ 1/2`, with its two exact
literature inputs kept separate and explicit. -/
theorem source_subcritical_or_critical_of_upperRate_le_half
    (hKesten : FK.Literature.KestenCriticalProbability)
    (hHarris : FK.Literature.HarrisCriticalNonpercolation)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (hup : (upperRateNN q p : ℝ) ≤ 1 / 2) :
    ∃ μ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) hq hp = {μ} ∧
      (∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      ∀ Φ : SourceConvention gridGraph hq hp, IsSourceGeometry Φ →
        SourceDLRMeasures Φ = {μ} := by
  have hp1 : p < 1 := by
    apply lt_of_le_of_ne hp
    intro hpone
    subst p
    have hu : (upperRateNN q 1 : ℝ) = 1 := by
      rw [FK.ClassicalSubcritical.upperRateNN_one hq]
      rfl
    rw [hu] at hup
    norm_num at hup
  rcases lt_or_eq_of_le hup with hlt | heq
  · exact source_subcritical_of_upperRate_lt_half hKesten hq hp1 hlt
  · exact source_critical_of_upperRate_eq_half hHarris hq hp heq

/-- Critical FK parameter for `q < 1`: at `p = q/(1+q)` the literal ordinary
upper rate is exactly `p' = 1/2`. -/
lemma upperRate_critical_q_lt_one {q : NNReal} (hq : 0 < q) (hq1 : q < 1) :
    (upperRateNN q (q / (1 + q)) : ℝ) = 1 / 2 := by
  let p : NNReal := q / (1 + q)
  have hden : 0 < (1 : NNReal) + q := by positivity
  have hp0 : 0 < p := div_pos hq hden
  have hp : p ≤ 1 := by
    rw [div_le_iff₀ hden]
    simp
  have hp1 : p < 1 := by
    rw [div_lt_iff₀ hden]
    simpa only [one_mul, add_comm] using (lt_add_one q)
  have hupper : upperRateNN q p = primeNN q p :=
    FK.ClassicalSubcritical.upperRateNN_eq_primeNN_of_q_lt_one hq hp0 hp1 hq1
  rw [hupper, coe_primeNN q p hq hp]
  simp only [p, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one, FK.prime]
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hdenR : (q : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hdenR, hqR.ne']
  ring

/-- Critical FK rate for both `q = 1` and `q > 1`: the upper rate is `p`. -/
lemma upperRate_critical_one_le_q {q : NNReal} (hq1 : 1 ≤ q) :
    (upperRateNN q ((1 : NNReal) / 2) : ℝ) = 1 / 2 := by
  rcases eq_or_lt_of_le hq1 with rfl | hq1
  · rw [FK.ClassicalSubcritical.upperRateNN_q_one (by norm_num : (1 : NNReal) / 2 ≤ 1)]
    norm_num
  · rw [FK.ClassicalSubcriticalGt.upperRateNN_eq_of_one_lt_q
      (by norm_num : 0 < (1 : NNReal) / 2) (by norm_num) hq1]
    norm_num

/-- The exact ordinary critical endpoint in the antiferromagnetic regime. -/
theorem source_critical_q_lt_one_at_div_one_add
    (hHarris : FK.Literature.HarrisCriticalNonpercolation)
    {q : NNReal} (hq : 0 < q) (hq1 : q < 1) :
    ∃ μ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) hq
          (p := q / (1 + q)) (by
            rw [div_le_iff₀ (by positivity : 0 < (1 : NNReal) + q)]
            simp) = {μ} ∧
      (∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      ∀ Φ : SourceConvention gridGraph hq
          (p := q / (1 + q)) (by
            rw [div_le_iff₀ (by positivity : 0 < (1 : NNReal) + q)]
            simp), IsSourceGeometry Φ →
        SourceDLRMeasures Φ = {μ} := by
  have hp : q / (1 + q) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < (1 : NNReal) + q)]
    simp
  exact source_critical_of_upperRate_eq_half hHarris hq hp
    (upperRate_critical_q_lt_one hq hq1)

/-- The exact ordinary critical endpoint in the `1 ≤ q` regime. -/
theorem source_critical_one_le_q_at_half
    (hHarris : FK.Literature.HarrisCriticalNonpercolation)
    {q : NNReal} (hq1 : 1 ≤ q) :
    ∃ μ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) (lt_of_lt_of_le zero_lt_one hq1)
          (p := (1 : NNReal) / 2) (by norm_num) = {μ} ∧
      (∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      ∀ Φ : SourceConvention gridGraph (lt_of_lt_of_le zero_lt_one hq1)
          (p := (1 : NNReal) / 2) (by norm_num), IsSourceGeometry Φ →
        SourceDLRMeasures Φ = {μ} := by
  exact source_critical_of_upperRate_eq_half hHarris
    (lt_of_lt_of_le zero_lt_one hq1) (by norm_num)
    (upperRate_critical_one_le_q hq1)

end
end FK.CriticalSourceAssembly

#check @FK.CriticalSourceAssembly.upperRate_unit_eq_halfRate
#check @FK.CriticalSourceAssembly.source_subcritical_of_upperRate_lt_half
#check @FK.CriticalSourceAssembly.source_critical_of_upperRate_eq_half
#print axioms FK.CriticalSourceAssembly.upperRate_unit_eq_halfRate
#print axioms FK.CriticalSourceAssembly.source_subcritical_of_upperRate_lt_half
#print axioms FK.CriticalSourceAssembly.source_critical_of_upperRate_eq_half
#check @FK.CriticalSourceAssembly.source_subcritical_or_critical_of_upperRate_le_half
#check @FK.CriticalSourceAssembly.upperRate_critical_q_lt_one
#check @FK.CriticalSourceAssembly.upperRate_critical_one_le_q
#check @FK.CriticalSourceAssembly.source_critical_q_lt_one_at_div_one_add
#check @FK.CriticalSourceAssembly.source_critical_one_le_q_at_half
#print axioms FK.CriticalSourceAssembly.source_subcritical_or_critical_of_upperRate_le_half
#print axioms FK.CriticalSourceAssembly.upperRate_critical_q_lt_one
#print axioms FK.CriticalSourceAssembly.upperRate_critical_one_le_q
#print axioms FK.CriticalSourceAssembly.source_critical_q_lt_one_at_div_one_add
#print axioms FK.CriticalSourceAssembly.source_critical_one_le_q_at_half
