import FK.GeneralSourceHighWindow
import FK.DualGlobalUniqueness
import FK.PcPred
import FK.PeierlsTail
import FK.CriticalSelfDuality

/-!
# An exact-one phase for the complementary dual of every source FK law

For `0 < q < 1`, the empty-device upper comparison puts every source FK law
below the ordinary product at its prime rate. Complementation reverses this
into a lower bound for the actual face-dual law. If the upper primal product
is nonpercolating and the lower dual product is supercritical, the reverse
square-grid planar theorem gives dual uniqueness while the lower bound gives
dual existence.

The explicit prime/Peierls window and the point `q = 1/2, p = 1/1000` make the
statement nonvacuous. There the source family is a singleton, its primal has
no infinite open cluster, and its actual complementary dual has exactly one.
No dual FK/DLR identification, primal/dual coexistence, critical-point claim,
or Theorem 1.11 is asserted.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2

namespace FK.PlaneTopology.SourceDualExactWindow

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

noncomputable section

/-- The source upper comparison reverses to a lower Bernoulli bound for the
actual complementary face-dual law. The upper primal rate is the literal
`upperRateNN`; no first-moment or percolation hypothesis is needed here. -/
theorem stochDom_bernoulliComplementUpper_dual_sourceFKMeasure {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le) :
    let R : unitInterval := unitOfNN (FK.Exploration.FKCoupling.upperRateNN q p)
      (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp₁.le)
    StochDom (bernoulliProduct (fun _ : gridDual.edgeSet => σ R))
      (Measure.map (dualMeasurableEquiv gridCrossEquiv)
        (μ : Measure (Configuration gridGraph.edgeSet))) := by
  let R : unitInterval := unitOfNN (FK.Exploration.FKCoupling.upperRateNN q p)
    (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp₁.le)
  let e₀ : gridGraph.edgeSet :=
    ⟨s(((0 : ℤ), (0 : ℤ)), ((1 : ℤ), (0 : ℤ))), gridAdj_fst_add 0 0⟩
  have hupperPM := FK.ClassicalSubcritical.globalBernoulli_dominates_sourceFKMeasure_q_lt_one
    hq hp₀ hp₁ hq1 e₀ hμ
  have hupper : StochDom (μ : Measure (Configuration gridGraph.edgeSet))
      (bernoulliProduct (fun _ : gridGraph.edgeSet => R)) := by
    intro A hA hAupper
    change (μ : Measure _) A ≤
      (FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet => R) : Measure _) A
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact_mod_cast hupperPM A hA hAupper
  have hdual := stochDom_dual gridCrossEquiv
    (μ : Measure (Configuration gridGraph.edgeSet))
    (bernoulliProduct (fun _ : gridGraph.edgeSet => R)) hupper
  rw [map_dual_bernoulliProduct] at hdual
  simpa only [R] using hdual

/-- Reverse planar uniqueness applies to the actual dual of any source law
which is almost surely primal-nonpercolating. This implication alone does
not decide whether the dual has zero or one infinite clusters. -/
theorem ae_globalAtMostOne_dual_sourceFKMeasure_of_nonpercolating
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hnp : ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
      NoInfiniteOpenCluster gridGraph ω) :
    ∀ᵐ η ∂(Measure.map (dualMeasurableEquiv gridCrossEquiv)
      (μ : Measure (Configuration gridGraph.edgeSet))),
      GlobalAtMostOne gridDual η := by
  have huniq : ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
      GlobalAtMostOne gridDual (dualConfig gridCrossEquiv ω) :=
    hnp.mono fun _ hω =>
      DualGlobalUniqueness.globalAtMostOne_dual_of_noInfiniteOpenCluster hω
  exact (ae_map_iff (dualMeasurableEquiv gridCrossEquiv).measurable.aemeasurable
    (measurableSet_globalAtMostOne gridDual)).mpr huniq

/-- **All-source dual exact-one phase.** A zero-root upper primal product
forces primal nonpercolation, hence dual at-most-one by reverse planar
geometry. A nonzero root probability for the complementary lower dual
product forces dual existence by stochastic domination. -/
theorem ae_globalExactlyOne_dual_sourceFKMeasure_of_upper_phases {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hzero : percolationProb gridGraph FK.SquareLatticeStar.origin
      (unitOfNN (FK.Exploration.FKCoupling.upperRateNN q p)
        (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp₁.le)) = 0)
    (hdualRoot : percolationProb gridDual FK.SquareLatticeStar.origin
      (σ (unitOfNN (FK.Exploration.FKCoupling.upperRateNN q p)
        (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp₁.le))) ≠ 0)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le) :
    ∀ᵐ η ∂(Measure.map (dualMeasurableEquiv gridCrossEquiv)
      (μ : Measure (Configuration gridGraph.edgeSet))),
      GlobalExactlyOne gridDual η := by
  let R : unitInterval := unitOfNN (FK.Exploration.FKCoupling.upperRateNN q p)
    (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp₁.le)
  let e₀ : gridGraph.edgeSet :=
    ⟨s(((0 : ℤ), (0 : ℤ)), ((1 : ℤ), (0 : ℤ))), gridAdj_fst_add 0 0⟩
  have hupperPM := FK.ClassicalSubcritical.globalBernoulli_dominates_sourceFKMeasure_q_lt_one
    hq hp₀ hp₁ hq1 e₀ hμ
  have hupper : StochDom (μ : Measure (Configuration gridGraph.edgeSet))
      (bernoulliProduct (fun _ : gridGraph.edgeSet => R)) := by
    intro A hA hAupper
    change (μ : Measure _) A ≤
      (FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet => R) : Measure _) A
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact_mod_cast hupperPM A hA hAupper
  have hzeroEvent : percolation gridGraph R {ω | HasInfiniteCluster gridGraph ω} = 0 := by
    apply (FK.ReferenceBaseline.percolation_hasInfiniteCluster_eq_zero_iff_forall
      gridGraph R).2
    intro x
    exact (FK.PercolationRoot.percolationProb_eq_zero_iff_root
      (o := FK.SquareLatticeStar.origin) (x := x)
      FK.SquareLatticeStar.grid_connected R).1 hzero
  have hnp : ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
      NoInfiniteOpenCluster gridGraph ω :=
    ae_noInfiniteOpenCluster_of_stochDom gridGraph _ (percolation gridGraph R)
      hupper hzeroEvent
  have huniq := ae_globalAtMostOne_dual_sourceFKMeasure_of_nonpercolating
    (μ := μ) hnp
  have hdualLower : StochDom (bernoulliProduct (fun _ : gridDual.edgeSet => σ R))
      (Measure.map (dualMeasurableEquiv gridCrossEquiv)
        (μ : Measure (Configuration gridGraph.edgeSet))) :=
    stochDom_bernoulliComplementUpper_dual_sourceFKMeasure hq hq1 hp₀ hp₁ hμ
  have hone : bernoulliProduct (fun _ : gridDual.edgeSet => σ R)
      {η | HasInfiniteCluster gridDual η} = 1 := by
    have hone' : (percolation gridDual (σ R))
        (FK.EssentialWindow.Percolating gridDual) = 1 :=
      (FK.PercolationRoot.percolating_measure_eq_one_iff_percolationProb_pos
        FK.SquareLatticeStar.grid_connected (σ R)).2 hdualRoot
    rw [FK.PercolationRoot.percolating_eq_hasInfiniteCluster] at hone'
    exact hone'
  have hexists : ∀ᵐ η ∂(Measure.map (dualMeasurableEquiv gridCrossEquiv)
      (μ : Measure (Configuration gridGraph.edgeSet))), HasInfiniteCluster gridDual η :=
    ae_hasInfiniteCluster_of_stochDom_of_measure_eq_one gridDual
      (bernoulliProduct (fun _ : gridDual.edgeSet => σ R))
      (Measure.map (dualMeasurableEquiv gridCrossEquiv)
        (μ : Measure (Configuration gridGraph.edgeSet))) hdualLower hone
  filter_upwards [hexists, huniq] with η hη hηunique
  exact ⟨hη, hηunique⟩

/-- The explicit nonbacktracking/Peierls window. It requires only the two
scalar inequalities `3*p' < 1` and `sqrt(169/170) < 1-p'`; both concern the
ordinary prime upper rate, not an asserted value of `p_c`. -/
theorem ae_globalExactlyOne_dual_sourceFKMeasure_of_prime_window {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hprime3 : (FK.Exploration.FKCoupling.primeNN q p : ℝ) * 3 < 1)
    (hdualSqrt : Real.sqrt ((169 : ℝ) / 170) <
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
    have hpc := FK.PeierlsTail.grid_criticalProb_le_sqrt_169_170
    change criticalProb gridGraph FK.SquareLatticeStar.origin < (σ R : ℝ)
    rw [unitInterval.coe_symm_eq]
    exact hpc.trans_lt (by simpa only [R, unitOfNN, hupperPrime] using hdualSqrt)
  exact ae_globalExactlyOne_dual_sourceFKMeasure_of_upper_phases
    hq hq1 hp₀ hp₁ hzero hdualRoot hμ

private lemma one_div_oneThousand_le_one : (1 : NNReal) / 1000 ≤ 1 := by
  rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 1000)]
  norm_num

/-- At `q = 1/2, p = 1/1000`, the prime rate is exactly `2/1001`. -/
lemma coe_primeNN_half_oneThousandth :
    ((FK.Exploration.FKCoupling.primeNN ((1 : NNReal) / 2)
      ((1 : NNReal) / 1000) : NNReal) : ℝ) = 2 / 1001 := by
  rw [FK.Exploration.FKCoupling.coe_primeNN _ _ (by positivity)
    one_div_oneThousand_le_one]
  norm_num [FK.prime]

/-- The primal nonbacktracking inequality at the explicit point. -/
lemma prime3_half_oneThousandth :
    ((FK.Exploration.FKCoupling.primeNN ((1 : NNReal) / 2)
      ((1 : NNReal) / 1000) : NNReal) : ℝ) * 3 < 1 := by
  rw [coe_primeNN_half_oneThousandth]
  norm_num

/-- The complementary lower dual rate is `999/1001`, which lies strictly
beyond the proved Peierls bond threshold. -/
lemma sqrt_dual_half_oneThousandth :
    Real.sqrt ((169 : ℝ) / 170) <
      1 - ((FK.Exploration.FKCoupling.primeNN ((1 : NNReal) / 2)
        ((1 : NNReal) / 1000) : NNReal) : ℝ) := by
  rw [coe_primeNN_half_oneThousandth]
  apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 - 2 / 1001)).2
  norm_num

/-- **Explicit nonvacuity.** At `q = 1/2, p = 1/1000`, the total source FK
family is a singleton. Its unique primal law is almost surely nonpercolating,
while its actual complementary face-dual law has almost surely exactly one
infinite open cluster. The last statement concerns the dual pushforward only;
it does not identify that pushforward with a dual FK or DLR measure. -/
theorem squareGrid_sourceFKMeasures_half_oneThousandth :
    ∃ μ₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) (q := (1 : NNReal) / 2) (by norm_num)
        (p := (1 : NNReal) / 1000) one_div_oneThousand_le_one = {μ₀} ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      (∀ᵐ η ∂(Measure.map (dualMeasurableEquiv gridCrossEquiv)
        (μ₀ : Measure (Configuration gridGraph.edgeSet))),
        GlobalExactlyOne gridDual η) := by
  obtain ⟨μ₀, hset, hnp, _⟩ :=
    OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_q_lt_one_nonbacktracking
      (q := (1 : NNReal) / 2) (p := (1 : NNReal) / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      prime3_half_oneThousandth
  have hmem : μ₀ ∈ SourceFKMeasures (G := gridGraph)
      (q := (1 : NNReal) / 2) (by norm_num)
      (p := (1 : NNReal) / 1000) one_div_oneThousand_le_one := by
    rw [hset]
    exact Set.mem_singleton μ₀
  refine ⟨μ₀, hset, hnp, ?_⟩
  exact ae_globalExactlyOne_dual_sourceFKMeasure_of_prime_window
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    prime3_half_oneThousandth sqrt_dual_half_oneThousandth hmem

end

end FK.PlaneTopology.SourceDualExactWindow

#print axioms FK.PlaneTopology.SourceDualExactWindow.stochDom_bernoulliComplementUpper_dual_sourceFKMeasure
#print axioms FK.PlaneTopology.SourceDualExactWindow.ae_globalAtMostOne_dual_sourceFKMeasure_of_nonpercolating
#print axioms FK.PlaneTopology.SourceDualExactWindow.ae_globalExactlyOne_dual_sourceFKMeasure_of_upper_phases
#print axioms FK.PlaneTopology.SourceDualExactWindow.ae_globalExactlyOne_dual_sourceFKMeasure_of_prime_window
#print axioms FK.PlaneTopology.SourceDualExactWindow.coe_primeNN_half_oneThousandth
#print axioms FK.PlaneTopology.SourceDualExactWindow.prime3_half_oneThousandth
#print axioms FK.PlaneTopology.SourceDualExactWindow.sqrt_dual_half_oneThousandth
#print axioms FK.PlaneTopology.SourceDualExactWindow.squareGrid_sourceFKMeasures_half_oneThousandth
