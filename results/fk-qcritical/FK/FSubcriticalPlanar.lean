import FK.StageDualStrongUniqueness

/-!
# Ordinary primal subcritical assembly on the square-grid stages

At `q = 1`, the general `QOneLine` theorem identifies the *whole* FK family on
any fixed box exhaustion.  On the actual primal rectangular stages, this file
adds the proved square-lattice first-moment phase input `4 * p < 1`.  Thus the
unique Bernoulli law is almost surely nonpercolating, and consequently has
almost surely at most one infinite open cluster.

A second theorem treats arbitrary-exterior free finite-volume conditionals.
These are not replaced by closed-exterior FK weak limits: their identification
uses `stage_free_primal_limit_q_one`, whose proof goes through the actual dual
stages.  The interior parameter hypotheses `0 < p < 1` needed by that theorem
are retained.

No all-rectangle rotation family, general `q < 1` crossed-DLR singleton,
critical-point identity, or supercritical exact-one assertion is used.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Topology

noncomputable section

namespace FK.PlaneTopology.OrdinaryPrimalSubcritical

open Set
open FK.Configuration
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.FinitePlane
open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal
open FK.PlaneTopology.GridRectangleDualLimit

/-- The unique `q = 1` Bernoulli law on the square grid is nonpercolating in
its certified first-moment window.  The root-independence step uses connectedness
of the actual square grid, not an asserted value of its critical probability. -/
theorem ae_nonPercolating_bernoulliConst_grid_of_first_moment
    {p : NNReal} (hp : p ≤ 1) (hp4 : (p : ℝ) * 4 < 1) :
    ∀ᵐ ω ∂(InfiniteVolume.QOne.bernoulliConst (E := gridGraph.edgeSet) p hp :
      Measure (Configuration gridGraph.edgeSet)),
      ω ∈ FK.NonPercolating gridGraph := by
  let s : unitInterval := NestedFiniteAssembly.unitOfNN p hp
  have hs4 : (s : ℝ) * 4 < 1 := by
    simpa [s, NestedFiniteAssembly.unitOfNN] using hp4
  have hzero := FK.SquareLatticeStarInterval.ordinary_nonpercolating_of_first_moment
    (p := s) hs4
  change ∀ᵐ ω ∂(CurvatureVariance.Infra.Percolation.percolation gridGraph s),
    ω ∈ FK.NonPercolating gridGraph
  exact FK.InfiniteVolume.NestedAssembly.ae_nonPercolating_percolation_of_percolationProb_eq_zero
    s (fun x => (FK.PercolationRoot.percolationProb_eq_zero_iff_root
      (o := FK.SquareLatticeStar.origin) (x := x)
      FK.SquareLatticeStar.grid_connected s).mp hzero)

/-- **Full ordinary primal stage assembly in the first-moment window.**

The singleton is the entire `FKFamily` on the genuine primal stage exhaustion:
all measurable-convention DLR classes together with all FK weak limits.  Its
unique law is the constant Bernoulli product and is almost surely
nonpercolating.  The last conjunct is the corresponding almost-sure
configurationwise `GlobalAtMostOne` statement. -/
theorem stagePrimal_fkFamily_q_one_first_moment
    {p : NNReal} (hp : p ≤ 1) (hp4 : (p : ℝ) * 4 < 1) :
    ∃ μ₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      FKFamily stageExhaustion (q := 1) zero_lt_one hp = {μ₀} ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        GlobalAtMostOne gridGraph ω) := by
  let μ₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet) :=
    InfiniteVolume.QOne.bernoulliConst p hp
  have hnp : ∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
      ω ∈ FK.NonPercolating gridGraph := by
    exact ae_nonPercolating_bernoulliConst_grid_of_first_moment hp hp4
  refine ⟨μ₀, InfiniteVolume.QOne.fkFamily_q_one_eq_singleton stageExhaustion hp,
    hnp, hnp.mono ?_⟩
  intro ω hω
  exact FK.SourceUniqueness.globalAtMostOne_of_nonPercolating hω

/-- Every member of the full primal stage `FKFamily` has almost-sure
configurationwise at-most-one in the same explicit window. -/
theorem ae_globalAtMostOne_of_mem_stagePrimal_fkFamily_q_one_first_moment
    {p : NNReal} (hp : p ≤ 1) (hp4 : (p : ℝ) * 4 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ FKFamily stageExhaustion (q := 1) zero_lt_one hp) :
    ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
      GlobalAtMostOne gridGraph ω := by
  obtain ⟨μ₀, hset, _hnp, hglobal⟩ := stagePrimal_fkFamily_q_one_first_moment hp hp4
  rw [hset] at hμ
  have hμ₀ : μ = μ₀ := Set.mem_singleton_iff.mp hμ
  subst μ
  exact hglobal

/-- **Arbitrary-exterior free-primal subcritical limit.**

The finite-volume laws here are the literal free-boundary conditional laws with
an arbitrary exterior configuration at each stage.  The dual q=1 singleton and
primal Bernoulli identification determine the limit; the first-moment theorem
then gives almost-sure nonpercolation and at-most-one. -/
theorem stage_free_primal_limit_q_one_first_moment
    {p : NNReal} (hp₀ : 0 < p) (hp₁ : p < 1) (hp4 : (p : ℝ) * 4 < 1)
    (η : ∀ k, (stageExhaustion.box k).Exterior)
    (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hμ : Tendsto (fun k => (stageExhaustion.box k).conditionalLaw
      (q := 1) zero_lt_one hp₁.le
      (fun _ => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) (η k))
      atTop (𝓝 μ)) :
    μ = InfiniteVolume.QOne.bernoulliConst (E := gridGraph.edgeSet) p hp₁.le ∧
      (∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      (∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
        GlobalAtMostOne gridGraph ω) := by
  have hident : μ = InfiniteVolume.QOne.bernoulliConst
      (E := gridGraph.edgeSet) p hp₁.le :=
    stage_free_primal_limit_q_one hp₀ hp₁ η μ hμ
  have hnp : ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
      ω ∈ FK.NonPercolating gridGraph := by
    rw [hident]
    exact ae_nonPercolating_bernoulliConst_grid_of_first_moment hp₁.le hp4
  exact ⟨hident, hnp, hnp.mono fun _ hω =>
    FK.SourceUniqueness.globalAtMostOne_of_nonPercolating hω⟩

open FK.SourceUniqueness
open FK.SourceRegions
open FK.Exploration.FKCoupling

/-- **Explicit source-family subcritical criterion on the square grid.**

For every positive `q`, if the literal FK upper rate satisfies `4p⁺ < 1`,
the total `SourceFKMeasures` family is a singleton.  The unique law is almost
surely nonpercolating and hence almost surely has `GlobalAtMostOne`.  The input
is actual nonpercolation of the ordinary upper Bernoulli product at `p⁺`,
proved by the square-lattice first-moment bound. -/
theorem squareGrid_sourceFKMeasures_first_moment
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (hup4 : (upperRateNN q p : ℝ) * 4 < 1) :
    ∃ μ₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) hq hp = {μ₀} ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        GlobalAtMostOne gridGraph ω) := by
  let s : unitInterval := NestedFiniteAssembly.unitOfNN (upperRateNN q p)
    (upperRateNN_le_one hq hp)
  have hs4 : (s : ℝ) * 4 < 1 := by
    simpa [s, NestedFiniteAssembly.unitOfNN] using hup4
  have hzero : CurvatureVariance.Infra.Percolation.percolationProb gridGraph
      FK.SquareLatticeStar.origin s = 0 :=
    FK.SquareLatticeStarInterval.ordinary_nonpercolating_of_first_moment hs4
  obtain ⟨μ₀, hset, hnp⟩ :=
    FK.ClassicalSubcritical.sourceFKMeasures_singleton_of_zero_percolationProb_upper_all
      FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin hq hp hzero
  exact ⟨μ₀, hset, hnp, hnp.mono fun _ hω =>
    FK.SourceUniqueness.globalAtMostOne_of_nonPercolating hω⟩

/-- At `q = 1`, the global total source family in the first-moment window is
explicitly the singleton Bernoulli product at rate `p`. -/
theorem squareGrid_sourceFKMeasures_q_one_first_moment
    {p : NNReal} (hp : p ≤ 1) (hp4 : (p : ℝ) * 4 < 1) :
    SourceFKMeasures (G := gridGraph) (q := 1) zero_lt_one hp =
      {InfiniteVolume.QOne.bernoulliConst (E := gridGraph.edgeSet) p hp} ∧
    (∀ᵐ ω ∂(InfiniteVolume.QOne.bernoulliConst (E := gridGraph.edgeSet) p hp :
      Measure (Configuration gridGraph.edgeSet)),
      ω ∈ FK.NonPercolating gridGraph) ∧
    (∀ᵐ ω ∂(InfiniteVolume.QOne.bernoulliConst (E := gridGraph.edgeSet) p hp :
      Measure (Configuration gridGraph.edgeSet)),
      GlobalAtMostOne gridGraph ω) := by
  have hnp := ae_nonPercolating_bernoulliConst_grid_of_first_moment hp hp4
  exact ⟨FK.ClassicalSubcritical.sourceFKMeasures_q_one_eq_bernoulliConst hp,
    hnp, hnp.mono fun _ hω =>
      FK.SourceUniqueness.globalAtMostOne_of_nonPercolating hω⟩

/-- Every compatible all-finite-region source DLR class is also a singleton in
the explicit first-moment window.  The geometry hypotheses on `Φ` are kept as
genuine inputs; they are not replaced by an exhaustion-indexed DLR class. -/
theorem squareGrid_sourceDLRMeasures_first_moment
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (hup4 : (upperRateNN q p : ℝ) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp) (hΦ : IsSourceGeometry Φ) :
    ∃ μ₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) hq hp = {μ₀} ∧
      SourceDLRMeasures Φ = {μ₀} ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        GlobalAtMostOne gridGraph ω) := by
  obtain ⟨μ₀, hset, hnp, hglobal⟩ :=
    squareGrid_sourceFKMeasures_first_moment hq hp hup4
  refine ⟨μ₀, hset, ?_, hnp, hglobal⟩
  exact FK.SourceUniqueness.sourceDLRMeasures_eq_singleton_of_sourceFKMeasures_singleton
    FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin hq hp
    hset hnp Φ hΦ

/-- Interior `q < 1` form: the upper rate is exactly
`p′ = p / (p + q(1-p))`, so `4p′ < 1` gives the same full source-family
singleton and nonpercolation conclusion. -/
theorem squareGrid_sourceFKMeasures_q_lt_one_first_moment
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hprime4 : (primeNN q p : ℝ) * 4 < 1) :
    ∃ μ₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) hq hp1.le = {μ₀} ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        GlobalAtMostOne gridGraph ω) := by
  apply squareGrid_sourceFKMeasures_first_moment hq hp1.le
  rwa [FK.ClassicalSubcritical.upperRateNN_eq_primeNN_of_q_lt_one
    hq hp0 hp1 hq1]

/-- A concrete interior FK example.  At `q = 1/2` and `p = 1/16`,
`p′ = 2/17`, hence `4p′ = 8/17 < 1`.  Thus the nonvacuous source-family
singleton/nonpercolation theorem applies at these exact parameters. -/
theorem squareGrid_sourceFKMeasures_half_oneSixteenth :
    ∃ μ₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) (q := (1 : NNReal) / 2) (by positivity)
        (p := (1 : NNReal) / 16) (by
          apply le_of_lt
          rw [div_lt_iff₀ (by norm_num : (0 : NNReal) < 16)]
          norm_num) = {μ₀} ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        GlobalAtMostOne gridGraph ω) := by
  refine squareGrid_sourceFKMeasures_q_lt_one_first_moment
    (q := (1 : NNReal) / 2) (p := (1 : NNReal) / 16)
    (by positivity) ?_ (by positivity) ?_ ?_
  · rw [div_lt_iff₀ (by norm_num : (0 : NNReal) < 2)]
    norm_num
  · rw [div_lt_iff₀ (by norm_num : (0 : NNReal) < 16)]
    norm_num
  · rw [coe_primeNN _ _ (by positivity) (by
      rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 16)]
      norm_num)]
    norm_num [FK.prime]

private lemma nnreal_one_div_four_le_one : (1 : NNReal) / 4 ≤ 1 := by
  rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 4)]
  norm_num

/-- Explicit open-interval form of the full-family assembly, `0 ≤ p < 1/4`.
The endpoint `p = 0` is included; no assertion is made at `p = 1/4`. -/
theorem stagePrimal_fkFamily_q_one_of_lt_quarter
    {p : NNReal} (hp : p < (1 : NNReal) / 4) :
    ∃ μ₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      FKFamily stageExhaustion (q := 1) zero_lt_one
        (hp.le.trans nnreal_one_div_four_le_one) = {μ₀} ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        GlobalAtMostOne gridGraph ω) := by
  have hp₄ : (p : ℝ) * 4 < 1 := by
    have hp' : (p : ℝ) < (1 : ℝ) / 4 := by exact_mod_cast hp
    linarith
  exact stagePrimal_fkFamily_q_one_first_moment
    (hp.le.trans nnreal_one_div_four_le_one) hp₄

end FK.PlaneTopology.OrdinaryPrimalSubcritical

/-! ## Fully qualified declaration and axiom audit -/

#check @FK.PlaneTopology.OrdinaryPrimalSubcritical.ae_nonPercolating_bernoulliConst_grid_of_first_moment
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.ae_nonPercolating_bernoulliConst_grid_of_first_moment
#check @FK.PlaneTopology.OrdinaryPrimalSubcritical.stagePrimal_fkFamily_q_one_first_moment
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.stagePrimal_fkFamily_q_one_first_moment
#check @FK.PlaneTopology.OrdinaryPrimalSubcritical.ae_globalAtMostOne_of_mem_stagePrimal_fkFamily_q_one_first_moment
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.ae_globalAtMostOne_of_mem_stagePrimal_fkFamily_q_one_first_moment
#check @FK.PlaneTopology.OrdinaryPrimalSubcritical.stage_free_primal_limit_q_one_first_moment
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.stage_free_primal_limit_q_one_first_moment
#check @FK.PlaneTopology.OrdinaryPrimalSubcritical.stagePrimal_fkFamily_q_one_of_lt_quarter
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.stagePrimal_fkFamily_q_one_of_lt_quarter
#check @FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_first_moment
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_first_moment
#check @FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_q_one_first_moment
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_q_one_first_moment
#check @FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceDLRMeasures_first_moment
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceDLRMeasures_first_moment
#check @FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_q_lt_one_first_moment
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_q_lt_one_first_moment
#check @FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_half_oneSixteenth
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_half_oneSixteenth
