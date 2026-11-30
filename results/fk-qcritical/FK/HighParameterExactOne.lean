import FK.ClassicalSubcritical
import FK.SignedGridGlobalUniqueness
import FK.CoarseBondSite
import FK.SquareLatticeStarInterval

/-!
# An unconditional high-parameter primal FK exact-one phase

For `0 < q < 1`, the empty-device case of Proposition 4.2 gives the uniform
Bernoulli lower bound `Ber(p)` for every source FK law. If `Ber(p)` is
supercritical and `Ber(1-p)` satisfies the square-lattice first-moment bound,
then the complementary dual has no infinite cluster. The completed signed
all-rectangle geometry turns this into at-most-one primal infinite cluster;
the lower bound supplies existence. This is an exact-one phase theorem, not
an assertion of source-measure uniqueness.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2

namespace FK.HighParameterExactOne

open FK.InfiniteVolume
open FK.InfiniteVolume.NestedFiniteAssembly
open FK.InfiniteVolume.ConventionTransport
open FK.SourceUniqueness
open FK.SourceWindow
open FK.Configuration
open FK.ClusterCover
open FK.Planar
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open CurvatureVariance.Infra.Percolation

noncomputable section

universe u

/-- With no enhanced star edges, the lower parameters in Proposition 4.2(1)
are the original constant parameter. -/
lemma ltLowerParameters_empty_eq_const {E : Type*} {q p : NNReal}
    (hp1 : p < 1) (hp : (p : ℝ) ∈ Set.Ioo 0 1) (hqR : 0 < (q : ℝ))
    (hpp : (p : ℝ) < FKLimit.fkSingletonParameter (p : ℝ) (q : ℝ)) (Delta : ℕ) :
    FKLimit.ltLowerParameters (p : ℝ) (q : ℝ) hp hqR hpp Delta (∅ : Set E) =
      fun _ => unitOfNN p hp1.le := by
  funext e
  apply Subtype.ext
  simp [FKLimit.ltLowerParameters, FKLimit.unitParameters, FKLimit.raisedOn,
    unitOfNN]

/-- **Uniform ordinary lower comparison for the whole source family.**
The empty star and cycle families specialize Proposition 4.2 without any
enhancement, AG-shift, uniqueness, or nonpercolation premise. -/
theorem bernoulliConst_dominatedBy_sourceFKMeasure_q_lt_one
    {V : Type u} [Countable V] [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1)
    (e₀ : G.edgeSet) {μ : ProbabilityMeasure (Configuration G.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := G) hq hp1.le) :
    FKLimit.StochasticallyDominates μ
      (FKLimit.bernoulliProduct (fun _ : G.edgeSet => unitOfNN p hp1.le)) := by
  obtain ⟨E, hsource, hne⟩ :=
    exists_nonempty_sourceFKMeasure_tail hq hp1.le e₀ hμ
  let hp : (p : ℝ) ∈ Set.Ioo 0 1 :=
    ⟨by exact_mod_cast hp0, by exact_mod_cast hp1⟩
  let hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  let hpp : (p : ℝ) < FKLimit.fkSingletonParameter (p : ℝ) (q : ℝ) :=
    (FKLimit.self_lt_fkSingletonParameter_iff hp hqR).2 (by exact_mod_cast hq1)
  have hcomp := FK.Prop42Source.proposition_4_2_lt
    (E.exhaustion (G := G)) (E.data (G := G)) (E.data_vertex_injective (G := G))
    hq hp0 hp1 hq1 hsource
    (∅ : Set G.edgeSet) (fun _ => ∅) 0 ClassicalSubcritical.empty_isSeparatedDeviceFamily
    (by intro f hf; simp at hf) (by intro f hf; simp at hf)
    (∅ : Set G.edgeSet) (fun _ => ∅) 0 ClassicalSubcritical.empty_isSeparatedDeviceFamily
    (by intro f hf; simp at hf) (by intro f hf; simp at hf) hne
  have hdom := hcomp.1
  change FKLimit.StochasticallyDominates μ
    (FKLimit.bernoulliProduct
      (FKLimit.ltLowerParameters (p : ℝ) (q : ℝ) hp hqR hpp 0 ∅)) at hdom
  rwa [ltLowerParameters_empty_eq_const hp1 hp hqR hpp 0] at hdom

/-- The signed all-rectangle theorem supplies the geometric input in the exact
convention expected by the planar measure assembly. -/
theorem dualNonpercolationForcesPrimalAtMostOne_grid :
    DualNonpercolationForcesPrimalAtMostOne gridGraph gridDual gridCrossEquiv := by
  intro ω hdual
  exact PlaneTopology.SignedGridGlobalUniqueness.globalAtMostOne_of_dualNonpercolation
    hdual ((0, 0) : ℝ × ℝ)

/-- **Primal FK exact-one phase on the square grid.** Every source FK law,
including arbitrary-exhaustion weak limits and compatible source-DLR laws, has
almost surely exactly one infinite open cluster whenever the uniform primal
lower law is supercritical and its complementary dual law satisfies the
first-moment bound. -/
theorem ae_exactlyOneInfiniteCluster_of_supercritical_complement_first_moment
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
      ExactlyOneInfiniteCluster gridGraph ω := by
  let P : unitInterval := unitOfNN p hp1.le
  let e₀ : gridGraph.edgeSet :=
    ⟨s(((0 : ℤ), (0 : ℤ)), ((1 : ℤ), (0 : ℤ))), gridAdj_fst_add 0 0⟩
  have hlowerPM := bernoulliConst_dominatedBy_sourceFKMeasure_q_lt_one
    hq hp0 hp1 hq1 e₀ hμ
  have hlower : StochDom (bernoulliProduct (fun _ : gridGraph.edgeSet => P))
      (μ : Measure (Configuration gridGraph.edgeSet)) := by
    intro A hA hAupper
    change (FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet => P) : Measure _) A ≤
      (μ : Measure _) A
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact_mod_cast hlowerPM A hA hAupper
  have hone : bernoulliProduct (fun _ : gridGraph.edgeSet => P)
      {ω | HasInfiniteCluster gridGraph ω} = 1 := by
    change (FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet => P) : Measure _)
      {ω | HasInfiniteCluster gridGraph ω} = 1
    exact FK.ReferenceBaseline.percolation_hasInfiniteCluster_eq_one_of_criticalProb_lt
      gridGraph FK.SquareLatticeStar.origin
      (show criticalProb gridGraph FK.SquareLatticeStar.origin < (P : ℝ) by
        simpa only [P, unitOfNN] using hpc)
  let R : unitInterval := σ P
  have hroot : percolationProb gridGraph FK.SquareLatticeStar.origin R = 0 := by
    apply FK.SquareLatticeStarInterval.ordinary_nonpercolating_of_first_moment
    change (1 - (p : ℝ)) * 4 < 1
    exact hdual
  have hzeroR : percolation gridDual R {ω | HasInfiniteCluster gridDual ω} = 0 := by
    apply (FK.ReferenceBaseline.percolation_hasInfiniteCluster_eq_zero_iff_forall
      gridDual R).2
    intro x
    exact (FK.PercolationRoot.percolationProb_eq_zero_iff_root
      (o := FK.SquareLatticeStar.origin) (x := x)
      FK.SquareLatticeStar.grid_connected R).1 hroot
  apply ae_exactlyOneInfiniteCluster_of_primal_bernoulliProduct_stochDom
    gridGraph gridDual gridCrossEquiv (fun _ => P)
    (μ : Measure (Configuration gridGraph.edgeSet))
    dualNonpercolationForcesPrimalAtMostOne_grid hlower ?_ hone
  change percolation gridDual R {ω | HasInfiniteCluster gridDual ω} = 0
  exact hzeroR

/-- The same phase in the repository's full extended infinite-cluster count. -/
theorem ae_infiniteClusterCount_eq_one_of_supercritical_complement_first_moment
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
      InfiniteClusterErgodicity.infiniteClusterCount gridGraph ω = 1 := by
  filter_upwards [ae_exactlyOneInfiniteCluster_of_supercritical_complement_first_moment
    hq hq1 hp0 hp1 hpc hdual hμ] with ω hω
  exact (OrdinaryExactOne.globalExactlyOne_iff_infiniteClusterCount_eq_one
    gridGraph ω).1 hω

/-- The scalar phase window is nonempty. No value of the ordinary critical
probability is used beyond the proved strict bound `p_c < 1`. -/
theorem exists_supercritical_complement_first_moment_rate :
    ∃ p : NNReal, 0 < p ∧ p < 1 ∧
      criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ) ∧
      (1 - (p : ℝ)) * 4 < 1 := by
  let a : ℝ := max (criticalProb gridGraph FK.SquareLatticeStar.origin) (3 / 4)
  have ha1 : a < 1 :=
    max_lt OrdinaryExactOne.grid_criticalProb_lt_one (by norm_num)
  obtain ⟨r, har, hr1⟩ := exists_between ha1
  have h34 : (3 : ℝ) / 4 < r := (le_max_right _ _).trans_lt har
  have hr0 : 0 ≤ r := by linarith
  let p : NNReal := ⟨r, hr0⟩
  have hp0R : 0 < r := by linarith
  have hp0 : 0 < p := by exact_mod_cast hp0R
  have hp1 : p < 1 := by exact_mod_cast hr1
  have hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ) := by
    exact (le_max_left _ _).trans_lt har
  have hdual : (1 - (p : ℝ)) * 4 < 1 := by
    change (1 - r) * 4 < 1
    linarith
  exact ⟨p, hp0, hp1, hpc, hdual⟩

/-- For every `0 < q < 1`, an actual source FK measure exists in the proved
exact-one phase. The source family itself is not asserted to be a singleton. -/
theorem exists_sourceFKMeasure_exactlyOne_q_lt_one (q : NNReal)
    (hq : 0 < q) (hq1 : q < 1) :
    ∃ (p : NNReal) (_hp0 : 0 < p) (hp1 : p < 1)
      (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)),
      criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ) ∧
      (1 - (p : ℝ)) * 4 < 1 ∧
      μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le ∧
      ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
        InfiniteClusterErgodicity.infiniteClusterCount gridGraph ω = 1 := by
  obtain ⟨p, hp0, hp1, hpc, hdual⟩ := exists_supercritical_complement_first_moment_rate
  obtain ⟨μ, hweak⟩ := sourceWeakLimits_nonempty (G := gridGraph) hq hp1.le
  have hmem : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le :=
    mem_sourceFKMeasures_of_weak hq hp1.le hweak
  exact ⟨p, hp0, hp1, μ, hpc, hdual, hmem,
    ae_infiniteClusterCount_eq_one_of_supercritical_complement_first_moment
      hq hq1 hp0 hp1 hpc hdual hmem⟩

/-- A completely parameter-free existence statement, at the explicit FK
cluster-weight `q = 1/2`. -/
theorem exists_sourceFKMeasure_exactlyOne_q_oneHalf :
    ∃ (p : NNReal) (_hp0 : 0 < p) (hp1 : p < 1)
      (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)),
      μ ∈ SourceFKMeasures (G := gridGraph) (q := (1 : NNReal) / 2)
        (by norm_num) hp1.le ∧
      ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
        InfiniteClusterErgodicity.infiniteClusterCount gridGraph ω = 1 := by
  obtain ⟨p, hp0, hp1, μ, hpc, hdual, hmem, hcount⟩ :=
    exists_sourceFKMeasure_exactlyOne_q_lt_one ((1 : NNReal) / 2)
      (by norm_num) (by norm_num)
  exact ⟨p, hp0, hp1, μ, hmem, hcount⟩

end
end FK.HighParameterExactOne

#check @FK.HighParameterExactOne.ltLowerParameters_empty_eq_const
#print axioms FK.HighParameterExactOne.ltLowerParameters_empty_eq_const
#check @FK.HighParameterExactOne.bernoulliConst_dominatedBy_sourceFKMeasure_q_lt_one
#print axioms FK.HighParameterExactOne.bernoulliConst_dominatedBy_sourceFKMeasure_q_lt_one
#check @FK.HighParameterExactOne.dualNonpercolationForcesPrimalAtMostOne_grid
#print axioms FK.HighParameterExactOne.dualNonpercolationForcesPrimalAtMostOne_grid
#check @FK.HighParameterExactOne.ae_exactlyOneInfiniteCluster_of_supercritical_complement_first_moment
#print axioms FK.HighParameterExactOne.ae_exactlyOneInfiniteCluster_of_supercritical_complement_first_moment
#check @FK.HighParameterExactOne.ae_infiniteClusterCount_eq_one_of_supercritical_complement_first_moment
#print axioms FK.HighParameterExactOne.ae_infiniteClusterCount_eq_one_of_supercritical_complement_first_moment
#check @FK.HighParameterExactOne.exists_supercritical_complement_first_moment_rate
#print axioms FK.HighParameterExactOne.exists_supercritical_complement_first_moment_rate
#check @FK.HighParameterExactOne.exists_sourceFKMeasure_exactlyOne_q_lt_one
#print axioms FK.HighParameterExactOne.exists_sourceFKMeasure_exactlyOne_q_lt_one
#check @FK.HighParameterExactOne.exists_sourceFKMeasure_exactlyOne_q_oneHalf
#print axioms FK.HighParameterExactOne.exists_sourceFKMeasure_exactlyOne_q_oneHalf
