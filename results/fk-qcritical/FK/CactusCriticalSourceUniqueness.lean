import FK.CactusEnhancedUniqueness

/-!
# Critical-endpoint source uniqueness on the triangle cactus

The exact effective-rate calculation for the triangle cactus includes
nonpercolation at its homogeneous critical parameter.  Combined with the
all-parameter source uniqueness theorem, this proves a full source-FK and
cross-convention DLR singleton theorem through the critical upper-rate
endpoint.  The strictly enhanced interval above `pc0` is not asserted here.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2

namespace FK.CactusSource

open CurvatureVariance.Infra.Percolation
open Ultra V
open Ultra.TriangleCactus
open FK.SourceWindow FK.AGShift
open FK.SourceUniqueness FK.SourceRegions
open FK.InfiniteVolume FK.InfiniteVolume.ConventionTransport
open FK.Exploration.FKCoupling
open FK.Adaptive.NestedSumGeometry

noncomputable section

/-- The nonpositive part of the exact cactus criticality trichotomy is global
nonpercolation, hence vanishing one-root percolation probability at every root. -/
theorem percolationProb_eq_zero_of_le_pc0 (o : Vertex) (r : unitInterval)
    (hr : (r : ℝ) ≤ (pc0 : ℝ)) :
    percolationProb graph o r = 0 := by
  apply FK.ClusterTail.percolationProb_eq_zero_of_noInfiniteCluster
  have hreal : ((percolation graph r)
      {ω | FK.ClusterCover.HasInfiniteCluster graph ω}).toReal = 0 := by
    rw [← FK.CactusDeactivation.actualPr_homogeneous_eq_toReal]
    rcases eq_or_lt_of_le hr with heq | hlt
    · have hr0 : r = pc0 := Subtype.ext heq
      subst r
      exact homogeneous_criticality.2.2
    · exact homogeneous_criticality.1 r hlt
  rcases (ENNReal.toReal_eq_zero_iff _).mp hreal with hzero | htop
  · exact hzero
  · exact (measure_ne_top _ _ htop).elim

/-- The same critical nonpercolation statement in `NonPercolating` form. -/
theorem ae_nonPercolating_of_le_pc0 (r : unitInterval)
    (hr : (r : ℝ) ≤ (pc0 : ℝ)) :
    ∀ᵐ ω ∂(percolation graph r), ω ∈ FK.NonPercolating graph := by
  exact FK.InfiniteVolume.NestedAssembly.ae_nonPercolating_percolation_of_percolationProb_eq_zero
    r (fun o => percolationProb_eq_zero_of_le_pc0 o r hr)

/-- Above `pc0`, every root's ordinary percolation probability is nonzero.  Hence
-- the zero-percolation premise used below cannot be extended to this range. -/
theorem percolationProb_ne_zero_of_pc0_lt (o : Vertex) (r : unitInterval)
    (hr : (pc0 : ℝ) < (r : ℝ)) :
    percolationProb graph o r ≠ 0 := by
  apply FK.ReferenceBaseline.percolationProb_ne_zero_of_criticalProb_lt graph o
  rwa [FK.CactusDeactivation.criticalProb_graph_eq_pc0]

/-- In fact, the whole ordinary nonpercolation event is null above `pc0`.
-- This is a limitation of the ordinary-upper proof, not a nonuniqueness claim. -/
theorem percolation_nonPercolating_eq_zero_of_pc0_lt (o : Vertex) (r : unitInterval)
    (hr : (pc0 : ℝ) < (r : ℝ)) :
    percolation graph r (FK.NonPercolating graph) = 0 := by
  apply FK.ReferenceBaseline.percolation_nonPercolating_eq_zero_of_criticalProb_lt graph o
  rwa [FK.CactusDeactivation.criticalProb_graph_eq_pc0]

/-- **Full cactus source uniqueness through the ordinary critical upper-rate
endpoint.**  The hypothesis includes equality.  The conclusion is about the
whole `SourceFKMeasures` collection, not only source weak limits, and gives the
singleton form of every compatible geometric source-DLR class. -/
theorem sourceFKMeasures_singleton_and_all_dlr_of_upperRate_le_pc0
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (hpr : (upperRateNN q p : ℝ) ≤ (pc0 : ℝ)) :
    ∃ μ : ProbabilityMeasure (Configuration graph.edgeSet),
      SourceFKMeasures (G := graph) hq hp = {μ} ∧
      (∀ᵐ ω ∂(μ : Measure (graph.edgeSet → Bool)),
        ω ∈ FK.NonPercolating graph) ∧
      ∀ Φ : SourceConvention graph hq hp, IsSourceGeometry Φ →
        SourceDLRMeasures Φ = {μ} := by
  let _ : Nonempty Vertex := ⟨Sum.inl V.root⟩
  apply sourceFKMeasures_singleton_and_freeCoherent_of_zero_percolationProb_upper_all
    graph_connected (Sum.inl V.root) hq hp
  exact percolationProb_eq_zero_of_le_pc0 (Sum.inl V.root) _ hpr

/-- The cactus critical rate as a nonnegative real parameter. -/
noncomputable def pc0NN : NNReal := ⟨(pc0 : ℝ), pc0.2.1⟩

lemma pc0NN_le_one : pc0NN ≤ 1 := by
  rw [← NNReal.coe_le_coe]
  change (pc0 : ℝ) ≤ 1
  exact pc0_lt_one.le

lemma unitOfNN_pc0NN :
    FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN pc0NN pc0NN_le_one = pc0 := by
  apply Subtype.ext
  rfl

/-- A completely explicit nonvacuous endpoint instance: ordinary FK parameter
`q = 1`, `p = pc0`. -/
theorem sourceFKMeasures_singleton_and_all_dlr_q_one_pc0 :
    ∃ μ : ProbabilityMeasure (Configuration graph.edgeSet),
      SourceFKMeasures (G := graph) (q := 1) (p := pc0NN)
        zero_lt_one pc0NN_le_one = {μ} ∧
      (∀ᵐ ω ∂(μ : Measure (graph.edgeSet → Bool)),
        ω ∈ FK.NonPercolating graph) ∧
      ∀ Φ : SourceConvention graph (q := 1) (p := pc0NN) zero_lt_one pc0NN_le_one,
        IsSourceGeometry Φ → SourceDLRMeasures Φ = {μ} := by
  apply sourceFKMeasures_singleton_and_all_dlr_of_upperRate_le_pc0
    (q := 1) (p := pc0NN) zero_lt_one pc0NN_le_one
  rw [FK.ClassicalSubcritical.upperRateNN_q_one pc0NN_le_one]
  exact le_rfl

/-- Interior `q < 1` form of the critical-endpoint theorem.  No strict inequality
below `pc0` is required. -/
theorem sourceFKMeasures_singleton_and_all_dlr_q_lt_one_of_prime_le_pc0
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1)
    (hpr : (primeNN q p : ℝ) ≤ (pc0 : ℝ)) :
    ∃ μ : ProbabilityMeasure (Configuration graph.edgeSet),
      SourceFKMeasures (G := graph) hq hp1.le = {μ} ∧
      (∀ᵐ ω ∂(μ : Measure (graph.edgeSet → Bool)),
        ω ∈ FK.NonPercolating graph) ∧
      ∀ Φ : SourceConvention graph hq hp1.le, IsSourceGeometry Φ →
        SourceDLRMeasures Φ = {μ} := by
  apply sourceFKMeasures_singleton_and_all_dlr_of_upperRate_le_pc0 hq hp1.le
  rw [FK.ClassicalSubcritical.upperRateNN_eq_primeNN_of_q_lt_one hq hp0 hp1 hq1]
  exact hpr

end

end FK.CactusSource

#check @FK.CactusSource.percolationProb_eq_zero_of_le_pc0
#print axioms FK.CactusSource.percolationProb_eq_zero_of_le_pc0
#check @FK.CactusSource.ae_nonPercolating_of_le_pc0
#print axioms FK.CactusSource.ae_nonPercolating_of_le_pc0
#check @FK.CactusSource.percolationProb_ne_zero_of_pc0_lt
#print axioms FK.CactusSource.percolationProb_ne_zero_of_pc0_lt
#check @FK.CactusSource.percolation_nonPercolating_eq_zero_of_pc0_lt
#print axioms FK.CactusSource.percolation_nonPercolating_eq_zero_of_pc0_lt
#check @FK.CactusSource.pc0NN
#print axioms FK.CactusSource.pc0NN
#check @FK.CactusSource.pc0NN_le_one
#print axioms FK.CactusSource.pc0NN_le_one
#check @FK.CactusSource.unitOfNN_pc0NN
#print axioms FK.CactusSource.unitOfNN_pc0NN
#check @FK.CactusSource.sourceFKMeasures_singleton_and_all_dlr_of_upperRate_le_pc0
#print axioms FK.CactusSource.sourceFKMeasures_singleton_and_all_dlr_of_upperRate_le_pc0
#check @FK.CactusSource.sourceFKMeasures_singleton_and_all_dlr_q_one_pc0
#print axioms FK.CactusSource.sourceFKMeasures_singleton_and_all_dlr_q_one_pc0
#check @FK.CactusSource.sourceFKMeasures_singleton_and_all_dlr_q_lt_one_of_prime_le_pc0
#print axioms FK.CactusSource.sourceFKMeasures_singleton_and_all_dlr_q_lt_one_of_prime_le_pc0
