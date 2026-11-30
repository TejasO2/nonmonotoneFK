import FK.HighParameterSourceDLR
import FK.WideRectangleGeometry
import FK.ResidualTailDLR

/-!
# The common all-region source class in the high-parameter phase

In the square-lattice high-parameter window, the exact-one theorem gives the
at-most-one input for every source FK law, including every weak-limit branch.
Source Proposition 1.8(2) therefore identifies the entire source FK family
with every compatible all-region source-DLR class.  The selected free wide
limit is a member of that common class.

This is a specification/class identification, not strong uniqueness: two
members are equal exactly when their exterior-tail trims are equal.  No
agreement of those trims is assumed or proved here.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology

namespace FK.HighParameterSourceFamily

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.SourceUniqueness
open FK.SourceRegions
open FK.Configuration
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridRectangleDualLimit
open FK.PlaneTopology.WideRectangleDualLimit
open CurvatureVariance.Infra.Percolation

noncomputable section

/-- Every high-parameter source FK law has almost-sure global at-most-one. -/
theorem ae_globalAtMostOne_sourceFKMeasure {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le) :
    ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
      GlobalAtMostOne gridGraph ω := by
  filter_upwards [
    FK.HighParameterExactOne.ae_exactlyOneInfiniteCluster_of_supercritical_complement_first_moment
      hq hq1 hp₀ hp₁ hpc hdual hμ] with ω hω
  exact hω.2

/-- Every source FK law lies in every compatible all-region source-DLR class. -/
theorem mem_sourceDLRMeasures_of_sourceFKMeasure {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le) :
    μ ∈ SourceDLRMeasures Φ := by
  exact mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_globalAtMostOne
    FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin
    hq hp₁.le Φ hΦ hμ (ae_globalAtMostOne_sourceFKMeasure
      hq hq1 hp₀ hp₁ hpc hdual hμ)

/-- Direct weak-schedule form: an arbitrary source outer-boundary schedule on
an arbitrary induced vertex exhaustion has the common all-region DLR property. -/
theorem mem_sourceDLRMeasures_of_sourceWeakLimit {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceWeakLimits (G := gridGraph) hq hp₁.le) :
    μ ∈ SourceDLRMeasures Φ := by
  exact mem_sourceDLRMeasures_of_sourceFKMeasure hq hq1 hp₀ hp₁ hpc hdual Φ hΦ
    (mem_sourceFKMeasures_of_weak hq hp₁.le hμ)

/-- The whole source FK family is exactly each compatible all-region DLR class. -/
theorem sourceFKMeasures_eq_sourceDLRMeasures {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ) :
    SourceFKMeasures (G := gridGraph) hq hp₁.le = SourceDLRMeasures Φ := by
  ext μ
  constructor
  · exact mem_sourceDLRMeasures_of_sourceFKMeasure hq hq1 hp₀ hp₁ hpc hdual Φ hΦ
  · exact mem_sourceFKMeasures_of_dlr hq hp₁.le hΦ

/-- All compatible all-region source-DLR conventions have the same total class
in the high-parameter phase. -/
theorem sourceDLRMeasures_eq_sourceDLRMeasures {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ Ψ : SourceConvention gridGraph hq hp₁.le)
    (hΦ : IsSourceGeometry Φ) (hΨ : IsSourceGeometry Ψ) :
    SourceDLRMeasures Φ = SourceDLRMeasures Ψ := by
  rw [← sourceFKMeasures_eq_sourceDLRMeasures hq hq1 hp₀ hp₁ hpc hdual Φ hΦ,
    sourceFKMeasures_eq_sourceDLRMeasures hq hq1 hp₀ hp₁ hpc hdual Ψ hΨ]

/-- Every arbitrary-exterior free wide limit lies in every compatible
all-region source-DLR class. -/
theorem mem_sourceDLRMeasures_of_wideFreePrimalLimit {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ WideFreePrimalLimitMeasures hq hp₁.le) :
    μ ∈ SourceDLRMeasures Φ := by
  rw [wideFreePrimalLimitMeasures_eq_singleton_of_complement_first_moment
    hq hq1 hp₀ hp₁ hdual] at hμ
  rw [Set.mem_singleton_iff] at hμ
  subst μ
  exact FK.HighParameterSourceDLR.mem_sourceDLR_highPrimalStageLaw
    hq hq1 hp₀ hp₁ hpc hdual Φ hΦ

/-- The wide free-limit class is a subset of the common all-region class. -/
theorem wideFreePrimalLimitMeasures_subset_sourceDLRMeasures {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ) :
    WideFreePrimalLimitMeasures hq hp₁.le ⊆ SourceDLRMeasures Φ := by
  intro μ hμ
  exact mem_sourceDLRMeasures_of_wideFreePrimalLimit
    hq hq1 hp₀ hp₁ hpc hdual Φ hΦ hμ

/-- Within the common class, equality to the selected wide/square-stage law is
exactly equality of the exterior-tail trims. -/
theorem eq_highPrimalStageLaw_iff_tail_trim {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (E : VertexExhaustion GridV)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le) :
    μ = highPrimalStageLaw hq hq1 hp₀ hp₁ hdual ↔
      (μ : Measure (Configuration gridGraph.edgeSet)).trim FKLimit.tailSigma_le =
        ((highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
          ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
            Measure (Configuration gridGraph.edgeSet)).trim FKLimit.tailSigma_le := by
  let μ₀ := highPrimalStageLaw hq hq1 hp₀ hp₁ hdual
  have hμD : μ ∈ SourceDLRMeasures Φ :=
    mem_sourceDLRMeasures_of_sourceFKMeasure hq hq1 hp₀ hp₁ hpc hdual Φ hΦ hμ
  have h₀D : μ₀ ∈ SourceDLRMeasures Φ :=
    FK.HighParameterSourceDLR.mem_sourceDLR_highPrimalStageLaw
      hq hq1 hp₀ hp₁ hpc hdual Φ hΦ
  exact FK.InfiniteVolume.eq_iff_tail_trim_of_dlr
    (E.exhaustion (G := gridGraph)) (assignment E Φ) hq hp₁.le μ μ₀
    ((mem_sourceDLR_iff_mem_dlr_restrict E Φ μ).1 hμD)
    ((mem_sourceDLR_iff_mem_dlr_restrict E Φ μ₀).1 h₀D)

/-- Strong source uniqueness at the selected law is equivalent to every source
law having the same exterior-tail trim as that law. -/
theorem sourceFKMeasures_eq_singleton_high_iff_tail_trim {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (E : VertexExhaustion GridV)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ) :
    SourceFKMeasures (G := gridGraph) hq hp₁.le =
        {highPrimalStageLaw hq hq1 hp₀ hp₁ hdual} ↔
      ∀ μ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
        μ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le →
          (μ : Measure (Configuration gridGraph.edgeSet)).trim FKLimit.tailSigma_le =
            ((highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
              ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
                Measure (Configuration gridGraph.edgeSet)).trim FKLimit.tailSigma_le := by
  let μ₀ := highPrimalStageLaw hq hq1 hp₀ hp₁ hdual
  have h₀source : μ₀ ∈ SourceFKMeasures (G := gridGraph) hq hp₁.le :=
    FK.HighParameterSourceDLR.mem_sourceFKMeasures_highPrimalStageLaw
      hq hq1 hp₀ hp₁ hpc hdual Φ hΦ
  constructor
  · intro hset μ hμ
    have hμ₀ : μ = μ₀ := by
      rw [hset] at hμ
      exact Set.mem_singleton_iff.mp hμ
    subst μ
    rfl
  · intro htail
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨h₀source, ?_⟩
    intro μ hμ
    exact (eq_highPrimalStageLaw_iff_tail_trim
      hq hq1 hp₀ hp₁ hpc hdual E Φ hΦ hμ).2 (htail μ hμ)

/-- The common-class theorem is nonvacuous at every `0 < q < 1`: an actual
supercritical primal rate with complementary first-moment bound supplies both
the class identification and the wide free-limit singleton. -/
theorem exists_common_sourceDLR_class_q_lt_one (q : NNReal)
    (hq : 0 < q) (hq1 : q < 1) :
    ∃ (p : NNReal) (hp₀ : 0 < p) (hp₁ : p < 1)
      (hdual : (1 - (p : ℝ)) * 4 < 1),
      criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ) ∧
      ∀ (Φ : SourceConvention gridGraph hq hp₁.le), IsSourceGeometry Φ →
        SourceFKMeasures (G := gridGraph) hq hp₁.le = SourceDLRMeasures Φ ∧
        WideFreePrimalLimitMeasures hq hp₁.le =
          {highPrimalStageLaw hq hq1 hp₀ hp₁ hdual} ∧
        highPrimalStageLaw hq hq1 hp₀ hp₁ hdual ∈ SourceDLRMeasures Φ := by
  obtain ⟨p, hp₀, hp₁, hpc, hdual⟩ :=
    FK.HighParameterExactOne.exists_supercritical_complement_first_moment_rate
  refine ⟨p, hp₀, hp₁, hdual, hpc, ?_⟩
  intro Φ hΦ
  exact ⟨sourceFKMeasures_eq_sourceDLRMeasures
      hq hq1 hp₀ hp₁ hpc hdual Φ hΦ,
    wideFreePrimalLimitMeasures_eq_singleton_of_complement_first_moment
      hq hq1 hp₀ hp₁ hdual,
    FK.HighParameterSourceDLR.mem_sourceDLR_highPrimalStageLaw
      hq hq1 hp₀ hp₁ hpc hdual Φ hΦ⟩

end
end FK.HighParameterSourceFamily

#check @FK.HighParameterSourceFamily.ae_globalAtMostOne_sourceFKMeasure
#print axioms FK.HighParameterSourceFamily.ae_globalAtMostOne_sourceFKMeasure
#check @FK.HighParameterSourceFamily.mem_sourceDLRMeasures_of_sourceFKMeasure
#print axioms FK.HighParameterSourceFamily.mem_sourceDLRMeasures_of_sourceFKMeasure
#check @FK.HighParameterSourceFamily.sourceFKMeasures_eq_sourceDLRMeasures
#print axioms FK.HighParameterSourceFamily.sourceFKMeasures_eq_sourceDLRMeasures
#check @FK.HighParameterSourceFamily.sourceDLRMeasures_eq_sourceDLRMeasures
#print axioms FK.HighParameterSourceFamily.sourceDLRMeasures_eq_sourceDLRMeasures
#check @FK.HighParameterSourceFamily.mem_sourceDLRMeasures_of_wideFreePrimalLimit
#print axioms FK.HighParameterSourceFamily.mem_sourceDLRMeasures_of_wideFreePrimalLimit
#check @FK.HighParameterSourceFamily.wideFreePrimalLimitMeasures_subset_sourceDLRMeasures
#print axioms FK.HighParameterSourceFamily.wideFreePrimalLimitMeasures_subset_sourceDLRMeasures
#check @FK.HighParameterSourceFamily.eq_highPrimalStageLaw_iff_tail_trim
#print axioms FK.HighParameterSourceFamily.eq_highPrimalStageLaw_iff_tail_trim
#check @FK.HighParameterSourceFamily.sourceFKMeasures_eq_singleton_high_iff_tail_trim
#print axioms FK.HighParameterSourceFamily.sourceFKMeasures_eq_singleton_high_iff_tail_trim
#check @FK.HighParameterSourceFamily.mem_sourceDLRMeasures_of_sourceWeakLimit
#print axioms FK.HighParameterSourceFamily.mem_sourceDLRMeasures_of_sourceWeakLimit
#check @FK.HighParameterSourceFamily.exists_common_sourceDLR_class_q_lt_one
#print axioms FK.HighParameterSourceFamily.exists_common_sourceDLR_class_q_lt_one
