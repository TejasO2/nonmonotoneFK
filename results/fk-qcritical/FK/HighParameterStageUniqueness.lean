import FK.CrossedFreeDLRUniqueness
import FK.HighParameterExactOne

/-!
# High-parameter uniqueness of square-stage free primal limits

This module specializes the actual crossed-dual subcritical uniqueness theorem
using `prime(q, dualParameter q p) = 1-p`.  It concerns arbitrary convergent
exterior schedules on the fixed square-stage exhaustion.  It does not assert
uniqueness for another exhaustion, for an all-region source convention, or for
`SourceFKMeasures`.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology

namespace FK.PlaneTopology.GridRectangleDualLimit

open FK.InfiniteVolume
open FK.Finite FK.FinitePlane
open FK.Configuration
open FK.NestedMixture
open FK.NestedFinDLR
open FK.InfiniteVolume.EdgeRelabel
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal

noncomputable section

/-- The prime upper rate at the actual finite-volume dual parameter is exactly
the ordinary complementary rate. -/
theorem coe_primeUnitInterval_dualParameter {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    ((primeUnitInterval hq (dualParameter_lt_one hq hp₀ hp₁.le) :
      unitInterval) : ℝ) = 1 - (p : ℝ) := by
  change FK.prime (q : ℝ) (dualParameter q p : ℝ) = 1 - (p : ℝ)
  rw [FK.InfiniteVolume.coe_dualParameter_eq_one_sub_prime hq hp₁.le]
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hp0R : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hp1R : (p : ℝ) ≤ 1 := by exact_mod_cast hp₁.le
  rw [← FK.dual_eq_one_sub_prime (FK.denominator_ne_zero hqR hp0R hp1R)]
  exact FK.prime_dual hqR hp0R hp1R

/-- The selected primal law obtained by complementing the unique crossed free
DLR law at the high primal parameter. -/
noncomputable def highPrimalStageLaw {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) :
    ProbabilityMeasure (Configuration gridGraph.edgeSet) :=
  ProbabilityMeasure.map (ProbabilityMeasure.map
    (stageDualCrossLaw hq hq1 (dualParameter_pos hq hp₀ hp₁)
      (dualParameter_lt_one hq hp₀ hp₁.le)
      (fun x => lt_criticalProb_of_first_moment
        (show ((primeUnitInterval hq
          (dualParameter_lt_one hq hp₀ hp₁.le) : unitInterval) : ℝ) * 4 < 1 by
            rw [coe_primeUnitInterval_dualParameter hq hp₀ hp₁]
            exact hdual) x))
    (config gridCrossEquiv).symm) (cfgDual gridGraph.edgeSet)

/-- Every convergent arbitrary-exterior, free-boundary square-stage limit at
the high primal parameter equals the complement of the selected dual law. -/
theorem stage_free_primal_limit_of_complement_first_moment {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (η : ∀ k, (stageExhaustion.box k).Exterior)
    (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hμ : Tendsto (fun k => (stageExhaustion.box k).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) (η k))
      atTop (𝓝 μ)) :
    μ = highPrimalStageLaw hq hq1 hp₀ hp₁ hdual := by
  unfold highPrimalStageLaw
  apply stage_free_primal_limit_of_first_moment hq hq1 hp₀ hp₁ _ η μ hμ
  rw [coe_primeUnitInterval_dualParameter hq hp₀ hp₁]
  exact hdual

/-- Pairwise uniqueness of the fixed-stage weak-limit branch. -/
theorem stage_free_primal_limits_eq_of_complement_first_moment {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    {μ ν : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    {η : ∀ k, (stageExhaustion.box k).Exterior}
    (hμ : Tendsto (fun k => (stageExhaustion.box k).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) (η k))
      atTop (𝓝 μ))
    {ξ : ∀ k, (stageExhaustion.box k).Exterior}
    (hν : Tendsto (fun k => (stageExhaustion.box k).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) (ξ k))
      atTop (𝓝 ν)) :
    μ = ν :=
  (stage_free_primal_limit_of_complement_first_moment
    hq hq1 hp₀ hp₁ hdual η μ hμ).trans
  (stage_free_primal_limit_of_complement_first_moment
    hq hq1 hp₀ hp₁ hdual ξ ν hν).symm

end
end FK.PlaneTopology.GridRectangleDualLimit

#check @FK.PlaneTopology.GridRectangleDualLimit.coe_primeUnitInterval_dualParameter
#print axioms FK.PlaneTopology.GridRectangleDualLimit.coe_primeUnitInterval_dualParameter
#check @FK.PlaneTopology.GridRectangleDualLimit.highPrimalStageLaw
#print axioms FK.PlaneTopology.GridRectangleDualLimit.highPrimalStageLaw
#check @FK.PlaneTopology.GridRectangleDualLimit.stage_free_primal_limit_of_complement_first_moment
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stage_free_primal_limit_of_complement_first_moment
#check @FK.PlaneTopology.GridRectangleDualLimit.stage_free_primal_limits_eq_of_complement_first_moment
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stage_free_primal_limits_eq_of_complement_first_moment


namespace FK.PlaneTopology.GridRectangleDualLimit

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology
open FK.InfiniteVolume
open FK.Finite FK.FinitePlane
open FK.Configuration
open FK.NestedMixture
open FK.NestedFinDLR
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.EdgeRelabel
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal

noncomputable section

/-- A source-boundary dual limit along any strictly increasing subsequence of
stages still belongs to the original crossed free-DLR class.  The final
compatibility step restores every stage omitted by the subsequence. -/
theorem mem_dlr_stageDualCross_of_reindexed_subcritical_prime
    {q r : NNReal} (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (α : ∀ k, (stageDualBox k).BoundaryPartition)
    (hα : ∀ k, CrossSourceBoundaryClass (α k))
    (ν : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hν : IsFKLimit (stageDualGrowingFamily.reindex φ hφ).exh hq hr₁.le
      (fun k => α (φ k)) ν)
    (hs : ∀ x : GridV,
      ((primeUnitInterval hq hr₁ : unitInterval) : ℝ) <
        CurvatureVariance.Infra.Percolation.criticalProb gridDual x) :
    ProbabilityMeasure.map ν (config gridCrossEquiv) ∈
      DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le := by
  let F' := stageDualCrossFamily.reindex φ hφ
  let data' := SimpleGraphBoxData.reindex stageDualCrossFamily stageDualCrossData φ hφ
  let νd : ProbabilityMeasure (Configuration gridDual.edgeSet) :=
    ProbabilityMeasure.map ν (config gridCrossEquiv)
  let s : unitInterval := primeUnitInterval hq hr₁
  let ρ : ProbabilityMeasure (Configuration gridDual.edgeSet) :=
    FKLimit.bernoulliProduct (fun _ => s)
  have hlim : IsFKLimit F'.exh hq hr₁.le (fun k => α (φ k)) νd := by
    exact FK.InfiniteVolume.EdgeRelabel.isFKLimit_map
      (stageDualGrowingFamily.reindex φ hφ).exh gridCrossEquiv hq hr₁.le
      (fun k => α (φ k)) ν hν
  have hdom : ∀ n, FKLimit.StochasticallyDominates ρ
      ((F'.box n).finiteVolumeLaw hq hr₁.le (α (φ n))) := by
    intro n
    have hprime := stochasticallyDominates_bernoulliPrime_finiteVolumeLaw
      (stageDualBox (φ n)) hq hr₀ hr₁ hq1 (α (φ n))
    have hmap := FK.InfiniteVolume.EdgeRelabel.stochasticallyDominates_map_config
      gridCrossEquiv ρ ((stageDualBox (φ n)).finiteVolumeLaw hq hr₁.le (α (φ n)))
      hprime
    rw [map_bernoulliProduct_config, map_finiteVolumeLaw] at hmap
    exact hmap
  have hnoPerc : ∀ x : GridV, (ρ : Measure (Configuration gridDual.edgeSet))
      {ω | {z : GridV | CurvatureVariance.Infra.Percolation.OpenConnected
        gridDual ω Set.univ x z}.Infinite} = 0 :=
    bernoulliProduct_prime_noPerc_of_subcritical
      FK.SquareLatticeStar.grid_connected hq hr₁ hs
  have hglobal : ∀ᵐ ω ∂(νd : Measure (Configuration gridDual.edgeSet)),
      GlobalAtMostOne gridDual ω :=
    ae_globalAtMostOne_of_dominated_fkLimit
      FK.SquareLatticeStar.grid_connected F'.exh hq hr₁.le
      (fun k => α (φ k)) νd ρ hlim hdom hnoPerc
  have hν' : νd ∈ DLRMeasures F'.exh data'.free hq hr₁.le := by
    exact NestedFinDLR.GlobalClosure.mem_dlrMeasures_of_globalAtMostOne_growingFamily_outerStage
      FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin
      F' data' (fun n => stageDualCrossData_vertex_injective (φ n))
      hq hr₀ hr₁ (fun k => α (φ k)) hlim
      (fun {_ _} hkn x => stageDualCrossData_nest_compat (hφ.monotone hkn) x)
      (fun n => externallySupportedOn_stageDualCrossData (hα (φ n)))
      data'.free data'.free_isGeometric hglobal
  change νd ∈ DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le
  intro m
  obtain ⟨j, hj⟩ := (hφ.tendsto_atTop.eventually (eventually_ge_atTop m)).exists
  exact CoherentAllBoxes.isDLR_of_isDLR_of_compatible
    (stageDualCrossFamily.box m) (stageDualCrossFamily.box (φ j)) hq hr₁.le
    (stageDualCrossData.free.partition m) (stageDualCrossData.measurable_components m)
    (stageDualCrossData.free.partition (φ j))
    (stageDualCrossData.measurable_components (φ j)) νd (hν' j) (fun ξ => by
      exact isDLR_free_conditionalLaw_nested
        (stageDualCrossFamily.nest m (φ j) hj)
        (constantBoxData stageDualCrossData m)
        (constantBoxData stageDualCrossData (φ j))
        (stageDualCrossData_nest_compat hj)
        (stageDualCrossData_vertex_injective (φ j)) hq hr₀ hr₁ ξ)

end
end FK.PlaneTopology.GridRectangleDualLimit

#check @FK.PlaneTopology.GridRectangleDualLimit.mem_dlr_stageDualCross_of_reindexed_subcritical_prime
#print axioms FK.PlaneTopology.GridRectangleDualLimit.mem_dlr_stageDualCross_of_reindexed_subcritical_prime


namespace FK.PlaneTopology.GridRectangleDualLimit

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology
open FK.InfiniteVolume
open FK.Finite FK.FinitePlane
open FK.Configuration
open FK.NestedMixture
open FK.NestedFinDLR
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.EdgeRelabel
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal

noncomputable section

local instance stageSetoidMeasurableSpace (V : Type*) : MeasurableSpace (Setoid V) := ⊤

/-- The square stages reindexed along a strictly increasing sequence. -/
noncomputable def stageReindexedExhaustion (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    BoxExhaustion gridGraph.edgeSet where
  box n := stageExhaustion.box (φ n)
  monotone _ _ hmn := stageExhaustion.monotone (hφ.monotone hmn)
  covers e := by
    obtain ⟨m, hm⟩ := stageExhaustion.covers e
    obtain ⟨n, hn⟩ := (hφ.tendsto_atTop.eventually (eventually_ge_atTop m)).exists
    exact ⟨n, stageExhaustion.monotone hn hm⟩

/-- Arbitrary-exterior free-primal identification along every strictly
increasing reindexing of the square stages. -/
theorem stage_reindexed_free_primal_limit_of_subcritical_prime
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hs : ∀ x : GridV,
      ((primeUnitInterval hq (dualParameter_lt_one hq hp₀ hp₁.le) :
        unitInterval) : ℝ) < CurvatureVariance.Infra.Percolation.criticalProb gridDual x)
    (η : ∀ k, (stageExhaustion.box k).Exterior)
    (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hμ : Tendsto (fun k => (stageExhaustion.box (φ k)).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (stageDim (φ k)) (stageDim (φ k))).freeBoundary)
      (η (φ k))) atTop (𝓝 μ)) :
    μ = ProbabilityMeasure.map (ProbabilityMeasure.map
      (stageDualCrossLaw hq hq1 (dualParameter_pos hq hp₀ hp₁)
        (dualParameter_lt_one hq hp₀ hp₁.le) hs)
      (config gridCrossEquiv).symm) (cfgDual gridGraph.edgeSet) := by
  let E := stageReindexedExhaustion φ hφ
  have hμE : Tendsto (fun k => (E.box k).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (stageDim (φ k)) (stageDim (φ k))).freeBoundary)
      (η (φ k))) atTop (𝓝 μ) := hμ
  have hdualT := tendsto_conditionalLaw_cfgDual E (fun k => StageFace (φ k))
    (fun k => stageDualSource (φ k)) (fun k => stageDualTarget (φ k)) hq hp₁.le
    (fun k _ => (rectanglePrimal (stageDim (φ k)) (stageDim (φ k))).freeBoundary)
    (fun _ => measurable_const)
    (fun k _ => exteriorBoundary (stageDim (φ k)) (stageDim (φ k)))
    (fun _ => measurable_const)
    (fun k => stageBox_fkPMF_exterior_duality (φ k) hq hp₀ hp₁)
    (fun k => η (φ k)) μ hμE
  have hν : IsFKLimit (stageDualGrowingFamily.reindex φ hφ).exh hq
      (dualParameter_le_one hq hp₁.le)
      (fun k => exteriorBoundary (stageDim (φ k)) (stageDim (φ k)))
      (ProbabilityMeasure.map μ (cfgDual gridGraph.edgeSet)) := by
    apply (tendsto_finiteVolumeLaw_iff_tendsto_conditionalLaw
      (stageDualGrowingFamily.reindex φ hφ).exh hq
      (dualParameter_le_one hq hp₁.le)
      (fun k _ => exteriorBoundary (stageDim (φ k)) (stageDim (φ k)))
      (fun k => extDual (stageExhaustion.box (φ k)) (η (φ k)))
      (ProbabilityMeasure.map μ (cfgDual gridGraph.edgeSet))).2
    exact hdualT
  have hmem := mem_dlr_stageDualCross_of_reindexed_subcritical_prime
    hq hq1 (dualParameter_pos hq hp₀ hp₁)
    (dualParameter_lt_one hq hp₀ hp₁.le) φ hφ
    (fun k => exteriorBoundary (stageDim k) (stageDim k))
    exteriorBoundary_crossSourceBoundaryClass
    (ProbabilityMeasure.map μ (cfgDual gridGraph.edgeSet)) hν hs
  rw [stageDualCrossLaw_spec hq hq1 (dualParameter_pos hq hp₀ hp₁)
    (dualParameter_lt_one hq hp₀ hp₁.le) hs] at hmem
  have hdualEq : ProbabilityMeasure.map μ (cfgDual gridGraph.edgeSet) =
      ProbabilityMeasure.map
        (stageDualCrossLaw hq hq1 (dualParameter_pos hq hp₀ hp₁)
          (dualParameter_lt_one hq hp₀ hp₁.le) hs)
        (config gridCrossEquiv).symm := by
    apply FK.InfiniteVolume.EdgeRelabel.map_config_injective gridCrossEquiv
    change ProbabilityMeasure.map (ProbabilityMeasure.map μ (cfgDual gridGraph.edgeSet))
        (config gridCrossEquiv) =
      ProbabilityMeasure.map (ProbabilityMeasure.map
        (stageDualCrossLaw hq hq1 (dualParameter_pos hq hp₀ hp₁)
          (dualParameter_lt_one hq hp₀ hp₁.le) hs)
        (config gridCrossEquiv).symm) (config gridCrossEquiv)
    rw [FK.InfiniteVolume.EdgeRelabel.map_config_map_config_symm]
    exact Set.mem_singleton_iff.mp hmem
  calc
    μ = ProbabilityMeasure.map (ProbabilityMeasure.map μ (cfgDual gridGraph.edgeSet))
        (cfgDual gridGraph.edgeSet) := (map_cfgDual_map_cfgDual μ).symm
    _ = _ := by rw [hdualEq]

/-- High-parameter form of reindexed stage identification. -/
theorem stage_reindexed_free_primal_limit_of_complement_first_moment
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (η : ∀ k, (stageExhaustion.box k).Exterior)
    (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hμ : Tendsto (fun k => (stageExhaustion.box (φ k)).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (stageDim (φ k)) (stageDim (φ k))).freeBoundary)
      (η (φ k))) atTop (𝓝 μ)) :
    μ = highPrimalStageLaw hq hq1 hp₀ hp₁ hdual := by
  unfold highPrimalStageLaw
  apply stage_reindexed_free_primal_limit_of_subcritical_prime
    hq hq1 hp₀ hp₁ φ hφ _ η μ hμ

/-- Not merely every convergent subsequence, but the whole arbitrary-exterior
free-primal stage sequence converges at the high parameter. -/
theorem tendsto_stage_free_primal_conditionalLaw_of_complement_first_moment
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (η : ∀ k, (stageExhaustion.box k).Exterior) :
    Tendsto (fun k => (stageExhaustion.box k).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) (η k))
      atTop (𝓝 (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual)) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro μ hcluster
  obtain ⟨φ, hφ, hμ⟩ := hcluster.tendsto_subseq
  apply stage_reindexed_free_primal_limit_of_complement_first_moment
    hq hq1 hp₀ hp₁ hdual φ hφ η μ
  simpa only [Function.comp_def] using hμ

/-- The actual arbitrary-exterior free square-stage weak-limit class. -/
def StageFreePrimalLimitMeasures {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) :
    Set (ProbabilityMeasure (Configuration gridGraph.edgeSet)) :=
  {μ | ∃ η : ∀ k, (stageExhaustion.box k).Exterior,
    Tendsto (fun k => (stageExhaustion.box k).conditionalLaw hq hp
      (fun _ => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) (η k))
      atTop (𝓝 μ)}

/-- The high square-stage free-limit branch is a singleton, including
nonemptiness and full-sequence convergence. -/
theorem stageFreePrimalLimitMeasures_eq_singleton_of_complement_first_moment
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) :
    StageFreePrimalLimitMeasures hq hp₁.le =
      {highPrimalStageLaw hq hq1 hp₀ hp₁ hdual} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  constructor
  · refine ⟨fun k => (stageExhaustion.box k).closedExterior, ?_⟩
    exact tendsto_stage_free_primal_conditionalLaw_of_complement_first_moment
      hq hq1 hp₀ hp₁ hdual _
  · intro μ hμ
    obtain ⟨η, hη⟩ := hμ
    exact stage_free_primal_limit_of_complement_first_moment
      hq hq1 hp₀ hp₁ hdual η μ hη

end
end FK.PlaneTopology.GridRectangleDualLimit

#check @FK.PlaneTopology.GridRectangleDualLimit.stage_reindexed_free_primal_limit_of_subcritical_prime
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stage_reindexed_free_primal_limit_of_subcritical_prime
#check @FK.PlaneTopology.GridRectangleDualLimit.tendsto_stage_free_primal_conditionalLaw_of_complement_first_moment
#print axioms FK.PlaneTopology.GridRectangleDualLimit.tendsto_stage_free_primal_conditionalLaw_of_complement_first_moment
#check @FK.PlaneTopology.GridRectangleDualLimit.stageFreePrimalLimitMeasures_eq_singleton_of_complement_first_moment
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageFreePrimalLimitMeasures_eq_singleton_of_complement_first_moment


namespace FK.PlaneTopology.GridRectangleDualLimit

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology
open FK.InfiniteVolume
open FK.Finite FK.FinitePlane
open FK.Configuration
open FK.NestedMixture
open FK.NestedFinDLR
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.EdgeRelabel
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal

noncomputable section

/-- The actual global square-grid endpoint data for the square stages. -/
noncomputable def stagePrimalData : SimpleGraphBoxData gridGraph stageExhaustion.box where
  vertex k := stageVertex k
  endpoint k e := by
    let e' : ↥(stageEdges k) := ⟨e.1, e.2⟩
    have h := (stageGlobalEmbedding k).primal.endpoint ((stageLocalEdgeEquiv k).symm e')
    change s(stageVertex k
        ((rectanglePrimal (stageDim k) (stageDim k)).source ((stageLocalEdgeEquiv k).symm e')),
      stageVertex k
        ((rectanglePrimal (stageDim k) (stageDim k)).target ((stageLocalEdgeEquiv k).symm e'))) =
      (stagePrimalLabel k ((stageLocalEdgeEquiv k).symm e') : Sym2 GridV) at h
    change s(stageVertex k
        ((rectanglePrimal (stageDim k) (stageDim k)).source ((stageLocalEdgeEquiv k).symm e')),
      stageVertex k
        ((rectanglePrimal (stageDim k) (stageDim k)).target ((stageLocalEdgeEquiv k).symm e'))) = e'.1.1
    rw [stagePrimalLabel_stageLocalEdgeEquiv_symm] at h
    exact h

lemma stagePrimalData_vertex_injective (k : ℕ) :
    Function.Injective (stagePrimalData.vertex k) := by
  exact translatedGridVertex_injective (lowerLeft k)

lemma stagePrimal_free_sourceBoundaryClasses :
    Prop42Source.SourceBoundaryClasses stagePrimalData
      (fun k => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) := by
  intro k c hc
  exact (stageBox k).graph.hasSingletonBoundaryClass_free c

lemma stageBox_edges_nonempty (k : ℕ) : Nonempty (stageBox k).edges := by
  exact ⟨(stageLocalEdgeEquiv k) (Sum.inl (0, 0))⟩

/-- The selected high-primal stage law dominates the ordinary Bernoulli
product with the original, unshifted parameter `p`. -/
theorem highPrimalStageLaw_dominates_bernoulli {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) :
    FKLimit.StochasticallyDominates (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual)
      (FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet =>
        FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN p hp₁.le)) := by
  have htend := tendsto_stage_free_primal_conditionalLaw_of_complement_first_moment
    hq hq1 hp₀ hp₁ hdual (fun k => (stageExhaustion.box k).closedExterior)
  have hlim : IsFKLimit stageExhaustion hq hp₁.le
      (fun k => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary)
      (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual) := by
    apply (tendsto_finiteVolumeLaw_iff_tendsto_conditionalLaw
      stageExhaustion hq hp₁.le
      (fun k _ => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary)
      (fun k => (stageExhaustion.box k).closedExterior)
      (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual)).2
    exact htend
  let hp : (p : ℝ) ∈ Set.Ioo 0 1 :=
    ⟨by exact_mod_cast hp₀, by exact_mod_cast hp₁⟩
  let hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  let hpp : (p : ℝ) < FKLimit.fkSingletonParameter (p : ℝ) (q : ℝ) :=
    (FKLimit.self_lt_fkSingletonParameter_iff hp hqR).2 (by exact_mod_cast hq1)
  have hcomp := FK.Prop42Source.lt_fkLimit_sandwich_of_source_devices
    stageExhaustion stagePrimalData
    (fun k => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary)
    stagePrimal_free_sourceBoundaryClasses stagePrimalData_vertex_injective
    hq hp₀ hp₁ hq1 hlim
    (∅ : Set gridGraph.edgeSet) (fun _ => ∅) 0 ClassicalSubcritical.empty_isSeparatedDeviceFamily
    (by intro f hf; simp at hf) (by intro f hf; simp at hf)
    (∅ : Set gridGraph.edgeSet) (fun _ => ∅) 0 ClassicalSubcritical.empty_isSeparatedDeviceFamily
    (by intro f hf; simp at hf) (by intro f hf; simp at hf) stageBox_edges_nonempty
  have hdom := hcomp.1
  change FKLimit.StochasticallyDominates (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual)
    (FKLimit.bernoulliProduct
      (FKLimit.ltLowerParameters (p : ℝ) (q : ℝ) hp hqR hpp 0 ∅)) at hdom
  rwa [FK.HighParameterExactOne.ltLowerParameters_empty_eq_const hp₁ hp hqR hpp 0] at hdom

end
end FK.PlaneTopology.GridRectangleDualLimit

#check @FK.PlaneTopology.GridRectangleDualLimit.stagePrimalData
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stagePrimalData
#check @FK.PlaneTopology.GridRectangleDualLimit.highPrimalStageLaw_dominates_bernoulli
#print axioms FK.PlaneTopology.GridRectangleDualLimit.highPrimalStageLaw_dominates_bernoulli


namespace FK.PlaneTopology.GridRectangleDualLimit

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology
open FK.InfiniteVolume
open FK.InfiniteVolume.NestedFiniteAssembly
open FK.Finite FK.FinitePlane
open FK.Configuration
open FK.ClusterCover
open FK.Planar
open FK.NestedMixture
open FK.NestedFinDLR
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.EdgeRelabel
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal
open CurvatureVariance.Infra.Percolation

noncomputable section

/-- The unique high square-stage law has exactly one infinite open cluster
whenever its ordinary lower law is supercritical. -/
theorem ae_exactlyOneInfiniteCluster_highPrimalStageLaw {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1) :
    ∀ᵐ ω ∂((highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
      ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
        Measure (Configuration gridGraph.edgeSet)),
      ExactlyOneInfiniteCluster gridGraph ω := by
  let P : unitInterval := unitOfNN p hp₁.le
  have hlowerPM := highPrimalStageLaw_dominates_bernoulli hq hq1 hp₀ hp₁ hdual
  have hlower : StochDom (bernoulliProduct (fun _ : gridGraph.edgeSet => P))
      ((highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
        ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
        Measure (Configuration gridGraph.edgeSet)) := by
    intro A hA hAupper
    change (FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet => P) : Measure _) A ≤
      ((highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
        ProbabilityMeasure (Configuration gridGraph.edgeSet)) : Measure _) A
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
    ((highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
      ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
      Measure (Configuration gridGraph.edgeSet))
    FK.HighParameterExactOne.dualNonpercolationForcesPrimalAtMostOne_grid
    hlower ?_ hone
  change percolation gridDual R {ω | HasInfiniteCluster gridDual ω} = 0
  exact hzeroR

/-- Extended infinite-cluster count form for the unique high stage law. -/
theorem ae_infiniteClusterCount_eq_one_highPrimalStageLaw {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1) :
    ∀ᵐ ω ∂((highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
      ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
        Measure (Configuration gridGraph.edgeSet)),
      InfiniteClusterErgodicity.infiniteClusterCount gridGraph ω = 1 := by
  filter_upwards [ae_exactlyOneInfiniteCluster_highPrimalStageLaw
    hq hq1 hp₀ hp₁ hpc hdual] with ω hω
  exact (OrdinaryExactOne.globalExactlyOne_iff_infiniteClusterCount_eq_one
    gridGraph ω).1 hω

/-- At every fixed `0 < q < 1`, there is an actual ordinary supercritical
parameter for which the high square-stage branch is a singleton with count one. -/
theorem exists_high_primal_stage_singleton_and_count_one_q_lt_one (q : NNReal)
    (hq : 0 < q) (hq1 : q < 1) :
    ∃ (p : NNReal) (hp₀ : 0 < p) (hp₁ : p < 1)
      (hdual : (1 - (p : ℝ)) * 4 < 1),
      criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ) ∧
      StageFreePrimalLimitMeasures hq hp₁.le =
        {highPrimalStageLaw hq hq1 hp₀ hp₁ hdual} ∧
      ∀ᵐ ω ∂((highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
        ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
          Measure (Configuration gridGraph.edgeSet)),
        InfiniteClusterErgodicity.infiniteClusterCount gridGraph ω = 1 := by
  obtain ⟨p, hp₀, hp₁, hpc, hdual⟩ :=
    FK.HighParameterExactOne.exists_supercritical_complement_first_moment_rate
  refine ⟨p, hp₀, hp₁, hdual, hpc, ?_, ?_⟩
  · exact stageFreePrimalLimitMeasures_eq_singleton_of_complement_first_moment
      hq hq1 hp₀ hp₁ hdual
  · exact ae_infiniteClusterCount_eq_one_highPrimalStageLaw
      hq hq1 hp₀ hp₁ hpc hdual

end
end FK.PlaneTopology.GridRectangleDualLimit

#check @FK.PlaneTopology.GridRectangleDualLimit.ae_exactlyOneInfiniteCluster_highPrimalStageLaw
#print axioms FK.PlaneTopology.GridRectangleDualLimit.ae_exactlyOneInfiniteCluster_highPrimalStageLaw
#check @FK.PlaneTopology.GridRectangleDualLimit.ae_infiniteClusterCount_eq_one_highPrimalStageLaw
#print axioms FK.PlaneTopology.GridRectangleDualLimit.ae_infiniteClusterCount_eq_one_highPrimalStageLaw
#check @FK.PlaneTopology.GridRectangleDualLimit.exists_high_primal_stage_singleton_and_count_one_q_lt_one
#print axioms FK.PlaneTopology.GridRectangleDualLimit.exists_high_primal_stage_singleton_and_count_one_q_lt_one
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageReindexedExhaustion
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stage_reindexed_free_primal_limit_of_complement_first_moment
#print axioms FK.PlaneTopology.GridRectangleDualLimit.StageFreePrimalLimitMeasures
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stagePrimalData_vertex_injective
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stagePrimal_free_sourceBoundaryClasses
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageBox_edges_nonempty
