import FK.SourceDualExactWindow
import FK.TranslatedHighParameter

/-!
# Selected dual/source-DLR identification in the low-primal window

At a high rate `r`, put the low primal rate equal to `dualParameter q r`.
The complementary first-moment window constructs the selected high-primal
stage law and makes its crossed law an actual low-primal source-FK member.
Low-primal source uniqueness therefore identifies that crossed law with every
low-primal source-FK law.  A separate double-crossing translation calculation
then identifies the actual face-dual pushforward with the selected high law.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2

namespace FK.PlaneTopology.SourceDualDLRIdentification

open FK.InfiniteVolume
open FK.InfiniteVolume.NestedFiniteAssembly
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.EdgeRelabel
open FK.SourceUniqueness
open FK.SourceRegions
open FK.Configuration
open FK.ClusterCover
open FK.Planar
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleDualLimit
open FK.OrdinaryExactOne
open FK.PlaneTopology.HighParameterCountWindow
open FK.PlaneTopology.HighParameterTranslation
open FK.BernoulliShift.SquareGrid
open FK.BurtonKeane.Automorphism
open FK.FinitePlane
open FK.NestedMixture
open FK.NestedFinDLR
open CurvatureVariance.Infra.Percolation

noncomputable section

/-- Two actual face complementations are the known diagonal translation. -/
theorem map_dual_map_dual_gridCross
    (μ : Measure (Configuration gridGraph.edgeSet)) :
    Measure.map (dualMeasurableEquiv gridCrossEquiv)
      (Measure.map (dualMeasurableEquiv gridCrossEquiv) μ) =
    Measure.map (permConfig (gridTranslationIso (-1, -1))) μ := by
  rw [Measure.map_map (dualMeasurableEquiv gridCrossEquiv).measurable
    (dualMeasurableEquiv gridCrossEquiv).measurable]
  congr 1
  funext ω
  exact DualGlobalUniqueness.dualConfig_dualConfig_gridCross ω

/-- Every low-primal source-FK law has the selected high-primal stage law as
its actual complementary face-dual pushforward.  Here the low primal
parameter is literally `dualParameter q r`; the only scalar input is the
complementary first-moment inequality at the high rate `r`. -/
theorem map_dual_sourceFKMeasure_eq_highPrimalStageLaw {q r : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq
      (dualParameter_le_one hq hr₁.le)) :
    Measure.map (dualMeasurableEquiv gridCrossEquiv)
        (μ : Measure (Configuration gridGraph.edgeSet)) =
      (highPrimalStageLaw hq hq1 hr₀ hr₁ hdual :
        Measure (Configuration gridDual.edgeSet)) := by
  let p := dualParameter q r
  have hp₀ : 0 < p := dualParameter_pos hq hr₀ hr₁
  have hp₁ : p < 1 := dualParameter_lt_one hq hr₀ hr₁.le
  let hs : ∀ x : GridV,
      ((NestedFinDLR.primeUnitInterval hq hp₁ : unitInterval) : ℝ) <
        criticalProb gridDual x := fun x =>
    lt_criticalProb_of_first_moment (by
      rw [coe_primeUnitInterval_dualParameter hq hr₀ hr₁]
      exact hdual) x
  let ν := stageDualCrossLaw hq hq1 hp₀ hp₁ hs
  have hs0 : (FK.Exploration.FKCoupling.upperRateNN q p : ℝ) <
      criticalProb gridDual FK.SquareLatticeStar.origin := by
    rw [← coe_primeUnitInterval_eq_upperRateNN hq hq1 hp₀ hp₁]
    exact hs FK.SquareLatticeStar.origin
  obtain ⟨μ₀, hsource, hnp⟩ :=
    FK.ClassicalSubcritical.sourceFKMeasures_singleton_and_nonpercolating_q_lt_one
      (G := gridDual) (o := FK.SquareLatticeStar.origin)
      FK.SquareLatticeStar.grid_connected hq hp₀ hp₁ hq1 hs0
  let E : VertexExhaustion GridV := Classical.choice
    (VertexExhaustion.exists_vertexExhaustion (V := GridV))
  have hνmem : ν ∈ SourceFKMeasures (G := gridDual) hq hp₁.le :=
    stageDualCrossLaw_mem_sourceFKMeasures E hq hq1 hp₀ hp₁ hs
  have hνeq : ν = μ₀ := by
    rw [hsource] at hνmem
    exact Set.mem_singleton_iff.mp hνmem
  have hμeq : μ = μ₀ := by
    rw [hsource] at hμ
    exact Set.mem_singleton_iff.mp hμ
  have hμν : μ = ν := hμeq.trans hνeq.symm
  have hDH := map_dualMeasurableEquiv_highPrimalStageLaw hq hq1 hr₀ hr₁ hdual
  change Measure.map (dualMeasurableEquiv gridCrossEquiv)
    ((highPrimalStageLaw hq hq1 hr₀ hr₁ hdual :
      ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
        Measure (Configuration gridGraph.edgeSet)) =
    (ν : Measure (Configuration gridDual.edgeSet)) at hDH
  calc
    Measure.map (dualMeasurableEquiv gridCrossEquiv)
        (μ : Measure (Configuration gridGraph.edgeSet)) =
      Measure.map (dualMeasurableEquiv gridCrossEquiv)
        (ν : Measure (Configuration gridGraph.edgeSet)) := by rw [hμν]
    _ = Measure.map (dualMeasurableEquiv gridCrossEquiv)
        (Measure.map (dualMeasurableEquiv gridCrossEquiv)
          ((highPrimalStageLaw hq hq1 hr₀ hr₁ hdual :
            ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
              Measure (Configuration gridGraph.edgeSet))) := by rw [hDH]
    _ = Measure.map (permConfig (gridTranslationIso (-1, -1)))
        ((highPrimalStageLaw hq hq1 hr₀ hr₁ hdual :
          ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
            Measure (Configuration gridGraph.edgeSet)) :=
      map_dual_map_dual_gridCross _
    _ = Measure.map (config (edgeTranslation (-1, -1)))
        ((highPrimalStageLaw hq hq1 hr₀ hr₁ hdual :
          ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
            Measure (Configuration gridGraph.edgeSet)) := by
      congr 1
      calc
        permConfig (gridTranslationIso (-1, -1)) =
            FK.BernoulliShift.coordShift (X := Bool) (edgeTranslation (-1, -1)) :=
          (FK.BernoulliShift.SquareGrid.coordShift_edgeTranslation_eq_permConfig
            (-1, -1)).symm
        _ = ⇑(config (edgeTranslation (-1, -1))) := by
          funext ω f
          exact (FK.TailShift.config_apply (edgeTranslation (-1, -1)) ω f).symm
    _ = (highPrimalStageLaw hq hq1 hr₀ hr₁ hdual :
        Measure (Configuration gridDual.edgeSet)) := by
      exact congrArg ProbabilityMeasure.toMeasure
        (map_highPrimalStageLaw_translation hq hq1 hr₀ hr₁ hdual (-1, -1))

/-- Probability-measure form of the selected dual identification. -/
theorem probabilityMap_dual_sourceFKMeasure_eq_highPrimalStageLaw {q r : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq
      (dualParameter_le_one hq hr₁.le)) :
    ProbabilityMeasure.map μ (dualMeasurableEquiv gridCrossEquiv) =
      highPrimalStageLaw hq hq1 hr₀ hr₁ hdual := by
  apply ProbabilityMeasure.toMeasure_injective
  exact map_dual_sourceFKMeasure_eq_highPrimalStageLaw hq hq1 hr₀ hr₁ hdual hμ

/-- The identified dual law belongs to every compatible high-rate source-DLR
class.  This is genuine membership of the actual pushforward, not merely a
stochastic-domination or cluster-count statement. -/
theorem probabilityMap_dual_sourceFKMeasure_mem_sourceDLR {q r : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridDual hq hr₁.le) (hΦ : IsSourceGeometry Φ)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq
      (dualParameter_le_one hq hr₁.le)) :
    ProbabilityMeasure.map μ (dualMeasurableEquiv gridCrossEquiv) ∈
      SourceDLRMeasures Φ := by
  rw [probabilityMap_dual_sourceFKMeasure_eq_highPrimalStageLaw
    hq hq1 hr₀ hr₁ hdual hμ]
  exact mem_sourceDLR_highPrimalStageLaw_of_dual_window
    hq hq1 hr₀ hr₁ hdual Φ hΦ

/-- Consequently the actual dual pushforward is also a member of the total
high-rate source-FK family. -/
theorem probabilityMap_dual_sourceFKMeasure_mem_sourceFK {q r : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridDual hq hr₁.le) (hΦ : IsSourceGeometry Φ)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq
      (dualParameter_le_one hq hr₁.le)) :
    ProbabilityMeasure.map μ (dualMeasurableEquiv gridCrossEquiv) ∈
      SourceFKMeasures (G := gridDual) hq hr₁.le := by
  exact mem_sourceFKMeasures_of_dlr hq hr₁.le hΦ
    (probabilityMap_dual_sourceFKMeasure_mem_sourceDLR
      hq hq1 hr₀ hr₁ hdual Φ hΦ hμ)

/-- With the additional Peierls lower-root inequality, the identified high
source-DLR law has almost surely exactly one infinite open cluster. -/
theorem ae_globalExactlyOne_highPrimalStageLaw_of_dual_window {q r : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1)
    (hroot : Real.sqrt ((169 : ℝ) / 170) < (r : ℝ))
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq
      (dualParameter_le_one hq hr₁.le)) :
    ∀ᵐ η ∂(highPrimalStageLaw hq hq1 hr₀ hr₁ hdual :
      Measure (Configuration gridDual.edgeSet)), GlobalExactlyOne gridDual η := by
  let p := dualParameter q r
  have hp₀ : 0 < p := dualParameter_pos hq hr₀ hr₁
  have hp₁ : p < 1 := dualParameter_lt_one hq hr₀ hr₁.le
  have hprime : (FK.Exploration.FKCoupling.primeNN q p : ℝ) = 1 - (r : ℝ) := by
    rw [FK.Exploration.FKCoupling.coe_primeNN q p hq hp₁.le]
    exact coe_primeUnitInterval_dualParameter hq hr₀ hr₁
  have hrle : (r : ℝ) ≤ 1 := by exact_mod_cast hr₁.le
  have hprime3 : (FK.Exploration.FKCoupling.primeNN q p : ℝ) * 3 < 1 := by
    rw [hprime]
    nlinarith
  have hsqrt : Real.sqrt ((169 : ℝ) / 170) <
      1 - (FK.Exploration.FKCoupling.primeNN q p : ℝ) := by
    rw [hprime]
    simpa only [sub_sub_cancel] using hroot
  rw [← probabilityMap_dual_sourceFKMeasure_eq_highPrimalStageLaw
    hq hq1 hr₀ hr₁ hdual hμ]
  exact SourceDualExactWindow.ae_globalExactlyOne_dual_sourceFKMeasure_of_prime_window
    hq hq1 hp₀ hp₁ hprime3 hsqrt hμ

/-- The identification is nonvacuous throughout its window: compactness
supplies a low-primal source weak limit, whose dual is in the high source-DLR
and source-FK classes. -/
theorem exists_low_source_dual_mem_high_source_classes {q r : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridDual hq hr₁.le) (hΦ : IsSourceGeometry Φ) :
    ∃ μ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      μ ∈ SourceFKMeasures (G := gridGraph) hq
        (dualParameter_le_one hq hr₁.le) ∧
      ProbabilityMeasure.map μ (dualMeasurableEquiv gridCrossEquiv) ∈
        SourceDLRMeasures Φ ∧
      ProbabilityMeasure.map μ (dualMeasurableEquiv gridCrossEquiv) ∈
        SourceFKMeasures (G := gridDual) hq hr₁.le := by
  obtain ⟨μ, hweak⟩ := sourceWeakLimits_nonempty (G := gridGraph) hq
    (dualParameter_le_one hq hr₁.le)
  have hμ := mem_sourceFKMeasures_of_weak hq
    (dualParameter_le_one hq hr₁.le) hweak
  exact ⟨μ, hμ,
    probabilityMap_dual_sourceFKMeasure_mem_sourceDLR
      hq hq1 hr₀ hr₁ hdual Φ hΦ hμ,
    probabilityMap_dual_sourceFKMeasure_mem_sourceFK
      hq hq1 hr₀ hr₁ hdual Φ hΦ hμ⟩

/-- The high rate `999/1001` at `q=1/2` has exactly the old explicit low
primal rate `1/1000` as its planar-dual parameter. -/
lemma dualParameter_half_999_1001 :
    dualParameter ((1 : NNReal) / 2) ((999 : NNReal) / 1001) =
      (1 : NNReal) / 1000 := by
  apply NNReal.eq
  rw [coe_dualParameter (by norm_num : (0 : NNReal) < 1 / 2)
    (by
      rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 1001)]
      norm_num)]
  norm_num [FK.dual]

/-- The combined first-moment and Peierls inequalities hold at that rate. -/
lemma high_half_999_1001_window :
    (1 - (((999 : NNReal) / 1001 : NNReal) : ℝ)) * 4 < 1 ∧
      Real.sqrt ((169 : ℝ) / 170) < (((999 : NNReal) / 1001 : NNReal) : ℝ) := by
  constructor
  · norm_num
  · apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 999 / 1001)).2
    norm_num

/-- Fully explicit combined nonvacuity.  A low-primal source-FK law at
`q=1/2,p=1/1000` has its actual dual pushforward in the prescribed compatible
high-rate source-DLR class, with exactly one infinite dual cluster almost
surely. -/
theorem exists_half_oneThousandth_dual_sourceDLR_exactOne
    (Φ : SourceConvention gridDual (q := (1 : NNReal) / 2)
      (p := (999 : NNReal) / 1001) (by positivity) (by
        rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 1001)]
        norm_num)) (hΦ : IsSourceGeometry Φ) :
    ∃ μ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      μ ∈ SourceFKMeasures (G := gridGraph) (q := (1 : NNReal) / 2) (by positivity)
        (p := (1 : NNReal) / 1000) (by
          rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 1000)]
          norm_num) ∧
      ProbabilityMeasure.map μ (dualMeasurableEquiv gridCrossEquiv) ∈
        SourceDLRMeasures Φ ∧
      (∀ᵐ η ∂(ProbabilityMeasure.map μ (dualMeasurableEquiv gridCrossEquiv) :
        Measure (Configuration gridDual.edgeSet)), GlobalExactlyOne gridDual η) := by
  have hr₀ : (0 : NNReal) < (999 : NNReal) / 1001 := by positivity
  have hr₁ : (999 : NNReal) / 1001 < (1 : NNReal) := by norm_num
  have hdual : (1 - ((((999 : NNReal) / 1001 : NNReal)) : ℝ)) * 4 < 1 :=
    high_half_999_1001_window.1
  have hroot : Real.sqrt ((169 : ℝ) / 170) <
      (((999 : NNReal) / 1001 : NNReal) : ℝ) := high_half_999_1001_window.2
  obtain ⟨μ, hμ, hdlr, _⟩ := exists_low_source_dual_mem_high_source_classes
    (q := (1 : NNReal) / 2) (r := (999 : NNReal) / 1001)
    (by positivity) (by norm_num) hr₀ hr₁ hdual Φ hΦ
  have hone : ∀ᵐ η ∂(ProbabilityMeasure.map μ (dualMeasurableEquiv gridCrossEquiv) :
      Measure (Configuration gridDual.edgeSet)), GlobalExactlyOne gridDual η := by
    rw [probabilityMap_dual_sourceFKMeasure_eq_highPrimalStageLaw
      (by positivity) (by norm_num) hr₀ hr₁ hdual hμ]
    exact ae_globalExactlyOne_highPrimalStageLaw_of_dual_window
      (by positivity) (by norm_num) hr₀ hr₁ hdual hroot hμ
  have hμ' : μ ∈ SourceFKMeasures (G := gridGraph) (q := (1 : NNReal) / 2)
      (by positivity) (p := (1 : NNReal) / 1000) (by
        rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 1000)]
        norm_num) := by
    convert hμ using 1
    congr 1
    exact dualParameter_half_999_1001.symm
  exact ⟨μ, hμ', hdlr, hone⟩

end

end FK.PlaneTopology.SourceDualDLRIdentification

#print axioms FK.PlaneTopology.SourceDualDLRIdentification.map_dual_map_dual_gridCross
#print axioms FK.PlaneTopology.SourceDualDLRIdentification.map_dual_sourceFKMeasure_eq_highPrimalStageLaw
#print axioms FK.PlaneTopology.SourceDualDLRIdentification.probabilityMap_dual_sourceFKMeasure_eq_highPrimalStageLaw
#print axioms FK.PlaneTopology.SourceDualDLRIdentification.probabilityMap_dual_sourceFKMeasure_mem_sourceDLR
#print axioms FK.PlaneTopology.SourceDualDLRIdentification.probabilityMap_dual_sourceFKMeasure_mem_sourceFK
#print axioms FK.PlaneTopology.SourceDualDLRIdentification.ae_globalExactlyOne_highPrimalStageLaw_of_dual_window
#print axioms FK.PlaneTopology.SourceDualDLRIdentification.exists_low_source_dual_mem_high_source_classes
#print axioms FK.PlaneTopology.SourceDualDLRIdentification.dualParameter_half_999_1001
#print axioms FK.PlaneTopology.SourceDualDLRIdentification.high_half_999_1001_window
#print axioms FK.PlaneTopology.SourceDualDLRIdentification.exists_half_oneThousandth_dual_sourceDLR_exactOne
