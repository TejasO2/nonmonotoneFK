import FK.SourceDualDLRIdentification
import FK.SourceDualScaledAxisWindow

/-!
# Scaled-axis exact-one phase for the identified dual source law

The selected low-primal/high-dual identification is combined with the improved
scaled-axis Peierls window. Thus the actual dual pushforward is simultaneously
a member of the prescribed high-rate source-DLR/FK classes and has exactly one
infinite open cluster almost surely. At `q = 1/2`, this reaches the endpoint
`r = 338/339`, whose low-primal parameter is `p = 1/677`; the old square-root
window is false there.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2

namespace FK.PlaneTopology.SourceDualScaledDLRIdentification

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
open FK.PlaneTopology.SourceDualDLRIdentification
open FK.BernoulliShift.SquareGrid
open FK.BurtonKeane.Automorphism
open FK.FinitePlane
open FK.NestedMixture
open FK.NestedFinDLR
open CurvatureVariance.Infra.Percolation

noncomputable section

/-- The identified high source law has exactly one infinite cluster already
under the improved scaled-axis Peierls inequality. -/
theorem ae_globalExactlyOne_highPrimalStageLaw_of_scaledAxis_dual_window
    {q r : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1)
    (hroot : Real.sqrt ((168 : ℝ) / 169) < (r : ℝ))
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
  have hsqrt : Real.sqrt ((168 : ℝ) / 169) <
      1 - (FK.Exploration.FKCoupling.primeNN q p : ℝ) := by
    rw [hprime]
    simpa only [sub_sub_cancel] using hroot
  rw [← probabilityMap_dual_sourceFKMeasure_eq_highPrimalStageLaw
    hq hq1 hr₀ hr₁ hdual hμ]
  exact SourceDualScaledAxisWindow.ae_globalExactlyOne_dual_sourceFKMeasure_of_prime_scaledAxis_window
    hq hq1 hp₀ hp₁ hprime3 hsqrt hμ

/-- Every low-primal source law in the scaled-axis window has an actual dual
pushforward in every supplied compatible high source-DLR class and in the total
high source-FK family, with exactly one infinite cluster almost surely. -/
theorem probabilityMap_dual_sourceFKMeasure_mem_high_source_classes_and_exactOne
    {q r : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1)
    (hroot : Real.sqrt ((168 : ℝ) / 169) < (r : ℝ))
    (Φ : SourceConvention gridDual hq hr₁.le) (hΦ : IsSourceGeometry Φ)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq
      (dualParameter_le_one hq hr₁.le)) :
    ProbabilityMeasure.map μ (dualMeasurableEquiv gridCrossEquiv) ∈
        SourceDLRMeasures Φ ∧
      ProbabilityMeasure.map μ (dualMeasurableEquiv gridCrossEquiv) ∈
        SourceFKMeasures (G := gridDual) hq hr₁.le ∧
      (∀ᵐ η ∂(ProbabilityMeasure.map μ (dualMeasurableEquiv gridCrossEquiv) :
        Measure (Configuration gridDual.edgeSet)), GlobalExactlyOne gridDual η) := by
  refine ⟨probabilityMap_dual_sourceFKMeasure_mem_sourceDLR
      hq hq1 hr₀ hr₁ hdual Φ hΦ hμ,
    probabilityMap_dual_sourceFKMeasure_mem_sourceFK
      hq hq1 hr₀ hr₁ hdual Φ hΦ hμ, ?_⟩
  rw [probabilityMap_dual_sourceFKMeasure_eq_highPrimalStageLaw
    hq hq1 hr₀ hr₁ hdual hμ]
  exact ae_globalExactlyOne_highPrimalStageLaw_of_scaledAxis_dual_window
    hq hq1 hr₀ hr₁ hdual hroot hμ

/-- Nonvacuous global phase assembly.  The whole low-primal source family at
`dualParameter q r` is a singleton and nonpercolating; the actual dual of its
unique law is in both high source classes and has exactly one infinite cluster.
Nothing is asserted about unrelated high-rate source laws. -/
theorem exists_dualParameter_source_singleton_nonpercolating_dual_exactOne
    {q r : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1)
    (hroot : Real.sqrt ((168 : ℝ) / 169) < (r : ℝ))
    (Φ : SourceConvention gridDual hq hr₁.le) (hΦ : IsSourceGeometry Φ) :
    ∃ μ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) hq
        (dualParameter_le_one hq hr₁.le) = {μ} ∧
      (∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      ProbabilityMeasure.map μ (dualMeasurableEquiv gridCrossEquiv) ∈
        SourceDLRMeasures Φ ∧
      ProbabilityMeasure.map μ (dualMeasurableEquiv gridCrossEquiv) ∈
        SourceFKMeasures (G := gridDual) hq hr₁.le ∧
      (∀ᵐ η ∂(ProbabilityMeasure.map μ (dualMeasurableEquiv gridCrossEquiv) :
        Measure (Configuration gridDual.edgeSet)), GlobalExactlyOne gridDual η) := by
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
  obtain ⟨μ, hset, hnp, _⟩ :=
    OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_q_lt_one_nonbacktracking
      hq hq1 hp₀ hp₁ hprime3
  have hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq
      (dualParameter_le_one hq hr₁.le) := by
    rw [hset]
    exact Set.mem_singleton μ
  obtain ⟨hdlr, hfk, hone⟩ :=
    probabilityMap_dual_sourceFKMeasure_mem_high_source_classes_and_exactOne
      hq hq1 hr₀ hr₁ hdual hroot Φ hΦ hμ
  exact ⟨μ, hset, hnp, hdlr, hfk, hone⟩

/-- The improved explicit high rate is exactly dual to low rate `1/677` on
the `q = 1/2` line. -/
lemma dualParameter_half_338_339 :
    dualParameter ((1 : NNReal) / 2) ((338 : NNReal) / 339) =
      (1 : NNReal) / 677 := by
  apply NNReal.eq
  rw [coe_dualParameter (by norm_num : (0 : NNReal) < 1 / 2)
    (by
      rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 339)]
      norm_num)]
  norm_num [FK.dual]

/-- The complementary first-moment inequality and the strict improved
scaled-axis Peierls inequality both hold at `r = 338/339`. -/
lemma high_half_338_339_scaledAxis_window :
    (1 - (((338 : NNReal) / 339 : NNReal) : ℝ)) * 4 < 1 ∧
      Real.sqrt ((168 : ℝ) / 169) < (((338 : NNReal) / 339 : NNReal) : ℝ) := by
  constructor
  · norm_num
  · apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 338 / 339)).2
    norm_num

/-- The preceding selected-DLR exact-one theorem genuinely does not apply at
this endpoint: its old square-root inequality is false. -/
theorem old_sqrt_window_fails_half_338_339 :
    ¬ Real.sqrt ((169 : ℝ) / 170) < (((338 : NNReal) / 339 : NNReal) : ℝ) := by
  intro h
  have hs := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 338 / 339)).1 h
  norm_num at hs

private lemma one_div_677_le_one : (1 : NNReal) / 677 ≤ 1 := by
  rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 677)]
  norm_num

private lemma high_338_339_le_one : (338 : NNReal) / 339 ≤ 1 := by
  rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 339)]
  norm_num

/-- Fully explicit new endpoint. The low-primal source family at
`q = 1/2, p = 1/677` is a singleton and nonpercolating. Its actual dual is in
the prescribed high-rate source-DLR class and the total high source-FK family,
and has exactly one infinite dual cluster almost surely. -/
theorem exists_half_sixHundredSeventySeventh_dual_sourceDLR_exactOne
    (Φ : SourceConvention gridDual (q := (1 : NNReal) / 2)
      (p := (338 : NNReal) / 339) (by positivity) high_338_339_le_one)
    (hΦ : IsSourceGeometry Φ) :
    ∃ μ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) (q := (1 : NNReal) / 2) (by norm_num)
        (p := (1 : NNReal) / 677) one_div_677_le_one = {μ} ∧
      (∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      ProbabilityMeasure.map μ (dualMeasurableEquiv gridCrossEquiv) ∈
        SourceDLRMeasures Φ ∧
      ProbabilityMeasure.map μ (dualMeasurableEquiv gridCrossEquiv) ∈
        SourceFKMeasures (G := gridDual) (q := (1 : NNReal) / 2) (by norm_num)
          (p := (338 : NNReal) / 339) high_338_339_le_one ∧
      (∀ᵐ η ∂(ProbabilityMeasure.map μ (dualMeasurableEquiv gridCrossEquiv) :
        Measure (Configuration gridDual.edgeSet)), GlobalExactlyOne gridDual η) := by
  have hr₀ : (0 : NNReal) < (338 : NNReal) / 339 := by positivity
  have hr₁ : (338 : NNReal) / 339 < (1 : NNReal) := by norm_num
  have hdual : (1 - ((((338 : NNReal) / 339 : NNReal)) : ℝ)) * 4 < 1 :=
    high_half_338_339_scaledAxis_window.1
  have hroot : Real.sqrt ((168 : ℝ) / 169) <
      (((338 : NNReal) / 339 : NNReal) : ℝ) :=
    high_half_338_339_scaledAxis_window.2
  obtain ⟨μ, hset, hnp, hdlr, hfk, hone⟩ :=
    exists_dualParameter_source_singleton_nonpercolating_dual_exactOne
      (q := (1 : NNReal) / 2) (r := (338 : NNReal) / 339)
      (by norm_num) (by norm_num) hr₀ hr₁ hdual hroot Φ hΦ
  have hset' : SourceFKMeasures (G := gridGraph)
      (q := (1 : NNReal) / 2) (by norm_num)
      (p := (1 : NNReal) / 677) one_div_677_le_one = {μ} := by
    convert hset using 1
    congr 1
    exact dualParameter_half_338_339.symm
  exact ⟨μ, hset', hnp, hdlr, hfk, hone⟩

end

end FK.PlaneTopology.SourceDualScaledDLRIdentification

#print axioms FK.PlaneTopology.SourceDualScaledDLRIdentification.ae_globalExactlyOne_highPrimalStageLaw_of_scaledAxis_dual_window
#print axioms FK.PlaneTopology.SourceDualScaledDLRIdentification.probabilityMap_dual_sourceFKMeasure_mem_high_source_classes_and_exactOne
#print axioms FK.PlaneTopology.SourceDualScaledDLRIdentification.exists_dualParameter_source_singleton_nonpercolating_dual_exactOne
#print axioms FK.PlaneTopology.SourceDualScaledDLRIdentification.dualParameter_half_338_339
#print axioms FK.PlaneTopology.SourceDualScaledDLRIdentification.high_half_338_339_scaledAxis_window
#print axioms FK.PlaneTopology.SourceDualScaledDLRIdentification.old_sqrt_window_fails_half_338_339
#print axioms FK.PlaneTopology.SourceDualScaledDLRIdentification.exists_half_sixHundredSeventySeventh_dual_sourceDLR_exactOne
