import FK.SourceDualDLRIdentification

/-!
# The high-source dual preimage determined by low-primal uniqueness

At a high rate `r`, put the low rate equal to `dualParameter q r`.  The
low-primal source family is a singleton and the forward dual of each of its
members is `highPrimalStageLaw q r`.  Two face crossings are the diagonal
translation `(-1,-1)`.  Since the selected high law is translation invariant,
this also determines the whole inverse image of the low source family under
face-dual pushforward: it contains only the selected high law.

Intersecting that inverse image with the high source family therefore gives a
nonempty singleton.  Strong uniqueness of the unrestricted high source family
is equivalent to the still-missing assertion that every high source law has
low-primal source-FK dual.  No such assertion is proved here.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2

namespace FK.PlaneTopology.HighSourceDualPreimage

open FK.InfiniteVolume
open FK.InfiniteVolume.EdgeRelabel
open FK.SourceUniqueness
open FK.SourceRegions
open FK.Configuration
open FK.Planar
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleDualLimit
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

/-- Probability-measure form of the exact double-crossing translation. -/
theorem probabilityMap_dual_map_dual_gridCross
    (ν : ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
    ProbabilityMeasure.map
        (ProbabilityMeasure.map ν (dualMeasurableEquiv gridCrossEquiv))
        (dualMeasurableEquiv gridCrossEquiv) =
      ProbabilityMeasure.map ν (config (edgeTranslation (-1, -1))) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (dualMeasurableEquiv gridCrossEquiv)
      (Measure.map (dualMeasurableEquiv gridCrossEquiv)
        (ν : Measure (Configuration gridGraph.edgeSet))) = _
  rw [map_dual_map_dual_gridCross]
  congr 1
  calc
    permConfig (gridTranslationIso (-1, -1)) =
        FK.BernoulliShift.coordShift (X := Bool) (edgeTranslation (-1, -1)) :=
      (FK.BernoulliShift.SquareGrid.coordShift_edgeTranslation_eq_permConfig
        (-1, -1)).symm
    _ = ⇑(config (edgeTranslation (-1, -1))) := by
      funext ω f
      exact (FK.TailShift.config_apply (edgeTranslation (-1, -1)) ω f).symm

/-- If the actual face-dual of a high-side law is a member of the low-primal
source family, then the high-side law is exactly the selected high law.  No
high-source membership is needed for this determination. -/
theorem eq_highPrimalStageLaw_of_probabilityMap_dual_mem_low_source
    {q r : NNReal} (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1)
    {ν : ProbabilityMeasure (Configuration gridDual.edgeSet)}
    (hν : ProbabilityMeasure.map ν (dualMeasurableEquiv gridCrossEquiv) ∈
      SourceFKMeasures (G := gridGraph) hq (dualParameter_le_one hq hr₁.le)) :
    ν = highPrimalStageLaw hq hq1 hr₀ hr₁ hdual := by
  have hdouble :
      ProbabilityMeasure.map
          (ProbabilityMeasure.map ν (dualMeasurableEquiv gridCrossEquiv))
          (dualMeasurableEquiv gridCrossEquiv) =
        highPrimalStageLaw hq hq1 hr₀ hr₁ hdual :=
    probabilityMap_dual_sourceFKMeasure_eq_highPrimalStageLaw
      hq hq1 hr₀ hr₁ hdual hν
  have htranslate : ProbabilityMeasure.map ν (config (edgeTranslation (-1, -1))) =
      highPrimalStageLaw hq hq1 hr₀ hr₁ hdual := by
    rw [← probabilityMap_dual_map_dual_gridCross]
    exact hdouble
  apply map_config_injective (edgeTranslation (-1, -1))
  exact htranslate.trans
    (map_highPrimalStageLaw_translation hq hq1 hr₀ hr₁ hdual (-1, -1)).symm

/-- The selected high law is a witness: its actual dual is the selected crossed
law, which is an actual low-primal source-FK member. -/
theorem probabilityMap_dual_highPrimalStageLaw_mem_low_source
    {q r : NNReal} (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1) :
    ProbabilityMeasure.map (highPrimalStageLaw hq hq1 hr₀ hr₁ hdual)
        (dualMeasurableEquiv gridCrossEquiv) ∈
      SourceFKMeasures (G := gridGraph) hq (dualParameter_le_one hq hr₁.le) := by
  let hp₀ : 0 < dualParameter q r := dualParameter_pos hq hr₀ hr₁
  let hp₁ : dualParameter q r < 1 := dualParameter_lt_one hq hr₀ hr₁.le
  let hs : ∀ x : GridV,
      ((NestedFinDLR.primeUnitInterval hq hp₁ : unitInterval) : ℝ) <
        criticalProb gridDual x := fun x =>
    lt_criticalProb_of_first_moment (by
      rw [coe_primeUnitInterval_dualParameter hq hr₀ hr₁]
      exact hdual) x
  let E : VertexExhaustion GridV := Classical.choice
    (VertexExhaustion.exists_vertexExhaustion (V := GridV))
  have hmem : stageDualCrossLaw hq hq1 hp₀ hp₁ hs ∈
      SourceFKMeasures (G := gridDual) hq hp₁.le :=
    stageDualCrossLaw_mem_sourceFKMeasures E hq hq1 hp₀ hp₁ hs
  have hmap : ProbabilityMeasure.map (highPrimalStageLaw hq hq1 hr₀ hr₁ hdual)
      (dualMeasurableEquiv gridCrossEquiv) = stageDualCrossLaw hq hq1 hp₀ hp₁ hs := by
    apply ProbabilityMeasure.toMeasure_injective
    exact map_dualMeasurableEquiv_highPrimalStageLaw hq hq1 hr₀ hr₁ hdual
  rw [hmap]
  exact hmem

/-- Exact determination of the full dual inverse image of the low-primal
source family.  In particular this inverse image is nonempty. -/
theorem probabilityMap_dual_preimage_low_source
    {q r : NNReal} (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1) :
    (fun ν : ProbabilityMeasure (Configuration gridDual.edgeSet) =>
        ProbabilityMeasure.map ν (dualMeasurableEquiv gridCrossEquiv)) ⁻¹'
      SourceFKMeasures (G := gridGraph) hq (dualParameter_le_one hq hr₁.le) =
    {highPrimalStageLaw hq hq1 hr₀ hr₁ hdual} := by
  ext ν
  constructor
  · exact eq_highPrimalStageLaw_of_probabilityMap_dual_mem_low_source
      hq hq1 hr₀ hr₁ hdual
  · intro hν
    rw [Set.mem_singleton_iff] at hν
    subst ν
    exact probabilityMap_dual_highPrimalStageLaw_mem_low_source
      hq hq1 hr₀ hr₁ hdual

/-- The high-source laws whose actual dual lies in the low-primal source
family form a genuine singleton.  This is a determined subclass, not an
assertion that its defining premise holds for every high-source law. -/
theorem sourceFK_dualCompatible_eq_singleton
    {q r : NNReal} (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridDual hq hr₁.le) (hΦ : IsSourceGeometry Φ) :
    {ν : ProbabilityMeasure (Configuration gridDual.edgeSet) |
      ν ∈ SourceFKMeasures (G := gridDual) hq hr₁.le ∧
      ProbabilityMeasure.map ν (dualMeasurableEquiv gridCrossEquiv) ∈
        SourceFKMeasures (G := gridGraph) hq (dualParameter_le_one hq hr₁.le)} =
      {highPrimalStageLaw hq hq1 hr₀ hr₁ hdual} := by
  ext ν
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hνdual⟩
    exact eq_highPrimalStageLaw_of_probabilityMap_dual_mem_low_source
      hq hq1 hr₀ hr₁ hdual hνdual
  · rintro rfl
    exact ⟨mem_sourceFKMeasures_highPrimalStageLaw_of_dual_window
        hq hq1 hr₀ hr₁ hdual Φ hΦ,
      probabilityMap_dual_highPrimalStageLaw_mem_low_source
        hq hq1 hr₀ hr₁ hdual⟩

/-- Exact missing assembly condition for unrestricted high-source uniqueness.
The right-hand side is a source-FK membership assertion for the actual dual
of every high-source law; it is not automatic from high-source membership and
is not proved here. -/
theorem sourceFKMeasures_eq_singleton_high_iff_every_dual_mem_low_source
    {q r : NNReal} (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdual : (1 - (r : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridDual hq hr₁.le) (hΦ : IsSourceGeometry Φ) :
    SourceFKMeasures (G := gridDual) hq hr₁.le =
        {highPrimalStageLaw hq hq1 hr₀ hr₁ hdual} ↔
      ∀ ν : ProbabilityMeasure (Configuration gridDual.edgeSet),
        ν ∈ SourceFKMeasures (G := gridDual) hq hr₁.le →
          ProbabilityMeasure.map ν (dualMeasurableEquiv gridCrossEquiv) ∈
            SourceFKMeasures (G := gridGraph) hq
              (dualParameter_le_one hq hr₁.le) := by
  constructor
  · intro hset ν hν
    have hνeq : ν = highPrimalStageLaw hq hq1 hr₀ hr₁ hdual := by
      rw [hset] at hν
      exact Set.mem_singleton_iff.mp hν
    subst ν
    exact probabilityMap_dual_highPrimalStageLaw_mem_low_source
      hq hq1 hr₀ hr₁ hdual
  · intro hcondition
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨mem_sourceFKMeasures_highPrimalStageLaw_of_dual_window
      hq hq1 hr₀ hr₁ hdual Φ hΦ, ?_⟩
    intro ν hν
    exact eq_highPrimalStageLaw_of_probabilityMap_dual_mem_low_source
      hq hq1 hr₀ hr₁ hdual (hcondition ν hν)

end

end FK.PlaneTopology.HighSourceDualPreimage

#print axioms FK.PlaneTopology.HighSourceDualPreimage.probabilityMap_dual_map_dual_gridCross
#print axioms FK.PlaneTopology.HighSourceDualPreimage.eq_highPrimalStageLaw_of_probabilityMap_dual_mem_low_source
#print axioms FK.PlaneTopology.HighSourceDualPreimage.probabilityMap_dual_highPrimalStageLaw_mem_low_source
#print axioms FK.PlaneTopology.HighSourceDualPreimage.probabilityMap_dual_preimage_low_source
#print axioms FK.PlaneTopology.HighSourceDualPreimage.sourceFK_dualCompatible_eq_singleton
#print axioms FK.PlaneTopology.HighSourceDualPreimage.sourceFKMeasures_eq_singleton_high_iff_every_dual_mem_low_source
