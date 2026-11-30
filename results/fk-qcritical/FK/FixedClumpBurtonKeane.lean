import FK.FixedClumpMarkedCount
import FK.FixedClumpFolner

open scoped Classical BigOperators ENNReal
open Set MeasureTheory ProbabilityTheory
open CurvatureVariance.Infra.Percolation

/-! ## Unconditional conclusions at the explicit measure class -/

namespace FK.BurtonKeane.FixedClumpBurtonKeane

open FK.BurtonKeane.BoxTrifurcation
open FK.BurtonKeane.DisjointTrifurcationClumps
open FK.BurtonKeane.Folner
open FK.BurtonKeane.Folner.SquareGrid
open FK.BurtonKeane.FixedClumpMarkedCount
open FK.BurtonKeane.FixedClumpFolner
open FK.BurtonKeane.Automorphism
open FK.PlaneTopology.GridFrontier
open FK.BernoulliShift.SquareGrid

/-- The constructed fixed-clump data give the affine count on the ordinary
index square directly.  No old square-tile event or physical-center window is
used in this statement. -/
theorem markedCount_tileCenter_clumpTileEvent_le_affine {D : Set GridV}
    (N n : ℕ) (ω : gridGraph.edgeSet → Bool)
    (hDN : D ⊆ (squareWindow N : Set GridV)) (hD : D.Nonempty) :
    markedCount (fun a => clumpTileEvent D (tileCenter N a))
      (squareWindow n) ω ≤ 8 * tileBound N n + 12 := by
  calc
    markedCount (fun a => clumpTileEvent D (tileCenter N a))
        (squareWindow n) ω ≤
        (squareBoundary (tileBound N n + 1)).card :=
      markedCount_tileCenter_clumpTileEvent_le_squareBoundary_of_data
        (nonempty_fixedClumpTileData N n ω hDN hD).some
    _ ≤ 8 * (tileBound N n + 1) + 4 := card_squareBoundary_le _
    _ = 8 * tileBound N n + 12 := by ring

/-- **Fixed-clump Burton--Keane box nullity.**  The geometric count is now
constructed, not hypothesized. -/
theorem measure_trifurcationBoxEvent_eq_zero
    (μ : Measure (gridGraph.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (hinv : GridTranslationInvariant μ) :
    μ (TrifurcationBoxEvent gridGraph) = 0 := by
  apply FixedClumpFolner.measure_trifurcationBoxEvent_eq_zero_of_clump_tileBound_bound
    μ hinv
  intro D N _hD hDne hDN n ω
  exact markedCount_tileCenter_clumpTileEvent_le_affine N n ω hDN hDne

/-- **Fixed-clump Burton--Keane three-cluster exclusion.**  For every
translation-invariant probability measure with the displayed finite-pattern
insertion tolerance, three separated infinite open clusters have probability
zero on the square grid. -/
theorem measure_threeInfiniteClusters_eq_zero
    (μ : Measure (gridGraph.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (hins : FinitePatternInsertionTolerance μ)
    (hinv : GridTranslationInvariant μ) :
    μ {ω | ThreeInfiniteClusters gridGraph ω} = 0 := by
  apply FixedClumpFolner.measure_threeInfiniteClusters_eq_zero_of_clump_tileBound_bound
    μ hins hinv
  intro D N _hD hDne hDN n ω
  exact markedCount_tileCenter_clumpTileEvent_le_affine N n ω hDN hDne

/-- The same conclusion for the repository's original all-automorphism
invariance interface. -/
theorem measure_threeInfiniteClusters_eq_zero_of_automorphismInvariant
    (μ : Measure (gridGraph.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (hins : FinitePatternInsertionTolerance μ)
    (hinv : ∀ φ : gridGraph ≃g gridGraph,
      MeasurePreserving (permConfig φ) μ μ) :
    μ {ω | ThreeInfiniteClusters gridGraph ω} = 0 :=
  measure_threeInfiniteClusters_eq_zero μ hins (fun v => hinv (gridTranslationIso v))

#check @FK.BurtonKeane.FixedClumpBurtonKeane.markedCount_tileCenter_clumpTileEvent_le_affine
#check @FK.BurtonKeane.FixedClumpBurtonKeane.measure_trifurcationBoxEvent_eq_zero
#check @FK.BurtonKeane.FixedClumpBurtonKeane.measure_threeInfiniteClusters_eq_zero
#check @FK.BurtonKeane.FixedClumpBurtonKeane.measure_threeInfiniteClusters_eq_zero_of_automorphismInvariant

#print axioms FK.BurtonKeane.FixedClumpBurtonKeane.markedCount_tileCenter_clumpTileEvent_le_affine
#print axioms FK.BurtonKeane.FixedClumpBurtonKeane.measure_trifurcationBoxEvent_eq_zero
#print axioms FK.BurtonKeane.FixedClumpBurtonKeane.measure_threeInfiniteClusters_eq_zero
#print axioms FK.BurtonKeane.FixedClumpBurtonKeane.measure_threeInfiniteClusters_eq_zero_of_automorphismInvariant

end FK.BurtonKeane.FixedClumpBurtonKeane
