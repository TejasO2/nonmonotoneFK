import FK.DisjointTrifurcationClumps
import FK.SquareLatticeStar

/-!
# First-moment obstruction for the actual fixed-clump events

The marked event at an index `a` is
`clumpTileEvent D (tileCenter N a)`, not the older
`squareTileTrifurcationEvent N`.  Its indices range over `squareWindow n`.
Only grid-translation invariance is used to normalize the masses.  The
configurationwise affine count remains an explicit hypothesis; no geometric
count theorem is smuggled into this file.
-/

open scoped Classical ENNReal
open Set MeasureTheory ProbabilityTheory
open CurvatureVariance.Infra.Percolation

namespace FK.BurtonKeane.FixedClumpFolner

open FK.BurtonKeane.BoxTrifurcation
open FK.BurtonKeane.Automorphism
open FK.BurtonKeane.DisjointTrifurcationClumps
open FK.BurtonKeane.Folner
open FK.BurtonKeane.Folner.SquareGrid
open FK.PlaneTopology.GridFrontier
open FK.BernoulliShift.SquareGrid

/-- Exactly the translation-invariance input used by fixed-clump mass
normalization.  Invariance under reflections or other automorphisms is not
needed for this step. -/
def GridTranslationInvariant (μ : Measure (gridGraph.edgeSet → Bool)) : Prop :=
  ∀ v : GridV, MeasurePreserving (permConfig (gridTranslationIso v)) μ μ

/-- All translates of the fixed connected clump have the unshifted clump's
mass, under translation invariance alone. -/
theorem measure_clumpTileEvent_of_translationInvariant
    (μ : Measure (gridGraph.edgeSet → Bool))
    (hinv : GridTranslationInvariant μ)
    {D : Set GridV} (hD : D.Finite) (v : GridV) :
    μ (clumpTileEvent D v) =
      μ {ω | PreconnectedTrifurcationAt gridGraph ω D} := by
  unfold clumpTileEvent
  rw [translateClump_eq_gridTranslationIso_image]
  exact measure_preconnectedTrifurcationAt_image_eq μ (gridTranslationIso v)
    (hinv v) D hD

/-- The positive fixed-clump selection needs only translation invariance.
The selected sparse translates have the same positive mass and disjoint
carriers. -/
theorem exists_positive_disjoint_preconnected_clump_tiles_of_translationInvariant
    (μ : Measure (gridGraph.edgeSet → Bool))
    (hinv : GridTranslationInvariant μ)
    (hpos : 0 < μ (TrifurcationBoxEvent gridGraph)) :
    ∃ D : Set GridV, ∃ N : ℕ, D.Finite ∧ D.Nonempty ∧
      D ⊆ (squareWindow N : Set GridV) ∧
      0 < μ {ω | PreconnectedTrifurcationAt gridGraph ω D} ∧
      (∀ a : GridV, μ (clumpTileEvent D (tileCenter N a)) =
        μ {ω | PreconnectedTrifurcationAt gridGraph ω D}) ∧
      (∀ {a b : GridV}, a ≠ b →
        Disjoint (translateClump D (tileCenter N a))
          (translateClump D (tileCenter N b))) := by
  obtain ⟨D, hD, hposD⟩ := exists_fixed_pos_preconnectedTrifurcationAt μ hpos
  obtain ⟨N, hDN⟩ := exists_squareWindow_superset hD
  have hDne : D.Nonempty := by
    obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero (ne_of_gt hposD)
    exact nonempty_of_trifurcationBoxAt hω.2.2
  exact ⟨D, N, hD, hDne, hDN, hposD,
    fun a => measure_clumpTileEvent_of_translationInvariant μ hinv hD _,
    fun {_ _} h => disjoint_translateClump_tileCenter hDN h⟩

/-- **Actual fixed-clump first-moment obstruction.**  The marked family is
indexed by the ordinary square `squareWindow n` and marked at `a` precisely
when the translate of `D` centered at `tileCenter N a` is a preconnected
trifurcation clump.  An affine configurationwise count forces the unshifted
fixed-clump event to be null. -/
theorem measure_preconnectedTrifurcationAt_eq_zero_of_clump_affine_bound
    (μ : Measure (gridGraph.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (hinv : GridTranslationInvariant μ)
    {D : Set GridV} (hD : D.Finite) (N C K : ℕ)
    (hbound : ∀ n (ω : gridGraph.edgeSet → Bool),
      markedCount (fun a : GridV => clumpTileEvent D (tileCenter N a))
        (squareWindow n) ω ≤ C * n + K) :
    μ {ω | PreconnectedTrifurcationAt gridGraph ω D} = 0 := by
  apply eq_zero_of_folner (μ := μ)
    (fun a : GridV => clumpTileEvent D (tileCenter N a))
    (fun a => measurableSet_clumpTileEvent hD (tileCenter N a))
    squareWindow (fun n => C * n + K) squareWindow_nonempty hbound
    (tendsto_affine_div_card_squareWindow C K)
    (c := μ {ω | PreconnectedTrifurcationAt gridGraph ω D})
  intro n a ha
  exact (measure_clumpTileEvent_of_translationInvariant μ hinv hD
    (tileCenter N a)).ge

/-- The concrete affine form produced by the fixed-clump boundary estimate.
Here `8 * tileBound N n + 12` is expanded rather than silently treated as
`8 * n + 12`. -/
theorem measure_preconnectedTrifurcationAt_eq_zero_of_clump_tileBound_bound
    (μ : Measure (gridGraph.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (hinv : GridTranslationInvariant μ)
    {D : Set GridV} (hD : D.Finite) (N : ℕ)
    (hbound : ∀ n (ω : gridGraph.edgeSet → Bool),
      markedCount (fun a : GridV => clumpTileEvent D (tileCenter N a))
        (squareWindow n) ω ≤ 8 * tileBound N n + 12) :
    μ {ω | PreconnectedTrifurcationAt gridGraph ω D} = 0 := by
  apply measure_preconnectedTrifurcationAt_eq_zero_of_clump_affine_bound
    μ hinv hD N (8 * (2 * N + 2)) (8 * N + 12)
  intro n ω
  have hb : 8 * tileBound N n + 12 =
      (8 * (2 * N + 2)) * n + (8 * N + 12) := by
    simp only [tileBound]
    ring
  rw [← hb]
  exact hbound n ω

/-- Positive mass of the some-box event contradicts the concrete fixed-clump
count at every possible selected clump type.  Thus the displayed count is the
sole remaining geometric input for nullity of `TrifurcationBoxEvent`. -/
theorem measure_trifurcationBoxEvent_eq_zero_of_clump_tileBound_bound
    (μ : Measure (gridGraph.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (hinv : GridTranslationInvariant μ)
    (hcount : ∀ (D : Set GridV) (N : ℕ), D.Finite → D.Nonempty →
      D ⊆ (squareWindow N : Set GridV) →
      ∀ n (ω : gridGraph.edgeSet → Bool),
        markedCount (fun a : GridV => clumpTileEvent D (tileCenter N a))
          (squareWindow n) ω ≤ 8 * tileBound N n + 12) :
    μ (TrifurcationBoxEvent gridGraph) = 0 := by
  by_contra hne
  have hpos : 0 < μ (TrifurcationBoxEvent gridGraph) := pos_iff_ne_zero.mpr hne
  obtain ⟨D, N, hD, hDne, hDN, hDpos, -⟩ :=
    exists_positive_disjoint_preconnected_clump_tiles_of_translationInvariant
      μ hinv hpos
  have hzero := measure_preconnectedTrifurcationAt_eq_zero_of_clump_tileBound_bound
    μ hinv hD N (hcount D N hD hDne hDN)
  exact (ne_of_gt hDpos) hzero

/-- Under finite-pattern insertion tolerance and translation invariance, the
actual fixed-clump count excludes three separated infinite open clusters on
the connected square grid. -/
theorem measure_threeInfiniteClusters_eq_zero_of_clump_tileBound_bound
    (μ : Measure (gridGraph.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (hins : FinitePatternInsertionTolerance μ)
    (hinv : GridTranslationInvariant μ)
    (hcount : ∀ (D : Set GridV) (N : ℕ), D.Finite → D.Nonempty →
      D ⊆ (squareWindow N : Set GridV) →
      ∀ n (ω : gridGraph.edgeSet → Bool),
        markedCount (fun a : GridV => clumpTileEvent D (tileCenter N a))
          (squareWindow n) ω ≤ 8 * tileBound N n + 12) :
    μ {ω | ThreeInfiniteClusters gridGraph ω} = 0 := by
  by_contra hne
  have hS : 0 < μ {ω | ThreeInfiniteClusters gridGraph ω} :=
    pos_iff_ne_zero.mpr hne
  have hbox : 0 < μ (TrifurcationBoxEvent gridGraph) :=
    measure_pos_trifurcationBoxEvent_of_threeInfinite
      FK.SquareLatticeStar.grid_connected μ hins hS
  have hzero := measure_trifurcationBoxEvent_eq_zero_of_clump_tileBound_bound
    μ hinv hcount
  exact (ne_of_gt hbox) hzero

/-! ## Fully qualified declaration and axiom audit -/

#check @FK.BurtonKeane.FixedClumpFolner.GridTranslationInvariant
#check @FK.BurtonKeane.FixedClumpFolner.measure_clumpTileEvent_of_translationInvariant
#check @FK.BurtonKeane.FixedClumpFolner.exists_positive_disjoint_preconnected_clump_tiles_of_translationInvariant
#check @FK.BurtonKeane.FixedClumpFolner.measure_preconnectedTrifurcationAt_eq_zero_of_clump_affine_bound
#check @FK.BurtonKeane.FixedClumpFolner.measure_preconnectedTrifurcationAt_eq_zero_of_clump_tileBound_bound
#check @FK.BurtonKeane.FixedClumpFolner.measure_trifurcationBoxEvent_eq_zero_of_clump_tileBound_bound
#check @FK.BurtonKeane.FixedClumpFolner.measure_threeInfiniteClusters_eq_zero_of_clump_tileBound_bound

#print axioms FK.BurtonKeane.FixedClumpFolner.GridTranslationInvariant
#print axioms FK.BurtonKeane.FixedClumpFolner.measure_clumpTileEvent_of_translationInvariant
#print axioms FK.BurtonKeane.FixedClumpFolner.exists_positive_disjoint_preconnected_clump_tiles_of_translationInvariant
#print axioms FK.BurtonKeane.FixedClumpFolner.measure_preconnectedTrifurcationAt_eq_zero_of_clump_affine_bound
#print axioms FK.BurtonKeane.FixedClumpFolner.measure_preconnectedTrifurcationAt_eq_zero_of_clump_tileBound_bound
#print axioms FK.BurtonKeane.FixedClumpFolner.measure_trifurcationBoxEvent_eq_zero_of_clump_tileBound_bound
#print axioms FK.BurtonKeane.FixedClumpFolner.measure_threeInfiniteClusters_eq_zero_of_clump_tileBound_bound

end FK.BurtonKeane.FixedClumpFolner
