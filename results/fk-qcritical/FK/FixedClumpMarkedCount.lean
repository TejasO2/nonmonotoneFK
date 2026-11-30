import FK.DisjointTrifurcationClumps
import FK.SparseTileAssembly

/-!
# Marked-count bounds for fixed trifurcation clumps

The counted indices in `tileIndexWindow N n` are the actual tile centres.
`FixedClumpTileData`, on the other hand, is indexed by `squareWindow n`.
We transport the count through the injective map `tileCenter N`.  The event is
`clumpTileEvent D`; it is not identified with `squareTileTrifurcationEvent N`.
-/

open scoped Classical BigOperators ENNReal
open Set MeasureTheory ProbabilityTheory
open CurvatureVariance.Infra.Percolation

namespace FK.BurtonKeane.FixedClumpMarkedCount

open FK.BernoulliShift.SquareGrid
open FK.BurtonKeane.Automorphism
open FK.BurtonKeane.BoxTrifurcation
open FK.BurtonKeane.DisjointTrifurcationClumps
open FK.BurtonKeane.Folner
open FK.BurtonKeane.Folner.SquareGrid
open FK.BurtonKeane.SparseTileAssembly
open FK.PlaneTopology.GridFrontier

universe u v w

/-- Reindex a marked count along an injective map on a finite index set. -/
lemma markedCount_image_of_injective {α : Type u} {β : Type v} {Ω : Type w}
    [DecidableEq α] [DecidableEq β] (f : α → β) (hf : Function.Injective f)
    (A : β → Set Ω) (F : Finset α) (ω : Ω) :
    markedCount A (F.image f) ω = markedCount (fun a => A (f a)) F ω := by
  classical
  unfold markedCount
  rw [Finset.filter_image]
  exact Finset.card_image_of_injective _ hf

/-- The boundary, viewed inside its containing square, has its original
cardinality. -/
lemma card_squareBoundary_subtype_squareWindow (M : ℕ) :
    (@Finset.subtype GridV
      (fun b => b ∈ (squareWindow M : Set GridV))
      (fun _ => Classical.propDecidable _) (squareBoundary M)).card =
      (squareBoundary M).card := by
  classical
  rw [Finset.card_subtype]
  congr 1
  exact (@Finset.filter_eq_self GridV
    (fun b : GridV => b ∈ (squareWindow M : Set GridV))
    (fun _ => Classical.propDecidable _) (squareBoundary M)).mpr
      (squareBoundary_subset_squareWindow M)

/-- Fixed-clump count on the center-indexed parameters used to construct the
finite clump data. -/
theorem markedCount_tileCenter_clumpTileEvent_le_squareBoundary_of_data
    {D : Set GridV} {N n : ℕ} {ω : gridGraph.edgeSet → Bool}
    (c : FixedClumpTileData D N n ω) :
    markedCount (fun a => clumpTileEvent D (tileCenter N a)) (squareWindow n) ω ≤
      (squareBoundary (tileBound N n + 1)).card := by
  classical
  let G := (openGraph gridGraph (openSet ω)).induce
    (squareWindow (tileBound N n + 1) : Set GridV)
  let B := @Finset.subtype GridV
    (fun b => b ∈ (squareWindow (tileBound N n + 1) : Set GridV))
    (fun b => Classical.propDecidable _) (squareBoundary (tileBound N n + 1))
  have hcount := markedCount_le_card_of_clump_terminals
    (fun a : GridV => clumpTileEvent D (tileCenter N a)) (squareWindow n)
    G c.clump c.representative B c.disjoint c.preconnected ω
    c.representative_mem (fun a ha => by
      simpa only [DisjointTrifurcationClumps.ThreeClumpBoundaryTerminals,
        SparseTileAssembly.ThreeClumpBoundaryTerminals] using c.arms a ha)
  change markedCount (fun a => clumpTileEvent D (tileCenter N a))
    (squareWindow n) ω ≤ B.card at hcount
  simpa only [B, card_squareBoundary_subtype_squareWindow] using hcount

/-- Constructed fixed clumps give the center-indexed boundary bound directly
on `squareWindow n`, which is the normalization used by the first-moment
argument. -/
theorem markedCount_tileCenter_clumpTileEvent_le_squareBoundary {D : Set GridV}
    (N n : ℕ) (ω : gridGraph.edgeSet → Bool)
    (hDN : D ⊆ (squareWindow N : Set GridV)) (hD : D.Nonempty) :
    markedCount (fun a => clumpTileEvent D (tileCenter N a)) (squareWindow n) ω ≤
      (squareBoundary (tileBound N n + 1)).card :=
  markedCount_tileCenter_clumpTileEvent_le_squareBoundary_of_data
    (nonempty_fixedClumpTileData N n ω hDN hD).some

/-- Affine center-indexed bound consumed by the fixed-clump Følner argument. -/
theorem markedCount_tileCenter_clumpTileEvent_le_affine {D : Set GridV}
    (N n : ℕ) (ω : gridGraph.edgeSet → Bool)
    (hDN : D ⊆ (squareWindow N : Set GridV)) (hD : D.Nonempty) :
    markedCount (fun a => clumpTileEvent D (tileCenter N a)) (squareWindow n) ω ≤
      8 * tileBound N n + 12 := by
  calc
    markedCount (fun a => clumpTileEvent D (tileCenter N a)) (squareWindow n) ω ≤
        (squareBoundary (tileBound N n + 1)).card :=
      markedCount_tileCenter_clumpTileEvent_le_squareBoundary N n ω hDN hD
    _ ≤ 8 * (tileBound N n + 1) + 4 := card_squareBoundary_le _
    _ = 8 * tileBound N n + 12 := by ring

/-- The actual fixed-clump event, counted on `tileIndexWindow N n`, is bounded
by the next-layer square boundary. -/
theorem markedCount_clumpTileEvent_le_squareBoundary_of_data
    {D : Set GridV} {N n : ℕ} {ω : gridGraph.edgeSet → Bool}
    (c : FixedClumpTileData D N n ω) :
    markedCount (clumpTileEvent D) (tileIndexWindow N n) ω ≤
      (squareBoundary (tileBound N n + 1)).card := by
  classical
  rw [tileIndexWindow, markedCount_image_of_injective (tileCenter N)
    (tileCenter_injective N)]
  exact markedCount_tileCenter_clumpTileEvent_le_squareBoundary_of_data c

/-- Affine form of the fixed-clump marked-count bound. -/
theorem markedCount_clumpTileEvent_le_affine_of_data
    {D : Set GridV} {N n : ℕ} {ω : gridGraph.edgeSet → Bool}
    (c : FixedClumpTileData D N n ω) :
    markedCount (clumpTileEvent D) (tileIndexWindow N n) ω ≤
      8 * tileBound N n + 12 := by
  calc
    markedCount (clumpTileEvent D) (tileIndexWindow N n) ω ≤
        (squareBoundary (tileBound N n + 1)).card :=
      markedCount_clumpTileEvent_le_squareBoundary_of_data c
    _ ≤ 8 * (tileBound N n + 1) + 4 := card_squareBoundary_le _
    _ = 8 * tileBound N n + 12 := by ring

/-- The constructed fixed clumps give the boundary bound without a certificate
premise. -/
theorem markedCount_clumpTileEvent_le_squareBoundary {D : Set GridV}
    (N n : ℕ) (ω : gridGraph.edgeSet → Bool)
    (hDN : D ⊆ (squareWindow N : Set GridV)) (hD : D.Nonempty) :
    markedCount (clumpTileEvent D) (tileIndexWindow N n) ω ≤
      (squareBoundary (tileBound N n + 1)).card :=
  markedCount_clumpTileEvent_le_squareBoundary_of_data
    (nonempty_fixedClumpTileData N n ω hDN hD).some

/-- The constructed fixed clumps give the affine bound at every scale. -/
theorem markedCount_clumpTileEvent_le_affine {D : Set GridV}
    (N n : ℕ) (ω : gridGraph.edgeSet → Bool)
    (hDN : D ⊆ (squareWindow N : Set GridV)) (hD : D.Nonempty) :
    markedCount (clumpTileEvent D) (tileIndexWindow N n) ω ≤
      8 * tileBound N n + 12 :=
  markedCount_clumpTileEvent_le_affine_of_data
    (nonempty_fixedClumpTileData N n ω hDN hD).some

end FK.BurtonKeane.FixedClumpMarkedCount

#check @FK.BurtonKeane.FixedClumpMarkedCount.markedCount_image_of_injective
#check @FK.BurtonKeane.FixedClumpMarkedCount.card_squareBoundary_subtype_squareWindow
#check @FK.BurtonKeane.FixedClumpMarkedCount.markedCount_tileCenter_clumpTileEvent_le_squareBoundary_of_data
#check @FK.BurtonKeane.FixedClumpMarkedCount.markedCount_tileCenter_clumpTileEvent_le_squareBoundary
#check @FK.BurtonKeane.FixedClumpMarkedCount.markedCount_tileCenter_clumpTileEvent_le_affine
#check @FK.BurtonKeane.FixedClumpMarkedCount.markedCount_clumpTileEvent_le_squareBoundary_of_data
#check @FK.BurtonKeane.FixedClumpMarkedCount.markedCount_clumpTileEvent_le_affine_of_data
#check @FK.BurtonKeane.FixedClumpMarkedCount.markedCount_clumpTileEvent_le_squareBoundary
#check @FK.BurtonKeane.FixedClumpMarkedCount.markedCount_clumpTileEvent_le_affine

#print axioms FK.BurtonKeane.FixedClumpMarkedCount.markedCount_image_of_injective
#print axioms FK.BurtonKeane.FixedClumpMarkedCount.card_squareBoundary_subtype_squareWindow
#print axioms FK.BurtonKeane.FixedClumpMarkedCount.markedCount_tileCenter_clumpTileEvent_le_squareBoundary_of_data
#print axioms FK.BurtonKeane.FixedClumpMarkedCount.markedCount_tileCenter_clumpTileEvent_le_squareBoundary
#print axioms FK.BurtonKeane.FixedClumpMarkedCount.markedCount_tileCenter_clumpTileEvent_le_affine
#print axioms FK.BurtonKeane.FixedClumpMarkedCount.markedCount_clumpTileEvent_le_squareBoundary_of_data
#print axioms FK.BurtonKeane.FixedClumpMarkedCount.markedCount_clumpTileEvent_le_affine_of_data
#print axioms FK.BurtonKeane.FixedClumpMarkedCount.markedCount_clumpTileEvent_le_squareBoundary
#print axioms FK.BurtonKeane.FixedClumpMarkedCount.markedCount_clumpTileEvent_le_affine
