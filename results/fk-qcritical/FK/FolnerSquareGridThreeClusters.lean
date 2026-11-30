import FK.SourceAutomorphismInvariance
import FK.FolnerSquareGrid

/-!
# The square-window asymptotic at the actual three-cluster interface

This adapter removes the abstract window and analytic limit hypotheses from
`measure_threeInfiniteClusters_eq_zero_of_folner` when the vertex type is
`ℤ × ℤ` and the marked-count bound is affine.  It deliberately retains all
geometric, probabilistic and root-transitivity hypotheses.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace FK.BurtonKeane.Automorphism

open FK.BurtonKeane.Folner
open FK.BurtonKeane.Folner.SquareGrid

/-- **Three-cluster exclusion with actual centred-square asymptotics.**  On a
connected locally finite graph with vertex type `ℤ × ℤ`, an affine
configurationwise bound for the patched multi-centre event gives the analytic
Følner hypothesis for the centred squares automatically. -/
theorem measure_threeInfiniteClusters_eq_zero_of_square_affine_bound
    {G : SimpleGraph (ℤ × ℤ)} [G.LocallyFinite] (hG : G.Connected)
    (μ : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (hins : FinitePatternInsertionTolerance μ)
    (hinv : ∀ φ : G ≃g G, MeasurePreserving (permConfig φ) μ μ)
    (root : ℤ × ℤ) (shift : ℤ × ℤ → G ≃g G)
    (hshift : ∀ v, shift v root = v) (C D : ℕ)
    (hbound : ∀ n ω,
      Folner.markedCount (PatchedEncounterAt G) (squareWindow n) ω ≤ C * n + D) :
    μ {ω | ThreeInfiniteClusters G ω} = 0 := by
  exact measure_threeInfiniteClusters_eq_zero_of_folner hG μ hins hinv
    root shift hshift squareWindow (fun n => C * n + D) squareWindow_nonempty
    hbound (tendsto_affine_div_card_squareWindow C D)

/-- Perimeter-linear specialization of the centred-square three-cluster
adapter. -/
theorem measure_threeInfiniteClusters_eq_zero_of_square_perimeter_bound
    {G : SimpleGraph (ℤ × ℤ)} [G.LocallyFinite] (hG : G.Connected)
    (μ : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (hins : FinitePatternInsertionTolerance μ)
    (hinv : ∀ φ : G ≃g G, MeasurePreserving (permConfig φ) μ μ)
    (root : ℤ × ℤ) (shift : ℤ × ℤ → G ≃g G)
    (hshift : ∀ v, shift v root = v)
    (hbound : ∀ n ω,
      Folner.markedCount (PatchedEncounterAt G) (squareWindow n) ω ≤ 8 * n + 4) :
    μ {ω | ThreeInfiniteClusters G ω} = 0 := by
  exact measure_threeInfiniteClusters_eq_zero_of_square_affine_bound hG μ hins
    hinv root shift hshift 8 4 hbound

/-- Geometric boundary-cardinality form of the three-cluster adapter. -/
theorem measure_threeInfiniteClusters_eq_zero_of_square_boundary_bound
    {G : SimpleGraph (ℤ × ℤ)} [G.LocallyFinite] (hG : G.Connected)
    (μ : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (hins : FinitePatternInsertionTolerance μ)
    (hinv : ∀ φ : G ≃g G, MeasurePreserving (permConfig φ) μ μ)
    (root : ℤ × ℤ) (shift : ℤ × ℤ → G ≃g G)
    (hshift : ∀ v, shift v root = v)
    (hbound : ∀ n ω, Folner.markedCount (PatchedEncounterAt G)
      (squareWindow n) ω ≤ (squareBoundary n).card) :
    μ {ω | ThreeInfiniteClusters G ω} = 0 := by
  exact measure_threeInfiniteClusters_eq_zero_of_folner hG μ hins hinv
    root shift hshift squareWindow (fun n => (squareBoundary n).card)
    squareWindow_nonempty hbound tendsto_boundaryCard_div_card_squareWindow

end FK.BurtonKeane.Automorphism
