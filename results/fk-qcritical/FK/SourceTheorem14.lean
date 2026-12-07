import FK.SourceTheorem14Lt
import FK.SourceTheorem14Gt

/-!
# Theorem 1.4 in both non-Bernoulli regimes

The two source-phase assemblies are here combined at the original `q ≠ 1`
parameter scope.  `RegimeAGShifts` asks, in each regime, only for the two AG
input properties used by that regime.  No universal AG theorem, DLR
uniqueness statement, or planar assertion is added.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical

namespace FK.SourceTheorem14

open FK.InfiniteVolume
open FK.SourceUniqueness
open FK.SourceWindow
open FK.EssentialWindow
open FK.SourceTheorem14Lt
open FK.SourceTheorem14Gt
open CurvatureVariance.Infra.Percolation

noncomputable section

universe u

/-- The named AG shifts actually consumed by the source theorem in each
non-Bernoulli regime.  For `q < 1`, the star is activated and the cycle is
thinned; for `1 < q`, those roles are exchanged. -/
def RegimeAGShifts {V : Type u} [Countable V] {G : SimpleGraph V}
    [G.LocallyFinite] (o : V) (D : SourceEnhancementDevices G) {q : NNReal} : Prop :=
  (q < 1 →
    FK.Literature.AGStrictActivationShift (Percolating G)
        (criticalProb G o) D.Sstar ∧
      FK.Literature.AGStrictShift (Percolating G)
        (criticalProb G o) D.Scycle) ∧
  (1 < q →
    FK.Literature.AGStrictActivationShift (Percolating G)
        (criticalProb G o) D.Scycle ∧
      FK.Literature.AGStrictShift (Percolating G)
        (criticalProb G o) D.Sstar)

/-- **Source-scope Theorem 1.4, both `q ≠ 1` regimes.**  The graph hypotheses
are the paper's hypotheses, the device package is deterministic geometry, and
`hshift` supplies exactly the named AG inputs used in the applicable regime.
Both product comparators and their phase conclusions apply to all source FK
measures over arbitrary exhaustions, source boundaries and compatible DLR
conventions. -/
theorem theorem_1_4_source_ne_one
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (o : V) (hinfinite : Infinite V) (hconn : G.Connected)
    (hqt : FK.QuasiTransitive.IsQuasiTransitive G)
    (hpc1 : criticalProb G o < 1)
    (hpivotal : ∃ e : G.edgeSet, FK.EssentialEnhancement.OnDoubleRay e ∧
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (e : Sym2 V) ∈ c.edges)
    (D : SourceEnhancementDevices G)
    {q : NNReal} (hq : 0 < q) (hq1 : q ≠ 1)
    (hshift : RegimeAGShifts o D (q := q)) :
    ∃ δ δ' : ℝ, 0 < δ ∧ 0 < δ' ∧
      (∀ (p : NNReal) (hp : p ≤ 1),
        max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) <
            criticalProb G o + δ' →
          ∃ μ : ProbabilityMeasure (Configuration G.edgeSet),
            (μ : Measure (Configuration G.edgeSet)) (Percolating G) = 0 ∧
            (∀ φ ∈ SourceFKMeasures (G := G) hq hp,
              FKLimit.StochasticallyDominates μ φ) ∧
            (∀ φ ∈ SourceFKMeasures (G := G) hq hp,
              (φ : Measure (Configuration G.edgeSet)) (Percolating G) = 0)) ∧
      (∀ (p : NNReal) (hp : p ≤ 1),
        criticalProb G o - δ <
            min (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) →
          ∃ μ : ProbabilityMeasure (Configuration G.edgeSet),
            (μ : Measure (Configuration G.edgeSet)) (Percolating G) = 1 ∧
            (∀ φ ∈ SourceFKMeasures (G := G) hq hp,
              FKLimit.StochasticallyDominates φ μ) ∧
            (∀ φ ∈ SourceFKMeasures (G := G) hq hp,
              (φ : Measure (Configuration G.edgeSet)) (Percolating G) = 1)) := by
  rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · obtain ⟨hact, hdeact⟩ := hshift.1 hlt
    exact theorem_1_4_source_q_lt_one o hinfinite hconn hqt hpc1 hpivotal
      D hact hdeact hq hlt
  · obtain ⟨hact, hdeact⟩ := hshift.2 hgt
    exact theorem_1_4_source_one_lt_q o hinfinite hconn hqt hpc1 hpivotal
      D hact hdeact hgt

end

end FK.SourceTheorem14

#print axioms FK.SourceTheorem14.RegimeAGShifts
#print axioms FK.SourceTheorem14.theorem_1_4_source_ne_one
