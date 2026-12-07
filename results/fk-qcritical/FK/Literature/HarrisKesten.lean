import FK.SelfDualCrossing
import FK.CoarseBondSite

/-! # Ordinary square-grid criticality as a named literature input

Harry Kesten, *The critical probability of bond percolation on the square
lattice equals 1/2* (1980); Harris' critical nonpercolation. These are ordinary
Bernoulli properties on `gridGraph`, not random-cluster/FK statements. -/

open Classical MeasureTheory ProbabilityTheory
open CurvatureVariance.Infra.Percolation

namespace FK.Literature

open FK.PlaneTopology.GridFrontier
open FK.OrdinarySelfDualCrossing

/-- Critical nonpercolation at the public self-dual rate. -/
def HarrisCriticalNonpercolation : Prop :=
  percolationProb gridGraph FK.SquareLatticeStar.origin halfRate = 0

/-- Kesten at the exact critical rate. -/
def KestenCriticalProbability : Prop :=
  criticalProb gridGraph FK.SquareLatticeStar.origin = 1 / 2

/-- Nonpercolation at `halfRate` already supplies the `1/2` lower bound in the
library's explicit supremum formulation. -/
theorem harris_implies_half_le_criticalProb
    (h : HarrisCriticalNonpercolation) :
    (1 / 2 : ℝ) ≤ criticalProb gridGraph FK.SquareLatticeStar.origin := by
  exact le_sSup_image_val
    (s := {p : unitInterval | percolationProb gridGraph
      FK.SquareLatticeStar.origin p = 0}) (p := halfRate) h

/-- First-moment lower bound, already proved independently and weaker than the
exact criticality proposition above. -/
theorem pc_positive_at_lattice :
    (1 / 4 : ℝ) ≤ criticalProb gridGraph FK.SquareLatticeStar.origin := by
  exact FK.OrdinaryExactOne.one_quarter_le_grid_criticalProb

end FK.Literature

#print axioms FK.Literature.harris_implies_half_le_criticalProb
#print axioms FK.Literature.pc_positive_at_lattice
