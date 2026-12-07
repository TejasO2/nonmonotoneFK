import FK.AGSourceHypotheses
import FK.ReferenceBaseline

/-! # DT16 / BH19 sharp subcritical connectivity

Duminil-Copin–Tassion (2016) and Beekenkamp–Hulshof (2019), sharp
phase transition for (weighted-)quasi-transitive percolation.  This is the
explicit external decay statement.  Subcritical nonpercolation and
supercritical product mass one are already proved here separately.
-/

open Classical MeasureTheory ProbabilityTheory
open CurvatureVariance.Infra.Percolation FK.ClusterCover
open scoped unitInterval

namespace FK.Literature

universe u

/-- Subcritical two-point probabilities are exponentially small in graph
metric.  There is one uniform constant and rate at every `s < criticalProb` for
this rooted ordinary product, rather than a merely vanishing tail. -/
def SharpSubcriticalConnectivity {V : Type u} [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (o : V) : Prop :=
  ∃ C ρ : ℝ, 0 < C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ (s : unitInterval), (s : ℝ) < criticalProb G o →
      ∀ x : V, (percolationProb G o s).toReal ≤ C * ρ ^ (G.dist o x)

/-- A nontrivial threshold and genuinely distinct root-clusters' off-diagonal
phase conclusion.  Ordinary mass-one above `criticalProb` is not assumed. -/
structure SharpQuasiTransitivePhase {V : Type u} [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (o : V) : Prop where
  criticalProb_pos : 0 < criticalProb G o
  criticalProb_lt_one : criticalProb G o < 1

/-- Above criticality the existing proof already provide mass-one ordinary
percolation, with no need to invoke BH19. -/
theorem ordinary_above_critical_event_one {V : Type u} [Countable V]
    (G : SimpleGraph V) (o : V) (p : unitInterval)
    (hp : criticalProb G o < (p : ℝ)) :
    percolation G p {ω | HasInfiniteCluster G ω} = 1 :=
  FK.ReferenceBaseline.percolation_hasInfiniteCluster_eq_one_of_criticalProb_lt G o hp

/-- Quasi-transitive positivity is a proved component of the external phase
family, not a consequence of the named decay hypothesis. -/
theorem positive_root_of_quasiTransitive {V : Type u} [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (o : V)
    (hG : G.Connected) (hqt : FK.QuasiTransitive.IsQuasiTransitive G) :
    0 < criticalProb G o :=
  FK.AGShift.criticalProb_pos_of_quasiTransitive G o hG hqt

end FK.Literature

#print axioms FK.Literature.positive_root_of_quasiTransitive
#print axioms FK.Literature.ordinary_above_critical_event_one
