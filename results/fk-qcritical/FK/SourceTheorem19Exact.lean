import FK.SourceTheorem19

/-!
# Theorem 1.9 at its literal source parameter interface

The public classical theorem proves the full stochastic argument, including
arbitrary nested equation (9), both parameter endpoints, source weak limits,
and all compatible source DLR conventions.  Its strict-subcritical wrapper
also asks for `p < 1`.  This file removes that redundant interface premise:
`p ≤ upperRateNN q p` and `criticalProb G o ≤ 1` imply it from the paper's
hypothesis `upperRateNN q p < criticalProb G o`.

No AG/enhancement input, nonpercolation premise, named literature hypothesis,
or new convention is introduced here.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology

namespace FK.SourceUniqueness

open FK.InfiniteVolume
open FK.SourceRegions
open FK.Exploration.FKCoupling
open CurvatureVariance.Infra.Percolation

noncomputable section

universe u

/-- The paper's strict ordinary-upper subcritical inequality itself rules out
the unit-rate endpoint.  This uses only `p ≤ max p p'` and `p_c ≤ 1`. -/
theorem lt_one_of_upperRateNN_lt_criticalProb
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (o : V) {q p : NNReal}
    (hs : (upperRateNN q p : ℝ) < criticalProb G o) : p < 1 := by
  have hp_upper : (p : ℝ) ≤ (upperRateNN q p : ℝ) := by
    exact_mod_cast (le_max_left p (primeNN q p))
  have hpc : criticalProb G o ≤ 1 := (criticalProb_mem_Icc G o).2
  have hp_real : (p : ℝ) < 1 := hp_upper.trans_lt (hs.trans_le hpc)
  exact_mod_cast hp_real

/-- **Theorem 1.9, exact strict-subcritical source interface.**

For a countable connected locally finite graph, every `q > 0`, and the
paper's sole parameter hypothesis `max(p,p') < p_c(G)`, the complete public
source FK family is a singleton and its unique member is subcritical.  The
same law is the unique member of every geometrically compatible all-finite-
region source DLR class.  No separate `p ≤ 1` or `p < 1` premise is needed:
the displayed subcritical inequality proves both.

Here `upperRateNN q p` is definitionally `max p (primeNN q p)`, and
`SourceFKMeasures` is the union of all geometric source DLR laws and all
source weak limits over arbitrary vertex exhaustions and source boundary
schedules. -/
theorem theorem_1_9
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {o : V} {q p : NNReal} (hq : 0 < q)
    (hs : (upperRateNN q p : ℝ) < criticalProb G o) :
    ∃ μ : ProbabilityMeasure (Configuration G.edgeSet),
      SourceFKMeasures (G := G) hq
          (lt_one_of_upperRateNN_lt_criticalProb o hs).le = {μ} ∧
        (∀ᵐ ω ∂(μ : Measure (Configuration G.edgeSet)),
          ω ∈ FK.NonPercolating G) ∧
        ∀ Φ : SourceConvention G hq
            (lt_one_of_upperRateNN_lt_criticalProb o hs).le,
          IsSourceGeometry Φ → SourceDLRMeasures Φ = {μ} := by
  exact sourceFKMeasures_singleton_and_freeCoherent_of_lt_criticalProb
    hG hq (lt_one_of_upperRateNN_lt_criticalProb o hs) hs

/-- Existential-uniqueness form of the same source theorem, retaining the
exact parameter interface and no additional percolation hypothesis. -/
theorem theorem_1_9_existsUnique
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {o : V} {q p : NNReal} (hq : 0 < q)
    (hs : (upperRateNN q p : ℝ) < criticalProb G o) :
    ∃! μ : ProbabilityMeasure (Configuration G.edgeSet),
      μ ∈ SourceFKMeasures (G := G) hq
        (lt_one_of_upperRateNN_lt_criticalProb o hs).le := by
  obtain ⟨μ, hset, _hnp, _hdlr⟩ := theorem_1_9 hG hq hs
  refine ⟨μ, ?_, ?_⟩
  · rw [hset]
    exact Set.mem_singleton μ
  · intro ν hν
    rw [hset] at hν
    exact Set.mem_singleton_iff.mp hν

end
end FK.SourceUniqueness

#check @FK.SourceUniqueness.lt_one_of_upperRateNN_lt_criticalProb
#print axioms FK.SourceUniqueness.lt_one_of_upperRateNN_lt_criticalProb

#check @FK.SourceUniqueness.theorem_1_9
#print axioms FK.SourceUniqueness.theorem_1_9

#check @FK.SourceUniqueness.theorem_1_9_existsUnique
#print axioms FK.SourceUniqueness.theorem_1_9_existsUnique
