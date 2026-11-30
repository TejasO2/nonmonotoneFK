import FK.FixedClumpBurtonKeane
import FK.InfiniteClusterErgodicity
import FK.DLRInsertionToleranceRegions
import FK.SourceTheorem19
import FK.PcPos

/-!
# Cluster consequences at the actual source-FK interface

For an all-finite-region source-DLR law, DLR supplies finite-pattern insertion
tolerance, but it does not supply translation invariance or ergodicity.  The
main square-grid theorem below keeps those two dynamical inputs explicit.

There is also an unconditional non-Bernoulli parameter range: in the strict
ordinary-upper subcritical window, `SourceTheorem19` identifies every actual
source-FK law and proves nonpercolation.  We record the resulting
`GlobalAtMostOne` statement for the entire source family, including source
weak limits, rather than inferring it from cluster-count arguments.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval Classical Topology

namespace FK.SourceClusterConsequences

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.SourceRegions
open FK.SourceUniqueness
open FK.InsertionTolerance
open FK.BurtonKeane
open FK.BurtonKeane.Automorphism
open FK.InfiniteClusterErgodicity
open FK.Exploration.FKCoupling
open FK.PlaneTopology.GridFrontier
open CurvatureVariance.Infra.Percolation

noncomputable section

universe u

/-- If global at-most-one fails, there are either three infinite open clusters
or exactly two.  This is a configurationwise alternative; no measurability or
count-constancy input is hidden in it. -/
theorem three_or_exactlyTwo_of_not_globalAtMostOne
    {V : Type u} {G : SimpleGraph V} {ω : Configuration G.edgeSet}
    (hω : ¬ GlobalAtMostOne G ω) :
    ThreeInfiniteClusters G ω ∨ ExactlyTwoInfiniteClusters G ω := by
  by_cases hthree : ThreeInfiniteClusters G ω
  · exact Or.inl hthree
  · refine Or.inr ⟨?_, hthree⟩
    unfold GlobalAtMostOne at hω
    push Not at hω
    obtain ⟨x, y, hx, hy, hxy⟩ := hω
    exact ⟨x, y, hx, hy, hxy⟩

/-- Nullity of the three-cluster and exactly-two events gives almost-sure
`GlobalAtMostOne`.  The hypotheses concern the exact repository events. -/
theorem ae_globalAtMostOne_of_three_and_exactlyTwo_eq_zero
    {V : Type u} {G : SimpleGraph V}
    (μ : Measure (Configuration G.edgeSet))
    (hthree : μ {ω | ThreeInfiniteClusters G ω} = 0)
    (htwo : μ {ω | ExactlyTwoInfiniteClusters G ω} = 0) :
    ∀ᵐ ω ∂μ, GlobalAtMostOne G ω := by
  apply ae_iff.mpr
  refine measure_mono_null (t := {ω | ThreeInfiniteClusters G ω} ∪
    {ω | ExactlyTwoInfiniteClusters G ω}) ?_ (measure_union_null hthree htwo)
  intro ω hω
  rcases three_or_exactlyTwo_of_not_globalAtMostOne hω with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- General source-DLR Burton--Keane assembly, conditional on the stated
three-cluster nullity and one genuinely ergodic graph automorphism.  DLR is
used only to discharge finite-pattern insertion tolerance. -/
theorem ae_globalAtMostOne_of_sourceDLR_of_ergodic
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (Φ : SourceConvention G hq hp1.le)
    (μ : ProbabilityMeasure (Configuration G.edgeSet))
    (hμ : μ ∈ SourceDLRMeasures Φ) (φ : G ≃g G)
    (hthree : (μ : Measure (Configuration G.edgeSet))
      {ω | ThreeInfiniteClusters G ω} = 0)
    (herg : Ergodic (permConfig φ) (μ : Measure (Configuration G.edgeSet))) :
    ∀ᵐ ω ∂(μ : Measure (Configuration G.edgeSet)), GlobalAtMostOne G ω := by
  have hins : FinitePatternInsertionTolerance (μ : Measure (Configuration G.edgeSet)) :=
    finitePatternInsertionTolerance_of_sourceDLR hq hp0 hp1 Φ μ hμ
  have htwo : (μ : Measure (Configuration G.edgeSet))
      {ω | ExactlyTwoInfiniteClusters G ω} = 0 :=
    measure_exactlyTwoInfiniteClusters_eq_zero_of_ergodic hG
      (μ : Measure (Configuration G.edgeSet)) hins φ herg
  exact ae_globalAtMostOne_of_three_and_exactlyTwo_eq_zero
    (μ : Measure (Configuration G.edgeSet)) hthree htwo

/-- Source-DLR insertion tolerance alone excludes an almost-sure exactly-two
phase.  This is weaker than zero mass of the exactly-two event and deliberately
has no translation-invariance or ergodicity hypothesis. -/
theorem not_ae_exactlyTwoInfiniteClusters_of_sourceDLR
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (Φ : SourceConvention G hq hp1.le)
    (μ : ProbabilityMeasure (Configuration G.edgeSet))
    (hμ : μ ∈ SourceDLRMeasures Φ) :
    ¬ (∀ᵐ ω ∂(μ : Measure (Configuration G.edgeSet)),
      ExactlyTwoInfiniteClusters G ω) :=
  not_ae_exactlyTwoInfiniteClusters_of_insertionTolerant hG
    (μ : Measure (Configuration G.edgeSet))
    (finitePatternInsertionTolerance_of_sourceDLR hq hp0 hp1 Φ μ hμ)

namespace SquareGrid

open FK.PlaneTopology.GridFrontier
open FK.BernoulliShift.SquareGrid
open FK.BurtonKeane.FixedClumpFolner
open FK.BurtonKeane.FixedClumpBurtonKeane

/-- Fixed-clump three-cluster exclusion for an actual square-grid source-DLR
law.  Translation invariance is sufficient here; no ergodicity is used. -/
theorem measure_threeInfiniteClusters_eq_zero_of_sourceDLR
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (Φ : SourceConvention gridGraph hq hp1.le)
    (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hμ : μ ∈ SourceDLRMeasures Φ)
    (hinv : GridTranslationInvariant (μ : Measure (Configuration gridGraph.edgeSet))) :
    (μ : Measure (Configuration gridGraph.edgeSet))
      {ω | ThreeInfiniteClusters gridGraph ω} = 0 :=
  measure_threeInfiniteClusters_eq_zero
    (μ : Measure (Configuration gridGraph.edgeSet))
    (finitePatternInsertionTolerance_of_sourceDLR hq hp0 hp1 Φ μ hμ) hinv

/-- Actual square-grid source-DLR at-most-one theorem.  Translation invariance
is used for fixed-clump three-cluster exclusion; ergodicity is a separate input
used for exactly-two exclusion.  No such invariance is inferred from DLR. -/
theorem ae_globalAtMostOne_of_sourceDLR
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (Φ : SourceConvention gridGraph hq hp1.le)
    (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hμ : μ ∈ SourceDLRMeasures Φ)
    (hinv : GridTranslationInvariant (μ : Measure (Configuration gridGraph.edgeSet)))
    {a : GridV}
    (herg : Ergodic (permConfig (gridTranslationIso a))
      (μ : Measure (Configuration gridGraph.edgeSet))) :
    ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
      GlobalAtMostOne gridGraph ω := by
  have hthree := measure_threeInfiniteClusters_eq_zero_of_sourceDLR
    hq hp0 hp1 Φ μ hμ hinv
  exact ae_globalAtMostOne_of_sourceDLR_of_ergodic
    FK.SquareLatticeStar.grid_connected hq hp0 hp1 Φ μ hμ
    (gridTranslationIso a) hthree herg

end SquareGrid

/-- In the strict ordinary-upper subcritical window, every member of the
actual total source-FK family has almost-sure global at-most-one.  This covers
source weak limits as well as geometric all-region source-DLR laws and uses
proved nonpercolation, not an assumed ergodicity property. -/
theorem ae_globalAtMostOne_of_mem_sourceFKMeasures_of_lt_criticalProb
    {V : Type u} [Countable V] [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} (hG : G.Connected) {q p : NNReal}
    (hq : 0 < q) (hp1 : p < 1)
    (hs : (upperRateNN q p : ℝ) < criticalProb G o)
    {μ : ProbabilityMeasure (Configuration G.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := G) hq hp1.le) :
    ∀ᵐ ω ∂(μ : Measure (Configuration G.edgeSet)), GlobalAtMostOne G ω := by
  obtain ⟨ν, hset, hnp, _hcoherent⟩ :=
    sourceFKMeasures_singleton_and_freeCoherent_of_lt_criticalProb
      hG hq hp1 hs
  have hmem : μ ∈ ({ν} : Set (ProbabilityMeasure (Configuration G.edgeSet))) := by
    rw [← hset]
    exact hμ
  have hμν : μ = ν := Set.mem_singleton_iff.mp hmem
  subst μ
  exact hnp.mono fun _ hω => globalAtMostOne_of_nonPercolating hω

/-- Source weak-limit specialization in the proved strict subcritical window. -/
theorem ae_globalAtMostOne_of_mem_sourceWeakLimits_of_lt_criticalProb
    {V : Type u} [Countable V] [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} (hG : G.Connected) {q p : NNReal}
    (hq : 0 < q) (hp1 : p < 1)
    (hs : (upperRateNN q p : ℝ) < criticalProb G o)
    {μ : ProbabilityMeasure (Configuration G.edgeSet)}
    (hμ : μ ∈ SourceWeakLimits (G := G) hq hp1.le) :
    ∀ᵐ ω ∂(μ : Measure (Configuration G.edgeSet)), GlobalAtMostOne G ω :=
  ae_globalAtMostOne_of_mem_sourceFKMeasures_of_lt_criticalProb
    hG hq hp1 hs (mem_sourceFKMeasures_of_weak hq hp1.le hμ)

/-- A genuine nonempty small-rate source window on every bounded-degree
connected graph.  At each rate below the constructed threshold, the total
source-FK family is a singleton represented by an actual source weak limit,
and that law has almost-sure `GlobalAtMostOne`.  The parameter `q` is
arbitrary positive; in particular this includes `q ≠ 1`, not merely the
Bernoulli line. -/
theorem exists_sourceFK_globalAtMostOne_window
    {V : Type u} [Countable V] [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {d : ℕ} (hG : G.Connected)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ d) (hd : 0 < d)
    {q : NNReal} (hq : 0 < q) :
    ∃ p₀ : NNReal, 0 < p₀ ∧ p₀ < 1 ∧
      ∀ (p : NNReal) (_hp0 : 0 < p) (hp1 : p < 1), p < p₀ →
        ∃ μ : ProbabilityMeasure (Configuration G.edgeSet),
          SourceFKMeasures (G := G) hq hp1.le = {μ} ∧
          μ ∈ SourceWeakLimits (G := G) hq hp1.le ∧
          ∀ᵐ ω ∂(μ : Measure (Configuration G.edgeSet)), GlobalAtMostOne G ω := by
  obtain ⟨P, hP0, hP⟩ := exists_prime_lt_criticalProb hG hdeg hd
    (q := (q : ℝ)) (by exact_mod_cast hq)
  have hpc : 0 < criticalProb G o := criticalProb_pos hG hdeg hd
  let r : ℝ := min (1 / 2 : ℝ) (min ((P : ℝ) / 2) (criticalProb G o / 2))
  have hrP : 0 < (P : ℝ) / 2 := by positivity
  have hrpc : 0 < criticalProb G o / 2 := half_pos hpc
  have hr : 0 < r := lt_min (by norm_num) (lt_min hrP hrpc)
  have hr1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let p₀ : NNReal := ⟨r, hr.le⟩
  have hp₀0 : 0 < p₀ := by exact_mod_cast hr
  have hp₀1 : p₀ < 1 := by exact_mod_cast hr1
  refine ⟨p₀, hp₀0, hp₀1, ?_⟩
  intro p hp0 hp1 hpp
  have hpr : (p : ℝ) < r := by exact_mod_cast hpp
  have hpP : (p : ℝ) < (P : ℝ) := by
    have hle : r ≤ (P : ℝ) / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hhalf : (P : ℝ) / 2 < (P : ℝ) := by
      have hP0' : 0 < (P : ℝ) := hP0
      linarith
    exact hpr.trans_le hle |>.trans hhalf
  have hp0I : 0 < ((InfiniteVolume.NestedFiniteAssembly.unitOfNN p hp1.le :
      unitInterval) : ℝ) := by exact_mod_cast hp0
  have hpPI : ((InfiniteVolume.NestedFiniteAssembly.unitOfNN p hp1.le :
      unitInterval) : ℝ) < (P : ℝ) := hpP
  have hprime : FK.prime (q : ℝ) (p : ℝ) < criticalProb G o := by
    exact hP (InfiniteVolume.NestedFiniteAssembly.unitOfNN p hp1.le) hp0I hpPI
  have hpcp : (p : ℝ) < criticalProb G o := by
    have hle : r ≤ criticalProb G o / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    exact hpr.trans_le hle |>.trans (by linarith)
  have hs : (upperRateNN q p : ℝ) < criticalProb G o := by
    rw [coe_upperRateNN q p hq hp1.le]
    exact max_lt hpcp hprime
  obtain ⟨ν, hset, hnp, _hcoherent⟩ :=
    sourceFKMeasures_singleton_and_freeCoherent_of_lt_criticalProb
      hG hq hp1 hs
  obtain ⟨μ, hμ⟩ := sourceWeakLimits_nonempty (G := G) hq hp1.le
  have hmem : μ ∈ SourceFKMeasures (G := G) hq hp1.le :=
    mem_sourceFKMeasures_of_weak hq hp1.le hμ
  rw [hset] at hmem
  have hμν : μ = ν := Set.mem_singleton_iff.mp hmem
  subst μ
  exact ⟨ν, hset, hμ, hnp.mono fun _ hω => globalAtMostOne_of_nonPercolating hω⟩

/-- Square-grid specialization of the constructed small-rate window, using
the actual degree-four bound. -/
theorem exists_squareGrid_sourceFK_globalAtMostOne_window
    {q : NNReal} (hq : 0 < q) :
    ∃ p₀ : NNReal, 0 < p₀ ∧ p₀ < 1 ∧
      ∀ (p : NNReal) (_hp0 : 0 < p) (hp1 : p < 1), p < p₀ →
        ∃ μ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
          SourceFKMeasures (G := gridGraph) hq hp1.le = {μ} ∧
          μ ∈ SourceWeakLimits (G := gridGraph) hq hp1.le ∧
          ∀ᵐ ω ∂(μ : Measure (Configuration gridGraph.edgeSet)),
            GlobalAtMostOne gridGraph ω :=
  exists_sourceFK_globalAtMostOne_window
    (o := FK.SquareLatticeStar.origin) FK.SquareLatticeStar.grid_connected
    FK.SquareLatticeStar.neighborSet_ncard_le_four (by decide : 0 < 4) hq

end

end FK.SourceClusterConsequences

#check @FK.SourceClusterConsequences.three_or_exactlyTwo_of_not_globalAtMostOne
#check @FK.SourceClusterConsequences.ae_globalAtMostOne_of_three_and_exactlyTwo_eq_zero
#check @FK.SourceClusterConsequences.ae_globalAtMostOne_of_sourceDLR_of_ergodic
#check @FK.SourceClusterConsequences.not_ae_exactlyTwoInfiniteClusters_of_sourceDLR
#check @FK.SourceClusterConsequences.SquareGrid.measure_threeInfiniteClusters_eq_zero_of_sourceDLR
#check @FK.SourceClusterConsequences.SquareGrid.ae_globalAtMostOne_of_sourceDLR
#check @FK.SourceClusterConsequences.ae_globalAtMostOne_of_mem_sourceFKMeasures_of_lt_criticalProb
#check @FK.SourceClusterConsequences.ae_globalAtMostOne_of_mem_sourceWeakLimits_of_lt_criticalProb
#check @FK.SourceClusterConsequences.exists_sourceFK_globalAtMostOne_window
#check @FK.SourceClusterConsequences.exists_squareGrid_sourceFK_globalAtMostOne_window

#print axioms FK.SourceClusterConsequences.three_or_exactlyTwo_of_not_globalAtMostOne
#print axioms FK.SourceClusterConsequences.ae_globalAtMostOne_of_three_and_exactlyTwo_eq_zero
#print axioms FK.SourceClusterConsequences.ae_globalAtMostOne_of_sourceDLR_of_ergodic
#print axioms FK.SourceClusterConsequences.not_ae_exactlyTwoInfiniteClusters_of_sourceDLR
#print axioms FK.SourceClusterConsequences.SquareGrid.measure_threeInfiniteClusters_eq_zero_of_sourceDLR
#print axioms FK.SourceClusterConsequences.SquareGrid.ae_globalAtMostOne_of_sourceDLR
#print axioms FK.SourceClusterConsequences.ae_globalAtMostOne_of_mem_sourceFKMeasures_of_lt_criticalProb
#print axioms FK.SourceClusterConsequences.ae_globalAtMostOne_of_mem_sourceWeakLimits_of_lt_criticalProb
#print axioms FK.SourceClusterConsequences.exists_sourceFK_globalAtMostOne_window
#print axioms FK.SourceClusterConsequences.exists_squareGrid_sourceFK_globalAtMostOne_window
