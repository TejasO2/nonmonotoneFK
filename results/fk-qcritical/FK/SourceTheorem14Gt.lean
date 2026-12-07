import FK.SourceLowerWindow
import FK.ClassicalSubcriticalAllParameters
import FK.Literature.AGStrictShift
import FK.AGSourceHypotheses

/-!
# The full source `q > 1` sandwich for Theorem 1.4

The only new mathematical step is the upper comparison on the whole source
family.  The public lower comparison already has that scope; the older public
upper comparison was restricted to source weak limits.  An arbitrary source
measure is restricted to a nonempty tail of a genuine vertex exhaustion, where
Proposition 4.2 applies with its actual source boundary classes.

The endpoint cases are deterministic and are handled explicitly, so the final
sandwich has the same parameter scope as the abstract phase theorem.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical

namespace FK.SourceTheorem14Gt

open FK.InfiniteVolume
open FK.SourceUniqueness
open FK.SourceWindow
open FK.EssentialWindow
open CurvatureVariance.Infra.Percolation

noncomputable section

universe u

variable {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
variable {q p : NNReal}

/-- Proposition 4.2's upper comparison for every source weak limit and every
geometric all-region source DLR law in the regime `1 < q`. -/
theorem upperLaw_dominates_sourceFKMeasures_one_lt_q [Nonempty V]
    (hp0 : 0 < p) (hp1 : p < 1) (hq1 : 1 < q)
    (D : SourceEnhancementDevices G) (e₀ : G.edgeSet)
    {μ : ProbabilityMeasure (Configuration G.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := G) (lt_trans zero_lt_one hq1) hp1.le) :
    FKLimit.StochasticallyDominates
      (upperLaw D.Sstar D.Scycle D.Delta D.L (lt_trans zero_lt_one hq1) hp1.le) μ := by
  let hq : 0 < q := lt_trans zero_lt_one hq1
  obtain ⟨E, hsource, hne⟩ :=
    exists_nonempty_sourceFKMeasure_tail hq hp1.le e₀ hμ
  have hcomp := FK.Prop42Source.proposition_4_2_gt
    (E.exhaustion (G := G)) (E.data (G := G))
    (E.data_vertex_injective (G := G)) hp0 hp1 hq1 hsource
    D.Sstar D.Dstar D.Delta D.separatedStar D.starDevice D.cardStar
    D.Scycle D.Dcycle D.L D.separatedCycle D.cycleDevice D.cardCycle hne
  rw [upperLaw_eq_gtUpperParameters hp0 hp1 hq1 D.Sstar D.Scycle D.Delta D.L]
  exact hcomp.2

/-- The full endpoint-inclusive Proposition 4.2 sandwich for the actual total
source family, in the `1 < q` regime. -/
theorem source_sandwich_one_lt_q [Nonempty V]
    (hq1 : 1 < q) (hp : p ≤ 1)
    (D : SourceEnhancementDevices G) (e₀ : G.edgeSet)
    {μ : ProbabilityMeasure (Configuration G.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := G) (lt_trans zero_lt_one hq1) hp) :
    FKLimit.StochasticallyDominates μ
        (lowerLaw D.Sstar D.Scycle D.Delta D.L (lt_trans zero_lt_one hq1) hp) ∧
      FKLimit.StochasticallyDominates
        (upperLaw D.Sstar D.Scycle D.Delta D.L (lt_trans zero_lt_one hq1) hp) μ := by
  let hq : 0 < q := lt_trans zero_lt_one hq1
  by_cases hp0 : p = 0
  · subst p
    have hμ0 := SourceWindow.eq_closedLaw_of_mem_sourceFKMeasures_zero hq hμ
    have hl : lowerLaw D.Sstar D.Scycle D.Delta D.L hq (p := 0) bot_le =
        FK.MainIntegration.Endpoint.closedLaw G.edgeSet := by
      change FKLimit.bernoulliProduct _ = _
      rw [← FK.MainIntegration.Endpoint.bernoulliProduct_zero_eq_closedLaw]
      congr 1
      funext e
      apply Subtype.ext
      simp [FK.Phases.lowerWeights, FK.Phases.lowerWeightsReal, FK.Enhancement.fkPrime,
        FK.Enhancement.cutsetEnhancement]
    have hu : upperLaw D.Sstar D.Scycle D.Delta D.L hq (p := 0) bot_le =
        FK.MainIntegration.Endpoint.closedLaw G.edgeSet := by
      change FKLimit.bernoulliProduct _ = _
      rw [← FK.MainIntegration.Endpoint.bernoulliProduct_zero_eq_closedLaw]
      congr 1
      funext e
      apply Subtype.ext
      simp [FK.Phases.upperWeights, FK.Phases.upperWeightsReal, FK.Enhancement.fkPrime,
        FK.Enhancement.pathEnhancement]
    rw [hμ0, hl, hu]
    exact ⟨fun _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩
  · have hp0' : 0 < p := pos_iff_ne_zero.mpr hp0
    by_cases hp1 : p = 1
    · subst p
      have hμ1 := FK.ClassicalSubcritical.eq_openLaw_of_mem_sourceFKMeasures_one hq hμ
      have hl : lowerLaw D.Sstar D.Scycle D.Delta D.L hq (p := 1) le_rfl =
          FK.MainIntegration.Endpoint.openLaw G.edgeSet := by
        change FKLimit.bernoulliProduct _ = _
        rw [← FK.MainIntegration.Endpoint.bernoulliProduct_one_eq_openLaw]
        congr 1
        funext e
        apply Subtype.ext
        simp [FK.Phases.lowerWeights, FK.Phases.lowerWeightsReal, FK.Enhancement.fkPrime,
          FK.Enhancement.cutsetEnhancement]
      have hu : upperLaw D.Sstar D.Scycle D.Delta D.L hq (p := 1) le_rfl =
          FK.MainIntegration.Endpoint.openLaw G.edgeSet := by
        change FKLimit.bernoulliProduct _ = _
        rw [← FK.MainIntegration.Endpoint.bernoulliProduct_one_eq_openLaw]
        congr 1
        funext e
        apply Subtype.ext
        simp [FK.Phases.upperWeights, FK.Phases.upperWeightsReal, FK.Enhancement.fkPrime,
          FK.Enhancement.pathEnhancement]
      rw [hμ1, hl, hu]
      exact ⟨fun _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩
    · have hp1' : p < 1 := lt_of_le_of_ne hp hp1
      exact ⟨lowerLaw_dominatedBy_sourceFKMeasures_one_lt_q hp0' hp1' hq1 D e₀ hμ,
        upperLaw_dominates_sourceFKMeasures_one_lt_q hp0' hp1' hq1 D e₀ hμ⟩

/-- **Theorem 1.4 for the actual full source family, antiferromagnetic regime
`1 < q`, modulo exactly the two named AG strict shifts.**  The graph hypotheses
are the paper's raw hypotheses.  `D` is geometric data only and can be produced
from them by `nonempty_sourceEnhancementDevices`; it carries no stochastic
premise. -/
theorem theorem_1_4_source_one_lt_q
    (o : V) (hinfinite : Infinite V) (hconn : G.Connected)
    (hqt : FK.QuasiTransitive.IsQuasiTransitive G)
    (hpc1 : criticalProb G o < 1)
    (hpivotal : ∃ e : G.edgeSet, FK.EssentialEnhancement.OnDoubleRay e ∧
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (e : Sym2 V) ∈ c.edges)
    (D : SourceEnhancementDevices G)
    (hact : FK.Literature.AGStrictActivationShift (Percolating G)
      (criticalProb G o) D.Scycle)
    (hdeact : FK.Literature.AGStrictShift (Percolating G)
      (criticalProb G o) D.Sstar)
    {q : NNReal} (hq1 : 1 < q) :
    ∃ δ δ' : ℝ, 0 < δ ∧ 0 < δ' ∧
      (∀ (p : NNReal) (hp : p ≤ 1),
        max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) <
            criticalProb G o + δ' →
          ∃ μ : ProbabilityMeasure (Configuration G.edgeSet),
            (μ : Measure (Configuration G.edgeSet)) (Percolating G) = 0 ∧
            (∀ φ ∈ SourceFKMeasures (G := G) (lt_trans zero_lt_one hq1) hp,
              FKLimit.StochasticallyDominates μ φ) ∧
            (∀ φ ∈ SourceFKMeasures (G := G) (lt_trans zero_lt_one hq1) hp,
              (φ : Measure (Configuration G.edgeSet)) (Percolating G) = 0)) ∧
      (∀ (p : NNReal) (hp : p ≤ 1),
        criticalProb G o - δ <
            min (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) →
          ∃ μ : ProbabilityMeasure (Configuration G.edgeSet),
            (μ : Measure (Configuration G.edgeSet)) (Percolating G) = 1 ∧
            (∀ φ ∈ SourceFKMeasures (G := G) (lt_trans zero_lt_one hq1) hp,
              FKLimit.StochasticallyDominates φ μ) ∧
            (∀ φ ∈ SourceFKMeasures (G := G) (lt_trans zero_lt_one hq1) hp,
              (φ : Measure (Configuration G.edgeSet)) (Percolating G) = 1)) := by
  let _ : Nonempty V := ⟨o⟩
  have hq : 0 < q := lt_trans zero_lt_one hq1
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1R : 1 < (q : ℝ) := by exact_mod_cast hq1
  have H : FK.AGShift.PaperGraphHypotheses G o :=
    FK.AGShift.PaperGraphHypotheses.of_source G o hinfinite hconn hqt hpc1 hpivotal
  obtain ⟨e₀, hr₀, v₀, c₀, hc₀, he₀⟩ := hpivotal
  obtain ⟨δ, hδ, hlower⟩ := FK.AGShift.lowerWindow_of_activationShift_one_lt_q
    D.Sstar D.Scycle (D.Delta - 1) (D.L - 1) (q : ℝ) hqR hq1R
    (isUpperSet_percolating G) (measurableSet_percolating G hconn)
    hact H.pc_pos H.pc_lt_one
  obtain ⟨δ', hδ', hupper⟩ := FK.AGShift.upperWindow_of_deactivationShift_one_lt_q
    D.Sstar D.Scycle (D.Delta - 1) (D.L - 1) (q : ℝ) hqR hq1R
    (isUpperSet_percolating G) (measurableSet_percolating G hconn)
    hdeact H.pc_pos H.pc_lt_one
  refine ⟨δ, δ', hδ, hδ', ?_, ?_⟩
  · intro p hp hpwindow
    let ρ := upperLaw D.Sstar D.Scycle D.Delta D.L hq hp
    have hpIcc : (p : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by exact_mod_cast hp⟩
    have hzero : (ρ : Measure (Configuration G.edgeSet)) (Percolating G) = 0 :=
      hupper (p : ℝ) hpIcc hpwindow
    refine ⟨ρ, hzero, ?_, ?_⟩
    · intro φ hφ
      exact (source_sandwich_one_lt_q hq1 hp D e₀ hφ).2
    · intro φ hφ
      exact measure_eq_zero_of_stochasticallyDominates
        (source_sandwich_one_lt_q hq1 hp D e₀ hφ).2
        (measurableSet_percolating G hconn) (isUpperSet_percolating G) hzero
  · intro p hp hpwindow
    let ρ := lowerLaw D.Sstar D.Scycle D.Delta D.L hq hp
    have hpIcc : (p : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by exact_mod_cast hp⟩
    have hone : (ρ : Measure (Configuration G.edgeSet)) (Percolating G) = 1 :=
      hlower (p : ℝ) hpIcc hpwindow
    refine ⟨ρ, hone, ?_, ?_⟩
    · intro φ hφ
      exact (source_sandwich_one_lt_q hq1 hp D e₀ hφ).1
    · intro φ hφ
      exact measure_eq_one_of_stochasticallyDominates
        (source_sandwich_one_lt_q hq1 hp D e₀ hφ).1
        (measurableSet_percolating G hconn) (isUpperSet_percolating G) hone

/-- The same source Theorem 1.4 with the geometric device package existentially
bundled with the two named strict-shift inputs.  No further hypothesis is
present. -/
theorem theorem_1_4_source_one_lt_q_of_shifted_devices
    (o : V) (hinfinite : Infinite V) (hconn : G.Connected)
    (hqt : FK.QuasiTransitive.IsQuasiTransitive G)
    (hpc1 : criticalProb G o < 1)
    (hpivotal : ∃ e : G.edgeSet, FK.EssentialEnhancement.OnDoubleRay e ∧
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (e : Sym2 V) ∈ c.edges)
    (hshift : ∃ D : SourceEnhancementDevices G,
      FK.Literature.AGStrictActivationShift (Percolating G)
          (criticalProb G o) D.Scycle ∧
        FK.Literature.AGStrictShift (Percolating G)
          (criticalProb G o) D.Sstar)
    {q : NNReal} (hq1 : 1 < q) :
    ∃ δ δ' : ℝ, 0 < δ ∧ 0 < δ' ∧
      (∀ (p : NNReal) (hp : p ≤ 1),
        max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) <
            criticalProb G o + δ' →
          ∃ μ : ProbabilityMeasure (Configuration G.edgeSet),
            (μ : Measure (Configuration G.edgeSet)) (Percolating G) = 0 ∧
            (∀ φ ∈ SourceFKMeasures (G := G) (lt_trans zero_lt_one hq1) hp,
              FKLimit.StochasticallyDominates μ φ) ∧
            (∀ φ ∈ SourceFKMeasures (G := G) (lt_trans zero_lt_one hq1) hp,
              (φ : Measure (Configuration G.edgeSet)) (Percolating G) = 0)) ∧
      (∀ (p : NNReal) (hp : p ≤ 1),
        criticalProb G o - δ <
            min (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) →
          ∃ μ : ProbabilityMeasure (Configuration G.edgeSet),
            (μ : Measure (Configuration G.edgeSet)) (Percolating G) = 1 ∧
            (∀ φ ∈ SourceFKMeasures (G := G) (lt_trans zero_lt_one hq1) hp,
              FKLimit.StochasticallyDominates φ μ) ∧
            (∀ φ ∈ SourceFKMeasures (G := G) (lt_trans zero_lt_one hq1) hp,
              (φ : Measure (Configuration G.edgeSet)) (Percolating G) = 1)) := by
  obtain ⟨D, hact, hdeact⟩ := hshift
  exact theorem_1_4_source_one_lt_q o hinfinite hconn hqt hpc1 hpivotal
    D hact hdeact hq1

end

end FK.SourceTheorem14Gt

#print axioms FK.SourceTheorem14Gt.upperLaw_dominates_sourceFKMeasures_one_lt_q
#print axioms FK.SourceTheorem14Gt.source_sandwich_one_lt_q
#print axioms FK.SourceTheorem14Gt.theorem_1_4_source_one_lt_q
#print axioms FK.SourceTheorem14Gt.theorem_1_4_source_one_lt_q_of_shifted_devices
