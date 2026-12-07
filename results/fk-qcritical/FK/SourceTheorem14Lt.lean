import FK.SourceUpperAssembly
import FK.AGSourceHypotheses

/-!
# Full-source Theorem 1.4 in the `q < 1` regime

This is the complementary source assembly to `FK.SourceTheorem14Gt`.  Both
enhanced comparisons hold for the entire source family, not only source weak
limits.  The two phase conclusions use the named AG activation and thinning
shifts, without constructing those literature inputs here.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical

namespace FK.SourceTheorem14Lt

open FK.InfiniteVolume
open FK.SourceUniqueness
open FK.SourceWindow
open FK.SourceUpperAssembly
open FK.EssentialWindow
open CurvatureVariance.Infra.Percolation

noncomputable section

universe u

variable {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
variable {q p : NNReal}

/-- The endpoint-inclusive Proposition 4.2 sandwich for every source FK law in
the `q < 1` regime. -/
theorem source_sandwich_q_lt_one [Nonempty V]
    (hq : 0 < q) (hp : p ≤ 1) (hq1 : q < 1)
    (D : SourceEnhancementDevices G) (e₀ : G.edgeSet)
    {μ : ProbabilityMeasure (Configuration G.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := G) hq hp) :
    FKLimit.StochasticallyDominates μ
        (lowerLaw D.Sstar D.Scycle D.Delta D.L hq hp) ∧
      FKLimit.StochasticallyDominates
        (upperLaw D.Sstar D.Scycle D.Delta D.L hq hp) μ := by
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
        norm_num [FK.Phases.upperWeights, FK.Phases.upperWeightsReal,
          FK.Enhancement.fkPrime, FK.Enhancement.pathEnhancement]
      rw [hμ1, hl, hu]
      exact ⟨fun _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩
    · have hp1' : p < 1 := lt_of_le_of_ne hp hp1
      exact ⟨lowerLaw_dominatedBy_sourceFKMeasures_q_lt_one hq hp0' hp1' hq1 D e₀ hμ,
        upperLaw_dominates_sourceFKMeasures_q_lt_one hq hp0' hp1' hq1 D e₀ hμ⟩

/-- Theorem 1.4 for the full source family in the `q < 1` regime, conditional
on the named AG activation shift on the star set and thinning shift on the
cycle set. -/
theorem theorem_1_4_source_q_lt_one
    (o : V) (hinfinite : Infinite V) (hconn : G.Connected)
    (hqt : FK.QuasiTransitive.IsQuasiTransitive G)
    (hpc1 : criticalProb G o < 1)
    (hpivotal : ∃ e : G.edgeSet, FK.EssentialEnhancement.OnDoubleRay e ∧
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (e : Sym2 V) ∈ c.edges)
    (D : SourceEnhancementDevices G)
    (hact : FK.Literature.AGStrictActivationShift (Percolating G)
      (criticalProb G o) D.Sstar)
    (hdeact : FK.Literature.AGStrictShift (Percolating G)
      (criticalProb G o) D.Scycle)
    {q : NNReal} (hq : 0 < q) (hq1 : q < 1) :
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
  let _ : Nonempty V := ⟨o⟩
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1R : (q : ℝ) < 1 := by exact_mod_cast hq1
  have H : FK.AGShift.PaperGraphHypotheses G o :=
    FK.AGShift.PaperGraphHypotheses.of_source G o hinfinite hconn hqt hpc1 hpivotal
  obtain ⟨e₀, hr₀, v₀, c₀, hc₀, he₀⟩ := hpivotal
  obtain ⟨δ, hδ, hlower⟩ := FK.AGShift.lowerWindow_of_activationShift_q_lt_one
    D.Sstar D.Scycle (D.Delta - 1) (D.L - 1) (q : ℝ) hqR hq1R
    (isUpperSet_percolating G) (measurableSet_percolating G hconn)
    hact H.pc_pos H.pc_lt_one
  obtain ⟨δ', hδ', hupper⟩ := FK.AGShift.upperWindow_of_deactivationShift_q_lt_one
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
      exact (source_sandwich_q_lt_one hq hp hq1 D e₀ hφ).2
    · intro φ hφ
      exact measure_eq_zero_of_stochasticallyDominates
        (source_sandwich_q_lt_one hq hp hq1 D e₀ hφ).2
        (measurableSet_percolating G hconn) (isUpperSet_percolating G) hzero
  · intro p hp hpwindow
    let ρ := lowerLaw D.Sstar D.Scycle D.Delta D.L hq hp
    have hpIcc : (p : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by exact_mod_cast hp⟩
    have hone : (ρ : Measure (Configuration G.edgeSet)) (Percolating G) = 1 :=
      hlower (p : ℝ) hpIcc hpwindow
    refine ⟨ρ, hone, ?_, ?_⟩
    · intro φ hφ
      exact (source_sandwich_q_lt_one hq hp hq1 D e₀ hφ).1
    · intro φ hφ
      exact measure_eq_one_of_stochasticallyDominates
        (source_sandwich_q_lt_one hq hp hq1 D e₀ hφ).1
        (measurableSet_percolating G hconn) (isUpperSet_percolating G) hone

/-- The same full-source phase theorem with the device and its two AG shifts
bundled existentially. -/
theorem theorem_1_4_source_q_lt_one_of_shifted_devices
    (o : V) (hinfinite : Infinite V) (hconn : G.Connected)
    (hqt : FK.QuasiTransitive.IsQuasiTransitive G)
    (hpc1 : criticalProb G o < 1)
    (hpivotal : ∃ e : G.edgeSet, FK.EssentialEnhancement.OnDoubleRay e ∧
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (e : Sym2 V) ∈ c.edges)
    (hshift : ∃ D : SourceEnhancementDevices G,
      FK.Literature.AGStrictActivationShift (Percolating G)
          (criticalProb G o) D.Sstar ∧
        FK.Literature.AGStrictShift (Percolating G)
          (criticalProb G o) D.Scycle)
    {q : NNReal} (hq : 0 < q) (hq1 : q < 1) :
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
  obtain ⟨D, hact, hdeact⟩ := hshift
  exact theorem_1_4_source_q_lt_one o hinfinite hconn hqt hpc1 hpivotal
    D hact hdeact hq hq1

end

end FK.SourceTheorem14Lt

#print axioms FK.SourceTheorem14Lt.source_sandwich_q_lt_one
#print axioms FK.SourceTheorem14Lt.theorem_1_4_source_q_lt_one
#print axioms FK.SourceTheorem14Lt.theorem_1_4_source_q_lt_one_of_shifted_devices
