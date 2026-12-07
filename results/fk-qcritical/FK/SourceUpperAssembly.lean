import FK.SourceLowerWindow
import FK.SourceTheorem19
import FK.Literature.AGStrictShift

/-!
# Full-source upper comparison and nonpercolating DLR bridge

`SourceWindow` originally applies the upper Proposition 4.2 comparison only to
source weak limits, because its following uniqueness proof uses the nested
coupling estimate. The actual Theorem 5.1 route instead needs the same dominant
for every source-DLR law. This file proves that missing comparison directly,
using the already established arbitrary-source tail lemma, and transports a
zero-percolation upper law to a.s. nonpercolation of every source FK law.

Proposition 1.8(2) then identifies the entire source FK family with each
compatible all-region source-DLR class. No equation-(9), dominant-DLR,
comparability, countably-supported-dominant, or uniqueness premise is introduced.
The remaining Theorem 5.1 uniqueness step is deliberately not asserted.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology

namespace FK.SourceUpperAssembly

open FK.InfiniteVolume
open FK.SourceUniqueness
open FK.SourceRegions
open FK.SourceWindow
open FK.EssentialWindow
open CurvatureVariance.Infra.Percolation

noncomputable section

universe u

section Comparison

variable {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]

/-- Proposition 4.2's device-decremented upper law dominates **every** source
FK measure in the `q < 1` regime, including geometric all-region DLR laws. -/
theorem upperLaw_dominates_sourceFKMeasures_q_lt_one [Nonempty V]
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1)
    (D : SourceEnhancementDevices G) (e₀ : G.edgeSet)
    {μ : ProbabilityMeasure (Configuration G.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := G) hq hp1.le) :
    FKLimit.StochasticallyDominates
      (upperLaw D.Sstar D.Scycle D.Delta D.L hq hp1.le) μ := by
  obtain ⟨E, hsource, hne⟩ := exists_nonempty_sourceFKMeasure_tail hq hp1.le e₀ hμ
  have hcomp := FK.Prop42Source.proposition_4_2_lt
    (E.exhaustion (G := G)) (E.data (G := G)) (E.data_vertex_injective (G := G))
    hq hp0 hp1 hq1 hsource
    D.Sstar D.Dstar D.Delta D.separatedStar D.starDevice D.cardStar
    D.Scycle D.Dcycle D.L D.separatedCycle D.cycleDevice D.cardCycle hne
  rw [upperLaw_eq_ltUpperParameters hq hp0 hp1 hq1
    D.Sstar D.Scycle D.Delta D.L]
  exact hcomp.2

/-- The full-source upper comparison in the `1 < q` regime. -/
theorem upperLaw_dominates_sourceFKMeasures_one_lt_q [Nonempty V]
    {q p : NNReal} (hp0 : 0 < p) (hp1 : p < 1) (hq1 : 1 < q)
    (D : SourceEnhancementDevices G) (e₀ : G.edgeSet)
    {μ : ProbabilityMeasure (Configuration G.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := G) (lt_trans zero_lt_one hq1) hp1.le) :
    FKLimit.StochasticallyDominates
      (upperLaw D.Sstar D.Scycle D.Delta D.L (lt_trans zero_lt_one hq1) hp1.le) μ := by
  let hq : 0 < q := lt_trans zero_lt_one hq1
  obtain ⟨E, hsource, hne⟩ := exists_nonempty_sourceFKMeasure_tail hq hp1.le e₀ hμ
  have hcomp := FK.Prop42Source.proposition_4_2_gt
    (E.exhaustion (G := G)) (E.data (G := G)) (E.data_vertex_injective (G := G))
    hp0 hp1 hq1 hsource
    D.Sstar D.Dstar D.Delta D.separatedStar D.starDevice D.cardStar
    D.Scycle D.Dcycle D.L D.separatedCycle D.cycleDevice D.cardCycle hne
  rw [upperLaw_eq_gtUpperParameters hp0 hp1 hq1
    D.Sstar D.Scycle D.Delta D.L]
  exact hcomp.2

end Comparison

section Nonpercolation

variable {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]

/-- A zero-percolation device-decremented upper law makes every source FK law
almost surely nonpercolating (`q < 1`). -/
theorem ae_nonPercolating_sourceFKMeasure_of_upperLaw_zero_q_lt_one [Nonempty V]
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1)
    (D : SourceEnhancementDevices G) (e₀ : G.edgeSet)
    (hzero : (upperLaw D.Sstar D.Scycle D.Delta D.L hq hp1.le :
      Measure (Configuration G.edgeSet)) (Percolating G) = 0)
    {μ : ProbabilityMeasure (Configuration G.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := G) hq hp1.le) :
    ∀ᵐ ω ∂(μ : Measure (Configuration G.edgeSet)), ω ∈ FK.NonPercolating G := by
  let ρ := upperLaw D.Sstar D.Scycle D.Delta D.L hq hp1.le
  have hρ : ∀ᵐ ω ∂(ρ : Measure (Configuration G.edgeSet)),
      ω ∈ FK.NonPercolating G :=
    (ae_nonPercolating_iff_measure_percolating_eq_zero G
      (ρ : Measure (Configuration G.edgeSet))).2 hzero
  exact FKLimit.ae_nonPercolating_of_stochasticallyDominates G
    (upperLaw_dominates_sourceFKMeasures_q_lt_one hq hp0 hp1 hq1 D e₀ hμ) hρ

/-- The `1 < q` nonpercolation transport. -/
theorem ae_nonPercolating_sourceFKMeasure_of_upperLaw_zero_one_lt_q [Nonempty V]
    {q p : NNReal} (hp0 : 0 < p) (hp1 : p < 1) (hq1 : 1 < q)
    (D : SourceEnhancementDevices G) (e₀ : G.edgeSet)
    (hzero : (upperLaw D.Sstar D.Scycle D.Delta D.L
      (lt_trans zero_lt_one hq1) hp1.le : Measure (Configuration G.edgeSet))
      (Percolating G) = 0)
    {μ : ProbabilityMeasure (Configuration G.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := G) (lt_trans zero_lt_one hq1) hp1.le) :
    ∀ᵐ ω ∂(μ : Measure (Configuration G.edgeSet)), ω ∈ FK.NonPercolating G := by
  let hq : 0 < q := lt_trans zero_lt_one hq1
  let ρ := upperLaw D.Sstar D.Scycle D.Delta D.L hq hp1.le
  have hρ : ∀ᵐ ω ∂(ρ : Measure (Configuration G.edgeSet)),
      ω ∈ FK.NonPercolating G :=
    (ae_nonPercolating_iff_measure_percolating_eq_zero G
      (ρ : Measure (Configuration G.edgeSet))).2 hzero
  exact FKLimit.ae_nonPercolating_of_stochasticallyDominates G
    (upperLaw_dominates_sourceFKMeasures_one_lt_q hp0 hp1 hq1 D e₀ hμ) hρ

/-- Compactness and the full-source upper bound give a genuinely nonpercolating
source FK law in the `q < 1` window. -/
theorem exists_sourceFKMeasure_nonPercolating_of_upperLaw_zero_q_lt_one
    (o : V)
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1)
    (D : SourceEnhancementDevices G) (e₀ : G.edgeSet)
    (hzero : (upperLaw D.Sstar D.Scycle D.Delta D.L hq hp1.le :
      Measure (Configuration G.edgeSet)) (Percolating G) = 0) :
    ∃ μ : ProbabilityMeasure (Configuration G.edgeSet),
      μ ∈ SourceFKMeasures (G := G) hq hp1.le ∧
      ∀ᵐ ω ∂(μ : Measure (Configuration G.edgeSet)), ω ∈ FK.NonPercolating G := by
  let _ : Nonempty V := ⟨o⟩
  obtain ⟨μ, hμ⟩ := sourceWeakLimits_nonempty (G := G) hq hp1.le
  have hmem := mem_sourceFKMeasures_of_weak hq hp1.le hμ
  exact ⟨μ, hmem, ae_nonPercolating_sourceFKMeasure_of_upperLaw_zero_q_lt_one
    hq hp0 hp1 hq1 D e₀ hzero hmem⟩

/-- The `1 < q` existence companion. -/
theorem exists_sourceFKMeasure_nonPercolating_of_upperLaw_zero_one_lt_q
    (o : V)
    {q p : NNReal} (hp0 : 0 < p) (hp1 : p < 1) (hq1 : 1 < q)
    (D : SourceEnhancementDevices G) (e₀ : G.edgeSet)
    (hzero : (upperLaw D.Sstar D.Scycle D.Delta D.L
      (lt_trans zero_lt_one hq1) hp1.le : Measure (Configuration G.edgeSet))
      (Percolating G) = 0) :
    ∃ μ : ProbabilityMeasure (Configuration G.edgeSet),
      μ ∈ SourceFKMeasures (G := G) (lt_trans zero_lt_one hq1) hp1.le ∧
      ∀ᵐ ω ∂(μ : Measure (Configuration G.edgeSet)), ω ∈ FK.NonPercolating G := by
  let _ : Nonempty V := ⟨o⟩
  let hq : 0 < q := lt_trans zero_lt_one hq1
  obtain ⟨μ, hμ⟩ := sourceWeakLimits_nonempty (G := G) hq hp1.le
  have hmem := mem_sourceFKMeasures_of_weak hq hp1.le hμ
  exact ⟨μ, hmem, ae_nonPercolating_sourceFKMeasure_of_upperLaw_zero_one_lt_q
    hp0 hp1 hq1 D e₀ hzero hmem⟩

/-- Under zero upper percolation, the whole source FK family is exactly each
compatible source-DLR class (`q < 1`). This is the precise input needed after
Theorem 5.1, not a substitute for Theorem 5.1. -/
theorem sourceFKMeasures_eq_sourceDLRMeasures_of_upperLaw_zero_q_lt_one
    (hG : G.Connected) (o : V)
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1)
    (D : SourceEnhancementDevices G) (e₀ : G.edgeSet)
    (hzero : (upperLaw D.Sstar D.Scycle D.Delta D.L hq hp1.le :
      Measure (Configuration G.edgeSet)) (Percolating G) = 0)
    (Φ : SourceConvention G hq hp1.le) (hΦ : IsSourceGeometry Φ) :
    SourceFKMeasures (G := G) hq hp1.le = SourceDLRMeasures Φ := by
  let _ : Nonempty V := ⟨o⟩
  ext μ
  constructor
  · intro hμ
    exact mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_nonpercolating
      hG o hq hp1.le Φ hΦ hμ
      (ae_nonPercolating_sourceFKMeasure_of_upperLaw_zero_q_lt_one
        hq hp0 hp1 hq1 D e₀ hzero hμ)
  · exact mem_sourceFKMeasures_of_dlr hq hp1.le hΦ

/-- The `1 < q` full-source/source-DLR identification. -/
theorem sourceFKMeasures_eq_sourceDLRMeasures_of_upperLaw_zero_one_lt_q
    (hG : G.Connected) (o : V)
    {q p : NNReal} (hp0 : 0 < p) (hp1 : p < 1) (hq1 : 1 < q)
    (D : SourceEnhancementDevices G) (e₀ : G.edgeSet)
    (hzero : (upperLaw D.Sstar D.Scycle D.Delta D.L
      (lt_trans zero_lt_one hq1) hp1.le : Measure (Configuration G.edgeSet))
      (Percolating G) = 0)
    (Φ : SourceConvention G (lt_trans zero_lt_one hq1) hp1.le)
    (hΦ : IsSourceGeometry Φ) :
    SourceFKMeasures (G := G) (lt_trans zero_lt_one hq1) hp1.le =
      SourceDLRMeasures Φ := by
  let _ : Nonempty V := ⟨o⟩
  let hq : 0 < q := lt_trans zero_lt_one hq1
  ext μ
  constructor
  · intro hμ
    exact mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_nonpercolating
      hG o hq hp1.le Φ hΦ hμ
      (ae_nonPercolating_sourceFKMeasure_of_upperLaw_zero_one_lt_q
        hp0 hp1 hq1 D e₀ hzero hμ)
  · exact mem_sourceFKMeasures_of_dlr hq hp1.le hΦ

/-- At zero rate, Prop 1.8(2) also identifies the entire source family with
each compatible source-DLR class. -/
theorem sourceFKMeasures_eq_sourceDLRMeasures_zero
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (o : V) {q : NNReal} (hq : 0 < q)
    (Φ : SourceConvention G hq (p := 0) bot_le) (hΦ : IsSourceGeometry Φ) :
    SourceFKMeasures (G := G) hq (p := 0) bot_le = SourceDLRMeasures Φ := by
  let _ : Nonempty V := ⟨o⟩
  obtain ⟨μ₀, hset, hnp⟩ := sourceFKMeasures_zero hG hq
  ext μ
  constructor
  · intro hμ
    apply mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_nonpercolating
      hG o hq (p := 0) bot_le Φ hΦ hμ
    rw [hset] at hμ
    have hμ₀ : μ = μ₀ := Set.mem_singleton_iff.mp hμ
    rwa [hμ₀]
  · exact mem_sourceFKMeasures_of_dlr hq (p := 0) bot_le hΦ

end Nonpercolation

section LiteratureWindow

variable {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]

/-- **Exact AG upper-window reduction for Theorem 1.10, `q < 1`.** In the
entire radius supplied by the named strict deactivation shift, every source FK
law is nonpercolating and the full source family equals every compatible
source-DLR class. The only remaining step for strong uniqueness is therefore
Theorem 5.1 itself. No nested-equation or dominant-DLR hypothesis occurs. -/
theorem sourceDLR_bridge_of_AGStrictShift_q_lt_one
    (hG : G.Connected) (o : V)
    (hpc0 : 0 < criticalProb G o) (hpc1 : criticalProb G o < 1)
    {q : NNReal} (hq : 0 < q) (hq1 : q < 1)
    (D : SourceEnhancementDevices G) (e₀ : G.edgeSet)
    (hdeact : FK.Literature.AGStrictShift (Percolating G) (criticalProb G o)
      D.Scycle) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ (p : NNReal) (hp : p ≤ 1),
      max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) <
          criticalProb G o + δ' →
      (∀ μ : ProbabilityMeasure (Configuration G.edgeSet),
        μ ∈ SourceFKMeasures (G := G) hq hp →
          ∀ᵐ ω ∂(μ : Measure (Configuration G.edgeSet)),
            ω ∈ FK.NonPercolating G) ∧
      ∀ Φ : SourceConvention G hq hp, IsSourceGeometry Φ →
        SourceFKMeasures (G := G) hq hp = SourceDLRMeasures Φ := by
  let _ : Nonempty V := ⟨o⟩
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1R : (q : ℝ) < 1 := by exact_mod_cast hq1
  obtain ⟨δ', hδ', hwin⟩ :=
    FK.Literature.upperWindow_of_AGStrictShift_q_lt_one
      (Percolating G) (criticalProb G o) D.Sstar D.Scycle
      (D.Delta - 1) (D.L - 1) (q : ℝ) hqR hq1R hpc0 hpc1
      (isUpperSet_percolating G) (measurableSet_percolating G hG) hdeact
  let δ := min δ' ((1 - criticalProb G o) / 2)
  have hδ : 0 < δ := lt_min hδ' (by linarith)
  have hδleft : δ ≤ δ' := min_le_left _ _
  have hδright : δ ≤ (1 - criticalProb G o) / 2 := min_le_right _ _
  have hpcδ : criticalProb G o + δ < 1 := by linarith
  refine ⟨δ, hδ, ?_⟩
  intro p hp hpwindow
  have hpwindow' : max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) <
      criticalProb G o + δ' :=
    hpwindow.trans_le (by linarith [hδleft])
  by_cases hpzero : p = 0
  · subst p
    obtain ⟨μ₀, hset, hnp⟩ := sourceFKMeasures_zero hG hq
    constructor
    · intro μ hμ
      rw [hset] at hμ
      have hμ₀ : μ = μ₀ := Set.mem_singleton_iff.mp hμ
      rwa [hμ₀]
    · intro Φ hΦ
      exact sourceFKMeasures_eq_sourceDLRMeasures_zero hG o hq Φ hΦ
  · have hp0 : 0 < p := pos_iff_ne_zero.mpr hpzero
    have hp1ne : p ≠ 1 := by
      intro hpone
      have hponeR : (p : ℝ) = 1 := by exact_mod_cast hpone
      have hge : (1 : ℝ) ≤ max (p : ℝ)
          (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) := by
        rw [hponeR]
        exact le_max_left _ _
      linarith [hge.trans_lt hpwindow]
    have hp1 : p < 1 := lt_of_le_of_ne hp hp1ne
    have hpIcc : (p : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by exact_mod_cast hp⟩
    have hzero : (upperLaw D.Sstar D.Scycle D.Delta D.L hq hp1.le :
        Measure (Configuration G.edgeSet)) (Percolating G) = 0 :=
      hwin (p : ℝ) hpIcc hpwindow'
    constructor
    · intro μ hμ
      exact ae_nonPercolating_sourceFKMeasure_of_upperLaw_zero_q_lt_one
        hq hp0 hp1 hq1 D e₀ hzero hμ
    · intro Φ hΦ
      exact sourceFKMeasures_eq_sourceDLRMeasures_of_upperLaw_zero_q_lt_one
        hG o hq hp0 hp1 hq1 D e₀ hzero Φ hΦ

/-- The `1 < q` upper-window reduction, with deactivation on the star set. -/
theorem sourceDLR_bridge_of_AGStrictShift_one_lt_q
    (hG : G.Connected) (o : V)
    (hpc0 : 0 < criticalProb G o) (hpc1 : criticalProb G o < 1)
    {q : NNReal} (hq1 : 1 < q)
    (D : SourceEnhancementDevices G) (e₀ : G.edgeSet)
    (hdeact : FK.Literature.AGStrictShift (Percolating G) (criticalProb G o)
      D.Sstar) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ (p : NNReal) (hp : p ≤ 1),
      max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) <
          criticalProb G o + δ' →
      (∀ μ : ProbabilityMeasure (Configuration G.edgeSet),
        μ ∈ SourceFKMeasures (G := G) (lt_trans zero_lt_one hq1) hp →
          ∀ᵐ ω ∂(μ : Measure (Configuration G.edgeSet)),
            ω ∈ FK.NonPercolating G) ∧
      ∀ Φ : SourceConvention G (lt_trans zero_lt_one hq1) hp,
        IsSourceGeometry Φ →
          SourceFKMeasures (G := G) (lt_trans zero_lt_one hq1) hp =
            SourceDLRMeasures Φ := by
  let _ : Nonempty V := ⟨o⟩
  let hq : 0 < q := lt_trans zero_lt_one hq1
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1R : 1 < (q : ℝ) := by exact_mod_cast hq1
  obtain ⟨δ', hδ', hwin⟩ :=
    FK.AGShift.upperWindow_of_deactivationShift_one_lt_q
      D.Sstar D.Scycle (D.Delta - 1) (D.L - 1) (q : ℝ) hqR hq1R
      (isUpperSet_percolating G) (measurableSet_percolating G hG)
      (show FK.AGShift.DeactivationShift (Percolating G) (criticalProb G o)
        D.Sstar from hdeact) hpc0 hpc1
  let δ := min δ' ((1 - criticalProb G o) / 2)
  have hδ : 0 < δ := lt_min hδ' (by linarith)
  have hδleft : δ ≤ δ' := min_le_left _ _
  have hδright : δ ≤ (1 - criticalProb G o) / 2 := min_le_right _ _
  have hpcδ : criticalProb G o + δ < 1 := by linarith
  refine ⟨δ, hδ, ?_⟩
  intro p hp hpwindow
  have hpwindow' : max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) <
      criticalProb G o + δ' :=
    hpwindow.trans_le (by linarith [hδleft])
  by_cases hpzero : p = 0
  · subst p
    obtain ⟨μ₀, hset, hnp⟩ := sourceFKMeasures_zero hG hq
    constructor
    · intro μ hμ
      rw [hset] at hμ
      have hμ₀ : μ = μ₀ := Set.mem_singleton_iff.mp hμ
      rwa [hμ₀]
    · intro Φ hΦ
      exact sourceFKMeasures_eq_sourceDLRMeasures_zero hG o hq Φ hΦ
  · have hp0 : 0 < p := pos_iff_ne_zero.mpr hpzero
    have hp1ne : p ≠ 1 := by
      intro hpone
      have hponeR : (p : ℝ) = 1 := by exact_mod_cast hpone
      have hge : (1 : ℝ) ≤ max (p : ℝ)
          (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) := by
        rw [hponeR]
        exact le_max_left _ _
      linarith [hge.trans_lt hpwindow]
    have hp1 : p < 1 := lt_of_le_of_ne hp hp1ne
    have hpIcc : (p : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by exact_mod_cast hp⟩
    have hzero : (upperLaw D.Sstar D.Scycle D.Delta D.L hq hp1.le :
        Measure (Configuration G.edgeSet)) (Percolating G) = 0 :=
      hwin (p : ℝ) hpIcc hpwindow'
    constructor
    · intro μ hμ
      exact ae_nonPercolating_sourceFKMeasure_of_upperLaw_zero_one_lt_q
        hp0 hp1 hq1 D e₀ hzero hμ
    · intro Φ hΦ
      exact sourceFKMeasures_eq_sourceDLRMeasures_of_upperLaw_zero_one_lt_q
        hG o hp0 hp1 hq1 D e₀ hzero Φ hΦ

end LiteratureWindow
end
end FK.SourceUpperAssembly

#check @FK.SourceUpperAssembly.upperLaw_dominates_sourceFKMeasures_q_lt_one
#check @FK.SourceUpperAssembly.upperLaw_dominates_sourceFKMeasures_one_lt_q
#check @FK.SourceUpperAssembly.ae_nonPercolating_sourceFKMeasure_of_upperLaw_zero_q_lt_one
#check @FK.SourceUpperAssembly.ae_nonPercolating_sourceFKMeasure_of_upperLaw_zero_one_lt_q
#check @FK.SourceUpperAssembly.exists_sourceFKMeasure_nonPercolating_of_upperLaw_zero_q_lt_one
#check @FK.SourceUpperAssembly.exists_sourceFKMeasure_nonPercolating_of_upperLaw_zero_one_lt_q
#check @FK.SourceUpperAssembly.sourceFKMeasures_eq_sourceDLRMeasures_of_upperLaw_zero_q_lt_one
#check @FK.SourceUpperAssembly.sourceFKMeasures_eq_sourceDLRMeasures_of_upperLaw_zero_one_lt_q
#print axioms FK.SourceUpperAssembly.upperLaw_dominates_sourceFKMeasures_q_lt_one
#print axioms FK.SourceUpperAssembly.upperLaw_dominates_sourceFKMeasures_one_lt_q
#print axioms FK.SourceUpperAssembly.ae_nonPercolating_sourceFKMeasure_of_upperLaw_zero_q_lt_one
#print axioms FK.SourceUpperAssembly.ae_nonPercolating_sourceFKMeasure_of_upperLaw_zero_one_lt_q
#print axioms FK.SourceUpperAssembly.exists_sourceFKMeasure_nonPercolating_of_upperLaw_zero_q_lt_one
#print axioms FK.SourceUpperAssembly.exists_sourceFKMeasure_nonPercolating_of_upperLaw_zero_one_lt_q
#print axioms FK.SourceUpperAssembly.sourceFKMeasures_eq_sourceDLRMeasures_of_upperLaw_zero_q_lt_one
#print axioms FK.SourceUpperAssembly.sourceFKMeasures_eq_sourceDLRMeasures_of_upperLaw_zero_one_lt_q
#check @FK.SourceUpperAssembly.sourceFKMeasures_eq_sourceDLRMeasures_zero
#check @FK.SourceUpperAssembly.sourceDLR_bridge_of_AGStrictShift_q_lt_one
#print axioms FK.SourceUpperAssembly.sourceFKMeasures_eq_sourceDLRMeasures_zero
#print axioms FK.SourceUpperAssembly.sourceDLR_bridge_of_AGStrictShift_q_lt_one
#check @FK.SourceUpperAssembly.sourceDLR_bridge_of_AGStrictShift_one_lt_q
#print axioms FK.SourceUpperAssembly.sourceDLR_bridge_of_AGStrictShift_one_lt_q
