import FK.BBRCellCriticalWindow
import FK.ClassicalSubcritical

/-!
# BBR cell overlays are excluded from the subcritical source FK family

The synchronized BBR window is a reference-model strict shift, not an FK
phase shift. This file makes that distinction a theorem rather than a mere
absence of an identification. Below ordinary criticality of the prime rate,
every member of the actual full `SourceFKMeasures` family has zero global
percolation mass. By contrast, whenever the BBR enhanced active-cell law has
positive origin-cluster probability, the associated four-bond cell overlay
has positive global percolation mass, for every inhomogeneous base bond
profile. Consequently that overlay is not a source FK law at those
parameters, and no source FK law stochastically dominates it.

This is an actual source-family exclusion, not the older one-point argument
against equality with an inhomogeneous product. It does not rule out an
overlay based on different FK parameters or a proof of percolation by another
mechanism.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology
open CurvatureVariance.Infra.Percolation

namespace FK.BBRSourceObstruction

open FK.PlaneTopology.GridFrontier
open FK.SquareCycleEnhancement
open FK.BBREssentialBridge
open FK.BBRCellCriticalWindow
open FK.InfiniteVolume
open FK.SourceUniqueness
open FK.SourceWindow
open FK.Exploration.FKCoupling
open FK.Adaptive.NestedSumGeometry

noncomputable section

/-- The enhanced BBR cell bond law, packaged with its proved total mass one. -/
def enhancedBondProbabilityMeasure (r : gridGraph.edgeSet → unitInterval)
    (b s : unitInterval) : ProbabilityMeasure (Configuration gridGraph.edgeSet) :=
  ⟨bbrEnhancedBondLaw r b s, by
    unfold bbrEnhancedBondLaw
    let _ : IsProbabilityMeasure (bbrJointLaw r b s) :=
      isProbabilityMeasure_bbrJointLaw r b s
    infer_instance⟩

@[simp] lemma coe_enhancedBondProbabilityMeasure
    (r : gridGraph.edgeSet → unitInterval) (b s : unitInterval) :
    (enhancedBondProbabilityMeasure r b s : Measure (Configuration gridGraph.edgeSet)) =
      bbrEnhancedBondLaw r b s := rfl

/-- Positive enhanced BBR origin percolation gives positive *global*
percolation of the cell bond overlay, uniformly in the base bond profile. -/
theorem enhancedBond_percolating_pos (r : gridGraph.edgeSet → unitInterval)
    {b s : unitInterval}
    (hθ : 0 < BBR.theta (FK.BBRStationaryBridge.bridgeAtOrigin (d := 2)) b s) :
    0 < (enhancedBondProbabilityMeasure r b s : Measure _)
      (FK.EssentialWindow.Percolating gridGraph) := by
  have hroot : 0 < bbrEnhancedBondLaw r b s
      (FK.AGShift.RootPercolating gridGraph origin) := by
    rw [bbrEnhancedBondLaw_rootPercolating]
    exact bbrJointLaw_enhancedRootEvent_pos r hθ
  exact hroot.trans_le (measure_mono
    (FK.AGShift.rootPercolating_subset gridGraph origin))

/-- In the ordinary-upper subcritical regime, every member of the full actual
source FK family has zero global percolation mass. -/
theorem sourceFKMeasure_percolating_eq_zero
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1)
    (hprime : FK.Enhancement.fkPrime (p : ℝ) (q : ℝ) <
      criticalProb gridGraph origin)
    (e₀ : gridGraph.edgeSet)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    (μ : Measure (Configuration gridGraph.edgeSet))
      (FK.EssentialWindow.Percolating gridGraph) = 0 := by
  have hs : (upperRateNN q p : ℝ) < criticalProb gridGraph origin := by
    rw [FK.ClassicalSubcritical.upperRateNN_eq_primeNN_of_q_lt_one
      hq hp0 hp1 hq1, coe_primeNN q p hq hp1.le]
    exact hprime
  have hρ := FK.ClassicalSubcritical.ae_nonPercolating_globalBernoulli_of_lt_criticalProb
    FK.SquareLatticeStar.grid_connected hq hp0 hp1 hs
  have hdom := FK.ClassicalSubcritical.globalBernoulli_dominates_sourceFKMeasure_q_lt_one
    hq hp0 hp1 hq1 e₀ hμ
  have hnp := FKLimit.ae_nonPercolating_of_stochasticallyDominates gridGraph hdom hρ
  exact (FK.EssentialWindow.ae_nonPercolating_iff_measure_percolating_eq_zero
    gridGraph (μ : Measure _)).1 hnp

/-- **Source-family exclusion.** A percolating BBR cell overlay cannot be an
actual source FK measure at the displayed subcritical FK parameters. -/
theorem enhancedBondProbabilityMeasure_not_mem_sourceFKMeasures
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1)
    (hprime : FK.Enhancement.fkPrime (p : ℝ) (q : ℝ) <
      criticalProb gridGraph origin)
    (r : gridGraph.edgeSet → unitInterval) {b s : unitInterval}
    (hθ : 0 < BBR.theta (FK.BBRStationaryBridge.bridgeAtOrigin (d := 2)) b s) :
    enhancedBondProbabilityMeasure r b s ∉
      SourceFKMeasures (G := gridGraph) hq hp1.le := by
  intro hmem
  have hzero := sourceFKMeasure_percolating_eq_zero hq hp0 hp1 hq1 hprime
    (southBond origin) hmem
  have hpos := enhancedBond_percolating_pos r hθ
  rw [hzero] at hpos
  exact (lt_irrefl 0 hpos)

/-- The stronger comparison obstruction: no source FK law at these parameters
can dominate the percolating BBR cell overlay on increasing events. -/
theorem not_sourceFKMeasure_dominates_enhancedBond
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1)
    (hprime : FK.Enhancement.fkPrime (p : ℝ) (q : ℝ) <
      criticalProb gridGraph origin)
    (r : gridGraph.edgeSet → unitInterval) {b s : unitInterval}
    (hθ : 0 < BBR.theta (FK.BBRStationaryBridge.bridgeAtOrigin (d := 2)) b s)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le) :
    ¬ FKLimit.StochasticallyDominates μ (enhancedBondProbabilityMeasure r b s) := by
  intro hdom
  have hzero := sourceFKMeasure_percolating_eq_zero hq hp0 hp1 hq1 hprime
    (southBond origin) hμ
  have hle := FK.EssentialWindow.measure_le_of_stochasticallyDominates hdom
    (FK.EssentialWindow.measurableSet_percolating gridGraph
      FK.SquareLatticeStar.grid_connected)
    (FK.EssentialWindow.isUpperSet_percolating gridGraph)
  rw [hzero] at hle
  exact (not_le_of_gt (enhancedBond_percolating_pos r hθ)) hle

/-- A synchronized nonempty interval of the same source obstruction. The
base bond profile of the overlay is homogeneous at the exact prime rate, and
the source family is the full public family, including source weak limits and
all compatible all-region source DLR laws. -/
theorem exists_synchronized_source_obstruction (s : unitInterval)
    (hs : 0 < (s : ℝ)) :
    ∃ b : unitInterval, 0 < (b : ℝ) ∧ (b : ℝ) < BBR.pcSite 2 ∧
      ∃ π : ℝ, 0 ≤ π ∧ π < criticalProb gridGraph origin ∧
        ∀ {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
          (hq1 : q < 1),
          π < FK.Enhancement.fkPrime (p : ℝ) (q : ℝ) →
          FK.Enhancement.fkPrime (p : ℝ) (q : ℝ) < criticalProb gridGraph origin →
          let P := primeRate (show 0 ≤ (p : ℝ) by positivity)
            (show (p : ℝ) ≤ 1 by exact_mod_cast hp1.le)
            (show 0 < (q : ℝ) by exact_mod_cast hq)
          let B := diagonalSiteRate b (criticalProb gridGraph origin)
            grid_criticalProb_pos P
          (SourceFKMeasures (G := gridGraph) hq hp1.le).Nonempty ∧
          enhancedBondProbabilityMeasure (fun _ => P) B s ∉
            SourceFKMeasures (G := gridGraph) hq hp1.le ∧
          ∀ μ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
            μ ∈ SourceFKMeasures (G := gridGraph) hq hp1.le →
            ¬ FKLimit.StochasticallyDominates μ
              (enhancedBondProbabilityMeasure (fun _ => P) B s) := by
  obtain ⟨b, hb0, hbsite, π, hπ0, hπ, hseed⟩ :=
    exists_synchronized_bbr_seed_window s hs
  refine ⟨b, hb0, hbsite, π, hπ0, hπ, ?_⟩
  intro q p hq hp0 hp1 hq1 hpπ hprime
  let hpR0 : 0 ≤ (p : ℝ) := by positivity
  let hpR1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp1.le
  let hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  let P : unitInterval := primeRate hpR0 hpR1 hqR
  have hθ := hseed P hpπ hprime
  refine ⟨?_,
    enhancedBondProbabilityMeasure_not_mem_sourceFKMeasures
      hq hp0 hp1 hq1 hprime (fun _ => P) hθ.2, ?_⟩
  · obtain ⟨μ, hμ⟩ := sourceWeakLimits_nonempty
      (G := gridGraph) hq hp1.le
    exact ⟨μ, mem_sourceFKMeasures_of_weak hq hp1.le hμ⟩
  · intro μ hμ
    exact not_sourceFKMeasure_dominates_enhancedBond
      hq hp0 hp1 hq1 hprime (fun _ => P) hθ.2 hμ

end

end FK.BBRSourceObstruction

#print axioms FK.BBRSourceObstruction.enhancedBondProbabilityMeasure
#print axioms FK.BBRSourceObstruction.coe_enhancedBondProbabilityMeasure
#print axioms FK.BBRSourceObstruction.enhancedBond_percolating_pos
#print axioms FK.BBRSourceObstruction.sourceFKMeasure_percolating_eq_zero
#print axioms FK.BBRSourceObstruction.enhancedBondProbabilityMeasure_not_mem_sourceFKMeasures
#print axioms FK.BBRSourceObstruction.not_sourceFKMeasure_dominates_enhancedBond
#print axioms FK.BBRSourceObstruction.exists_synchronized_source_obstruction
