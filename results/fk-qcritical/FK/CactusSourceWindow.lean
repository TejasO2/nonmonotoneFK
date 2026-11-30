import FK.CactusSourceDevices
import FK.RootUniformSource

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2

/- The remainder is direction F: analytic and actual source weak-limit windows. -/

/-!
# Cactus upper-law and source windows

The analytic results are unconditional: the actual cactus deactivation shift
controls every upper Bernoulli law whose cycle set is the direct bonds.  Source
weak-limit conclusions are kept separate, since Proposition 4.2 additionally
requires a genuine separated-device package with that same cycle set.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Sym2 Topology Classical

namespace FK.CactusSource

open CurvatureVariance.Infra.Percolation
open Ultra V
open Ultra.TriangleCactus
open FK.SourceWindow FK.AGShift

noncomputable section

/-- Unconditional global zero-window for the actual cactus upper law.  No
`SourceEnhancementDevices` package occurs in this statement. -/
theorem upperLaw_percolating_eq_zero
    (Sstar : Set graph.edgeSet) (Delta L : ℕ) (o : Vertex)
    {q p : NNReal} (hq : 0 < q) (hp1 : p < 1) (hq1 : q < 1) :
    ∃ δ' : ℝ, 0 < δ' ∧
      (max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) < (pc0 : ℝ) + δ' →
        (upperLaw Sstar (Set.range baseEdge) Delta L hq hp1.le :
          Measure (graph.edgeSet → Bool))
            (FK.EssentialWindow.Percolating graph) = 0) := by
  rw [← FK.CactusDeactivation.criticalProb_graph_eq_pc0 o]
  have hpc0 : 0 < criticalProb graph o := by
    rw [FK.CactusDeactivation.criticalProb_graph_eq_pc0]
    exact pc0_pos
  have hpc1 : criticalProb graph o < 1 := by
    rw [FK.CactusDeactivation.criticalProb_graph_eq_pc0]
    exact pc0_lt_one
  obtain ⟨δ', hδ', hwin⟩ :=
    FK.AGShift.upperWindow_of_deactivationShift_q_lt_one
      Sstar (Set.range baseEdge) (Delta - 1) (L - 1) (q : ℝ)
      (by exact_mod_cast hq) (by exact_mod_cast hq1)
      (FK.EssentialWindow.isUpperSet_percolating graph)
      (FK.EssentialWindow.measurableSet_percolating graph graph_connected)
      (FK.CactusDeactivation.cactus_percolating_deactivationShift o)
      hpc0 hpc1
  refine ⟨δ', hδ', fun hpwindow => ?_⟩
  exact hwin (p : ℝ)
    ⟨by positivity, by exact_mod_cast hp1.le⟩ hpwindow

/-- The same analytic window is uniform over all roots. -/
theorem upperLaw_root_uniform_eq_zero
    (Sstar : Set graph.edgeSet) (Delta L : ℕ) (o : Vertex)
    {q p : NNReal} (hq : 0 < q) (hp1 : p < 1) (hq1 : q < 1) :
    ∃ δ' : ℝ, 0 < δ' ∧
      (max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) < (pc0 : ℝ) + δ' →
        ∀ r : Vertex,
          (upperLaw Sstar (Set.range baseEdge) Delta L hq hp1.le :
            Measure (graph.edgeSet → Bool))
              (RootPercolating graph r) = 0) := by
  obtain ⟨δ', hδ', hzero⟩ := upperLaw_percolating_eq_zero Sstar Delta L o hq hp1 hq1
  refine ⟨δ', hδ', fun hpwindow r => ?_⟩
  have hsub : RootPercolating graph r ⊆ FK.EssentialWindow.Percolating graph := by
    rw [FK.RootUniformSource.percolating_eq_iUnion_rootPercolating]
    exact Set.subset_iUnion (fun x : Vertex => RootPercolating graph x) r
  exact measure_mono_null hsub (hzero hpwindow)

/-- Actual global nonpercolation of every cactus source weak limit in the
 proved upper window.  The canonical separated-device package is part of the
 construction; there is no unmatched device or cycle-set hypothesis. -/
theorem cactus_sourceWeakLimits_global_eq_zero
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1) :
    ∃ δ' : ℝ, 0 < δ' ∧
      ∀ {μ : ProbabilityMeasure (FK.InfiniteVolume.Configuration graph.edgeSet)},
        μ ∈ FK.SourceUniqueness.SourceWeakLimits (G := graph) hq hp1.le →
          (max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) <
              (pc0 : ℝ) + δ') →
            (μ : Measure (graph.edgeSet → Bool))
              (FK.EssentialWindow.Percolating graph) = 0 := by
  obtain ⟨δ', hδ', hzero⟩ := upperLaw_percolating_eq_zero
    cactusSourceDevices.Sstar cactusSourceDevices.Delta cactusSourceDevices.L
    (Sum.inl V.root) hq hp1 hq1
  rw [← cactusSourceDevices_Scycle] at hzero
  refine ⟨δ', hδ', fun {μ} hμ hpwindow => ?_⟩
  have hdom : FKLimit.StochasticallyDominates
      (upperLaw cactusSourceDevices.Sstar cactusSourceDevices.Scycle
        cactusSourceDevices.Delta cactusSourceDevices.L hq hp1.le) μ :=
    upperLaw_dominates_q_lt_one hq hp0 hp1 hq1 cactusSourceDevices
      (baseEdge rootTreeEdge) hμ
  exact FK.EssentialWindow.measure_eq_zero_of_stochasticallyDominates hdom
    (FK.EssentialWindow.measurableSet_percolating graph graph_connected)
    (FK.EssentialWindow.isUpperSet_percolating graph) (hzero hpwindow)

/-- Root-uniform form of the actual cactus source weak-limit window. -/
theorem cactus_sourceWeakLimits_root_uniform_eq_zero
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1) :
    ∃ δ' : ℝ, 0 < δ' ∧
      ∀ {μ : ProbabilityMeasure (FK.InfiniteVolume.Configuration graph.edgeSet)},
        μ ∈ FK.SourceUniqueness.SourceWeakLimits (G := graph) hq hp1.le →
          (max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) <
              (pc0 : ℝ) + δ') →
            ∀ r : Vertex,
              (μ : Measure (graph.edgeSet → Bool)) (RootPercolating graph r) = 0 := by
  obtain ⟨δ', hδ', hglobal⟩ := cactus_sourceWeakLimits_global_eq_zero hq hp0 hp1 hq1
  refine ⟨δ', hδ', fun {μ} hμ hpwindow r => ?_⟩
  have hsub : RootPercolating graph r ⊆ FK.EssentialWindow.Percolating graph := by
    rw [FK.RootUniformSource.percolating_eq_iUnion_rootPercolating]
    exact Set.subset_iUnion (fun x : Vertex => RootPercolating graph x) r
  exact measure_mono_null hsub (hglobal hμ hpwindow)

end

end FK.CactusSource

#check @FK.CactusSource.upperLaw_percolating_eq_zero
#print axioms FK.CactusSource.upperLaw_percolating_eq_zero
#check @FK.CactusSource.upperLaw_root_uniform_eq_zero
#print axioms FK.CactusSource.upperLaw_root_uniform_eq_zero
#check @FK.CactusSource.cactus_sourceWeakLimits_global_eq_zero
#print axioms FK.CactusSource.cactus_sourceWeakLimits_global_eq_zero
#check @FK.CactusSource.cactus_sourceWeakLimits_root_uniform_eq_zero
#print axioms FK.CactusSource.cactus_sourceWeakLimits_root_uniform_eq_zero
