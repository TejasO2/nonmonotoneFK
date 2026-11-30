import FK.ArmMassLimit
import FK.CactusGeometry
import FK.ReferenceBaseline

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Sym2 Topology Classical

namespace FK.CactusDeactivation

open CurvatureVariance.Infra.Percolation
open Ultra V
open Ultra.TriangleCactus

noncomputable section

/-- The cactus law is the ordinary independent bond law used by the AG
interface, without a change of open-edge convention. -/
lemma actualLaw_eq_bernoulliProduct (r : Fin 3 → unitInterval) :
    actualLaw r = (FKLimit.bernoulliProduct (profile r) : Measure (graph.edgeSet → Bool)) := by
  rfl

lemma actualPerc_eq_hasInfiniteCluster :
    {ω | ActualPerc ω} = {ω | FK.ClusterCover.HasInfiniteCluster graph ω} := by
  ext ω
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by rwa [FK.ClusterCover.clusterAvoid_empty_eq]⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by rwa [FK.ClusterCover.clusterAvoid_empty_eq] at hx⟩

lemma actualLaw_homogeneous (p : unitInterval) :
    actualLaw (homogeneousRates p) = percolation graph p := by
  rfl

lemma actualPr_homogeneous_eq_toReal (p : unitInterval) :
    actualPr (homogeneousRates p) {ω | ActualPerc ω} =
      (percolation graph p {ω | FK.ClusterCover.HasInfiniteCluster graph ω}).toReal := by
  change ((actualLaw (homogeneousRates p)) {ω | ActualPerc ω}).toReal = _
  rw [actualLaw_homogeneous, actualPerc_eq_hasInfiniteCluster]

/-- The exact critical value from the cactus branching calculation is also the
repository's root-based `criticalProb`. -/
theorem criticalProb_graph_eq_pc0 (o : Vertex) :
    criticalProb graph o = (pc0 : ℝ) := by
  have hc : criticalProb graph o ∈ Set.Icc (0 : ℝ) 1 := criticalProb_mem_Icc graph o
  apply le_antisymm
  · by_contra hnot
    have hpc : (pc0 : ℝ) < criticalProb graph o := lt_of_not_ge hnot
    let x : ℝ := ((pc0 : ℝ) + criticalProb graph o) / 2
    have hx0 : 0 ≤ x := by dsimp [x]; linarith [pc0_pos]
    have hx1 : x ≤ 1 := by dsimp [x]; linarith [hc.2]
    let p : unitInterval := ⟨x, hx0, hx1⟩
    have hpc_p : (pc0 : ℝ) < (p : ℝ) := by dsimp [p, x]; linarith
    have hp_c : (p : ℝ) < criticalProb graph o := by dsimp [p, x]; linarith
    have hzero := FK.ReferenceBaseline.percolation_hasInfiniteCluster_eq_zero_of_lt_criticalProb
      graph graph_connected o hp_c
    have hpos := homogeneous_criticality.2.1 p hpc_p
    rw [actualPr_homogeneous_eq_toReal, hzero] at hpos
    norm_num at hpos
  · by_contra hnot
    have hpc : criticalProb graph o < (pc0 : ℝ) := lt_of_not_ge hnot
    let x : ℝ := (criticalProb graph o + (pc0 : ℝ)) / 2
    have hx0 : 0 ≤ x := by dsimp [x]; linarith [pc0_pos, hc.1]
    have hx1 : x ≤ 1 := by dsimp [x]; linarith [hc.2, pc0_lt_one]
    let p : unitInterval := ⟨x, hx0, hx1⟩
    have hc_p : criticalProb graph o < (p : ℝ) := by dsimp [p, x]; linarith
    have hp_pc : (p : ℝ) < (pc0 : ℝ) := by dsimp [p, x]; linarith
    have hone := FK.ReferenceBaseline.percolation_hasInfiniteCluster_eq_one_of_criticalProb_lt
      graph o hc_p
    have hzero := homogeneous_criticality.1 p hp_pc
    rw [actualPr_homogeneous_eq_toReal, hone] at hzero
    norm_num at hzero

/-- A multiplicative thinning of the direct bonds is dominated by the uniform
additive penalty used in the exact cactus calculation. -/
lemma deactProfile_le_penaltyProfile (p ε : unitInterval) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hε : (ε : ℝ) = (pc0 : ℝ) * s / 2)
    (hpc : (pc0 : ℝ) ≤ (p : ℝ)) (hεp : (ε : ℝ) ≤ (p : ℝ)) :
    FK.AGShift.deactProfile (Set.range baseEdge) (p : ℝ) s ≤
      profile (penaltyRates p ε) := by
  intro e
  obtain ⟨⟨f, k⟩, rfl⟩ := bond_surjective e
  fin_cases k
  · change FK.AGShift.deactProfile (Set.range baseEdge) (p : ℝ) s (baseEdge f) ≤
      profile (penaltyRates p ε) (baseEdge f)
    rw [Subtype.mk_le_mk,
      FK.AGShift.coe_deactProfile (unitInterval.nonneg p) (unitInterval.le_one p) hs0 hs1,
      profile_baseEdge, penaltyRates_zero_coe p ε hεp]
    unfold FK.AGShift.deactWeight
    rw [ite_eq_left ⟨f, rfl⟩]
    have hprod : (pc0 : ℝ) * s ≤ (p : ℝ) * s :=
      mul_le_mul_of_nonneg_right hpc hs0
    nlinarith
  · change FK.AGShift.deactProfile (Set.range baseEdge) (p : ℝ) s (leftSpoke f) ≤
      profile (penaltyRates p ε) (leftSpoke f)
    rw [Subtype.mk_le_mk,
      FK.AGShift.coe_deactProfile (unitInterval.nonneg p) (unitInterval.le_one p) hs0 hs1,
      profile_leftSpoke]
    have hnot : leftSpoke f ∉ Set.range baseEdge := by
      rintro ⟨g, hgf⟩
      exact baseEdge_ne_leftSpoke g f hgf
    simp [FK.AGShift.deactWeight, hnot, penaltyRates]
  · change FK.AGShift.deactProfile (Set.range baseEdge) (p : ℝ) s (rightSpoke f) ≤
      profile (penaltyRates p ε) (rightSpoke f)
    rw [Subtype.mk_le_mk,
      FK.AGShift.coe_deactProfile (unitInterval.nonneg p) (unitInterval.le_one p) hs0 hs1,
      profile_rightSpoke]
    have hnot : rightSpoke f ∉ Set.range baseEdge := by
      rintro ⟨g, hgf⟩
      exact baseEdge_ne_rightSpoke g f hgf
    simp [FK.AGShift.deactWeight, hnot, penaltyRates]

lemma rootPercolating_subset_actualPerc (o : Vertex) :
    FK.AGShift.RootPercolating graph o ⊆ {ω | ActualPerc ω} := by
  intro ω hω
  exact ⟨o, hω⟩

lemma actualLaw_eq_zero_of_actualPr_eq_zero {r : Fin 3 → unitInterval}
    {A : Set (graph.edgeSet → Bool)} (h : actualPr r A = 0) : actualLaw r A = 0 := by
  change (actualLaw r A).toReal = 0 at h
  rcases (ENNReal.toReal_eq_zero_iff _).mp h with hzero | htop
  · exact hzero
  · exact (measure_ne_top _ _ htop).elim

/-- The exact cactus penalty window gives a deactivation shift for every
measurable upper event contained in the actual percolation event. -/
theorem cactus_deactivationShift_of_subset_actualPerc (o : Vertex)
    (A : Set (graph.edgeSet → Bool)) (hsub : A ⊆ {ω | ActualPerc ω})
    (hmeas : MeasurableSet A) (hupper : IsUpperSet A) :
    FK.AGShift.DeactivationShift A (criticalProb graph o) (Set.range baseEdge) := by
  rw [criticalProb_graph_eq_pc0 o]
  intro s hs0 hs1
  let εr : ℝ := (pc0 : ℝ) * s / 2
  have hεr0 : 0 < εr := by
    exact div_pos (mul_pos pc0_pos hs0) (by norm_num)
  have hprod_pc : (pc0 : ℝ) * s ≤ (pc0 : ℝ) := by
    calc
      (pc0 : ℝ) * s ≤ (pc0 : ℝ) * 1 := mul_le_mul_of_nonneg_left hs1 pc0_pos.le
      _ = (pc0 : ℝ) := mul_one _
  have hεrpc : εr < (pc0 : ℝ) := by
    dsimp [εr]
    linarith [hprod_pc, pc0_pos]
  have hεr1 : εr ≤ 1 := by
    have hprod : (pc0 : ℝ) * s ≤ 1 / 4 := by
      calc
        (pc0 : ℝ) * s ≤ (1 / 4 : ℝ) * 1 :=
          mul_le_mul pc0_lt_quarter.le hs1 hs0.le (by norm_num)
        _ = 1 / 4 := mul_one _
    dsimp [εr]
    linarith
  let ε : unitInterval := ⟨εr, hεr0.le, hεr1⟩
  have hε0 : 0 < (ε : ℝ) := hεr0
  have hεpc : (ε : ℝ) < (pc0 : ℝ) := hεrpc
  obtain ⟨δ, hδ0, hwin⟩ := strict_direct_penalty_window ε hε0 hεpc
  let π : ℝ := min 1 ((pc0 : ℝ) + δ)
  refine ⟨π, ?_, ?_⟩
  · exact lt_min pc0_lt_one (by linarith [hδ0])
  · intro b hb0 hb1 hpcb hbπ
    have hbδ : b < (pc0 : ℝ) + δ := by
      exact lt_of_lt_of_le hbπ (by exact min_le_right _ _)
    let p : unitInterval := ⟨b, hb0, hb1⟩
    have hpc : (pc0 : ℝ) ≤ (p : ℝ) := hpcb.le
    have hεp : (ε : ℝ) ≤ (p : ℝ) := by
      exact le_trans hεpc.le hpc
    have hzeroReal := hwin p hpc hbδ
    have hglobal0 : actualLaw (penaltyRates p ε) {ω | ActualPerc ω} = 0 :=
      actualLaw_eq_zero_of_actualPr_eq_zero hzeroReal
    have hA0 : (FKLimit.bernoulliProduct (profile (penaltyRates p ε)) :
        Measure (graph.edgeSet → Bool)) A = 0 := by
      rw [← actualLaw_eq_bernoulliProduct]
      exact measure_mono_null hsub hglobal0
    have hle := deactProfile_le_penaltyProfile p ε s hs0.le hs1 rfl hpc hεp
    have hdom := FK.EssentialWindow.stochasticallyDominates_bernoulliProduct_of_le hle
    exact FK.EssentialWindow.measure_eq_zero_of_stochasticallyDominates hdom
      hmeas hupper hA0

/-- **Actual fixed-root deactivation on the triangle cactus.**  The thinned set
is exactly the direct bonds, one essential three-edge cycle device per base
edge.  The proof uses the model's exact effective two-rate branching recursion;
it does not assert a bounded-radius pivot-rerouting construction. -/
theorem cactus_root_deactivationShift (o : Vertex) :
    FK.AGShift.DeactivationShift (FK.AGShift.RootPercolating graph o)
      (criticalProb graph o) (Set.range baseEdge) :=
  cactus_deactivationShift_of_subset_actualPerc o _ (rootPercolating_subset_actualPerc o)
    (FK.AGShift.measurableSet_rootPercolating graph o graph_connected)
    (FK.ArmMassLimit.isUpperSet_rootPercolating graph o)

lemma percolating_eq_actualPerc :
    FK.EssentialWindow.Percolating graph = {ω | ActualPerc ω} := by
  rw [FK.PercolationRoot.percolating_eq_hasInfiniteCluster,
    ← actualPerc_eq_hasInfiniteCluster]

/-- Global-event form for compatibility with the older AG/source interfaces. -/
theorem cactus_percolating_deactivationShift (o : Vertex) :
    FK.AGShift.DeactivationShift (FK.EssentialWindow.Percolating graph)
      (criticalProb graph o) (Set.range baseEdge) :=
  cactus_deactivationShift_of_subset_actualPerc o _ (by rw [percolating_eq_actualPerc])
    (FK.EssentialWindow.measurableSet_percolating graph graph_connected)
    (FK.EssentialWindow.isUpperSet_percolating graph)

end

end FK.CactusDeactivation

#check @FK.CactusDeactivation.actualLaw_eq_bernoulliProduct
#check @FK.CactusDeactivation.actualPerc_eq_hasInfiniteCluster
#check @FK.CactusDeactivation.actualLaw_homogeneous
#check @FK.CactusDeactivation.actualPr_homogeneous_eq_toReal
#check @FK.CactusDeactivation.criticalProb_graph_eq_pc0
#check @FK.CactusDeactivation.deactProfile_le_penaltyProfile
#check @FK.CactusDeactivation.rootPercolating_subset_actualPerc
#check @FK.CactusDeactivation.actualLaw_eq_zero_of_actualPr_eq_zero
#check @FK.CactusDeactivation.cactus_deactivationShift_of_subset_actualPerc
#check @FK.CactusDeactivation.cactus_root_deactivationShift
#check @FK.CactusDeactivation.percolating_eq_actualPerc
#check @FK.CactusDeactivation.cactus_percolating_deactivationShift

#print axioms FK.CactusDeactivation.actualLaw_eq_bernoulliProduct
#print axioms FK.CactusDeactivation.actualPerc_eq_hasInfiniteCluster
#print axioms FK.CactusDeactivation.actualLaw_homogeneous
#print axioms FK.CactusDeactivation.actualPr_homogeneous_eq_toReal
#print axioms FK.CactusDeactivation.criticalProb_graph_eq_pc0
#print axioms FK.CactusDeactivation.deactProfile_le_penaltyProfile
#print axioms FK.CactusDeactivation.rootPercolating_subset_actualPerc
#print axioms FK.CactusDeactivation.actualLaw_eq_zero_of_actualPr_eq_zero
#print axioms FK.CactusDeactivation.cactus_deactivationShift_of_subset_actualPerc
#print axioms FK.CactusDeactivation.cactus_root_deactivationShift
#print axioms FK.CactusDeactivation.percolating_eq_actualPerc
#print axioms FK.CactusDeactivation.cactus_percolating_deactivationShift
