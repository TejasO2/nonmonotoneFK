import FK.CactusDeactivationShift

/-!
# A strict deactivation window for the left-spoke cactus device

The direct bonds and the two spokes of a triangle are different edge families on
`Ultra.TriangleCactus.graph`. This file deactivates the left spoke of every
triangle. The exact effective branching rate is `tri p - ε * p * (1 - p)`.
No bounded-radius pivot surgery or equality with a BBR product law is used.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Sym2 Topology Classical

namespace FK.CactusLeftSpoke

open CurvatureVariance.Infra.Percolation
open Ultra V
open Ultra.TriangleCactus

noncomputable section

/-- Decrement only the left spoke in each triangle, with truncation at zero. -/
noncomputable def leftPenaltyRates (p ε : unitInterval) : Fin 3 → unitInterval :=
  ![p, ⟨max 0 ((p : ℝ) - (ε : ℝ)), by
    exact ⟨le_max_left _ _, max_le (by norm_num)
      (by linarith [unitInterval.le_one p, unitInterval.nonneg ε])⟩⟩, p]

lemma leftPenaltyRates_one_coe (p ε : unitInterval) (hεp : (ε : ℝ) ≤ (p : ℝ)) :
    ((leftPenaltyRates p ε 1 : unitInterval) : ℝ) = (p : ℝ) - (ε : ℝ) := by
  simp [leftPenaltyRates, max_eq_right (sub_nonneg.mpr hεp)]

/-- The exact one-triangle effective rate after the left-spoke penalty. -/
lemma effectiveRate_leftPenalty (p ε : unitInterval) (hεp : (ε : ℝ) ≤ (p : ℝ)) :
    (effectiveRate (leftPenaltyRates p ε) : ℝ) =
      tri (p : ℝ) - (ε : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) := by
  simp only [coe_effectiveRate]
  rw [leftPenaltyRates_one_coe p ε hεp]
  norm_num [leftPenaltyRates]
  simp only [tri]
  ring

lemma one_sub_effectiveRate_leftPenalty (p ε : unitInterval)
    (hεp : (ε : ℝ) ≤ (p : ℝ)) :
    1 - (effectiveRate (leftPenaltyRates p ε) : ℝ) =
      (1 - (p : ℝ)) * (1 - (p : ℝ) ^ 2) +
        (ε : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) := by
  rw [effectiveRate_leftPenalty p ε hεp]
  simp only [tri]
  ring

/-- A strict subcritical interval for the left-spoke-penalized product law. -/
theorem strict_leftPenalty_window (ε : unitInterval)
    (hε0 : 0 < (ε : ℝ)) (hεpc : (ε : ℝ) < (pc0 : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : unitInterval, (pc0 : ℝ) ≤ (p : ℝ) →
      (p : ℝ) < (pc0 : ℝ) + δ →
        actualPr (leftPenaltyRates p ε) {ω | ActualPerc ω} = 0 := by
  let δ : ℝ := min ((1 / 4 - (pc0 : ℝ)) / 2) ((ε : ℝ) / 80)
  have hδ0 : 0 < δ := lt_min (by linarith [pc0_lt_quarter]) (by linarith)
  refine ⟨δ, hδ0, ?_⟩
  intro p hpc hp
  have hδleft : δ ≤ (1 / 4 - (pc0 : ℝ)) / 2 := min_le_left _ _
  have hδright : δ ≤ (ε : ℝ) / 80 := min_le_right _ _
  have htop : (pc0 : ℝ) + δ < 1 / 4 := by
    calc
      (pc0 : ℝ) + δ ≤ (pc0 : ℝ) + (1 / 4 - (pc0 : ℝ)) / 2 :=
        add_le_add (le_refl _) hδleft
      _ < 1 / 4 := by linarith [pc0_lt_quarter]
  have hpq : (p : ℝ) < 1 / 4 := hp.trans htop
  have hεp : (ε : ℝ) ≤ (p : ℝ) := hεpc.le.trans hpc
  have hdiff : (p : ℝ) - (pc0 : ℝ) < δ := by linarith
  have hdrop := failure_drop_le_three (x := (pc0 : ℝ)) (y := (p : ℝ))
    pc0_pos.le hpc (unitInterval.le_one p)
  rw [pc0_failure] at hdrop
  have hsmall : 3 * ((p : ℝ) - (pc0 : ℝ)) < 3 * ((ε : ℝ) / 80) := by
    linarith
  have hplow : (1 / 5 : ℝ) < (p : ℝ) := pc0_gt_fifth.trans_le hpc
  have hfactor : 0 < ((p : ℝ) - 1 / 5) * ((1 - (p : ℝ)) - 3 / 4) :=
    mul_pos (by linarith) (by linarith)
  have hprod : (3 / 20 : ℝ) < (p : ℝ) * (1 - (p : ℝ)) := by
    nlinarith
  have hpen : (ε : ℝ) * (3 / 20) <
      (ε : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) :=
    mul_lt_mul_of_pos_left hprod hε0
  have hfailure : 3 / 4 < (1 - (p : ℝ)) * (1 - (p : ℝ) ^ 2) +
      (ε : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) := by
    nlinarith
  apply (actualPr_quarter _).1
  have hid := one_sub_effectiveRate_leftPenalty p ε hεp
  linarith

/-- Multiplicative thinning of the left spokes is dominated by the additive penalty. -/
lemma deactProfile_le_leftPenaltyProfile (p ε : unitInterval) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hε : (ε : ℝ) = (pc0 : ℝ) * s / 2)
    (hpc : (pc0 : ℝ) ≤ (p : ℝ)) (hεp : (ε : ℝ) ≤ (p : ℝ)) :
    FK.AGShift.deactProfile (Set.range leftSpoke) (p : ℝ) s ≤
      profile (leftPenaltyRates p ε) := by
  intro e
  obtain ⟨⟨f, k⟩, rfl⟩ := bond_surjective e
  fin_cases k
  · change FK.AGShift.deactProfile (Set.range leftSpoke) (p : ℝ) s (baseEdge f) ≤
      profile (leftPenaltyRates p ε) (baseEdge f)
    rw [Subtype.mk_le_mk,
      FK.AGShift.coe_deactProfile (unitInterval.nonneg p) (unitInterval.le_one p) hs0 hs1,
      profile_baseEdge]
    have hnot : baseEdge f ∉ Set.range leftSpoke := by
      rintro ⟨g, hgf⟩
      exact baseEdge_ne_leftSpoke f g hgf.symm
    simp [FK.AGShift.deactWeight, hnot, leftPenaltyRates]
  · change FK.AGShift.deactProfile (Set.range leftSpoke) (p : ℝ) s (leftSpoke f) ≤
      profile (leftPenaltyRates p ε) (leftSpoke f)
    rw [Subtype.mk_le_mk,
      FK.AGShift.coe_deactProfile (unitInterval.nonneg p) (unitInterval.le_one p) hs0 hs1,
      profile_leftSpoke, leftPenaltyRates_one_coe p ε hεp]
    unfold FK.AGShift.deactWeight
    rw [ite_eq_left ⟨f, rfl⟩]
    have hprod : (pc0 : ℝ) * s ≤ (p : ℝ) * s :=
      mul_le_mul_of_nonneg_right hpc hs0
    nlinarith
  · change FK.AGShift.deactProfile (Set.range leftSpoke) (p : ℝ) s (rightSpoke f) ≤
      profile (leftPenaltyRates p ε) (rightSpoke f)
    rw [Subtype.mk_le_mk,
      FK.AGShift.coe_deactProfile (unitInterval.nonneg p) (unitInterval.le_one p) hs0 hs1,
      profile_rightSpoke]
    have hnot : rightSpoke f ∉ Set.range leftSpoke := by
      rintro ⟨g, hgf⟩
      exact leftSpoke_ne_rightSpoke g f hgf
    simp [FK.AGShift.deactWeight, hnot, leftPenaltyRates]

/-- The one-sided stochastic comparison underlying the strict window. -/
theorem leftSpoke_stochastic_upper_comparison (p ε : unitInterval) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hε : (ε : ℝ) = (pc0 : ℝ) * s / 2)
    (hpc : (pc0 : ℝ) ≤ (p : ℝ)) (hεp : (ε : ℝ) ≤ (p : ℝ)) :
    FKLimit.StochasticallyDominates
      (FKLimit.bernoulliProduct (profile (leftPenaltyRates p ε)))
      (FKLimit.bernoulliProduct
        (FK.AGShift.deactProfile (Set.range leftSpoke) (p : ℝ) s)) :=
  FK.EssentialWindow.stochasticallyDominates_bernoulliProduct_of_le
    (deactProfile_le_leftPenaltyProfile p ε s hs0 hs1 hε hpc hεp)

/-- Actual deactivation of the left-spoke family. -/
theorem leftSpoke_deactivationShift_of_subset_actualPerc (o : Vertex)
    (A : Set (graph.edgeSet → Bool)) (hsub : A ⊆ {ω | ActualPerc ω})
    (hmeas : MeasurableSet A) (hupper : IsUpperSet A) :
    FK.AGShift.DeactivationShift A (criticalProb graph o) (Set.range leftSpoke) := by
  rw [FK.CactusDeactivation.criticalProb_graph_eq_pc0 o]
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
    linarith [pc0_pos]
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
  obtain ⟨δ, hδ0, hwin⟩ := strict_leftPenalty_window ε hε0 hεpc
  let π : ℝ := min 1 ((pc0 : ℝ) + δ)
  refine ⟨π, ?_, ?_⟩
  · exact lt_min pc0_lt_one (by linarith [hδ0])
  · intro b hb0 hb1 hpcb hbπ
    have hbδ : b < (pc0 : ℝ) + δ := by
      exact lt_of_lt_of_le hbπ (by exact min_le_right _ _)
    let p : unitInterval := ⟨b, hb0, hb1⟩
    have hpc : (pc0 : ℝ) ≤ (p : ℝ) := hpcb.le
    have hεp : (ε : ℝ) ≤ (p : ℝ) := hεpc.le.trans hpc
    have hzeroReal := hwin p hpc hbδ
    have hglobal0 : actualLaw (leftPenaltyRates p ε) {ω | ActualPerc ω} = 0 :=
      FK.CactusDeactivation.actualLaw_eq_zero_of_actualPr_eq_zero hzeroReal
    have hA0 : (FKLimit.bernoulliProduct (profile (leftPenaltyRates p ε)) :
        Measure (graph.edgeSet → Bool)) A = 0 := by
      rw [← FK.CactusDeactivation.actualLaw_eq_bernoulliProduct]
      exact measure_mono_null hsub hglobal0
    have hdom := leftSpoke_stochastic_upper_comparison p ε s hs0.le hs1 rfl hpc hεp
    exact FK.EssentialWindow.measure_eq_zero_of_stochasticallyDominates hdom
      hmeas hupper hA0

/-- Fixed-root form of the new left-spoke deactivation shift. -/
theorem cactus_leftSpoke_root_deactivationShift (o : Vertex) :
    FK.AGShift.DeactivationShift (FK.AGShift.RootPercolating graph o)
      (criticalProb graph o) (Set.range leftSpoke) :=
  leftSpoke_deactivationShift_of_subset_actualPerc o _
    (FK.CactusDeactivation.rootPercolating_subset_actualPerc o)
    (FK.AGShift.measurableSet_rootPercolating graph o graph_connected)
    (FK.ArmMassLimit.isUpperSet_rootPercolating graph o)

/-- Global-event form of the new left-spoke deactivation shift. -/
theorem cactus_leftSpoke_percolating_deactivationShift (o : Vertex) :
    FK.AGShift.DeactivationShift (FK.EssentialWindow.Percolating graph)
      (criticalProb graph o) (Set.range leftSpoke) :=
  leftSpoke_deactivationShift_of_subset_actualPerc o _
    (by rw [FK.CactusDeactivation.percolating_eq_actualPerc])
    (FK.EssentialWindow.measurableSet_percolating graph graph_connected)
    (FK.EssentialWindow.isUpperSet_percolating graph)

/-- On one explicit interval above the homogeneous critical value, the
homogeneous product has positive percolation probability while the genuinely
inhomogeneous left-spoke-deactivated product has no infinite cluster. -/
theorem leftSpoke_strict_window_contrast (o : Vertex) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ π : ℝ, (pc0 : ℝ) < π ∧ ∀ p : unitInterval,
      (pc0 : ℝ) < (p : ℝ) → (p : ℝ) < π →
        0 < actualPr (homogeneousRates p) {ω | ActualPerc ω} ∧
        ((FKLimit.bernoulliProduct
          (FK.AGShift.deactProfile (Set.range leftSpoke) (p : ℝ) s)) :
            Measure (graph.edgeSet → Bool))
          (FK.EssentialWindow.Percolating graph) = 0 := by
  have hshift := cactus_leftSpoke_percolating_deactivationShift o
  rw [FK.CactusDeactivation.criticalProb_graph_eq_pc0 o] at hshift
  obtain ⟨π, hπ, hzero⟩ := hshift s hs0 hs1
  refine ⟨π, hπ, ?_⟩
  intro p hpc hpπ
  exact ⟨homogeneous_criticality.2.1 p hpc,
    hzero (p : ℝ) (unitInterval.nonneg p) (unitInterval.le_one p) hpc hpπ⟩

end

end FK.CactusLeftSpoke

#check @FK.CactusLeftSpoke.leftPenaltyRates
#check @FK.CactusLeftSpoke.effectiveRate_leftPenalty
#check @FK.CactusLeftSpoke.strict_leftPenalty_window
#check @FK.CactusLeftSpoke.deactProfile_le_leftPenaltyProfile
#check @FK.CactusLeftSpoke.leftSpoke_stochastic_upper_comparison
#check @FK.CactusLeftSpoke.leftSpoke_deactivationShift_of_subset_actualPerc
#check @FK.CactusLeftSpoke.cactus_leftSpoke_root_deactivationShift
#check @FK.CactusLeftSpoke.cactus_leftSpoke_percolating_deactivationShift
#check @FK.CactusLeftSpoke.leftSpoke_strict_window_contrast

#print axioms FK.CactusLeftSpoke.leftPenaltyRates
#print axioms FK.CactusLeftSpoke.leftPenaltyRates_one_coe
#print axioms FK.CactusLeftSpoke.effectiveRate_leftPenalty
#print axioms FK.CactusLeftSpoke.one_sub_effectiveRate_leftPenalty
#print axioms FK.CactusLeftSpoke.strict_leftPenalty_window
#print axioms FK.CactusLeftSpoke.deactProfile_le_leftPenaltyProfile
#print axioms FK.CactusLeftSpoke.leftSpoke_stochastic_upper_comparison
#print axioms FK.CactusLeftSpoke.leftSpoke_deactivationShift_of_subset_actualPerc
#print axioms FK.CactusLeftSpoke.cactus_leftSpoke_root_deactivationShift
#print axioms FK.CactusLeftSpoke.cactus_leftSpoke_percolating_deactivationShift
#print axioms FK.CactusLeftSpoke.leftSpoke_strict_window_contrast
