import FK.AGTree.TwoRateCritical
import FK.AGShift
import FK.ReferenceBaselinePercolating

/-!
# A sharp class-edge deactivation interval on the two-class tree

This file proves a genuine deactivation theorem on `Ultra.G`, the connected,
locally finite, degree-five reduced-word tree.  The deactivated edges are the
class-`0` edges.  At base parameter `b` and deactivation probability `s`, the
result is exactly the independent two-rate law with rates
`(b * (1 - s), b)`.

The already proved two-class branching criterion gives nonpercolation when
`2 * (b * (1 - s)) + b + 4 * (b * (1 - s)) * b < 1`.  The homogeneous critical
parameter is `1/4`; for every `0 < s ≤ 1`, the explicit interval
`1/4 < b < 1/4 + s / 16` lies strictly on the subcritical side.  We convert
this into `FK.AGShift.DeactivationShift` for the actual global and root
percolation events.  These are independent-product conclusions, not FK/DLR or
source-law assertions.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Sym2 Topology Classical

namespace Ultra.TreeDeactivation

open CurvatureVariance.Infra.Percolation
open Ultra V

noncomputable section

/-- The class-`0` edge family on the reduced-word tree. -/
def classZeroEdges : Set G.edgeSet := {e | acls (letterOf e) = 0}

/-- The two rates obtained by deactivating class `0` at probability `s`.
The singleton profile on `Fin 2` makes the other class keep rate `b`. -/
noncomputable def rates (b s : ℝ) : Fin 2 → unitInterval :=
  FK.AGShift.deactProfile {0} b s

/-- The homogeneous two-class rate profile. -/
noncomputable def homogeneousRates (p : unitInterval) : Fin 2 → unitInterval :=
  fun _ => p

@[simp] lemma homogeneousRates_zero (p : unitInterval) :
    homogeneousRates p 0 = p := rfl

@[simp] lemma homogeneousRates_one (p : unitInterval) :
    homogeneousRates p 1 = p := rfl

/-- Open walk connectivity on the tree is the same relation as the `OReach`
relation used by the branching development. -/
theorem oReach_iff_openConnected (ω : G.edgeSet → Bool) (u v : V) :
    OReach ω u v ↔ OpenConnected G ω Set.univ u v := by
  constructor
  · intro h
    induction h with
    | refl => exact OpenConnected.refl ω _ _
    | @tail y z hxy hyz ih =>
        obtain ⟨hadj, hopen⟩ := hyz
        exact ih.trans (OpenConnected.of_adj hadj (Set.mem_univ _) hopen)
  · rintro ⟨p, hp⟩
    induction p with
    | nil => exact oReach_refl _ _
    | @cons x y z hadj p ih =>
        rw [isOpenIn_cons] at hp
        exact oReach_trans (oReach_single ⟨hadj, hp.1.2⟩) (ih hp.2)

/-- The branching cluster set is the actual open-walk cluster. -/
theorem clusterSet_eq_openCluster (ω : G.edgeSet → Bool) (u : V) :
    clusterSet ω u = {x | OpenConnected G ω Set.univ u x} := by
  ext x
  exact oReach_iff_openConnected ω u x

/-- The two formulations of existence of an infinite open cluster agree. -/
theorem percolating_eq_Perc :
    FK.EssentialWindow.Percolating G = {ω : G.edgeSet → Bool | Perc ω} := by
  ext ω
  simp only [FK.EssentialWindow.Percolating, Perc, InfiniteClusterAt,
    Set.mem_ofPred_eq, clusterSet_eq_openCluster]

/-- The homogeneous independent law is exactly the repository's ordinary bond
percolation law. -/
theorem law_homogeneous (p : unitInterval) :
    law (homogeneousRates p) = percolation G p := rfl

/-- Sharp homogeneous criticality, inherited directly from the exact two-rate
criterion with both class rates set to `p`. -/
theorem homogeneous_criticality (p : unitInterval) :
    ((p : ℝ) < 1 / 4 → pr (homogeneousRates p) {ω | Perc ω} = 0) ∧
      (1 / 4 < (p : ℝ) → 0 < pr (homogeneousRates p) {ω | Perc ω}) ∧
      ((p : ℝ) = 1 / 4 → pr (homogeneousRates p) {ω | Perc ω} = 0) := by
  have hnonneg : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  refine ⟨?_, ?_, ?_⟩
  · intro hp
    apply percolation_zero_of_lt
    simp only [homogeneousRates_zero, homogeneousRates_one]
    have hfac : 0 < 4 * (p : ℝ) + 4 := by positivity
    have hprod : ((p : ℝ) - 1 / 4) * (4 * (p : ℝ) + 4) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hfac
    nlinarith
  · intro hp
    apply percolation_pos_of_one_lt
    simp only [homogeneousRates_zero, homogeneousRates_one]
    have hfac : 0 < 4 * (p : ℝ) + 4 := by positivity
    have hprod : 0 < ((p : ℝ) - 1 / 4) * (4 * (p : ℝ) + 4) :=
      mul_pos (by linarith) hfac
    nlinarith
  · intro hp
    apply percolation_zero_of_critical
    · simp only [homogeneousRates_zero, homogeneousRates_one]
      rw [hp]
      norm_num
    · simp only [homogeneousRates_zero]
      rw [hp]
      norm_num

/-- The homogeneous critical parameter in the repository's root convention is
exactly `1/4`. -/
theorem criticalProb_eq_quarter (o : V) : criticalProb G o = 1 / 4 := by
  have hc : criticalProb G o ∈ Set.Icc (0 : ℝ) 1 := criticalProb_mem_Icc G o
  apply le_antisymm
  · by_contra hnot
    have hpc : (1 / 4 : ℝ) < criticalProb G o := lt_of_not_ge hnot
    let x : ℝ := ((1 / 4 : ℝ) + criticalProb G o) / 2
    have hx0 : 0 ≤ x := by dsimp [x]; linarith
    have hx1 : x ≤ 1 := by dsimp [x]; linarith [hc.2]
    let p : unitInterval := ⟨x, hx0, hx1⟩
    have hquarter_p : (1 / 4 : ℝ) < (p : ℝ) := by dsimp [p, x]; linarith
    have hp_c : (p : ℝ) < criticalProb G o := by dsimp [p, x]; linarith
    have hzero := FK.PercolationRoot.percolation_percolating_eq_zero
      G_connected hx0 hp_c
    have hpos := (homogeneous_criticality p).2.1 hquarter_p
    change percolation G p (FK.EssentialWindow.Percolating G) = 0 at hzero
    rw [← law_homogeneous, percolating_eq_Perc] at hzero
    rw [pr, measureReal_def, hzero, ENNReal.toReal_zero] at hpos
    exact (lt_irrefl 0 hpos)
  · by_contra hnot
    have hpc : criticalProb G o < (1 / 4 : ℝ) := lt_of_not_ge hnot
    let x : ℝ := (criticalProb G o + (1 / 4 : ℝ)) / 2
    have hx0 : 0 ≤ x := by dsimp [x]; linarith [hc.1]
    have hx1 : x ≤ 1 := by dsimp [x]; linarith [hc.2]
    let p : unitInterval := ⟨x, hx0, hx1⟩
    have hc_p : criticalProb G o < (p : ℝ) := by dsimp [p, x]; linarith
    have hp_quarter : (p : ℝ) < (1 / 4 : ℝ) := by dsimp [p, x]; linarith
    have hone := FK.ReferenceBaseline.percolation_percolating_eq_one G o hc_p
    have hzeroReal := (homogeneous_criticality p).1 hp_quarter
    have hzero := measure_eq_zero_of_pr_eq_zero hzeroReal
    rw [← law_homogeneous, percolating_eq_Perc] at hone
    rw [hzero] at hone
    exact zero_ne_one hone

@[simp] lemma rates_zero_coe {b s : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ((rates b s 0 : unitInterval) : ℝ) = b * (1 - s) := by
  rw [rates, FK.AGShift.coe_deactProfile hb0 hb1 hs0 hs1]
  simp [FK.AGShift.deactWeight]

@[simp] lemma rates_one_coe {b s : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ((rates b s 1 : unitInterval) : ℝ) = b := by
  rw [rates, FK.AGShift.coe_deactProfile hb0 hb1 hs0 hs1]
  simp [FK.AGShift.deactWeight]

/-- The class-indexed rates are exactly the edge-inhomogeneous AG deactivation
profile; this is a profile equality, not merely stochastic domination. -/
theorem edgeRate_rates (b s : ℝ) (e : G.edgeSet) :
    edgeRate (rates b s) e = FK.AGShift.deactProfile classZeroEdges b s e := by
  have hj : acls (letterOf e) = 0 ∨ acls (letterOf e) = 1 := by omega
  rcases hj with hj | hj
  · apply Subtype.ext
    simp [edgeRate, rates, classZeroEdges, FK.AGShift.deactProfile,
      FK.AGShift.clampProfile, FK.AGShift.deactWeight, hj]
  · apply Subtype.ext
    simp [edgeRate, rates, classZeroEdges, FK.AGShift.deactProfile,
      FK.AGShift.clampProfile, FK.AGShift.deactWeight, hj]

/-- The deactivated AG Bernoulli product is exactly the two-class tree law. -/
theorem law_rates (b s : ℝ) :
    law (rates b s) =
      (FKLimit.bernoulliProduct (FK.AGShift.deactProfile classZeroEdges b s) :
        Measure (G.edgeSet → Bool)) := by
  change Measure.infinitePi (fun e => bernoulliMeasure true false
      (rates b s (acls (letterOf e)))) =
    Measure.infinitePi (fun e => bernoulliMeasure true false
      (FK.AGShift.deactProfile classZeroEdges b s e))
  congr 1

/-- Explicit subcritical estimate for class-`0` deactivation. -/
theorem pr_deactivated_eq_zero_of_interval {b s : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hquarter : 1 / 4 < b) (hb : b < 1 / 4 + s / 16) :
    pr (rates b s) {ω : G.edgeSet → Bool | Perc ω} = 0 := by
  apply percolation_zero_of_lt
  rw [rates_zero_coe hb0 hb1 hs0 hs1, rates_one_coe hb0 hb1 hs0 hs1]
  have hb_upper : b < 5 / 16 := by linarith
  have heta0 : 0 < b - 1 / 4 := by linarith
  have heta : b - 1 / 4 < s / 16 := by linarith
  have hfac : 0 < 4 * b + 4 := by linarith
  have hspos : 0 < s := by linarith
  have hsdiv : 0 < s / 16 := by linarith
  have hgrowth : (b - 1 / 4) * (4 * b + 4) < (s / 16) * (21 / 4) := calc
    (b - 1 / 4) * (4 * b + 4) < (s / 16) * (4 * b + 4) :=
      mul_lt_mul_of_pos_right heta hfac
    _ < (s / 16) * (21 / 4) := by
      apply mul_lt_mul_of_pos_left _ hsdiv
      linarith
  have hbsq : (1 / 4 : ℝ) ^ 2 < b ^ 2 := by nlinarith
  have hpen : 3 * s / 4 < s * (2 * b + 4 * b ^ 2) := by
    have hfac' : 3 / 4 < 2 * b + 4 * b ^ 2 := by nlinarith
    have hmul := mul_lt_mul_of_pos_left hfac' hspos
    nlinarith
  nlinarith

/-- Zero mass for the actual global percolation event on the explicit strict
interval above the homogeneous critical parameter. -/
theorem deactivated_percolating_eq_zero_of_interval {b s : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hquarter : 1 / 4 < b) (hb : b < 1 / 4 + s / 16) :
    ((FKLimit.bernoulliProduct (FK.AGShift.deactProfile classZeroEdges b s)) :
      Measure (G.edgeSet → Bool)) (FK.EssentialWindow.Percolating G) = 0 := by
  rw [← law_rates, percolating_eq_Perc]
  exact measure_eq_zero_of_pr_eq_zero
    (pr_deactivated_eq_zero_of_interval hb0 hb1 hs0 hs1 hquarter hb)

/-- A genuine AG deactivation shift on the two-class tree.  The witness is the
explicit linear interval `1/4 + s/16`; no existential phase comparison is
hidden in the proof. -/
theorem tree_percolating_deactivationShift (o : V) :
    FK.AGShift.DeactivationShift (FK.EssentialWindow.Percolating G)
      (criticalProb G o) classZeroEdges := by
  rw [criticalProb_eq_quarter]
  intro s hs0 hs1
  refine ⟨1 / 4 + s / 16, by linarith, ?_⟩
  intro b hb0 hb1 hquarter hb
  exact deactivated_percolating_eq_zero_of_interval
    hb0 hb1 hs0.le hs1 hquarter hb

/-- Fixed-root form, obtained by restriction of the same actual zero-mass
global event, not by a separate criticality assumption. -/
theorem tree_root_deactivationShift (o : V) :
    FK.AGShift.DeactivationShift (FK.AGShift.RootPercolating G o)
      (criticalProb G o) classZeroEdges := by
  rw [criticalProb_eq_quarter]
  intro s hs0 hs1
  refine ⟨1 / 4 + s / 16, by linarith, ?_⟩
  intro b hb0 hb1 hquarter hb
  apply measure_mono_null (FK.AGShift.rootPercolating_subset G o)
  exact deactivated_percolating_eq_zero_of_interval
    hb0 hb1 hs0.le hs1 hquarter hb

/-- On every explicit interval, the unthinned homogeneous product percolates
with positive probability while the class-deactivated product has zero global
percolation mass for the same base parameter. -/
theorem strict_window_contrast (o : V) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ π : ℝ, criticalProb G o < π ∧ ∀ p : unitInterval,
      criticalProb G o < (p : ℝ) → (p : ℝ) < π →
        0 < pr (homogeneousRates p) {ω | Perc ω} ∧
        ((FKLimit.bernoulliProduct
          (FK.AGShift.deactProfile classZeroEdges (p : ℝ) s)) :
            Measure (G.edgeSet → Bool)) (FK.EssentialWindow.Percolating G) = 0 := by
  rw [criticalProb_eq_quarter]
  refine ⟨1 / 4 + s / 16, by linarith, ?_⟩
  intro p hquarter hp
  exact ⟨(homogeneous_criticality p).2.1 hquarter,
    deactivated_percolating_eq_zero_of_interval (unitInterval.nonneg p)
      (unitInterval.le_one p) hs0.le hs1 hquarter hp⟩

end

end Ultra.TreeDeactivation

#check Ultra.TreeDeactivation.classZeroEdges
#check Ultra.TreeDeactivation.rates
#check Ultra.TreeDeactivation.homogeneousRates
#check Ultra.TreeDeactivation.oReach_iff_openConnected
#check Ultra.TreeDeactivation.clusterSet_eq_openCluster
#check Ultra.TreeDeactivation.percolating_eq_Perc
#check Ultra.TreeDeactivation.law_homogeneous
#check Ultra.TreeDeactivation.homogeneous_criticality
#check Ultra.TreeDeactivation.criticalProb_eq_quarter
#check Ultra.TreeDeactivation.rates_zero_coe
#check Ultra.TreeDeactivation.rates_one_coe
#check Ultra.TreeDeactivation.edgeRate_rates
#check Ultra.TreeDeactivation.law_rates
#check Ultra.TreeDeactivation.pr_deactivated_eq_zero_of_interval
#check Ultra.TreeDeactivation.deactivated_percolating_eq_zero_of_interval
#check Ultra.TreeDeactivation.tree_percolating_deactivationShift
#check Ultra.TreeDeactivation.tree_root_deactivationShift
#check Ultra.TreeDeactivation.strict_window_contrast

#print axioms Ultra.TreeDeactivation.classZeroEdges
#print axioms Ultra.TreeDeactivation.rates
#print axioms Ultra.TreeDeactivation.homogeneousRates
#print axioms Ultra.TreeDeactivation.oReach_iff_openConnected
#print axioms Ultra.TreeDeactivation.clusterSet_eq_openCluster
#print axioms Ultra.TreeDeactivation.percolating_eq_Perc
#print axioms Ultra.TreeDeactivation.law_homogeneous
#print axioms Ultra.TreeDeactivation.homogeneous_criticality
#print axioms Ultra.TreeDeactivation.criticalProb_eq_quarter
#print axioms Ultra.TreeDeactivation.rates_zero_coe
#print axioms Ultra.TreeDeactivation.rates_one_coe
#print axioms Ultra.TreeDeactivation.edgeRate_rates
#print axioms Ultra.TreeDeactivation.law_rates
#print axioms Ultra.TreeDeactivation.pr_deactivated_eq_zero_of_interval
#print axioms Ultra.TreeDeactivation.deactivated_percolating_eq_zero_of_interval
#print axioms Ultra.TreeDeactivation.tree_percolating_deactivationShift
#print axioms Ultra.TreeDeactivation.tree_root_deactivationShift
#print axioms Ultra.TreeDeactivation.strict_window_contrast
