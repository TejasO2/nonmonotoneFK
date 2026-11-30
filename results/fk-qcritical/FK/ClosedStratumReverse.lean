import FK.NonexchangeableClosedFrontier
import FK.PositiveBlockPosterior

/-!
# Reverse reconstruction on the closed FK stratum

This module computes the full closed-dominant stratum of the concrete
nonexchangeable two-edge FK product--join coupling. In addition to the open
stopped history already evaluated in `NonexchangeableClosedFrontier`, there is
a positive-mass closed history. Conditioning on the whole closed stratum and
then disintegrating over these two histories gives the exact selection
correction

`(8 / 9) * (3 / 4) + (1 / 9) * 0 = 2 / 3`.

Thus `3 / 4` is a history-fibre conditional, not the original interior
marginal. All assertions here are finite; no infinite-volume reverse limit or
tail-triviality statement is claimed.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum

open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.ExchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric
open FKLimit.JointStoppedRegion
open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.MarkovFactorization

/-- The closed-dominant event in the actual product--join coupling. -/
def closedStratum : Set Joint := {z | ExteriorClosed z.2.2}

/-- The fourth source pair in the closed stratum; its join is wholly closed. -/
def pairCC : ambientG.Configuration × ambientG.Configuration :=
  (sourceClosed, sourceClosed)

/-- The wholly closed dominant and its fully masked stopped history. -/
def closedHistory : Joint := (sourceClosed, ambientG.allClosed, ambientG.allClosed)

/-- The wholly open ambient source configuration. -/
def sourceAllOpen : ambientG.Configuration :=
  joinConfig interiorG.allOpen exteriorG.allOpen

lemma dominant_sourceClosed_sourceClosed : dominant sourceClosed sourceClosed = sourceClosed := by
  funext e
  cases e <;> rfl

lemma history_fromPair_eq_fullHistory_of_closed
    {z : ambientG.Configuration × ambientG.Configuration}
    (hz : ExteriorClosed (dominant z.1 z.2)) :
    history region 1 (fromPair z) =
      (dominant z.1 z.2, ambientG.allClosed, ambientG.allClosed) := by
  have hf : region 1 (dominant z.1 z.2) = Finset.univ := by
    exact region_succ_eq_univ_of_closed hz 0
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change mask (region 1 (dominant z.1 z.2)) z.1 = ambientG.allClosed
      funext e
      simp [hf, LabelledMultigraph.allClosed]
    · change mask (region 1 (dominant z.1 z.2)) z.2 = ambientG.allClosed
      funext e
      simp [hf, LabelledMultigraph.allClosed]

lemma history_pairCC : history region 1 (fromPair pairCC) = closedHistory := by
  have hc : ExteriorClosed (dominant pairCC.1 pairCC.2) := by
    change ExteriorClosed (dominant sourceClosed sourceClosed)
    rw [dominant_sourceClosed_sourceClosed]
    exact sourceClosed_exteriorClosed
  simpa [closedHistory, pairCC, dominant_sourceClosed_sourceClosed] using
    (history_fromPair_eq_fullHistory_of_closed (z := pairCC) hc)

lemma pairOC_ne_pairCC : pairOC ≠ pairCC := by
  intro h
  exact sourceOpen_ne_sourceClosed (congrArg Prod.fst h)

lemma pairOO_ne_pairCC : pairOO ≠ pairCC := by
  intro h
  exact sourceOpen_ne_sourceClosed (congrArg Prod.fst h)

lemma pairCO_ne_pairCC : pairCO ≠ pairCC := by
  intro h
  exact sourceOpen_ne_sourceClosed (congrArg Prod.snd h)

lemma openHistory_ne_closedHistory : openHistory ≠ closedHistory := by
  intro h
  exact sourceOpen_ne_sourceClosed (congrArg (fun w : Joint ↦ w.1) h)

lemma pairLaw_pairCC : pairLaw pairCC = ((1 / 54 : NNReal) : ℝ≥0∞) := by
  rw [pairLaw, pairCC, independentProd_apply, firstSource_sourceClosed,
    secondSource_sourceClosed]
  exact_mod_cast (show (1 / 9 : NNReal) * (1 / 6 : NNReal) = 1 / 54 by norm_num)

/-- Mass of four explicitly distinct atoms of a finite PMF. -/
lemma pmf_toMeasure_quad {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    p.toMeasure {a, b, c, d} = p a + p b + p c + p d := by
  have hd : Disjoint ({a} : Set α) {b, c, d} := Set.disjoint_left.mpr (by
    intro x hxa hxbcd
    rw [Set.mem_singleton_iff] at hxa
    rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hxbcd
    rcases hxbcd with hxb | hxc | hxd
    · exact hab (hxa.symm.trans hxb)
    · exact hac (hxa.symm.trans hxc)
    · exact had (hxa.symm.trans hxd))
  rw [Set.insert_eq, measure_union hd ((measurableSet_singleton d).insert c |>.insert b),
    pmf_toMeasure_triple p hbc hbd hcd,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  simp only [add_assoc]

/-- The four independent pairs whose join has closed exterior. -/
lemma fromPair_preimage_closedStratum :
    fromPair ⁻¹' closedStratum = {pairOC, pairOO, pairCO, pairCC} := by
  ext z
  change ExteriorClosed (dominant z.1 z.2) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    have hc : ExteriorClosed z.1 ∧ ExteriorClosed z.2 :=
      sources_closed_of_join (z := (z.1, z.2, dominant z.1 z.2)) rfl hz
    rcases eq_sourceOpen_or_sourceClosed_of_closed hc.1 with ha | ha <;>
      rcases eq_sourceOpen_or_sourceClosed_of_closed hc.2 with hb | hb
    · exact Or.inr (Or.inl (Prod.ext ha hb))
    · exact Or.inl (Prod.ext ha hb)
    · exact Or.inr (Or.inr (Or.inl (Prod.ext ha hb)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext ha hb)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact exteriorClosed_fromPair sourceOpen_exteriorClosed sourceClosed_exteriorClosed
    · exact exteriorClosed_fromPair sourceOpen_exteriorClosed sourceOpen_exteriorClosed
    · exact exteriorClosed_fromPair sourceClosed_exteriorClosed sourceOpen_exteriorClosed
    · exact exteriorClosed_fromPair sourceClosed_exteriorClosed sourceClosed_exteriorClosed

/-- The open history is one of the two attained histories on the closed stratum. -/
lemma closedStratum_inter_openHistory :
    closedStratum ∩ historyFibre (history region 1) openHistory =
      historyFibre (history region 1) openHistory := by
  apply Set.inter_eq_right.mpr
  intro z hz
  have hd := congrArg (fun w : Joint ↦ w.1) hz
  change z.2.2 = sourceOpen at hd
  change ExteriorClosed z.2.2
  rw [hd]
  exact sourceOpen_exteriorClosed

/-- The wholly closed history is the other attained history on that stratum. -/
lemma closedStratum_inter_closedHistory :
    closedStratum ∩ historyFibre (history region 1) closedHistory =
      historyFibre (history region 1) closedHistory := by
  apply Set.inter_eq_right.mpr
  intro z hz
  have hd := congrArg (fun w : Joint ↦ w.1) hz
  change z.2.2 = sourceClosed at hd
  change ExteriorClosed z.2.2
  rw [hd]
  exact sourceClosed_exteriorClosed

lemma fromPair_preimage_closedHistory :
    fromPair ⁻¹' (historyFibre (history region 1) closedHistory) = {pairCC} := by
  ext z
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hz
    have hclosed : z ∈ fromPair ⁻¹' closedStratum := by
      have hmem : fromPair z ∈ historyFibre (history region 1) closedHistory := hz
      have hinter : fromPair z ∈ closedStratum ∩
          historyFibre (history region 1) closedHistory := by
        rw [closedStratum_inter_closedHistory]
        exact hmem
      exact hinter.1
    rw [fromPair_preimage_closedStratum] at hclosed
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hclosed
    rcases hclosed with rfl | rfl | rfl | rfl
    · exact False.elim (openHistory_ne_closedHistory (history_pairOC.symm.trans hz))
    · exact False.elim (openHistory_ne_closedHistory
        ((history_fromPair_eq_openHistory_of_dominant dominant_sourceOpen_sourceOpen).symm.trans hz))
    · exact False.elim (openHistory_ne_closedHistory
        ((history_fromPair_eq_openHistory_of_dominant dominant_sourceClosed_sourceOpen).symm.trans hz))
    · rfl
  · rintro rfl
    exact history_pairCC

end FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum

open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric
open FKLimit.JointStoppedRegion
open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.MarkovFactorization

/-- At stage one, every closed dominant has its two candidates fully masked. -/
lemma history_eq_fullHistory_of_closed {z : Joint} (hz : ExteriorClosed z.2.2) :
    history region 1 z = (z.2.2, ambientG.allClosed, ambientG.allClosed) := by
  have hf : region 1 z.2.2 = Finset.univ := region_succ_eq_univ_of_closed hz 0
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change mask (region 1 z.2.2) z.1 = ambientG.allClosed
      funext e
      simp [hf, LabelledMultigraph.allClosed]
    · change mask (region 1 z.2.2) z.2.1 = ambientG.allClosed
      funext e
      simp [hf, LabelledMultigraph.allClosed]

/-- Exhaustiveness of the two selected histories on the closed stratum. -/
lemma closedStratum_eq_openHistory_union_closedHistory :
    closedStratum = historyFibre (history region 1) openHistory ∪
      historyFibre (history region 1) closedHistory := by
  ext z
  constructor
  · intro hz
    change ExteriorClosed z.2.2 at hz
    have hh := history_eq_fullHistory_of_closed hz
    rcases eq_sourceOpen_or_sourceClosed_of_closed hz with ho | hc
    · left
      change history region 1 z = openHistory
      rw [hh, ho]
      rfl
    · right
      change history region 1 z = closedHistory
      rw [hh, hc]
      rfl
  · intro hz
    rcases hz with hz | hz
    · have hd := congrArg (fun w : Joint ↦ w.1) hz
      change z.2.2 = sourceOpen at hd
      change ExteriorClosed z.2.2
      rw [hd]
      exact sourceOpen_exteriorClosed
    · have hd := congrArg (fun w : Joint ↦ w.1) hz
      change z.2.2 = sourceClosed at hd
      change ExteriorClosed z.2.2
      rw [hd]
      exact sourceClosed_exteriorClosed

lemma pairLaw_closedHistory_mass :
    pairLaw.toMeasure (fromPair ⁻¹' historyFibre (history region 1) closedHistory) =
      ((1 / 54 : NNReal) : ℝ≥0∞) := by
  rw [fromPair_preimage_closedHistory,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton pairCC), pairLaw_pairCC]

lemma jointLaw_openHistory_mass :
    jointLaw.toMeasure (historyFibre (history region 1) openHistory) =
      ((4 / 27 : NNReal) : ℝ≥0∞) := by
  rw [jointLaw_toMeasure,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]
  exact pairLaw_openHistory_mass

lemma jointLaw_closedHistory_mass :
    jointLaw.toMeasure (historyFibre (history region 1) closedHistory) =
      ((1 / 54 : NNReal) : ℝ≥0∞) := by
  rw [jointLaw_toMeasure,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]
  exact pairLaw_closedHistory_mass

lemma pairLaw_closedStratum_mass :
    pairLaw.toMeasure (fromPair ⁻¹' closedStratum) =
      ((1 / 6 : NNReal) : ℝ≥0∞) := by
  rw [fromPair_preimage_closedStratum,
    pmf_toMeasure_quad pairLaw pairOC_ne_pairOO pairOC_ne_pairCO pairOC_ne_pairCC
      pairOO_ne_pairCO pairOO_ne_pairCC pairCO_ne_pairCC,
    pairLaw_pairOC, pairLaw_pairOO, pairLaw_pairCO, pairLaw_pairCC]
  exact_mod_cast (show (1 / 27 : NNReal) + 2 / 27 + 1 / 27 + 1 / 54 = 1 / 6 by
    norm_num)

lemma jointLaw_closedStratum_mass :
    jointLaw.toMeasure closedStratum = ((1 / 6 : NNReal) : ℝ≥0∞) := by
  rw [jointLaw_toMeasure,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]
  exact pairLaw_closedStratum_mass

/-- Closed-stratum pairs with first interior open are exactly the two pairs
already carrying the numerator of the open-history conditional. -/
lemma fromPair_preimage_closedStratum_first :
    fromPair ⁻¹' (closedStratum ∩ firstEvent interiorOpenEvent) =
      {pairOC, pairOO} := by
  ext z
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc, hopen⟩
    have hc' : z ∈ fromPair ⁻¹' closedStratum := hc
    rw [fromPair_preimage_closedStratum] at hc'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc'
    rcases hc' with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      change interiorRestriction sourceClosed = interiorG.allOpen at hopen
      have hd := congrFun hopen (default : interiorG.Edge)
      cases hd
    · exfalso
      change interiorRestriction sourceClosed = interiorG.allOpen at hopen
      have hd := congrFun hopen (default : interiorG.Edge)
      cases hd
  · rintro (rfl | rfl)
    · exact ⟨exteriorClosed_fromPair sourceOpen_exteriorClosed sourceClosed_exteriorClosed,
        rfl⟩
    · exact ⟨exteriorClosed_fromPair sourceOpen_exteriorClosed sourceOpen_exteriorClosed,
        rfl⟩

/-- The second-interior numerator is carried by the other two pairs. -/
lemma fromPair_preimage_closedStratum_second :
    fromPair ⁻¹' (closedStratum ∩ secondEvent interiorOpenEvent) =
      {pairOO, pairCO} := by
  ext z
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc, hopen⟩
    have hc' : z ∈ fromPair ⁻¹' closedStratum := hc
    rw [fromPair_preimage_closedStratum] at hc'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc'
    rcases hc' with rfl | rfl | rfl | rfl
    · exfalso
      change interiorRestriction sourceClosed = interiorG.allOpen at hopen
      have hd := congrFun hopen (default : interiorG.Edge)
      cases hd
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      change interiorRestriction sourceClosed = interiorG.allOpen at hopen
      have hd := congrFun hopen (default : interiorG.Edge)
      cases hd
  · rintro (rfl | rfl)
    · exact ⟨exteriorClosed_fromPair sourceOpen_exteriorClosed sourceOpen_exteriorClosed,
        rfl⟩
    · exact ⟨exteriorClosed_fromPair sourceClosed_exteriorClosed sourceOpen_exteriorClosed,
        rfl⟩

lemma fromPair_preimage_closedHistory_first :
    fromPair ⁻¹' (historyFibre (history region 1) closedHistory ∩
      firstEvent interiorOpenEvent) = ∅ := by
  ext z
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.notMem_empty, iff_false]
  rintro ⟨hh, hopen⟩
  have hz : z ∈ fromPair ⁻¹' historyFibre (history region 1) closedHistory := hh
  rw [fromPair_preimage_closedHistory] at hz
  have hzc : z = pairCC := by simpa using hz
  subst z
  change interiorRestriction sourceClosed = interiorG.allOpen at hopen
  have hd := congrFun hopen (default : interiorG.Edge)
  cases hd

lemma fromPair_preimage_closedHistory_second :
    fromPair ⁻¹' (historyFibre (history region 1) closedHistory ∩
      secondEvent interiorOpenEvent) = ∅ := by
  ext z
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.notMem_empty, iff_false]
  rintro ⟨hh, hopen⟩
  have hz : z ∈ fromPair ⁻¹' historyFibre (history region 1) closedHistory := hh
  rw [fromPair_preimage_closedHistory] at hz
  have hzc : z = pairCC := by simpa using hz
  subst z
  change interiorRestriction sourceClosed = interiorG.allOpen at hopen
  have hd := congrFun hopen (default : interiorG.Edge)
  cases hd

lemma jointLaw_closedStratum_first_mass :
    jointLaw.toMeasure (closedStratum ∩ firstEvent interiorOpenEvent) =
      ((1 / 9 : NNReal) : ℝ≥0∞) := by
  rw [jointLaw_toMeasure,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    fromPair_preimage_closedStratum_first,
    pmf_toMeasure_pair pairLaw pairOC_ne_pairOO, pairLaw_pairOC, pairLaw_pairOO]
  exact_mod_cast (show (1 / 27 : NNReal) + 2 / 27 = 1 / 9 by norm_num)

lemma jointLaw_closedStratum_second_mass :
    jointLaw.toMeasure (closedStratum ∩ secondEvent interiorOpenEvent) =
      ((1 / 9 : NNReal) : ℝ≥0∞) := by
  rw [jointLaw_toMeasure,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    fromPair_preimage_closedStratum_second,
    pmf_toMeasure_pair pairLaw pairOO_ne_pairCO, pairLaw_pairOO, pairLaw_pairCO]
  exact_mod_cast (show (2 / 27 : NNReal) + 1 / 27 = 1 / 9 by norm_num)

lemma jointLaw_closedHistory_first_mass :
    jointLaw.toMeasure (historyFibre (history region 1) closedHistory ∩
      firstEvent interiorOpenEvent) = 0 := by
  rw [jointLaw_toMeasure,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    fromPair_preimage_closedHistory_first, measure_empty]

lemma jointLaw_closedHistory_second_mass :
    jointLaw.toMeasure (historyFibre (history region 1) closedHistory ∩
      secondEvent interiorOpenEvent) = 0 := by
  rw [jointLaw_toMeasure,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    fromPair_preimage_closedHistory_second, measure_empty]

end FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum

open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric
open FKLimit.JointStoppedKernel.ExchangeableFinite
open FKLimit.JointStoppedRegion

/-- The first candidate's interior-open posterior on the entire closed stratum. -/
theorem closedStratumCond_first :
    jointLaw.toMeasure[firstEvent interiorOpenEvent | closedStratum] =
      ((2 / 3 : NNReal) : ℝ≥0∞) := by
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    jointLaw_closedStratum_mass, jointLaw_closedStratum_first_mass]
  have h : ((1 / 6 : NNReal))⁻¹ * (1 / 9 : NNReal) = 2 / 3 := by norm_num
  rw [← ENNReal.coe_inv (by norm_num : (1 / 6 : NNReal) ≠ 0), ← ENNReal.coe_mul]
  exact congrArg (fun r : NNReal ↦ (r : ℝ≥0∞)) h

/-- The second candidate has the same full-stratum posterior. -/
theorem closedStratumCond_second :
    jointLaw.toMeasure[secondEvent interiorOpenEvent | closedStratum] =
      ((2 / 3 : NNReal) : ℝ≥0∞) := by
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    jointLaw_closedStratum_mass, jointLaw_closedStratum_second_mass]
  have h : ((1 / 6 : NNReal))⁻¹ * (1 / 9 : NNReal) = 2 / 3 := by norm_num
  rw [← ENNReal.coe_inv (by norm_num : (1 / 6 : NNReal) ≠ 0), ← ENNReal.coe_mul]
  exact congrArg (fun r : NNReal ↦ (r : ℝ≥0∞)) h

/-- The missed history fibre has zero first-interior-open conditional. -/
theorem historyCond_closedFirst :
    historyCond jointLaw.toMeasure (history region 1) closedHistory
      (firstEvent interiorOpenEvent) = 0 := by
  rw [historyCond_apply jointLaw.toMeasure (measurable_history region measurable_region 1),
    jointLaw_closedHistory_first_mass, mul_zero]

/-- The same closed-history evaluation for the second candidate. -/
theorem historyCond_closedSecond :
    historyCond jointLaw.toMeasure (history region 1) closedHistory
      (secondEvent interiorOpenEvent) = 0 := by
  rw [historyCond_apply jointLaw.toMeasure (measurable_history region measurable_region 1),
    jointLaw_closedHistory_second_mass, mul_zero]

/-- Posterior probability of the open history within the closed stratum. -/
theorem closedStratumCond_openHistory :
    jointLaw.toMeasure[historyFibre (history region 1) openHistory | closedStratum] =
      ((8 / 9 : NNReal) : ℝ≥0∞) := by
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    closedStratum_inter_openHistory, jointLaw_closedStratum_mass,
    jointLaw_openHistory_mass]
  have h : ((1 / 6 : NNReal))⁻¹ * (4 / 27 : NNReal) = 8 / 9 := by norm_num
  rw [← ENNReal.coe_inv (by norm_num : (1 / 6 : NNReal) ≠ 0), ← ENNReal.coe_mul]
  exact congrArg (fun r : NNReal ↦ (r : ℝ≥0∞)) h

/-- Posterior probability of the closed history within the closed stratum. -/
theorem closedStratumCond_closedHistory :
    jointLaw.toMeasure[historyFibre (history region 1) closedHistory | closedStratum] =
      ((1 / 9 : NNReal) : ℝ≥0∞) := by
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    closedStratum_inter_closedHistory, jointLaw_closedStratum_mass,
    jointLaw_closedHistory_mass]
  have h : ((1 / 6 : NNReal))⁻¹ * (1 / 54 : NNReal) = 1 / 9 := by norm_num
  rw [← ENNReal.coe_inv (by norm_num : (1 / 6 : NNReal) ≠ 0), ← ENNReal.coe_mul]
  exact congrArg (fun r : NNReal ↦ (r : ℝ≥0∞)) h

/-- The two actual posterior history weights already normalize to one. -/
theorem selectedHistoryWeights_sum :
    jointLaw.toMeasure[historyFibre (history region 1) openHistory | closedStratum] +
      jointLaw.toMeasure[historyFibre (history region 1) closedHistory | closedStratum] = 1 := by
  rw [closedStratumCond_openHistory, closedStratumCond_closedHistory]
  exact_mod_cast (show (8 / 9 : NNReal) + 1 / 9 = 1 by norm_num)

/-- Exact selected-history disintegration of the first candidate's posterior.
The factors on the right are respectively the actual posterior history masses
and the normalized conditionals inside those histories. -/
theorem closedStratum_first_eq_selectedHistory_mixture :
    jointLaw.toMeasure[firstEvent interiorOpenEvent | closedStratum] =
      jointLaw.toMeasure[historyFibre (history region 1) openHistory | closedStratum] *
          historyCond jointLaw.toMeasure (history region 1) openHistory
            (firstEvent interiorOpenEvent) +
        jointLaw.toMeasure[historyFibre (history region 1) closedHistory | closedStratum] *
          historyCond jointLaw.toMeasure (history region 1) closedHistory
            (firstEvent interiorOpenEvent) := by
  rw [closedStratumCond_first, closedStratumCond_openHistory,
    closedStratumCond_closedHistory, historyCond_openFirst, historyCond_closedFirst]
  exact_mod_cast (show (2 / 3 : NNReal) = (8 / 9 : NNReal) * (3 / 4) + (1 / 9) * 0 by
    norm_num)

/-- Exact selected-history disintegration for the second candidate. -/
theorem closedStratum_second_eq_selectedHistory_mixture :
    jointLaw.toMeasure[secondEvent interiorOpenEvent | closedStratum] =
      jointLaw.toMeasure[historyFibre (history region 1) openHistory | closedStratum] *
          historyCond jointLaw.toMeasure (history region 1) openHistory
            (secondEvent interiorOpenEvent) +
        jointLaw.toMeasure[historyFibre (history region 1) closedHistory | closedStratum] *
          historyCond jointLaw.toMeasure (history region 1) closedHistory
            (secondEvent interiorOpenEvent) := by
  have hopen : historyCond jointLaw.toMeasure (history region 1) openHistory
      (secondEvent interiorOpenEvent) = ((3 / 4 : NNReal) : ℝ≥0∞) := by
    have hsym : ∀ z, history region 1 z = openHistory →
        jointLaw z = jointLaw (swapCandidates z) := by
      intro z hz
      apply jointLaw_swap_apply_of_closed
      have hd := congrArg (fun w : Joint ↦ w.1) hz
      change z.2.2 = sourceOpen at hd
      rw [hd]
      exact sourceOpen_exteriorClosed
    calc
      historyCond jointLaw.toMeasure (history region 1) openHistory
          (secondEvent interiorOpenEvent) =
        historyCond jointLaw.toMeasure (history region 1) openHistory
          (firstEvent interiorOpenEvent) :=
        (historyCond_first_eq_second_of_symmetric jointLaw region measurable_region 1
          openHistory (by rfl) hsym interiorOpenEvent).symm
      _ = ((3 / 4 : NNReal) : ℝ≥0∞) := historyCond_openFirst
  rw [closedStratumCond_second, closedStratumCond_openHistory,
    closedStratumCond_closedHistory, hopen, historyCond_closedSecond]
  exact_mod_cast (show (2 / 3 : NNReal) = (8 / 9 : NNReal) * (3 / 4) + (1 / 9) * 0 by
    norm_num)

/-- The numerical stopping/selection correction, isolated without any
infinite-volume or tail-triviality premise. -/
theorem selectedHistory_mixture_eq_two_thirds :
    ((8 / 9 : NNReal) : ℝ≥0∞) * ((3 / 4 : NNReal) : ℝ≥0∞) +
      ((1 / 9 : NNReal) : ℝ≥0∞) * 0 = ((2 / 3 : NNReal) : ℝ≥0∞) := by
  exact_mod_cast (show (8 / 9 : NNReal) * (3 / 4) + (1 / 9) * 0 = 2 / 3 by norm_num)

/-- In particular, the single open-fibre conditional is not the full-stratum
posterior. -/
theorem openHistory_conditional_ne_closedStratum_first :
    historyCond jointLaw.toMeasure (history region 1) openHistory
        (firstEvent interiorOpenEvent) ≠
      jointLaw.toMeasure[firstEvent interiorOpenEvent | closedStratum] := by
  rw [historyCond_openFirst, closedStratumCond_first]
  intro h
  have h' := ENNReal.coe_injective h
  norm_num at h'

/-- Positive mass is not confined to the open selected history. -/
theorem positive_closedHistory_mass :
    jointLaw.toMeasure (historyFibre (history region 1) closedHistory) ≠ 0 := by
  rw [jointLaw_closedHistory_mass]
  exact_mod_cast (show (1 / 54 : NNReal) ≠ 0 by norm_num)

end FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum

open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric
open FKLimit.JointStoppedRegion
open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.MarkovFactorization
open FK.Finite.BlockResampling.DLR.Posterior

/-- Closed-exterior event on one ambient source configuration. -/
def sourceClosedExterior : Set ambientG.Configuration := {ω | ExteriorClosed ω}

/-- Probability-measure packaging of the first actual FK source. -/
noncomputable def firstProbability : ProbabilityMeasure ambientG.Configuration :=
  ⟨firstSource.toMeasure, inferInstance⟩

/-- Probability-measure packaging of the second actual FK source. -/
noncomputable def secondProbability : ProbabilityMeasure ambientG.Configuration :=
  ⟨secondSource.toMeasure, inferInstance⟩

lemma firstSource_sourceAllOpen :
    firstSource sourceAllOpen = ((4 / 9 : NNReal) : ℝ≥0∞) := by
  exact firstSource_allOpen_mass

lemma secondSource_sourceAllOpen :
    secondSource sourceAllOpen = ((1 / 3 : NNReal) : ℝ≥0∞) := by
  exact secondSource_allOpen_mass

lemma sourceOpen_ne_sourceAllOpen : sourceOpen ≠ sourceAllOpen := by
  intro h
  have hd := congrFun h (Sum.inr (default : exteriorG.Edge))
  cases hd

lemma interiorOpenEvent_eq_source_pair :
    interiorOpenEvent = {sourceOpen, sourceAllOpen} := by
  ext ω
  change interiorRestriction ω = interiorG.allOpen ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hi
    rcases interiorConfig_eq_allOpen_or_allClosed (exteriorRestriction ω) with he | he
    · right
      rw [← join_restrictions ω, hi, he]
      rfl
    · left
      rw [← join_restrictions ω, hi, he]
      rfl
  · rintro (rfl | rfl) <;> rfl

lemma sourceClosedExterior_eq_source_pair :
    sourceClosedExterior = {sourceOpen, sourceClosed} := by
  ext ω
  change ExteriorClosed ω ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · exact eq_sourceOpen_or_sourceClosed_of_closed
  · rintro (rfl | rfl)
    · exact sourceOpen_exteriorClosed
    · exact sourceClosed_exteriorClosed

lemma sourceClosedExterior_inter_interiorOpen :
    sourceClosedExterior ∩ interiorOpenEvent = {sourceOpen} := by
  rw [sourceClosedExterior_eq_source_pair, interiorOpenEvent_eq_source_pair]
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc, hi⟩
    rcases hc with rfl | rfl
    · rfl
    · exfalso
      rcases hi with h | h
      · have hd := congrFun h (Sum.inl (default : interiorG.Edge))
        cases hd
      · have hd := congrFun h (Sum.inl (default : interiorG.Edge))
        cases hd
  · rintro rfl
    exact ⟨Or.inl rfl, Or.inl rfl⟩

/-- Original first-source mass of the interior-open cylinder. -/
theorem firstSource_interiorOpen_mass :
    firstSource.toMeasure interiorOpenEvent = ((2 / 3 : NNReal) : ℝ≥0∞) := by
  rw [interiorOpenEvent_eq_source_pair,
    pmf_toMeasure_pair firstSource sourceOpen_ne_sourceAllOpen,
    firstSource_sourceOpen, firstSource_sourceAllOpen]
  exact_mod_cast (show (2 / 9 : NNReal) + 4 / 9 = 2 / 3 by norm_num)

/-- Original second-source mass of the same interior cylinder. -/
theorem secondSource_interiorOpen_mass :
    secondSource.toMeasure interiorOpenEvent = ((2 / 3 : NNReal) : ℝ≥0∞) := by
  rw [interiorOpenEvent_eq_source_pair,
    pmf_toMeasure_pair secondSource sourceOpen_ne_sourceAllOpen,
    secondSource_sourceOpen, secondSource_sourceAllOpen]
  exact_mod_cast (show (1 / 3 : NNReal) + 1 / 3 = 2 / 3 by norm_num)

lemma firstSourceClosedExterior_mass :
    firstSource.toMeasure sourceClosedExterior = ((1 / 3 : NNReal) : ℝ≥0∞) := by
  rw [sourceClosedExterior_eq_source_pair,
    pmf_toMeasure_pair firstSource sourceOpen_ne_sourceClosed,
    firstSource_sourceOpen, firstSource_sourceClosed]
  exact_mod_cast (show (2 / 9 : NNReal) + 1 / 9 = 1 / 3 by norm_num)

lemma secondSourceClosedExterior_mass :
    secondSource.toMeasure sourceClosedExterior = ((1 / 2 : NNReal) : ℝ≥0∞) := by
  rw [sourceClosedExterior_eq_source_pair,
    pmf_toMeasure_pair secondSource sourceOpen_ne_sourceClosed,
    secondSource_sourceOpen, secondSource_sourceClosed]
  exact_mod_cast (show (1 / 3 : NNReal) + 1 / 6 = 1 / 2 by norm_num)

lemma firstSourceClosedExterior_pos :
    (firstProbability : Measure ambientG.Configuration) sourceClosedExterior ≠ 0 := by
  change firstSource.toMeasure sourceClosedExterior ≠ 0
  rw [firstSourceClosedExterior_mass]
  exact_mod_cast (show (1 / 3 : NNReal) ≠ 0 by norm_num)

lemma secondSourceClosedExterior_pos :
    (secondProbability : Measure ambientG.Configuration) sourceClosedExterior ≠ 0 := by
  change secondSource.toMeasure sourceClosedExterior ≠ 0
  rw [secondSourceClosedExterior_mass]
  exact_mod_cast (show (1 / 2 : NNReal) ≠ 0 by norm_num)

lemma firstSourceClosedExterior_inter_interiorOpen_mass :
    firstSource.toMeasure (sourceClosedExterior ∩ interiorOpenEvent) =
      ((2 / 9 : NNReal) : ℝ≥0∞) := by
  rw [sourceClosedExterior_inter_interiorOpen,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton sourceOpen),
    firstSource_sourceOpen]

lemma secondSourceClosedExterior_inter_interiorOpen_mass :
    secondSource.toMeasure (sourceClosedExterior ∩ interiorOpenEvent) =
      ((1 / 3 : NNReal) : ℝ≥0∞) := by
  rw [sourceClosedExterior_inter_interiorOpen,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton sourceOpen),
    secondSource_sourceOpen]

/-- Positive closed-exterior conditioning of the actual first FK source also
has interior-open mass `2 / 3`. -/
theorem firstSource_positiveClosed_posterior :
    (positiveEventLaw firstProbability firstSourceClosedExterior_pos :
      Measure ambientG.Configuration) interiorOpenEvent =
        ((2 / 3 : NNReal) : ℝ≥0∞) := by
  change firstSource.toMeasure[interiorOpenEvent | sourceClosedExterior] = _
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    firstSourceClosedExterior_mass, firstSourceClosedExterior_inter_interiorOpen_mass]
  have h : ((1 / 3 : NNReal))⁻¹ * (2 / 9 : NNReal) = 2 / 3 := by norm_num
  rw [← ENNReal.coe_inv (by norm_num : (1 / 3 : NNReal) ≠ 0), ← ENNReal.coe_mul]
  exact congrArg (fun r : NNReal ↦ (r : ℝ≥0∞)) h

/-- The second source has a different closed-exterior normalizer but the same
actual interior posterior. -/
theorem secondSource_positiveClosed_posterior :
    (positiveEventLaw secondProbability secondSourceClosedExterior_pos :
      Measure ambientG.Configuration) interiorOpenEvent =
        ((2 / 3 : NNReal) : ℝ≥0∞) := by
  change secondSource.toMeasure[interiorOpenEvent | sourceClosedExterior] = _
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    secondSourceClosedExterior_mass, secondSourceClosedExterior_inter_interiorOpen_mass]
  have h : ((1 / 2 : NNReal))⁻¹ * (1 / 3 : NNReal) = 2 / 3 := by norm_num
  rw [← ENNReal.coe_inv (by norm_num : (1 / 2 : NNReal) ≠ 0), ← ENNReal.coe_mul]
  exact congrArg (fun r : NNReal ↦ (r : ℝ≥0∞)) h

/-- The selected-history correction recovers the actual first-source original
interior mass, not merely an abstract numerical constant. -/
theorem selectedHistory_mixture_recovers_firstSource :
    jointLaw.toMeasure[historyFibre (history region 1) openHistory | closedStratum] *
          historyCond jointLaw.toMeasure (history region 1) openHistory
            (firstEvent interiorOpenEvent) +
        jointLaw.toMeasure[historyFibre (history region 1) closedHistory | closedStratum] *
          historyCond jointLaw.toMeasure (history region 1) closedHistory
            (firstEvent interiorOpenEvent) =
      firstSource.toMeasure interiorOpenEvent := by
  rw [← closedStratum_first_eq_selectedHistory_mixture, closedStratumCond_first,
    firstSource_interiorOpen_mass]

/-- The same exact correction recovers the second-source interior mass even
though its exterior law and closed-exterior normalizer are different. -/
theorem selectedHistory_mixture_recovers_secondSource :
    jointLaw.toMeasure[historyFibre (history region 1) openHistory | closedStratum] *
          historyCond jointLaw.toMeasure (history region 1) openHistory
            (secondEvent interiorOpenEvent) +
        jointLaw.toMeasure[historyFibre (history region 1) closedHistory | closedStratum] *
          historyCond jointLaw.toMeasure (history region 1) closedHistory
            (secondEvent interiorOpenEvent) =
      secondSource.toMeasure interiorOpenEvent := by
  rw [← closedStratum_second_eq_selectedHistory_mixture, closedStratumCond_second,
    secondSource_interiorOpen_mass]

end FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum

/-! ## Numbered statement types and axiom audit -/

-- 001. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratum
-- 001. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratum

-- 002. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.pairCC
-- 002. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.pairCC

-- 003. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedHistory
-- 003. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedHistory

-- 004. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.sourceAllOpen
-- 004. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.sourceAllOpen

-- 005. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.dominant_sourceClosed_sourceClosed
-- 005. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.dominant_sourceClosed_sourceClosed

-- 006. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.history_fromPair_eq_fullHistory_of_closed
-- 006. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.history_fromPair_eq_fullHistory_of_closed

-- 007. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.history_pairCC
-- 007. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.history_pairCC

-- 008. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.pairOC_ne_pairCC
-- 008. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.pairOC_ne_pairCC

-- 009. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.pairOO_ne_pairCC
-- 009. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.pairOO_ne_pairCC

-- 010. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.pairCO_ne_pairCC
-- 010. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.pairCO_ne_pairCC

-- 011. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.openHistory_ne_closedHistory
-- 011. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.openHistory_ne_closedHistory

-- 012. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.pairLaw_pairCC
-- 012. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.pairLaw_pairCC

-- 013. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.pmf_toMeasure_quad
-- 013. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.pmf_toMeasure_quad

-- 014. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.fromPair_preimage_closedStratum
-- 014. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.fromPair_preimage_closedStratum

-- 015. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratum_inter_openHistory
-- 015. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratum_inter_openHistory

-- 016. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratum_inter_closedHistory
-- 016. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratum_inter_closedHistory

-- 017. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.fromPair_preimage_closedHistory
-- 017. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.fromPair_preimage_closedHistory

-- 018. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.history_eq_fullHistory_of_closed
-- 018. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.history_eq_fullHistory_of_closed

-- 019. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratum_eq_openHistory_union_closedHistory
-- 019. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratum_eq_openHistory_union_closedHistory

-- 020. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.pairLaw_closedHistory_mass
-- 020. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.pairLaw_closedHistory_mass

-- 021. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.jointLaw_openHistory_mass
-- 021. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.jointLaw_openHistory_mass

-- 022. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.jointLaw_closedHistory_mass
-- 022. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.jointLaw_closedHistory_mass

-- 023. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.pairLaw_closedStratum_mass
-- 023. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.pairLaw_closedStratum_mass

-- 024. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.jointLaw_closedStratum_mass
-- 024. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.jointLaw_closedStratum_mass

-- 025. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.fromPair_preimage_closedStratum_first
-- 025. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.fromPair_preimage_closedStratum_first

-- 026. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.fromPair_preimage_closedStratum_second
-- 026. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.fromPair_preimage_closedStratum_second

-- 027. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.fromPair_preimage_closedHistory_first
-- 027. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.fromPair_preimage_closedHistory_first

-- 028. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.fromPair_preimage_closedHistory_second
-- 028. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.fromPair_preimage_closedHistory_second

-- 029. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.jointLaw_closedStratum_first_mass
-- 029. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.jointLaw_closedStratum_first_mass

-- 030. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.jointLaw_closedStratum_second_mass
-- 030. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.jointLaw_closedStratum_second_mass

-- 031. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.jointLaw_closedHistory_first_mass
-- 031. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.jointLaw_closedHistory_first_mass

-- 032. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.jointLaw_closedHistory_second_mass
-- 032. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.jointLaw_closedHistory_second_mass

-- 033. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratumCond_first
-- 033. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratumCond_first

-- 034. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratumCond_second
-- 034. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratumCond_second

-- 035. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.historyCond_closedFirst
-- 035. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.historyCond_closedFirst

-- 036. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.historyCond_closedSecond
-- 036. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.historyCond_closedSecond

-- 037. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratumCond_openHistory
-- 037. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratumCond_openHistory

-- 038. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratumCond_closedHistory
-- 038. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratumCond_closedHistory

-- 039. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.selectedHistoryWeights_sum
-- 039. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.selectedHistoryWeights_sum

-- 040. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratum_first_eq_selectedHistory_mixture
-- 040. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratum_first_eq_selectedHistory_mixture

-- 041. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratum_second_eq_selectedHistory_mixture
-- 041. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.closedStratum_second_eq_selectedHistory_mixture

-- 042. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.selectedHistory_mixture_eq_two_thirds
-- 042. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.selectedHistory_mixture_eq_two_thirds

-- 043. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.openHistory_conditional_ne_closedStratum_first
-- 043. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.openHistory_conditional_ne_closedStratum_first

-- 044. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.positive_closedHistory_mass
-- 044. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.positive_closedHistory_mass

-- 045. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.sourceClosedExterior
-- 045. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.sourceClosedExterior

-- 046. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.firstProbability
-- 046. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.firstProbability

-- 047. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.secondProbability
-- 047. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.secondProbability

-- 048. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.firstSource_sourceAllOpen
-- 048. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.firstSource_sourceAllOpen

-- 049. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.secondSource_sourceAllOpen
-- 049. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.secondSource_sourceAllOpen

-- 050. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.sourceOpen_ne_sourceAllOpen
-- 050. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.sourceOpen_ne_sourceAllOpen

-- 051. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.interiorOpenEvent_eq_source_pair
-- 051. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.interiorOpenEvent_eq_source_pair

-- 052. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.sourceClosedExterior_eq_source_pair
-- 052. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.sourceClosedExterior_eq_source_pair

-- 053. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.sourceClosedExterior_inter_interiorOpen
-- 053. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.sourceClosedExterior_inter_interiorOpen

-- 054. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.firstSource_interiorOpen_mass
-- 054. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.firstSource_interiorOpen_mass

-- 055. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.secondSource_interiorOpen_mass
-- 055. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.secondSource_interiorOpen_mass

-- 056. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.firstSourceClosedExterior_mass
-- 056. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.firstSourceClosedExterior_mass

-- 057. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.secondSourceClosedExterior_mass
-- 057. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.secondSourceClosedExterior_mass

-- 058. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.firstSourceClosedExterior_pos
-- 058. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.firstSourceClosedExterior_pos

-- 059. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.secondSourceClosedExterior_pos
-- 059. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.secondSourceClosedExterior_pos

-- 060. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.firstSourceClosedExterior_inter_interiorOpen_mass
-- 060. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.firstSourceClosedExterior_inter_interiorOpen_mass

-- 061. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.secondSourceClosedExterior_inter_interiorOpen_mass
-- 061. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.secondSourceClosedExterior_inter_interiorOpen_mass

-- 062. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.firstSource_positiveClosed_posterior
-- 062. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.firstSource_positiveClosed_posterior

-- 063. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.secondSource_positiveClosed_posterior
-- 063. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.secondSource_positiveClosed_posterior

-- 064. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.selectedHistory_mixture_recovers_firstSource
-- 064. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.selectedHistory_mixture_recovers_firstSource

-- 065. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.selectedHistory_mixture_recovers_secondSource
-- 065. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.ClosedStratum.selectedHistory_mixture_recovers_secondSource
