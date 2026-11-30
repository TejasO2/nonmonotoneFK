import FK.ClosedStratumReverse
import FK.ClosedFrontierLikelihoodLedger

/-!
# Global finite residual with the noncofinal stratum retained

The closed-stratum reverse calculation is exact, but its conditioning event has
mass only `1/6`.  This module adds the complementary noncofinal contribution
instead of discarding it.  For both actual FK sources it proves the raw-mass
identity

`(4/27)(3/4) + (1/54)0 + (5/6)(2/3) = 2/3`.

The first two terms are the two complete stopped-history fibres on the closed
stratum.  The last term is the actual conditional contribution from the
noncofinal event of mass `5/6`.  The two full-mask histories are stable at
every positive stage, so the same identity holds at every such stage.  This is
a finite total-probability calculation, not a reverse-limit, tail-triviality,
DLR-uniqueness or infinite-volume theorem.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual

open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.ExchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric
open FKLimit.JointStoppedRegion
open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.MarkovFactorization

/-- The first coordinate of the actual product--join law has exactly the first
source law, on every source event. -/
theorem jointLaw_first_marginal (A : Set ambientG.Configuration) :
    jointLaw.toMeasure (firstEvent A) = firstSource.toMeasure A := by
  calc
    jointLaw.toMeasure (firstEvent A) =
        (jointLaw.map (fun z : Joint ↦ z.1)).toMeasure A :=
      (PMF.toMeasure_map_apply (fun z : Joint ↦ z.1) jointLaw A
        (measurable_of_finite _) MeasurableSet.of_discrete).symm
    _ = firstSource.toMeasure A := by
      rw [show jointLaw.map (fun z : Joint ↦ z.1) = firstSource from
        law_map_first firstSource secondSource]

/-- The second coordinate has exactly the different second source law. -/
theorem jointLaw_second_marginal (A : Set ambientG.Configuration) :
    jointLaw.toMeasure (secondEvent A) = secondSource.toMeasure A := by
  calc
    jointLaw.toMeasure (secondEvent A) =
        (jointLaw.map (fun z : Joint ↦ z.2.1)).toMeasure A :=
      (PMF.toMeasure_map_apply (fun z : Joint ↦ z.2.1) jointLaw A
        (measurable_of_finite _) MeasurableSet.of_discrete).symm
    _ = secondSource.toMeasure A := by
      rw [show jointLaw.map (fun z : Joint ↦ z.2.1) = secondSource from
        law_map_second firstSource secondSource]

/-- Mapping a joint event back to the independent source pairs preserves its
actual mass. -/
lemma pairLaw_preimage_mass (S : Set Joint) :
    pairLaw.toMeasure (fromPair ⁻¹' S) = jointLaw.toMeasure S := by
  rw [jointLaw_toMeasure,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]

/-- Raw fibre mass times the genuine history conditional is exactly the
joint mass on the fibre intersected with the observed event. -/
lemma pairLaw_mul_historyCond (H : Joint → Joint) (hH : Measurable H) (h : Joint)
    (B : Set Joint) :
    pairLaw.toMeasure (fromPair ⁻¹' historyFibre H h) *
        historyCond jointLaw.toMeasure H h B =
      jointLaw.toMeasure (historyFibre H h ∩ B) := by
  rw [pairLaw_preimage_mass]
  change jointLaw.toMeasure (historyFibre H h) *
    jointLaw.toMeasure[B | historyFibre H h] = _
  rw [mul_comm]
  exact ProbabilityTheory.cond_mul_eq_inter
    (measurable_historyFibre hH h) B jointLaw.toMeasure

/-- The same raw-mass identity for the ordinary conditional law on the
noncofinal event. -/
lemma noncofinal_mul_cond (B : Set Joint) :
    jointLaw.toMeasure noncofinalEvent * jointLaw.toMeasure[B | noncofinalEvent] =
      jointLaw.toMeasure (noncofinalEvent ∩ B) := by
  rw [mul_comm]
  exact ProbabilityTheory.cond_mul_eq_inter MeasurableSet.of_discrete B jointLaw.toMeasure

/-- The closed-dominant stratum is exhausted by its two actual full-mask
histories. -/
lemma closed_eq_selected_histories :
    closedDominantEvent =
      historyFibre (history region 1) openHistory ∪
        historyFibre (history region 1) ClosedStratum.closedHistory := by
  change ClosedStratum.closedStratum = _
  exact ClosedStratum.closedStratum_eq_openHistory_union_closedHistory

lemma openHistory_fibre_disjoint_closedHistory_fibre :
    Disjoint (historyFibre (history region 1) openHistory)
      (historyFibre (history region 1) ClosedStratum.closedHistory) := by
  apply Set.disjoint_left.mpr
  intro z hzo hzc
  exact ClosedStratum.openHistory_ne_closedHistory (hzo.symm.trans hzc)

lemma open_inter_disjoint_closed_inter (B : Set Joint) :
    Disjoint (historyFibre (history region 1) openHistory ∩ B)
      (historyFibre (history region 1) ClosedStratum.closedHistory ∩ B) :=
  openHistory_fibre_disjoint_closedHistory_fibre.mono
    Set.inter_subset_left Set.inter_subset_left

/-- The noncofinal event is disjoint from the union of the two selected
closed-history fibres. -/
lemma selected_histories_disjoint_noncofinal (B : Set Joint) :
    Disjoint
      ((historyFibre (history region 1) openHistory ∩ B) ∪
        (historyFibre (history region 1) ClosedStratum.closedHistory ∩ B))
      (noncofinalEvent ∩ B) := by
  rw [noncofinalEvent_eq_closedDominant_compl]
  apply Set.disjoint_left.mpr
  rintro z (hz | hz) hn
  · apply hn.1
    rw [closed_eq_selected_histories]
    exact Or.inl hz.1
  · apply hn.1
    rw [closed_eq_selected_histories]
    exact Or.inr hz.1

/-- Every joint event partitions into the open full-mask fibre, the closed
full-mask fibre, and the noncofinal event.  Nothing is discarded. -/
lemma selected_histories_noncofinal_partition (B : Set Joint) :
    ((historyFibre (history region 1) openHistory ∩ B) ∪
        (historyFibre (history region 1) ClosedStratum.closedHistory ∩ B)) ∪
      (noncofinalEvent ∩ B) = B := by
  rw [noncofinalEvent_eq_closedDominant_compl]
  ext z
  constructor
  · rintro ((⟨_ho, hB⟩ | ⟨_hc, hB⟩) | ⟨_hn, hB⟩) <;> exact hB
  · intro hB
    by_cases hc : z ∈ closedDominantEvent
    · rw [closed_eq_selected_histories] at hc
      rcases hc with ho | hc
      · exact Or.inl (Or.inl ⟨ho, hB⟩)
      · exact Or.inl (Or.inr ⟨hc, hB⟩)
    · exact Or.inr ⟨hc, hB⟩

/-- Additivity of the actual joint law over the exhaustive three-part
partition. -/
lemma measure_selected_histories_add_noncofinal (B : Set Joint) :
    jointLaw.toMeasure (historyFibre (history region 1) openHistory ∩ B) +
        jointLaw.toMeasure
          (historyFibre (history region 1) ClosedStratum.closedHistory ∩ B) +
      jointLaw.toMeasure (noncofinalEvent ∩ B) = jointLaw.toMeasure B := by
  calc
    jointLaw.toMeasure (historyFibre (history region 1) openHistory ∩ B) +
          jointLaw.toMeasure
            (historyFibre (history region 1) ClosedStratum.closedHistory ∩ B) +
        jointLaw.toMeasure (noncofinalEvent ∩ B) =
      jointLaw.toMeasure
          ((historyFibre (history region 1) openHistory ∩ B) ∪
            (historyFibre (history region 1) ClosedStratum.closedHistory ∩ B)) +
        jointLaw.toMeasure (noncofinalEvent ∩ B) := by
      rw [measure_union (open_inter_disjoint_closed_inter B) MeasurableSet.of_discrete]
    _ = jointLaw.toMeasure
        (((historyFibre (history region 1) openHistory ∩ B) ∪
            (historyFibre (history region 1) ClosedStratum.closedHistory ∩ B)) ∪
          (noncofinalEvent ∩ B)) :=
      (measure_union (selected_histories_disjoint_noncofinal B)
        MeasurableSet.of_discrete).symm
    _ = jointLaw.toMeasure B := by rw [selected_histories_noncofinal_partition]

/-- **Exact first-source reconstruction for an arbitrary source event.**  The
weights on the left are raw pair-law history masses, not weights renormalized
on the closed stratum.  The last summand retains the complete noncofinal
contribution. -/
theorem global_raw_residual_first_event (A : Set ambientG.Configuration) :
    pairLaw.toMeasure
          (fromPair ⁻¹' historyFibre (history region 1) openHistory) *
        historyCond jointLaw.toMeasure (history region 1) openHistory
          (firstEvent A) +
      pairLaw.toMeasure
          (fromPair ⁻¹' historyFibre (history region 1) ClosedStratum.closedHistory) *
        historyCond jointLaw.toMeasure (history region 1) ClosedStratum.closedHistory
          (firstEvent A) +
      jointLaw.toMeasure noncofinalEvent *
        jointLaw.toMeasure[firstEvent A | noncofinalEvent] =
    firstSource.toMeasure A := by
  rw [pairLaw_mul_historyCond (history region 1)
      (measurable_history region measurable_region 1) openHistory,
    pairLaw_mul_historyCond (history region 1)
      (measurable_history region measurable_region 1) ClosedStratum.closedHistory,
    noncofinal_mul_cond, measure_selected_histories_add_noncofinal,
    jointLaw_first_marginal]

/-- Exact second-source reconstruction for the same arbitrary source event,
without exchanging the source laws or identifying their normalizers. -/
theorem global_raw_residual_second_event (A : Set ambientG.Configuration) :
    pairLaw.toMeasure
          (fromPair ⁻¹' historyFibre (history region 1) openHistory) *
        historyCond jointLaw.toMeasure (history region 1) openHistory
          (secondEvent A) +
      pairLaw.toMeasure
          (fromPair ⁻¹' historyFibre (history region 1) ClosedStratum.closedHistory) *
        historyCond jointLaw.toMeasure (history region 1) ClosedStratum.closedHistory
          (secondEvent A) +
      jointLaw.toMeasure noncofinalEvent *
        jointLaw.toMeasure[secondEvent A | noncofinalEvent] =
    secondSource.toMeasure A := by
  rw [pairLaw_mul_historyCond (history region 1)
      (measurable_history region measurable_region 1) openHistory,
    pairLaw_mul_historyCond (history region 1)
      (measurable_history region measurable_region 1) ClosedStratum.closedHistory,
    noncofinal_mul_cond, measure_selected_histories_add_noncofinal,
    jointLaw_second_marginal]

/-- Raw first-open numerator on the whole closed-dominant stratum. -/
theorem jointLaw_closedFirst_raw_mass :
    jointLaw.toMeasure (closedDominantEvent ∩ firstEvent interiorOpenEvent) =
      ((1 / 9 : NNReal) : ℝ≥0∞) := by
  rw [jointLaw_toMeasure,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]
  exact pairLaw_closedFirst_mass

/-- Raw second-open numerator on the whole closed-dominant stratum. -/
theorem jointLaw_closedSecond_raw_mass :
    jointLaw.toMeasure (closedDominantEvent ∩ secondEvent interiorOpenEvent) =
      ((1 / 9 : NNReal) : ℝ≥0∞) := by
  rw [jointLaw_toMeasure,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]
  exact pairLaw_closedSecond_mass

/-- The original first-open cylinder is the disjoint union of its closed and
noncofinal parts. -/
lemma first_open_eq_closed_union_noncofinal :
    (closedDominantEvent ∩ firstEvent interiorOpenEvent) ∪
      (noncofinalEvent ∩ firstEvent interiorOpenEvent) =
        firstEvent interiorOpenEvent := by
  rw [noncofinalEvent_eq_closedDominant_compl]
  ext z
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
  tauto

/-- The same partition for the second candidate. -/
lemma second_open_eq_closed_union_noncofinal :
    (closedDominantEvent ∩ secondEvent interiorOpenEvent) ∪
      (noncofinalEvent ∩ secondEvent interiorOpenEvent) =
        secondEvent interiorOpenEvent := by
  rw [noncofinalEvent_eq_closedDominant_compl]
  ext z
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
  tauto

lemma closed_first_disjoint_noncofinal_first :
    Disjoint (closedDominantEvent ∩ firstEvent interiorOpenEvent)
      (noncofinalEvent ∩ firstEvent interiorOpenEvent) := by
  rw [noncofinalEvent_eq_closedDominant_compl]
  exact Set.disjoint_left.mpr (by
    intro z hz hn
    exact hn.1 hz.1)

lemma closed_second_disjoint_noncofinal_second :
    Disjoint (closedDominantEvent ∩ secondEvent interiorOpenEvent)
      (noncofinalEvent ∩ secondEvent interiorOpenEvent) := by
  rw [noncofinalEvent_eq_closedDominant_compl]
  exact Set.disjoint_left.mpr (by
    intro z hz hn
    exact hn.1 hz.1)

/-- Exact raw first-open mass left on the noncofinal event.  It is positive
and is not absorbed into either closed full-mask history. -/
theorem jointLaw_noncofinalFirst_raw_mass :
    jointLaw.toMeasure (noncofinalEvent ∩ firstEvent interiorOpenEvent) =
      ((5 / 9 : NNReal) : ℝ≥0∞) := by
  have hsum :
      jointLaw.toMeasure (closedDominantEvent ∩ firstEvent interiorOpenEvent) +
        jointLaw.toMeasure (noncofinalEvent ∩ firstEvent interiorOpenEvent) =
      jointLaw.toMeasure (firstEvent interiorOpenEvent) := by
    rw [← measure_union closed_first_disjoint_noncofinal_first
      MeasurableSet.of_discrete, first_open_eq_closed_union_noncofinal]
  rw [jointLaw_closedFirst_raw_mass, jointLaw_first_marginal,
    ClosedStratum.firstSource_interiorOpen_mass] at hsum
  apply (ENNReal.add_right_inj
    (a := ((1 / 9 : NNReal) : ℝ≥0∞)) (by simp)).mp
  calc
    ((1 / 9 : NNReal) : ℝ≥0∞) +
        jointLaw.toMeasure (noncofinalEvent ∩ firstEvent interiorOpenEvent) =
      ((2 / 3 : NNReal) : ℝ≥0∞) := hsum
    _ = ((1 / 9 : NNReal) : ℝ≥0∞) + ((5 / 9 : NNReal) : ℝ≥0∞) := by
      exact_mod_cast (show (2 / 3 : NNReal) = 1 / 9 + 5 / 9 by norm_num)

/-- Exact raw second-open mass left on the noncofinal event. -/
theorem jointLaw_noncofinalSecond_raw_mass :
    jointLaw.toMeasure (noncofinalEvent ∩ secondEvent interiorOpenEvent) =
      ((5 / 9 : NNReal) : ℝ≥0∞) := by
  have hsum :
      jointLaw.toMeasure (closedDominantEvent ∩ secondEvent interiorOpenEvent) +
        jointLaw.toMeasure (noncofinalEvent ∩ secondEvent interiorOpenEvent) =
      jointLaw.toMeasure (secondEvent interiorOpenEvent) := by
    rw [← measure_union closed_second_disjoint_noncofinal_second
      MeasurableSet.of_discrete, second_open_eq_closed_union_noncofinal]
  rw [jointLaw_closedSecond_raw_mass, jointLaw_second_marginal,
    ClosedStratum.secondSource_interiorOpen_mass] at hsum
  apply (ENNReal.add_right_inj
    (a := ((1 / 9 : NNReal) : ℝ≥0∞)) (by simp)).mp
  calc
    ((1 / 9 : NNReal) : ℝ≥0∞) +
        jointLaw.toMeasure (noncofinalEvent ∩ secondEvent interiorOpenEvent) =
      ((2 / 3 : NNReal) : ℝ≥0∞) := hsum
    _ = ((1 / 9 : NNReal) : ℝ≥0∞) + ((5 / 9 : NNReal) : ℝ≥0∞) := by
      exact_mod_cast (show (2 / 3 : NNReal) = 1 / 9 + 5 / 9 by norm_num)

/-- The first candidate's posterior on the actual noncofinal complement. -/
theorem jointLaw_noncofinalFirst_posterior :
    jointLaw.toMeasure[firstEvent interiorOpenEvent | noncofinalEvent] =
      ((2 / 3 : NNReal) : ℝ≥0∞) := by
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    jointLaw_noncofinal_mass, jointLaw_noncofinalFirst_raw_mass]
  have h : (((5 / 6 : NNReal))⁻¹ * (5 / 9 : NNReal) = 2 / 3) := by norm_num
  rw [← ENNReal.coe_inv (by norm_num : (5 / 6 : NNReal) ≠ 0), ← ENNReal.coe_mul]
  exact congrArg (fun r : NNReal ↦ (r : ℝ≥0∞)) h

/-- The second candidate's posterior on the same noncofinal complement, using
its own raw numerator and the common actual joint-event mass. -/
theorem jointLaw_noncofinalSecond_posterior :
    jointLaw.toMeasure[secondEvent interiorOpenEvent | noncofinalEvent] =
      ((2 / 3 : NNReal) : ℝ≥0∞) := by
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    jointLaw_noncofinal_mass, jointLaw_noncofinalSecond_raw_mass]
  have h : (((5 / 6 : NNReal))⁻¹ * (5 / 9 : NNReal) = 2 / 3) := by norm_num
  rw [← ENNReal.coe_inv (by norm_num : (5 / 6 : NNReal) ≠ 0), ← ENNReal.coe_mul]
  exact congrArg (fun r : NNReal ↦ (r : ℝ≥0∞)) h

/-- First-candidate global raw residual at stage one.  Unlike the normalized
closed-stratum mixture, the left side contains the actual `5/6` noncofinal
weight and therefore accounts for all source mass. -/
theorem global_raw_residual_first :
    pairLaw.toMeasure
          (fromPair ⁻¹' historyFibre (history region 1) openHistory) *
        historyCond jointLaw.toMeasure (history region 1) openHistory
          (firstEvent interiorOpenEvent) +
      pairLaw.toMeasure
          (fromPair ⁻¹' historyFibre (history region 1) ClosedStratum.closedHistory) *
        historyCond jointLaw.toMeasure (history region 1) ClosedStratum.closedHistory
          (firstEvent interiorOpenEvent) +
      jointLaw.toMeasure noncofinalEvent *
        jointLaw.toMeasure[firstEvent interiorOpenEvent | noncofinalEvent] =
    firstSource.toMeasure interiorOpenEvent := by
  rw [pairLaw_openHistory_mass, ClosedStratum.pairLaw_closedHistory_mass,
    historyCond_openFirst, ClosedStratum.historyCond_closedFirst,
    jointLaw_noncofinal_mass, jointLaw_noncofinalFirst_posterior,
    ClosedStratum.firstSource_interiorOpen_mass]
  exact_mod_cast (show (4 / 27 : NNReal) * (3 / 4) + (1 / 54) * 0 +
    (5 / 6) * (2 / 3) = 2 / 3 by norm_num)

/-- Second-candidate global raw residual at stage one, with the same actual
noncofinal event retained. -/
theorem global_raw_residual_second :
    pairLaw.toMeasure
          (fromPair ⁻¹' historyFibre (history region 1) openHistory) *
        historyCond jointLaw.toMeasure (history region 1) openHistory
          (secondEvent interiorOpenEvent) +
      pairLaw.toMeasure
          (fromPair ⁻¹' historyFibre (history region 1) ClosedStratum.closedHistory) *
        historyCond jointLaw.toMeasure (history region 1) ClosedStratum.closedHistory
          (secondEvent interiorOpenEvent) +
      jointLaw.toMeasure noncofinalEvent *
        jointLaw.toMeasure[secondEvent interiorOpenEvent | noncofinalEvent] =
    secondSource.toMeasure interiorOpenEvent := by
  rw [pairLaw_openHistory_mass, ClosedStratum.pairLaw_closedHistory_mass,
    historyCond_openSecond, ClosedStratum.historyCond_closedSecond,
    jointLaw_noncofinal_mass, jointLaw_noncofinalSecond_posterior,
    ClosedStratum.secondSource_interiorOpen_mass]
  exact_mod_cast (show (4 / 27 : NNReal) * (3 / 4) + (1 / 54) * 0 +
    (5 / 6) * (2 / 3) = 2 / 3 by norm_num)

/-- At every positive stage the first-candidate raw residual uses the two
stable full-mask histories and the unmodified noncofinal contribution. -/
theorem global_raw_residual_first_succ (n : ℕ) :
    pairLaw.toMeasure
          (fromPair ⁻¹' historyFibre (history region (n + 1)) openHistory) *
        historyCond jointLaw.toMeasure (history region (n + 1)) openHistory
          (firstEvent interiorOpenEvent) +
      pairLaw.toMeasure
          (fromPair ⁻¹' historyFibre (history region (n + 1)) ClosedStratum.closedHistory) *
        historyCond jointLaw.toMeasure (history region (n + 1)) ClosedStratum.closedHistory
          (firstEvent interiorOpenEvent) +
      jointLaw.toMeasure noncofinalEvent *
        jointLaw.toMeasure[firstEvent interiorOpenEvent | noncofinalEvent] =
    firstSource.toMeasure interiorOpenEvent := by
  rw [historyFibre_succ_eq_one_of_first_closed n openHistory sourceOpen_exteriorClosed,
    historyFibre_succ_eq_one_of_first_closed n ClosedStratum.closedHistory
      sourceClosed_exteriorClosed,
    historyCond_succ_eq_one_of_first_closed n openHistory sourceOpen_exteriorClosed,
    historyCond_succ_eq_one_of_first_closed n ClosedStratum.closedHistory
      sourceClosed_exteriorClosed]
  exact global_raw_residual_first

/-- The corresponding positive-stage identity for the second candidate. -/
theorem global_raw_residual_second_succ (n : ℕ) :
    pairLaw.toMeasure
          (fromPair ⁻¹' historyFibre (history region (n + 1)) openHistory) *
        historyCond jointLaw.toMeasure (history region (n + 1)) openHistory
          (secondEvent interiorOpenEvent) +
      pairLaw.toMeasure
          (fromPair ⁻¹' historyFibre (history region (n + 1)) ClosedStratum.closedHistory) *
        historyCond jointLaw.toMeasure (history region (n + 1)) ClosedStratum.closedHistory
          (secondEvent interiorOpenEvent) +
      jointLaw.toMeasure noncofinalEvent *
        jointLaw.toMeasure[secondEvent interiorOpenEvent | noncofinalEvent] =
    secondSource.toMeasure interiorOpenEvent := by
  rw [historyFibre_succ_eq_one_of_first_closed n openHistory sourceOpen_exteriorClosed,
    historyFibre_succ_eq_one_of_first_closed n ClosedStratum.closedHistory
      sourceClosed_exteriorClosed,
    historyCond_succ_eq_one_of_first_closed n openHistory sourceOpen_exteriorClosed,
    historyCond_succ_eq_one_of_first_closed n ClosedStratum.closedHistory
      sourceClosed_exteriorClosed]
  exact global_raw_residual_second

/-- Positive-stage first-source reconstruction for every source event.  The
closed histories are genuinely cofinal from stage one onward; the separate
noncofinal term remains unchanged and explicit. -/
theorem global_raw_residual_first_event_succ (n : ℕ) (A : Set ambientG.Configuration) :
    pairLaw.toMeasure
          (fromPair ⁻¹' historyFibre (history region (n + 1)) openHistory) *
        historyCond jointLaw.toMeasure (history region (n + 1)) openHistory
          (firstEvent A) +
      pairLaw.toMeasure
          (fromPair ⁻¹' historyFibre (history region (n + 1)) ClosedStratum.closedHistory) *
        historyCond jointLaw.toMeasure (history region (n + 1)) ClosedStratum.closedHistory
          (firstEvent A) +
      jointLaw.toMeasure noncofinalEvent *
        jointLaw.toMeasure[firstEvent A | noncofinalEvent] =
    firstSource.toMeasure A := by
  rw [historyFibre_succ_eq_one_of_first_closed n openHistory sourceOpen_exteriorClosed,
    historyFibre_succ_eq_one_of_first_closed n ClosedStratum.closedHistory
      sourceClosed_exteriorClosed,
    historyCond_succ_eq_one_of_first_closed n openHistory sourceOpen_exteriorClosed,
    historyCond_succ_eq_one_of_first_closed n ClosedStratum.closedHistory
      sourceClosed_exteriorClosed]
  exact global_raw_residual_first_event A

/-- Positive-stage second-source reconstruction for every source event. -/
theorem global_raw_residual_second_event_succ (n : ℕ) (A : Set ambientG.Configuration) :
    pairLaw.toMeasure
          (fromPair ⁻¹' historyFibre (history region (n + 1)) openHistory) *
        historyCond jointLaw.toMeasure (history region (n + 1)) openHistory
          (secondEvent A) +
      pairLaw.toMeasure
          (fromPair ⁻¹' historyFibre (history region (n + 1)) ClosedStratum.closedHistory) *
        historyCond jointLaw.toMeasure (history region (n + 1)) ClosedStratum.closedHistory
          (secondEvent A) +
      jointLaw.toMeasure noncofinalEvent *
        jointLaw.toMeasure[secondEvent A | noncofinalEvent] =
    secondSource.toMeasure A := by
  rw [historyFibre_succ_eq_one_of_first_closed n openHistory sourceOpen_exteriorClosed,
    historyFibre_succ_eq_one_of_first_closed n ClosedStratum.closedHistory
      sourceClosed_exteriorClosed,
    historyCond_succ_eq_one_of_first_closed n openHistory sourceOpen_exteriorClosed,
    historyCond_succ_eq_one_of_first_closed n ClosedStratum.closedHistory
      sourceClosed_exteriorClosed]
  exact global_raw_residual_second_event A

/-- The numerical form of the complete raw-mass correction.  In particular,
the closed-stratum value `2/3` is not obtained by setting the noncofinal
`5/6` mass to zero. -/
theorem global_raw_residual_numeric :
    ((4 / 27 : NNReal) : ℝ≥0∞) * ((3 / 4 : NNReal) : ℝ≥0∞) +
      ((1 / 54 : NNReal) : ℝ≥0∞) * 0 +
      ((5 / 6 : NNReal) : ℝ≥0∞) * ((2 / 3 : NNReal) : ℝ≥0∞) =
    ((2 / 3 : NNReal) : ℝ≥0∞) := by
  exact_mod_cast (show (4 / 27 : NNReal) * (3 / 4) + (1 / 54) * 0 +
    (5 / 6) * (2 / 3) = 2 / 3 by norm_num)

/-- The retained first-candidate noncofinal contribution itself is strictly
positive. -/
theorem noncofinal_contribution_ne_zero :
    jointLaw.toMeasure noncofinalEvent *
        jointLaw.toMeasure[firstEvent interiorOpenEvent | noncofinalEvent] ≠ 0 := by
  rw [jointLaw_noncofinal_mass, jointLaw_noncofinalFirst_posterior]
  exact_mod_cast (show (5 / 6 : NNReal) * (2 / 3) ≠ 0 by norm_num)

/-- The retained second-candidate noncofinal contribution is also strictly
positive. -/
theorem noncofinal_second_contribution_ne_zero :
    jointLaw.toMeasure noncofinalEvent *
        jointLaw.toMeasure[secondEvent interiorOpenEvent | noncofinalEvent] ≠ 0 := by
  rw [jointLaw_noncofinal_mass, jointLaw_noncofinalSecond_posterior]
  exact_mod_cast (show (5 / 6 : NNReal) * (2 / 3) ≠ 0 by norm_num)

end FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual

/-! ## Numbered statement types and axiom audit -/

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.jointLaw_first_marginal
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.jointLaw_first_marginal

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.jointLaw_second_marginal
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.jointLaw_second_marginal

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.jointLaw_closedFirst_raw_mass
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.jointLaw_closedFirst_raw_mass

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.jointLaw_closedSecond_raw_mass
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.jointLaw_closedSecond_raw_mass

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.jointLaw_noncofinalFirst_raw_mass
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.jointLaw_noncofinalFirst_raw_mass

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.jointLaw_noncofinalSecond_raw_mass
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.jointLaw_noncofinalSecond_raw_mass

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.jointLaw_noncofinalFirst_posterior
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.jointLaw_noncofinalFirst_posterior

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.jointLaw_noncofinalSecond_posterior
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.jointLaw_noncofinalSecond_posterior

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.global_raw_residual_first
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.global_raw_residual_first

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.global_raw_residual_second
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.global_raw_residual_second

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.global_raw_residual_first_succ
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.global_raw_residual_first_succ

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.global_raw_residual_second_succ
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.global_raw_residual_second_succ

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.noncofinal_contribution_ne_zero
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.noncofinal_contribution_ne_zero

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.selected_histories_noncofinal_partition
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.selected_histories_noncofinal_partition

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.measure_selected_histories_add_noncofinal
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.measure_selected_histories_add_noncofinal

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.global_raw_residual_first_event
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.global_raw_residual_first_event

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.global_raw_residual_second_event
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.global_raw_residual_second_event

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.global_raw_residual_first_event_succ
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.global_raw_residual_first_event_succ

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.global_raw_residual_second_event_succ
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.global_raw_residual_second_event_succ

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.global_raw_residual_numeric
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.global_raw_residual_numeric

#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.noncofinal_second_contribution_ne_zero
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual.noncofinal_second_contribution_ne_zero
