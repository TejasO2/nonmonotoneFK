import FK.NonexchangeableClosedFrontier
import FK.PositiveBlockPosterior

/-!
# Closed-frontier likelihood ledger for the actual nonexchangeable FK model

This file keeps three different normalizations separate: each candidate's
closed-exterior mass, the joint mass of a selected stopped history, and the
mass of the whole selected closed stratum. All configurations and laws below
are the concrete ones from `FK.NonexchangeableClosedFrontier`.
-/

open scoped BigOperators ENNReal NNReal Classical ProbabilityTheory

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

open MeasureTheory ProbabilityTheory
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.ExchangeableFinite
open FKLimit.JointStoppedRegion
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.MarkovFactorization

/-- The selected exterior event, as a set rather than a Boolean predicate. -/
def exteriorClosedEvent : Set ambientG.Configuration :=
  {ω | ExteriorClosed ω}

/-- The selected closed-dominant event in the ordered product--join space. -/
def closedDominantEvent : Set Joint :=
  {z | ExteriorClosed z.2.2}

/-- The interior-closed cylinder. -/
def interiorClosedEvent : Set ambientG.Configuration :=
  interiorEvent {interiorG.allClosed}

/-- Both source interiors closed, on the distinguished closed configurations. -/
def pairCC : ambientG.Configuration × ambientG.Configuration :=
  (sourceClosed, sourceClosed)

lemma sourceOpen_mem_interiorOpenEvent : sourceOpen ∈ interiorOpenEvent := rfl

lemma sourceClosed_mem_interiorClosedEvent : sourceClosed ∈ interiorClosedEvent := rfl

lemma sourceClosed_not_mem_interiorOpenEvent : sourceClosed ∉ interiorOpenEvent := by
  intro h
  have hd := congrFun h (default : interiorG.Edge)
  exact Bool.false_ne_true hd

lemma sourceOpen_not_mem_interiorClosedEvent : sourceOpen ∉ interiorClosedEvent := by
  intro h
  have hd := congrFun h (default : interiorG.Edge)
  cases hd

/-- On the selected exterior event there are exactly the two advertised
source configurations. -/
lemma exteriorClosedEvent_eq_pair :
    exteriorClosedEvent = {sourceOpen, sourceClosed} := by
  ext ω
  change ExteriorClosed ω ↔ ω = sourceOpen ∨ ω = sourceClosed
  constructor
  · exact eq_sourceOpen_or_sourceClosed_of_closed
  · rintro (rfl | rfl)
    · exact sourceOpen_exteriorClosed
    · exact sourceClosed_exteriorClosed

lemma exteriorClosed_inter_interiorOpen :
    exteriorClosedEvent ∩ interiorOpenEvent = {sourceOpen} := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hω, hi⟩
    rcases eq_sourceOpen_or_sourceClosed_of_closed hω with rfl | rfl
    · rfl
    · exact (sourceClosed_not_mem_interiorOpenEvent hi).elim
  · rintro rfl
    exact ⟨sourceOpen_exteriorClosed, sourceOpen_mem_interiorOpenEvent⟩

lemma exteriorClosed_inter_interiorClosed :
    exteriorClosedEvent ∩ interiorClosedEvent = {sourceClosed} := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hω, hi⟩
    rcases eq_sourceOpen_or_sourceClosed_of_closed hω with rfl | rfl
    · exact (sourceOpen_not_mem_interiorClosedEvent hi).elim
    · rfl
  · rintro rfl
    exact ⟨sourceClosed_exteriorClosed, sourceClosed_mem_interiorClosedEvent⟩

/-- First candidate's actual closed-exterior normalizer. -/
theorem firstSource_closedNormalizer :
    firstSource.toMeasure exteriorClosedEvent = ((1 / 3 : NNReal) : ℝ≥0∞) := by
  rw [exteriorClosedEvent_eq_pair, pmf_toMeasure_pair firstSource sourceOpen_ne_sourceClosed,
    firstSource_sourceOpen, firstSource_sourceClosed]
  exact_mod_cast (show (2 / 9 : NNReal) + 1 / 9 = 1 / 3 by norm_num)

/-- Second candidate's actual closed-exterior normalizer. It is deliberately
not identified with the first candidate's normalizer. -/
theorem secondSource_closedNormalizer :
    secondSource.toMeasure exteriorClosedEvent = ((1 / 2 : NNReal) : ℝ≥0∞) := by
  rw [exteriorClosedEvent_eq_pair, pmf_toMeasure_pair secondSource sourceOpen_ne_sourceClosed,
    secondSource_sourceOpen, secondSource_sourceClosed]
  exact_mod_cast (show (1 / 3 : NNReal) + 1 / 6 = 1 / 2 by norm_num)

/-- First candidate's raw selected likelihood of interior open. -/
theorem firstSource_openLikelihood :
    firstSource.toMeasure (exteriorClosedEvent ∩ interiorOpenEvent) =
      ((2 / 9 : NNReal) : ℝ≥0∞) := by
  rw [exteriorClosed_inter_interiorOpen,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton sourceOpen),
    firstSource_sourceOpen]

/-- Second candidate's raw selected likelihood of interior open. -/
theorem secondSource_openLikelihood :
    secondSource.toMeasure (exteriorClosedEvent ∩ interiorOpenEvent) =
      ((1 / 3 : NNReal) : ℝ≥0∞) := by
  rw [exteriorClosed_inter_interiorOpen,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton sourceOpen),
    secondSource_sourceOpen]

/-- First candidate's raw selected likelihood of interior closed. -/
theorem firstSource_closedLikelihood :
    firstSource.toMeasure (exteriorClosedEvent ∩ interiorClosedEvent) =
      ((1 / 9 : NNReal) : ℝ≥0∞) := by
  rw [exteriorClosed_inter_interiorClosed,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton sourceClosed),
    firstSource_sourceClosed]

/-- Second candidate's raw selected likelihood of interior closed. -/
theorem secondSource_closedLikelihood :
    secondSource.toMeasure (exteriorClosedEvent ∩ interiorClosedEvent) =
      ((1 / 6 : NNReal) : ℝ≥0∞) := by
  rw [exteriorClosed_inter_interiorClosed,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton sourceClosed),
    secondSource_sourceClosed]

/-- Candidate posterior with its own closed-exterior normalizer. -/
theorem firstSource_interiorOpen_posterior :
    firstSource.toMeasure[interiorOpenEvent | exteriorClosedEvent] =
      ((2 / 3 : NNReal) : ℝ≥0∞) := by
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    firstSource_closedNormalizer, firstSource_openLikelihood]
  have h : (((1 / 3 : NNReal))⁻¹ * (2 / 9 : NNReal) = 2 / 3) := by norm_num
  rw [← ENNReal.coe_inv (by norm_num : (1 / 3 : NNReal) ≠ 0), ← ENNReal.coe_mul]
  exact congrArg (fun r : NNReal ↦ (r : ℝ≥0∞)) h

/-- The second candidate uses its different normalizer and obtains the same
posterior. This is not the `3/4` masked-history value. -/
theorem secondSource_interiorOpen_posterior :
    secondSource.toMeasure[interiorOpenEvent | exteriorClosedEvent] =
      ((2 / 3 : NNReal) : ℝ≥0∞) := by
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    secondSource_closedNormalizer, secondSource_openLikelihood]
  have h : (((1 / 2 : NNReal))⁻¹ * (1 / 3 : NNReal) = 2 / 3) := by norm_num
  rw [← ENNReal.coe_inv (by norm_num : (1 / 2 : NNReal) ≠ 0), ← ENNReal.coe_mul]
  exact congrArg (fun r : NNReal ↦ (r : ℝ≥0∞)) h

/-- Exact cross-multiplied likelihood balance, with no common-normalizer
assumption. -/
theorem closed_posterior_cross_balance :
    secondSource.toMeasure exteriorClosedEvent *
        firstSource.toMeasure (exteriorClosedEvent ∩ interiorOpenEvent) =
      firstSource.toMeasure exteriorClosedEvent *
        secondSource.toMeasure (exteriorClosedEvent ∩ interiorOpenEvent) := by
  rw [firstSource_closedNormalizer, secondSource_closedNormalizer,
    firstSource_openLikelihood, secondSource_openLikelihood]
  exact_mod_cast (show (1 / 2 : NNReal) * (2 / 9) = (1 / 3) * (1 / 3) by norm_num)

end FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

open MeasureTheory ProbabilityTheory
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.ExchangeableFinite
open FKLimit.JointStoppedRegion
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.MarkovFactorization

lemma pairOO_ne_pairCC : pairOO ≠ pairCC := by
  intro h
  exact sourceOpen_ne_sourceClosed (congrArg Prod.fst h)

lemma pairOC_ne_pairCC : pairOC ≠ pairCC := by
  intro h
  exact sourceOpen_ne_sourceClosed (congrArg Prod.fst h)

lemma pairCO_ne_pairCC : pairCO ≠ pairCC := by
  intro h
  exact sourceOpen_ne_sourceClosed (congrArg Prod.snd h)

lemma pairCC_ne_pairOO : pairCC ≠ pairOO := pairOO_ne_pairCC.symm
lemma pairCC_ne_pairOC : pairCC ≠ pairOC := pairOC_ne_pairCC.symm
lemma pairCC_ne_pairCO : pairCC ≠ pairCO := pairCO_ne_pairCC.symm

/-- PMF mass on four explicitly distinct atoms. -/
lemma pmf_toMeasure_quad {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    p.toMeasure {a, b, c, d} = p a + p b + p c + p d := by
  have hd : Disjoint ({a} : Set α) {b, c, d} := Set.disjoint_left.mpr (by
    intro x hxa hxbcd
    rw [Set.mem_singleton_iff] at hxa
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxbcd
    rcases hxbcd with hxb | hxc | hxd
    · exact hab (hxa.symm.trans hxb)
    · exact hac (hxa.symm.trans hxc)
    · exact had (hxa.symm.trans hxd))
  rw [Set.insert_eq, measure_union hd (((measurableSet_singleton d).insert c).insert b),
    pmf_toMeasure_triple p hbc hbd hcd,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  simp only [add_assoc]

lemma dominant_sourceClosed_sourceClosed : dominant sourceClosed sourceClosed = sourceClosed := by
  funext e
  simp [dominant]

/-- The independent product pairs on the whole closed-dominant stratum. -/
lemma fromPair_preimage_closedDominant :
    fromPair ⁻¹' closedDominantEvent = {pairOO, pairOC, pairCO, pairCC} := by
  ext z
  change ExteriorClosed (dominant z.1 z.2) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    have hc : ExteriorClosed z.1 ∧ ExteriorClosed z.2 :=
      sources_closed_of_join (z := fromPair z) rfl hz
    rcases eq_sourceOpen_or_sourceClosed_of_closed hc.1 with ha | ha <;>
      rcases eq_sourceOpen_or_sourceClosed_of_closed hc.2 with hb | hb
    · exact Or.inl (Prod.ext ha hb)
    · exact Or.inr (Or.inl (Prod.ext ha hb))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext ha hb)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext ha hb)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact exteriorClosed_fromPair sourceOpen_exteriorClosed sourceOpen_exteriorClosed
    · exact exteriorClosed_fromPair sourceOpen_exteriorClosed sourceClosed_exteriorClosed
    · exact exteriorClosed_fromPair sourceClosed_exteriorClosed sourceOpen_exteriorClosed
    · exact exteriorClosed_fromPair sourceClosed_exteriorClosed sourceClosed_exteriorClosed

lemma pairLaw_pairCC : pairLaw pairCC = ((1 / 54 : NNReal) : ℝ≥0∞) := by
  rw [pairLaw, pairCC, independentProd_apply, firstSource_sourceClosed,
    secondSource_sourceClosed]
  exact_mod_cast (show (1 / 9 : NNReal) * (1 / 6) = 1 / 54 by norm_num)

/-- Raw mass of the whole selected closed stratum in the product pair law. -/
theorem pairLaw_closedDominant_mass :
    pairLaw.toMeasure (fromPair ⁻¹' closedDominantEvent) =
      ((1 / 6 : NNReal) : ℝ≥0∞) := by
  rw [fromPair_preimage_closedDominant, pmf_toMeasure_quad pairLaw
    pairOC_ne_pairOO.symm pairOO_ne_pairCO pairOO_ne_pairCC
    pairOC_ne_pairCO pairOC_ne_pairCC pairCO_ne_pairCC,
    pairLaw_pairOO, pairLaw_pairOC, pairLaw_pairCO, pairLaw_pairCC]
  exact_mod_cast (show (2 / 27 : NNReal) + 1 / 27 + 1 / 27 + 1 / 54 = 1 / 6 by norm_num)

/-- Joint selected mass factors into the two different candidate
normalizers, as it must for the independent product before conditioning. -/
theorem pairLaw_closedDominant_mass_eq_normalizers :
    pairLaw.toMeasure (fromPair ⁻¹' closedDominantEvent) =
      firstSource.toMeasure exteriorClosedEvent *
        secondSource.toMeasure exteriorClosedEvent := by
  rw [pairLaw_closedDominant_mass, firstSource_closedNormalizer,
    secondSource_closedNormalizer]
  exact_mod_cast (show (1 / 6 : NNReal) = (1 / 3) * (1 / 2) by norm_num)

/-- The closed-selected stratum has positive proper mass.  Hence it cannot
silently be treated as a full-mass residual tail event. -/
theorem closedDominant_mass_ne_one :
    jointLaw.toMeasure closedDominantEvent ≠ 1 := by
  rw [jointLaw_toMeasure, Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    pairLaw_closedDominant_mass]
  intro h
  have h' := ENNReal.coe_injective h
  norm_num at h'

end FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

open MeasureTheory ProbabilityTheory
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.ExchangeableFinite
open FKLimit.JointStoppedRegion
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.MarkovFactorization

/-- First-open numerator on the whole selected closed stratum. -/
lemma fromPair_preimage_closedFirst :
    fromPair ⁻¹' (closedDominantEvent ∩ firstEvent interiorOpenEvent) =
      {pairOC, pairOO} := by
  ext z
  change (ExteriorClosed (dominant z.1 z.2) ∧ z.1 ∈ interiorOpenEvent) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hclosed, hopen⟩
    have hc : ExteriorClosed z.1 ∧ ExteriorClosed z.2 :=
      sources_closed_of_join (z := fromPair z) rfl hclosed
    rcases eq_sourceOpen_or_sourceClosed_of_closed hc.1 with ha | ha <;>
      rcases eq_sourceOpen_or_sourceClosed_of_closed hc.2 with hb | hb
    · exact Or.inr (Prod.ext ha hb)
    · exact Or.inl (Prod.ext ha hb)
    · rw [ha] at hopen
      exact (sourceClosed_not_mem_interiorOpenEvent hopen).elim
    · rw [ha] at hopen
      exact (sourceClosed_not_mem_interiorOpenEvent hopen).elim
  · rintro (rfl | rfl)
    · exact ⟨exteriorClosed_fromPair sourceOpen_exteriorClosed sourceClosed_exteriorClosed,
        sourceOpen_mem_interiorOpenEvent⟩
    · exact ⟨exteriorClosed_fromPair sourceOpen_exteriorClosed sourceOpen_exteriorClosed,
        sourceOpen_mem_interiorOpenEvent⟩

/-- Second-open numerator on the whole selected closed stratum. -/
lemma fromPair_preimage_closedSecond :
    fromPair ⁻¹' (closedDominantEvent ∩ secondEvent interiorOpenEvent) =
      {pairOO, pairCO} := by
  ext z
  change (ExteriorClosed (dominant z.1 z.2) ∧ z.2 ∈ interiorOpenEvent) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hclosed, hopen⟩
    have hc : ExteriorClosed z.1 ∧ ExteriorClosed z.2 :=
      sources_closed_of_join (z := fromPair z) rfl hclosed
    rcases eq_sourceOpen_or_sourceClosed_of_closed hc.1 with ha | ha <;>
      rcases eq_sourceOpen_or_sourceClosed_of_closed hc.2 with hb | hb
    · exact Or.inl (Prod.ext ha hb)
    · rw [hb] at hopen
      exact (sourceClosed_not_mem_interiorOpenEvent hopen).elim
    · exact Or.inr (Prod.ext ha hb)
    · rw [hb] at hopen
      exact (sourceClosed_not_mem_interiorOpenEvent hopen).elim
  · rintro (rfl | rfl)
    · exact ⟨exteriorClosed_fromPair sourceOpen_exteriorClosed sourceOpen_exteriorClosed,
        sourceOpen_mem_interiorOpenEvent⟩
    · exact ⟨exteriorClosed_fromPair sourceClosed_exteriorClosed sourceOpen_exteriorClosed,
        sourceOpen_mem_interiorOpenEvent⟩

theorem pairLaw_closedFirst_mass :
    pairLaw.toMeasure (fromPair ⁻¹' (closedDominantEvent ∩ firstEvent interiorOpenEvent)) =
      ((1 / 9 : NNReal) : ℝ≥0∞) := by
  rw [fromPair_preimage_closedFirst, pmf_toMeasure_pair pairLaw pairOC_ne_pairOO,
    pairLaw_pairOC, pairLaw_pairOO]
  exact_mod_cast (show (1 / 27 : NNReal) + 2 / 27 = 1 / 9 by norm_num)

theorem pairLaw_closedSecond_mass :
    pairLaw.toMeasure (fromPair ⁻¹' (closedDominantEvent ∩ secondEvent interiorOpenEvent)) =
      ((1 / 9 : NNReal) : ℝ≥0∞) := by
  rw [fromPair_preimage_closedSecond, pmf_toMeasure_pair pairLaw pairOO_ne_pairCO,
    pairLaw_pairOO, pairLaw_pairCO]
  exact_mod_cast (show (2 / 27 : NNReal) + 1 / 27 = 1 / 9 by norm_num)

/-- The first joint numerator carries the second candidate's full selected
normalizer, not merely its open-outcome likelihood. -/
theorem pairLaw_closedFirst_mass_eq_weighted_likelihood :
    pairLaw.toMeasure (fromPair ⁻¹' (closedDominantEvent ∩ firstEvent interiorOpenEvent)) =
      firstSource.toMeasure (exteriorClosedEvent ∩ interiorOpenEvent) *
        secondSource.toMeasure exteriorClosedEvent := by
  rw [pairLaw_closedFirst_mass, firstSource_openLikelihood, secondSource_closedNormalizer]
  exact_mod_cast (show (1 / 9 : NNReal) = (2 / 9) * (1 / 2) by norm_num)

/-- The symmetric weighted-likelihood formula for the second candidate. -/
theorem pairLaw_closedSecond_mass_eq_weighted_likelihood :
    pairLaw.toMeasure (fromPair ⁻¹' (closedDominantEvent ∩ secondEvent interiorOpenEvent)) =
      firstSource.toMeasure exteriorClosedEvent *
        secondSource.toMeasure (exteriorClosedEvent ∩ interiorOpenEvent) := by
  rw [pairLaw_closedSecond_mass, firstSource_closedNormalizer, secondSource_openLikelihood]
  exact_mod_cast (show (1 / 9 : NNReal) = (1 / 3) * (1 / 3) by norm_num)

/-- Residual posterior after conditioning the actual joint law on the whole
closed stratum.  This is an integrated stratum identity, not a fixed-stage
average over the unselected coupling. -/
theorem jointLaw_closedFirst_posterior :
    jointLaw.toMeasure[firstEvent interiorOpenEvent | closedDominantEvent] =
      ((2 / 3 : NNReal) : ℝ≥0∞) := by
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete, jointLaw_toMeasure,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    pairLaw_closedDominant_mass, pairLaw_closedFirst_mass]
  have h : (((1 / 6 : NNReal))⁻¹ * (1 / 9 : NNReal) = 2 / 3) := by norm_num
  rw [← ENNReal.coe_inv (by norm_num : (1 / 6 : NNReal) ≠ 0), ← ENNReal.coe_mul]
  exact congrArg (fun r : NNReal ↦ (r : ℝ≥0∞)) h

/-- The second candidate has the same whole-closed-stratum posterior after
its own likelihood and normalizer have been used. -/
theorem jointLaw_closedSecond_posterior :
    jointLaw.toMeasure[secondEvent interiorOpenEvent | closedDominantEvent] =
      ((2 / 3 : NNReal) : ℝ≥0∞) := by
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete, jointLaw_toMeasure,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    pairLaw_closedDominant_mass, pairLaw_closedSecond_mass]
  have h : (((1 / 6 : NNReal))⁻¹ * (1 / 9 : NNReal) = 2 / 3) := by norm_num
  rw [← ENNReal.coe_inv (by norm_num : (1 / 6 : NNReal) ≠ 0), ← ENNReal.coe_mul]
  exact congrArg (fun r : NNReal ↦ (r : ℝ≥0∞)) h

/-- The other full-mask history on the closed stratum. -/
def closedHistory : Joint := (sourceClosed, ambientG.allClosed, ambientG.allClosed)

lemma history_pairCC : history region 1 (fromPair pairCC) = closedHistory := by
  have hf : region 1 (dominant sourceClosed sourceClosed) = Finset.univ := by
    rw [dominant_sourceClosed_sourceClosed]
    exact region_succ_eq_univ_of_closed sourceClosed_exteriorClosed 0
  apply Prod.ext
  · exact dominant_sourceClosed_sourceClosed
  · apply Prod.ext
    · change mask (region 1 (dominant sourceClosed sourceClosed)) sourceClosed =
        ambientG.allClosed
      funext e
      simp [hf, LabelledMultigraph.allClosed]
    · change mask (region 1 (dominant sourceClosed sourceClosed)) sourceClosed =
        ambientG.allClosed
      funext e
      simp [hf, LabelledMultigraph.allClosed]

/-- The full-mask closed history has exactly one independent pair. -/
lemma fromPair_preimage_closedHistory :
    fromPair ⁻¹' (historyFibre (history region 1) closedHistory) = {pairCC} := by
  ext z
  change history region 1 (fromPair z) = closedHistory ↔ z = pairCC
  constructor
  · intro hh
    have hdom : dominant z.1 z.2 = sourceClosed := congrArg (fun w : Joint ↦ w.1) hh
    have hc : ExteriorClosed z.1 ∧ ExteriorClosed z.2 :=
      sources_closed_of_join (z := fromPair z) rfl
        (by
          change ExteriorClosed (dominant z.1 z.2)
          rw [hdom]
          exact sourceClosed_exteriorClosed)
    rcases eq_sourceOpen_or_sourceClosed_of_closed hc.1 with ha | ha <;>
      rcases eq_sourceOpen_or_sourceClosed_of_closed hc.2 with hb | hb
    · rw [ha, hb, dominant_sourceOpen_sourceOpen] at hdom
      exact (sourceOpen_ne_sourceClosed hdom).elim
    · rw [ha, hb, dominant_sourceOpen_sourceClosed] at hdom
      exact (sourceOpen_ne_sourceClosed hdom).elim
    · rw [ha, hb, dominant_sourceClosed_sourceOpen] at hdom
      exact (sourceOpen_ne_sourceClosed hdom).elim
    · exact Prod.ext ha hb
  · rintro rfl
    exact history_pairCC

theorem pairLaw_closedHistory_mass :
    pairLaw.toMeasure (fromPair ⁻¹' (historyFibre (history region 1) closedHistory)) =
      ((1 / 54 : NNReal) : ℝ≥0∞) := by
  rw [fromPair_preimage_closedHistory,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton pairCC), pairLaw_pairCC]

end FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

open MeasureTheory ProbabilityTheory
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.ExchangeableFinite
open FKLimit.JointStoppedRegion
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.MarkovFactorization

lemma fromPair_preimage_closedHistory_first :
    fromPair ⁻¹' (historyFibre (history region 1) closedHistory ∩
      firstEvent interiorOpenEvent) = ∅ := by
  ext z
  change (history region 1 (fromPair z) = closedHistory ∧
    z.1 ∈ interiorOpenEvent) ↔ False
  constructor
  · rintro ⟨hh, hopen⟩
    have hz : z ∈ fromPair ⁻¹' (historyFibre (history region 1) closedHistory) := hh
    rw [fromPair_preimage_closedHistory, Set.mem_singleton_iff] at hz
    subst z
    exact sourceClosed_not_mem_interiorOpenEvent hopen
  · exact False.elim

lemma fromPair_preimage_closedHistory_second :
    fromPair ⁻¹' (historyFibre (history region 1) closedHistory ∩
      secondEvent interiorOpenEvent) = ∅ := by
  ext z
  change (history region 1 (fromPair z) = closedHistory ∧
    z.2 ∈ interiorOpenEvent) ↔ False
  constructor
  · rintro ⟨hh, hopen⟩
    have hz : z ∈ fromPair ⁻¹' (historyFibre (history region 1) closedHistory) := hh
    rw [fromPair_preimage_closedHistory, Set.mem_singleton_iff] at hz
    subst z
    exact sourceClosed_not_mem_interiorOpenEvent hopen
  · exact False.elim

/-- The closed full-mask history contributes zero to either open numerator. -/
theorem historyCond_closedFirst :
    historyCond jointLaw.toMeasure (history region 1) closedHistory
      (firstEvent interiorOpenEvent) = 0 := by
  rw [historyCond_apply jointLaw.toMeasure (measurable_history region measurable_region 1),
    jointLaw_toMeasure,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    fromPair_preimage_closedHistory_first, pairLaw_closedHistory_mass]
  simp

/-- The same zero contribution in the second candidate coordinate. -/
theorem historyCond_closedSecond :
    historyCond jointLaw.toMeasure (history region 1) closedHistory
      (secondEvent interiorOpenEvent) = 0 := by
  rw [historyCond_apply jointLaw.toMeasure (measurable_history region measurable_region 1),
    jointLaw_toMeasure,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    fromPair_preimage_closedHistory_second, pairLaw_closedHistory_mass]
  simp

/-- Second-open part of the open full-mask history. -/
lemma fromPair_preimage_openHistory_second :
    fromPair ⁻¹' (historyFibre (history region 1) openHistory ∩
      secondEvent interiorOpenEvent) = {pairOO, pairCO} := by
  ext z
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hzh, hza⟩
    have hz : history region 1 (fromPair z) = openHistory := hzh
    have hdom := congrArg (fun w : Joint ↦ w.1) hz
    rcases pair_eq_of_dominant_eq_sourceOpen hdom with rfl | rfl | rfl
    · exfalso
      exact sourceClosed_not_mem_interiorOpenEvent hza
    · left
      rfl
    · right
      rfl
  · rintro (rfl | rfl)
    · exact ⟨history_fromPair_eq_openHistory_of_dominant dominant_sourceOpen_sourceOpen,
        rfl⟩
    · exact ⟨history_fromPair_eq_openHistory_of_dominant dominant_sourceClosed_sourceOpen,
        rfl⟩

theorem pairLaw_openHistory_second_mass :
    pairLaw.toMeasure (fromPair ⁻¹' (historyFibre (history region 1) openHistory ∩
      secondEvent interiorOpenEvent)) = ((1 / 9 : NNReal) : ℝ≥0∞) := by
  rw [fromPair_preimage_openHistory_second, pmf_toMeasure_pair pairLaw pairOO_ne_pairCO,
    pairLaw_pairOO, pairLaw_pairCO]
  exact_mod_cast (show (2 / 27 : NNReal) + 1 / 27 = 1 / 9 by norm_num)

/-- The masked `3/4` value holds for the second coordinate as well. -/
theorem historyCond_openSecond :
    historyCond jointLaw.toMeasure (history region 1) openHistory
      (secondEvent interiorOpenEvent) = ((3 / 4 : NNReal) : ℝ≥0∞) := by
  rw [historyCond_apply jointLaw.toMeasure (measurable_history region measurable_region 1),
    jointLaw_toMeasure,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    pairLaw_openHistory_mass, pairLaw_openHistory_second_mass]
  have h : (((4 / 27 : NNReal))⁻¹ * (1 / 9 : NNReal) = 3 / 4) := by norm_num
  rw [← ENNReal.coe_inv (by norm_num : (4 / 27 : NNReal) ≠ 0), ← ENNReal.coe_mul]
  exact congrArg (fun r : NNReal ↦ (r : ℝ≥0∞)) h

/-- Exact stopping/selection correction: the open-history normalizer contains
both the first-open term and the closed-first/open-second cross term.  It is
therefore not either candidate's original closed-exterior normalizer. -/
theorem pairLaw_openHistory_mass_eq_selection_weights :
    pairLaw.toMeasure (fromPair ⁻¹' (historyFibre (history region 1) openHistory)) =
      firstSource.toMeasure (exteriorClosedEvent ∩ interiorOpenEvent) *
          secondSource.toMeasure exteriorClosedEvent +
        firstSource.toMeasure (exteriorClosedEvent ∩ interiorClosedEvent) *
          secondSource.toMeasure (exteriorClosedEvent ∩ interiorOpenEvent) := by
  rw [pairLaw_openHistory_mass, firstSource_openLikelihood, secondSource_closedNormalizer,
    firstSource_closedLikelihood, secondSource_openLikelihood]
  exact_mod_cast (show (4 / 27 : NNReal) =
    (2 / 9) * (1 / 2) + (1 / 9) * (1 / 3) by norm_num)

end FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

open MeasureTheory ProbabilityTheory
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.ExchangeableFinite
open FKLimit.JointStoppedRegion
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.MarkovFactorization

/-- On a closed dominant, every positive stage already masks the whole finite
edge set.  Thus the stopped histories are exactly stable, not merely
asymptotically cofinal. -/
lemma history_succ_eq_history_one_of_closed (n : ℕ) {z : Joint}
    (hz : ExteriorClosed z.2.2) :
    history region (n + 1) z = history region 1 z := by
  have hn : region (n + 1) z.2.2 = Finset.univ :=
    region_succ_eq_univ_of_closed hz n
  have h₀ : region (0 + 1) z.2.2 = Finset.univ :=
    region_succ_eq_univ_of_closed hz 0
  change (z.2.2, mask (region (n + 1) z.2.2) z.1,
      mask (region (n + 1) z.2.2) z.2.1) =
    (z.2.2, mask (region 1 z.2.2) z.1, mask (region 1 z.2.2) z.2.1)
  rw [hn]
  change (z.2.2, mask Finset.univ z.1, mask Finset.univ z.2.1) =
    (z.2.2, mask (region (0 + 1) z.2.2) z.1,
      mask (region (0 + 1) z.2.2) z.2.1)
  rw [h₀]

/-- A fibre whose retained dominant is closed is unchanged at every positive
stage.  This is the precise compatible-exhaustion fact on the selected event. -/
lemma historyFibre_succ_eq_one_of_first_closed (n : ℕ) (h : Joint)
    (hh : ExteriorClosed h.1) :
    historyFibre (history region (n + 1)) h = historyFibre (history region 1) h := by
  ext z
  change history region (n + 1) z = h ↔ history region 1 z = h
  constructor
  · intro hz
    have hzclosed : ExteriorClosed z.2.2 := by
      have hd := congrArg (fun w : Joint ↦ w.1) hz
      change z.2.2 = h.1 at hd
      rw [hd]
      exact hh
    rwa [history_succ_eq_history_one_of_closed n hzclosed] at hz
  · intro hz
    have hzclosed : ExteriorClosed z.2.2 := by
      have hd := congrArg (fun w : Joint ↦ w.1) hz
      change z.2.2 = h.1 at hd
      rw [hd]
      exact hh
    rw [history_succ_eq_history_one_of_closed n hzclosed]
    exact hz

/-- On the actual selected product support, the closed stratum is exactly the
disjoint collection of its open and closed full-mask histories. -/
theorem closed_stratum_history_partition (n : ℕ) :
    fromPair ⁻¹' closedDominantEvent =
      (fromPair ⁻¹' (historyFibre (history region (n + 1)) openHistory)) ∪
      (fromPair ⁻¹' (historyFibre (history region (n + 1)) closedHistory)) := by
  rw [historyFibre_succ_eq_one_of_first_closed n openHistory sourceOpen_exteriorClosed,
    historyFibre_succ_eq_one_of_first_closed n closedHistory sourceClosed_exteriorClosed,
    fromPair_preimage_closedDominant, fromPair_preimage_openHistory,
    fromPair_preimage_closedHistory]
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
  tauto

/-- The two selected history normalizers add up to the whole candidate-product
closed-stratum normalizer. -/
theorem closed_stratum_history_normalization :
    pairLaw.toMeasure (fromPair ⁻¹' (historyFibre (history region 1) openHistory)) +
        pairLaw.toMeasure (fromPair ⁻¹' (historyFibre (history region 1) closedHistory)) =
      pairLaw.toMeasure (fromPair ⁻¹' closedDominantEvent) := by
  rw [pairLaw_openHistory_mass, pairLaw_closedHistory_mass, pairLaw_closedDominant_mass]
  exact_mod_cast (show (4 / 27 : NNReal) + 1 / 54 = 1 / 6 by norm_num)

end FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

open MeasureTheory ProbabilityTheory
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.ExchangeableFinite
open FKLimit.JointStoppedRegion
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.MarkovFactorization

lemma historyCond_succ_eq_one_of_first_closed (n : ℕ) (h : Joint)
    (hh : ExteriorClosed h.1) (A : Set Joint) :
    historyCond jointLaw.toMeasure (history region (n + 1)) h A =
      historyCond jointLaw.toMeasure (history region 1) h A := by
  unfold historyCond
  rw [historyFibre_succ_eq_one_of_first_closed n h hh]

theorem historyCond_openFirst_succ (n : ℕ) :
    historyCond jointLaw.toMeasure (history region (n + 1)) openHistory
      (firstEvent interiorOpenEvent) = ((3 / 4 : NNReal) : ℝ≥0∞) := by
  rw [historyCond_succ_eq_one_of_first_closed n openHistory sourceOpen_exteriorClosed,
    historyCond_openFirst]

theorem historyCond_openSecond_succ (n : ℕ) :
    historyCond jointLaw.toMeasure (history region (n + 1)) openHistory
      (secondEvent interiorOpenEvent) = ((3 / 4 : NNReal) : ℝ≥0∞) := by
  rw [historyCond_succ_eq_one_of_first_closed n openHistory sourceOpen_exteriorClosed,
    historyCond_openSecond]

theorem historyCond_closedFirst_succ (n : ℕ) :
    historyCond jointLaw.toMeasure (history region (n + 1)) closedHistory
      (firstEvent interiorOpenEvent) = 0 := by
  rw [historyCond_succ_eq_one_of_first_closed n closedHistory sourceClosed_exteriorClosed,
    historyCond_closedFirst]

theorem historyCond_closedSecond_succ (n : ℕ) :
    historyCond jointLaw.toMeasure (history region (n + 1)) closedHistory
      (secondEvent interiorOpenEvent) = 0 := by
  rw [historyCond_succ_eq_one_of_first_closed n closedHistory sourceClosed_exteriorClosed,
    historyCond_closedSecond]

/-- **Selected residual weighted-average identity, first candidate.**  At
 every positive stage, the two genuine history conditionals are averaged with
 their own selected-stratum probabilities.  The result is the whole-closed-
 stratum posterior.  No fixed-stage average over the open-exterior stratum is
 used. -/
theorem history_weighted_residual_first (n : ℕ) :
    (pairLaw.toMeasure (fromPair ⁻¹' closedDominantEvent))⁻¹ *
          pairLaw.toMeasure
            (fromPair ⁻¹' (historyFibre (history region (n + 1)) openHistory)) *
        historyCond jointLaw.toMeasure (history region (n + 1)) openHistory
          (firstEvent interiorOpenEvent) +
      (pairLaw.toMeasure (fromPair ⁻¹' closedDominantEvent))⁻¹ *
          pairLaw.toMeasure
            (fromPair ⁻¹' (historyFibre (history region (n + 1)) closedHistory)) *
        historyCond jointLaw.toMeasure (history region (n + 1)) closedHistory
          (firstEvent interiorOpenEvent) =
    jointLaw.toMeasure[firstEvent interiorOpenEvent | closedDominantEvent] := by
  rw [historyCond_openFirst_succ, historyCond_closedFirst_succ,
    historyFibre_succ_eq_one_of_first_closed n openHistory sourceOpen_exteriorClosed,
    historyFibre_succ_eq_one_of_first_closed n closedHistory sourceClosed_exteriorClosed,
    pairLaw_openHistory_mass, pairLaw_closedHistory_mass, pairLaw_closedDominant_mass,
    jointLaw_closedFirst_posterior]
  have h : (((1 / 6 : NNReal))⁻¹ * (4 / 27) * (3 / 4) +
      ((1 / 6 : NNReal))⁻¹ * (1 / 54) * 0 = 2 / 3) := by norm_num
  have hc := congrArg (fun r : NNReal ↦ (r : ℝ≥0∞)) h
  simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_zero,
    ENNReal.coe_inv (by norm_num : (1 / 6 : NNReal) ≠ 0)] using hc

/-- The same exact residual identity for the second candidate. -/
theorem history_weighted_residual_second (n : ℕ) :
    (pairLaw.toMeasure (fromPair ⁻¹' closedDominantEvent))⁻¹ *
          pairLaw.toMeasure
            (fromPair ⁻¹' (historyFibre (history region (n + 1)) openHistory)) *
        historyCond jointLaw.toMeasure (history region (n + 1)) openHistory
          (secondEvent interiorOpenEvent) +
      (pairLaw.toMeasure (fromPair ⁻¹' closedDominantEvent))⁻¹ *
          pairLaw.toMeasure
            (fromPair ⁻¹' (historyFibre (history region (n + 1)) closedHistory)) *
        historyCond jointLaw.toMeasure (history region (n + 1)) closedHistory
          (secondEvent interiorOpenEvent) =
    jointLaw.toMeasure[secondEvent interiorOpenEvent | closedDominantEvent] := by
  rw [historyCond_openSecond_succ, historyCond_closedSecond_succ,
    historyFibre_succ_eq_one_of_first_closed n openHistory sourceOpen_exteriorClosed,
    historyFibre_succ_eq_one_of_first_closed n closedHistory sourceClosed_exteriorClosed,
    pairLaw_openHistory_mass, pairLaw_closedHistory_mass, pairLaw_closedDominant_mass,
    jointLaw_closedSecond_posterior]
  have h : (((1 / 6 : NNReal))⁻¹ * (4 / 27) * (3 / 4) +
      ((1 / 6 : NNReal))⁻¹ * (1 / 54) * 0 = 2 / 3) := by norm_num
  have hc := congrArg (fun r : NNReal ↦ (r : ℝ≥0∞)) h
  simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_zero,
    ENNReal.coe_inv (by norm_num : (1 / 6 : NNReal) ≠ 0)] using hc

/-- The individual open-history value is strictly different from the selected
residual marginal.  The correction is averaging over closedHistory as well. -/
theorem openHistory_value_ne_residual_posterior :
    historyCond jointLaw.toMeasure (history region 1) openHistory
        (firstEvent interiorOpenEvent) ≠
      jointLaw.toMeasure[firstEvent interiorOpenEvent | closedDominantEvent] := by
  rw [historyCond_openFirst, jointLaw_closedFirst_posterior]
  intro h
  have h' := ENNReal.coe_injective h
  norm_num at h'

end FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

open MeasureTheory ProbabilityTheory
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.ExchangeableFinite
open FKLimit.JointStoppedRegion
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.MarkovFactorization

/-- The actual locus where the chosen random regions fail cofinality. -/
def noncofinalEvent : Set Joint :=
  {z | ¬ (∀ K : Finset ambientG.Edge, ∃ n, K ⊆ region n z.2.2)}

/-- Noncofinality is exactly the open-exterior complement of the selected
closed stratum; no positive-mass failure is discarded by definition. -/
theorem noncofinalEvent_eq_closedDominant_compl :
    noncofinalEvent = closedDominantEventᶜ := by
  ext z
  change (¬ (∀ K : Finset ambientG.Edge, ∃ n, K ⊆ region n z.2.2)) ↔
    ¬ ExteriorClosed z.2.2
  constructor
  · intro hn hc
    apply hn
    intro K
    exact cofinal_region_of_closed hc K
  · intro hc
    exact not_cofinal_region_of_not_closed hc

theorem jointLaw_closedDominant_mass :
    jointLaw.toMeasure closedDominantEvent = ((1 / 6 : NNReal) : ℝ≥0∞) := by
  rw [jointLaw_toMeasure, Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    pairLaw_closedDominant_mass]

/-- The noncofinal complement has exact positive mass `5/6`.  Therefore the
closed residual theorem above cannot be extended to the original coupling by
an almost-sure-cofinality assertion. -/
theorem jointLaw_noncofinal_mass :
    jointLaw.toMeasure noncofinalEvent = ((5 / 6 : NNReal) : ℝ≥0∞) := by
  rw [noncofinalEvent_eq_closedDominant_compl,
    measure_compl MeasurableSet.of_discrete (measure_ne_top _ _),
    jointLaw_closedDominant_mass]
  simp only [measure_univ]
  have hs : (5 / 6 : NNReal) + 1 / 6 = 1 := by norm_num
  have h : (1 : NNReal) - 1 / 6 = 5 / 6 := by
    calc
      (1 : NNReal) - 1 / 6 = ((5 / 6 : NNReal) + 1 / 6) - 1 / 6 := by rw [hs]
      _ = 5 / 6 := by simp
  have hc := congrArg (fun r : NNReal ↦ (r : ℝ≥0∞)) h
  simpa only [ENNReal.coe_one, ENNReal.coe_sub] using hc

/-- Whole-stratum conditional agreement of the two selected posteriors. -/
theorem closed_selected_posterior_agreement :
    jointLaw.toMeasure[firstEvent interiorOpenEvent | closedDominantEvent] =
      jointLaw.toMeasure[secondEvent interiorOpenEvent | closedDominantEvent] := by
  rw [jointLaw_closedFirst_posterior, jointLaw_closedSecond_posterior]

/-- The selected residual equality does not recover equality of the original
marginals.  Any general reverse-limit use therefore still needs a tail/full-
mass step, which is false on this deliberately noncofinal complement. -/
theorem closed_selection_does_not_imply_source_equality :
    firstSource ≠ secondSource ∧
      jointLaw.toMeasure[firstEvent interiorOpenEvent | closedDominantEvent] =
        jointLaw.toMeasure[secondEvent interiorOpenEvent | closedDominantEvent] := by
  exact ⟨firstSource_ne_secondSource, closed_selected_posterior_agreement⟩

end FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

/-! ## Complete type and axiom audit -/

-- 01. Type and axioms of `exteriorClosedEvent`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.exteriorClosedEvent
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.exteriorClosedEvent

-- 02. Type and axioms of `closedDominantEvent`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.closedDominantEvent
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.closedDominantEvent

-- 03. Type and axioms of `interiorClosedEvent`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.interiorClosedEvent
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.interiorClosedEvent

-- 04. Type and axioms of `pairCC`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairCC
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairCC

-- 05. Type and axioms of `sourceOpen_mem_interiorOpenEvent`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceOpen_mem_interiorOpenEvent
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceOpen_mem_interiorOpenEvent

-- 06. Type and axioms of `sourceClosed_mem_interiorClosedEvent`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceClosed_mem_interiorClosedEvent
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceClosed_mem_interiorClosedEvent

-- 07. Type and axioms of `sourceClosed_not_mem_interiorOpenEvent`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceClosed_not_mem_interiorOpenEvent
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceClosed_not_mem_interiorOpenEvent

-- 08. Type and axioms of `sourceOpen_not_mem_interiorClosedEvent`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceOpen_not_mem_interiorClosedEvent
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceOpen_not_mem_interiorClosedEvent

-- 09. Type and axioms of `exteriorClosedEvent_eq_pair`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.exteriorClosedEvent_eq_pair
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.exteriorClosedEvent_eq_pair

-- 10. Type and axioms of `exteriorClosed_inter_interiorOpen`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.exteriorClosed_inter_interiorOpen
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.exteriorClosed_inter_interiorOpen

-- 11. Type and axioms of `exteriorClosed_inter_interiorClosed`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.exteriorClosed_inter_interiorClosed
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.exteriorClosed_inter_interiorClosed

-- 12. Type and axioms of `firstSource_closedNormalizer`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.firstSource_closedNormalizer
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.firstSource_closedNormalizer

-- 13. Type and axioms of `secondSource_closedNormalizer`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.secondSource_closedNormalizer
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.secondSource_closedNormalizer

-- 14. Type and axioms of `firstSource_openLikelihood`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.firstSource_openLikelihood
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.firstSource_openLikelihood

-- 15. Type and axioms of `secondSource_openLikelihood`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.secondSource_openLikelihood
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.secondSource_openLikelihood

-- 16. Type and axioms of `firstSource_closedLikelihood`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.firstSource_closedLikelihood
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.firstSource_closedLikelihood

-- 17. Type and axioms of `secondSource_closedLikelihood`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.secondSource_closedLikelihood
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.secondSource_closedLikelihood

-- 18. Type and axioms of `firstSource_interiorOpen_posterior`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.firstSource_interiorOpen_posterior
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.firstSource_interiorOpen_posterior

-- 19. Type and axioms of `secondSource_interiorOpen_posterior`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.secondSource_interiorOpen_posterior
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.secondSource_interiorOpen_posterior

-- 20. Type and axioms of `closed_posterior_cross_balance`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.closed_posterior_cross_balance
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.closed_posterior_cross_balance

-- 21. Type and axioms of `pairOO_ne_pairCC`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairOO_ne_pairCC
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairOO_ne_pairCC

-- 22. Type and axioms of `pairOC_ne_pairCC`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairOC_ne_pairCC
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairOC_ne_pairCC

-- 23. Type and axioms of `pairCO_ne_pairCC`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairCO_ne_pairCC
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairCO_ne_pairCC

-- 24. Type and axioms of `pairCC_ne_pairOO`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairCC_ne_pairOO
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairCC_ne_pairOO

-- 25. Type and axioms of `pairCC_ne_pairOC`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairCC_ne_pairOC
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairCC_ne_pairOC

-- 26. Type and axioms of `pairCC_ne_pairCO`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairCC_ne_pairCO
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairCC_ne_pairCO

-- 27. Type and axioms of `pmf_toMeasure_quad`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pmf_toMeasure_quad
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pmf_toMeasure_quad

-- 28. Type and axioms of `dominant_sourceClosed_sourceClosed`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.dominant_sourceClosed_sourceClosed
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.dominant_sourceClosed_sourceClosed

-- 29. Type and axioms of `fromPair_preimage_closedDominant`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.fromPair_preimage_closedDominant
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.fromPair_preimage_closedDominant

-- 30. Type and axioms of `pairLaw_pairCC`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_pairCC
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_pairCC

-- 31. Type and axioms of `pairLaw_closedDominant_mass`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_closedDominant_mass
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_closedDominant_mass

-- 32. Type and axioms of `pairLaw_closedDominant_mass_eq_normalizers`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_closedDominant_mass_eq_normalizers
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_closedDominant_mass_eq_normalizers

-- 33. Type and axioms of `closedDominant_mass_ne_one`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.closedDominant_mass_ne_one
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.closedDominant_mass_ne_one

-- 34. Type and axioms of `fromPair_preimage_closedFirst`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.fromPair_preimage_closedFirst
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.fromPair_preimage_closedFirst

-- 35. Type and axioms of `fromPair_preimage_closedSecond`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.fromPair_preimage_closedSecond
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.fromPair_preimage_closedSecond

-- 36. Type and axioms of `pairLaw_closedFirst_mass`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_closedFirst_mass
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_closedFirst_mass

-- 37. Type and axioms of `pairLaw_closedSecond_mass`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_closedSecond_mass
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_closedSecond_mass

-- 38. Type and axioms of `pairLaw_closedFirst_mass_eq_weighted_likelihood`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_closedFirst_mass_eq_weighted_likelihood
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_closedFirst_mass_eq_weighted_likelihood

-- 39. Type and axioms of `pairLaw_closedSecond_mass_eq_weighted_likelihood`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_closedSecond_mass_eq_weighted_likelihood
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_closedSecond_mass_eq_weighted_likelihood

-- 40. Type and axioms of `jointLaw_closedFirst_posterior`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.jointLaw_closedFirst_posterior
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.jointLaw_closedFirst_posterior

-- 41. Type and axioms of `jointLaw_closedSecond_posterior`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.jointLaw_closedSecond_posterior
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.jointLaw_closedSecond_posterior

-- 42. Type and axioms of `closedHistory`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.closedHistory
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.closedHistory

-- 43. Type and axioms of `history_pairCC`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.history_pairCC
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.history_pairCC

-- 44. Type and axioms of `fromPair_preimage_closedHistory`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.fromPair_preimage_closedHistory
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.fromPair_preimage_closedHistory

-- 45. Type and axioms of `pairLaw_closedHistory_mass`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_closedHistory_mass
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_closedHistory_mass

-- 46. Type and axioms of `fromPair_preimage_closedHistory_first`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.fromPair_preimage_closedHistory_first
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.fromPair_preimage_closedHistory_first

-- 47. Type and axioms of `fromPair_preimage_closedHistory_second`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.fromPair_preimage_closedHistory_second
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.fromPair_preimage_closedHistory_second

-- 48. Type and axioms of `historyCond_closedFirst`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyCond_closedFirst
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyCond_closedFirst

-- 49. Type and axioms of `historyCond_closedSecond`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyCond_closedSecond
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyCond_closedSecond

-- 50. Type and axioms of `fromPair_preimage_openHistory_second`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.fromPair_preimage_openHistory_second
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.fromPair_preimage_openHistory_second

-- 51. Type and axioms of `pairLaw_openHistory_second_mass`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_openHistory_second_mass
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_openHistory_second_mass

-- 52. Type and axioms of `historyCond_openSecond`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyCond_openSecond
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyCond_openSecond

-- 53. Type and axioms of `pairLaw_openHistory_mass_eq_selection_weights`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_openHistory_mass_eq_selection_weights
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_openHistory_mass_eq_selection_weights

-- 54. Type and axioms of `history_succ_eq_history_one_of_closed`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.history_succ_eq_history_one_of_closed
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.history_succ_eq_history_one_of_closed

-- 55. Type and axioms of `historyFibre_succ_eq_one_of_first_closed`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyFibre_succ_eq_one_of_first_closed
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyFibre_succ_eq_one_of_first_closed

-- 56. Type and axioms of `closed_stratum_history_partition`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.closed_stratum_history_partition
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.closed_stratum_history_partition

-- 57. Type and axioms of `closed_stratum_history_normalization`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.closed_stratum_history_normalization
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.closed_stratum_history_normalization

-- 58. Type and axioms of `historyCond_succ_eq_one_of_first_closed`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyCond_succ_eq_one_of_first_closed
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyCond_succ_eq_one_of_first_closed

-- 59. Type and axioms of `historyCond_openFirst_succ`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyCond_openFirst_succ
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyCond_openFirst_succ

-- 60. Type and axioms of `historyCond_openSecond_succ`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyCond_openSecond_succ
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyCond_openSecond_succ

-- 61. Type and axioms of `historyCond_closedFirst_succ`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyCond_closedFirst_succ
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyCond_closedFirst_succ

-- 62. Type and axioms of `historyCond_closedSecond_succ`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyCond_closedSecond_succ
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyCond_closedSecond_succ

-- 63. Type and axioms of `history_weighted_residual_first`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.history_weighted_residual_first
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.history_weighted_residual_first

-- 64. Type and axioms of `history_weighted_residual_second`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.history_weighted_residual_second
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.history_weighted_residual_second

-- 65. Type and axioms of `openHistory_value_ne_residual_posterior`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.openHistory_value_ne_residual_posterior
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.openHistory_value_ne_residual_posterior

-- 66. Type and axioms of `noncofinalEvent`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.noncofinalEvent
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.noncofinalEvent

-- 67. Type and axioms of `noncofinalEvent_eq_closedDominant_compl`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.noncofinalEvent_eq_closedDominant_compl
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.noncofinalEvent_eq_closedDominant_compl

-- 68. Type and axioms of `jointLaw_closedDominant_mass`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.jointLaw_closedDominant_mass
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.jointLaw_closedDominant_mass

-- 69. Type and axioms of `jointLaw_noncofinal_mass`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.jointLaw_noncofinal_mass
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.jointLaw_noncofinal_mass

-- 70. Type and axioms of `closed_selected_posterior_agreement`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.closed_selected_posterior_agreement
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.closed_selected_posterior_agreement

-- 71. Type and axioms of `closed_selection_does_not_imply_source_equality`.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.closed_selection_does_not_imply_source_equality
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.closed_selection_does_not_imply_source_equality
