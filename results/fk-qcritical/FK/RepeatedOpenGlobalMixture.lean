import FK.RepeatedOpenStoppedHistory
import FK.ProjectiveExteriorObstruction

/-!
# The complete stopped first-open mixture

The positive first-open fibres of `RepeatedOpenProjective.commonMeasure` form a
measurable partition of its full-mass `anyOpenEvent`.  This module sums their
raw restrictions, after tagging the stopping index, padding the finite history,
and retaining the restarted base and future.  No value or probability law is
assigned to the null all-closed fibre.

On fibre `n`, the normalized tagged observation is the product of a point mass
at `n`, an explicit normalized padded history, and the original `commonMeasure`.
The global law is the raw-mass weighted sum of these products.  Thus renewal is
an identity for the complete stopped law, not merely a separate assertion for
each `n`.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture

open FK FK.Finite FK.Finite.LabelledMultigraph
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.DependentMixture
open FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample
open FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent
open FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective
open FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory
open FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.ExteriorObstruction
open FK.Finite.MarkovFactorization

/-- The first-open events are pairwise disjoint. -/
lemma pairwise_disjoint_firstOpenEvent :
    Pairwise (fun m n : ℕ => Disjoint (firstOpenEvent m) (firstOpenEvent n)) := by
  intro m n hmn
  apply Set.disjoint_left.mpr
  intro z hzm hzn
  have hmclosed : ∀ k < m, z.2 k ∈ closedPairEvent := hzm.1
  have hnopen : PairOpen (z.2 n) := hzn.2
  by_cases hmn' : m < n
  · exact (pairOpen_iff_not_closed (z.2 m)).mp hzm.2 (hzn.1 m hmn')
  · exact (pairOpen_iff_not_closed (z.2 n)).mp hzn.2 (hzm.1 n (Nat.lt_of_le_of_ne
      (Nat.le_of_not_gt hmn') (Ne.symm hmn)))

/-- The first-open strata exactly cover the any-open event. -/
lemma iUnion_firstOpenEvent : (⋃ n, firstOpenEvent n) = anyOpenEvent := by
  ext z
  constructor
  · intro hz
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
    exact ⟨n, hn.2⟩
  · rintro ⟨n, hn⟩
    have hex : ∃ k, PairOpen (z.2 k) := ⟨n, hn⟩
    let N := Nat.find hex
    have hNopen : PairOpen (z.2 N) := Nat.find_spec hex
    have hNclosed : ∀ k < N, z.2 k ∈ closedPairEvent := by
      intro k hk
      by_contra hopen
      exact Nat.find_min hex hk ((pairOpen_iff_not_closed (z.2 k)).mpr hopen)
    exact Set.mem_iUnion.mpr ⟨N, hNclosed, hNopen⟩

/-- The raw first-open restrictions reconstruct the original common law. -/
theorem sum_firstOpen_restrictions :
    Measure.sum (fun n => commonMeasure.restrict (firstOpenEvent n)) = commonMeasure := by
  rw [← Measure.restrict_iUnion pairwise_disjoint_firstOpenEvent
    measurableSet_firstOpenEvent, iUnion_firstOpenEvent]
  apply Measure.restrict_eq_self_of_ae_mem
  exact (ae_mem_iff_measure_eq measurableSet_anyOpenEvent.nullMeasurableSet).mpr
    (by simpa using commonMeasure_anyOpenEvent)

/-- Their unnormalized weights sum to one. -/
theorem tsum_firstOpen_mass :
    (∑' n, commonMeasure (firstOpenEvent n)) = 1 := by
  have h := congrArg (fun μ : Measure (Base × LeftInfinite) => μ Set.univ)
    sum_firstOpen_restrictions
  simpa only [Measure.sum_apply _ MeasurableSet.univ, Measure.restrict_apply
    MeasurableSet.univ, Set.univ_inter, measure_univ] using h

/-- The exact geometric weights sum to one. -/
theorem tsum_geometric_firstOpen_weight :
    (∑' n : ℕ, ((1 / 9 : NNReal) : ℝ≥0∞) ^ n * (8 / 9 : ℝ≥0∞)) = 1 := by
  rw [← tsum_firstOpen_mass]
  apply tsum_congr
  intro n
  exact (commonMeasure_firstOpenEvent n).symm

/-- A finite history is padded by the closed pair after its terminal index. -/
def paddedPrefix (n : ℕ) (u : Fin (n + 1) → LeftPair) : LeftInfinite :=
  fun k => if h : k ≤ n then u ⟨k, Nat.lt_succ_of_le h⟩ else closedPair

lemma measurable_paddedPrefix (n : ℕ) : Measurable (paddedPrefix n) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k ≤ n
  · simpa only [paddedPrefix, hk, ↓reduceDIte] using
      (measurable_pi_apply (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)))
  · simp [paddedPrefix, hk]

/-- The finite history padded on the original common space. -/
def paddedHistory (n : ℕ) (z : Base × LeftInfinite) : LeftInfinite :=
  fun k => if k ≤ n then z.2 k else closedPair

lemma paddedHistory_eq_comp (n : ℕ) :
    paddedHistory n = paddedPrefix n ∘
    FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.history (n + 1) := by
  funext z k
  by_cases hk : k ≤ n
  · simp only [paddedHistory, paddedPrefix, Function.comp_apply,
      FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.history,
      FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.leftPrefix,
      hk, ↓reduceIte, ↓reduceDIte]
  · simp [paddedHistory, paddedPrefix, hk]

lemma measurable_paddedHistory (n : ℕ) : Measurable (paddedHistory n) := by
  rw [paddedHistory_eq_comp]
  exact (measurable_paddedPrefix n).comp
    (FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.measurable_history
      (n + 1))

/-- The normalized explicit finite history law on the `n`th first-open fibre. -/
noncomputable def firstOpenHistoryLaw (n : ℕ) : Measure (Fin (n + 1) → LeftPair) :=
  Measure.pi (fun i : Fin (n + 1) =>
    if (i : ℕ) < n then Measure.dirac closedPair else openPairLaw)

instance (n : ℕ) : IsProbabilityMeasure (firstOpenHistoryLaw n) := by
  unfold firstOpenHistoryLaw
  infer_instance

/-- The same normalized law after padding to a common infinite-history space. -/
noncomputable def paddedFirstOpenLaw (n : ℕ) : Measure LeftInfinite :=
  Measure.map (paddedPrefix n) (firstOpenHistoryLaw n)

instance (n : ℕ) : IsProbabilityMeasure (paddedFirstOpenLaw n) := by
  unfold paddedFirstOpenLaw
  infer_instance

/-- Combined normalized finite-history/restart product on a first-open fibre. -/
theorem map_historyRestart_cond_firstOpenEvent (n : ℕ) :
    Measure.map (historyRestart (n + 1)) (commonMeasure[|firstOpenEvent n]) =
      (firstOpenHistoryLaw n).prod commonMeasure := by
  rw [← history_preimage_firstOpenPrefix n,
    map_historyRestart_cond (n + 1) (firstOpenPrefix n)
      (measurableSet_firstOpenPrefix n), cond_firstOpenPrefix]
  rfl

/-- The common output space carries the stopping tag, padded history, and restart. -/
abbrev GlobalStoppedObservation := ℕ × (LeftInfinite × (Base × LeftInfinite))

/-- Observe the complete stopped process on its `n`th positive fibre. -/
def stoppedObservation (n : ℕ) (z : Base × LeftInfinite) : GlobalStoppedObservation :=
  (n, (paddedHistory n z, restart (n + 1) z))

lemma measurable_stoppedObservation (n : ℕ) : Measurable (stoppedObservation n) := by
  exact measurable_const.prodMk
    ((measurable_paddedHistory n).prodMk (measurable_restart (n + 1)))

/-- On every positive first-open fibre, the tagged, padded stopped observation
is exactly the normalized point-mass/history/restart product. -/
theorem map_stoppedObservation_cond_firstOpenEvent (n : ℕ) :
    Measure.map (stoppedObservation n) (commonMeasure[|firstOpenEvent n]) =
      (Measure.dirac n).prod ((paddedFirstOpenLaw n).prod commonMeasure) := by
  let F : ((Fin (n + 1) → LeftPair) × (Base × LeftInfinite)) →
      (LeftInfinite × (Base × LeftInfinite)) := Prod.map (paddedPrefix n) id
  let G : (LeftInfinite × (Base × LeftInfinite)) → GlobalStoppedObservation := Prod.mk n
  have hF : Measurable F := (measurable_paddedPrefix n).prodMap measurable_id
  have hG : Measurable G := measurable_prodMk_left
  have hfactor : stoppedObservation n = G ∘ (F ∘
      FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.historyRestart
        (n + 1)) := by
    rfl
  calc
    Measure.map (stoppedObservation n) (commonMeasure[|firstOpenEvent n]) =
        Measure.map (G ∘ (F ∘
          FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.historyRestart
            (n + 1))) (commonMeasure[|firstOpenEvent n]) := by rw [hfactor]
    _ = Measure.map G (Measure.map (F ∘
          FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.historyRestart
            (n + 1)) (commonMeasure[|firstOpenEvent n])) :=
      (Measure.map_map hG (hF.comp
        (FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.measurable_historyRestart
          (n + 1)))).symm
    _ = Measure.map G (Measure.map F (Measure.map
          (FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.historyRestart
            (n + 1)) (commonMeasure[|firstOpenEvent n]))) := by
      rw [← Measure.map_map hF
        (FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.measurable_historyRestart
          (n + 1))]
    _ = Measure.map G (Measure.map F ((firstOpenHistoryLaw n).prod commonMeasure)) := by
      rw [map_historyRestart_cond_firstOpenEvent]
    _ = Measure.map G ((paddedFirstOpenLaw n).prod commonMeasure) := by
      congr 1
      dsimp [F, paddedFirstOpenLaw]
      rw [← Measure.map_prod_map (firstOpenHistoryLaw n) commonMeasure
        (measurable_paddedPrefix n) measurable_id, Measure.map_id]
    _ = (Measure.dirac n).prod ((paddedFirstOpenLaw n).prod commonMeasure) :=
      (Measure.dirac_prod n).symm

/-- Sum all positive raw first-open fibres in the one tagged observation space. -/
noncomputable def globalStoppedLaw : Measure GlobalStoppedObservation :=
  Measure.sum (fun n => Measure.map (stoppedObservation n)
    (commonMeasure.restrict (firstOpenEvent n)))

/-- Every normalized fibre term, weighted by its actual raw mass, is the
corresponding raw restricted term in `globalStoppedLaw`. -/
lemma weighted_normalized_term (n : ℕ) :
    commonMeasure (firstOpenEvent n) •
        Measure.map (stoppedObservation n) (commonMeasure[|firstOpenEvent n]) =
      Measure.map (stoppedObservation n) (commonMeasure.restrict (firstOpenEvent n)) := by
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul _ (measurable_stoppedObservation n).aemeasurable,
    smul_smul]
  have hmass : commonMeasure (firstOpenEvent n) ≠ 0 := by
    rw [commonMeasure_firstOpenEvent]
    have h₁ : (((1 / 9 : NNReal) : ℝ≥0∞) ^ n) ≠ 0 := by positivity
    have h₂ : (8 / 9 : ℝ≥0∞) ≠ 0 := by norm_num
    exact mul_ne_zero h₁ h₂
  rw [ENNReal.mul_inv_cancel hmass (measure_ne_top _ _), one_smul]

/-- **Complete stopped mixture/product/renewal formula.**  The weights are the
actual unnormalised first-open masses, and every normalized factor is a
probability measure. -/
theorem globalStoppedLaw_eq_weighted_products :
    globalStoppedLaw = Measure.sum (fun n => commonMeasure (firstOpenEvent n) •
      ((Measure.dirac n).prod ((paddedFirstOpenLaw n).prod commonMeasure))) := by
  unfold globalStoppedLaw
  congr 1
  funext n
  rw [← map_stoppedObservation_cond_firstOpenEvent, weighted_normalized_term]


/-- The complete raw first-open mixture is a probability measure. -/
instance globalStoppedLaw_isProbabilityMeasure : IsProbabilityMeasure globalStoppedLaw := by
  constructor
  rw [globalStoppedLaw_eq_weighted_products]
  simp only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  exact tsum_firstOpen_mass

/-- Forget the stopping tag and stopped history, retaining the restart. -/
def restartedObservation (o : GlobalStoppedObservation) : Base × LeftInfinite := o.2.2

lemma measurable_restartedObservation : Measurable restartedObservation :=
  measurable_snd.comp measurable_snd

/-- On a normalized fibre, projection of the explicit product to its restart
returns `commonMeasure`. -/
lemma map_restartedObservation_fibre (n : ℕ) :
    Measure.map restartedObservation
      ((Measure.dirac n).prod ((paddedFirstOpenLaw n).prod commonMeasure)) = commonMeasure := by
  change Measure.map (Prod.snd ∘ Prod.snd)
    ((Measure.dirac n).prod ((paddedFirstOpenLaw n).prod commonMeasure)) = commonMeasure
  rw [← Measure.map_map measurable_snd measurable_snd]
  simp [Measure.map_snd_prod]

/-- **Global stopped renewal.**  Averaging over every first-open stratum still
leaves exactly the original projective base/future law. -/
theorem map_restartedObservation_globalStoppedLaw :
    Measure.map restartedObservation globalStoppedLaw = commonMeasure := by
  rw [globalStoppedLaw_eq_weighted_products,
    Measure.map_sum measurable_restartedObservation.aemeasurable]
  ext A hA
  rw [Measure.sum_apply _ hA]
  simp_rw [Measure.map_smul _ measurable_restartedObservation.aemeasurable,
    Measure.smul_apply, smul_eq_mul, map_restartedObservation_fibre]
  rw [ENNReal.tsum_mul_right, tsum_firstOpen_mass, one_mul]

/-- The first-open stopping index carried by the global observation. -/
def stopIndex (o : GlobalStoppedObservation) : ℕ := o.1

lemma measurable_stopIndex : Measurable stopIndex := measurable_fst

/-- The complete stopping-time law is the actual geometric mixture of point
masses; in particular there is no extra atom on an all-closed residual. -/
theorem map_stopIndex_globalStoppedLaw :
    Measure.map stopIndex globalStoppedLaw =
      Measure.sum (fun n => commonMeasure (firstOpenEvent n) • Measure.dirac n) := by
  rw [globalStoppedLaw_eq_weighted_products, Measure.map_sum measurable_stopIndex.aemeasurable]
  congr 1
  funext n
  rw [Measure.map_smul _ measurable_stopIndex.aemeasurable]
  congr 1
  change Measure.map Prod.fst
    ((Measure.dirac n).prod ((paddedFirstOpenLaw n).prod commonMeasure)) = Measure.dirac n
  rw [Measure.map_fst_prod, measure_univ, one_smul]




/-- The global observation event fixing its first-open index is measurable. -/
lemma measurableSet_stopIndex_eq (n : ℕ) :
    MeasurableSet (stopIndex ⁻¹' {n}) :=
  (measurableSet_singleton n).preimage measurable_stopIndex

/-- Slicing the complete raw mixture by `stopIndex = n` leaves exactly its
`n`th raw restricted term; all other tags vanish. -/
theorem restrict_globalStoppedLaw_stopIndex (n : ℕ) :
    globalStoppedLaw.restrict (stopIndex ⁻¹' {n}) =
      Measure.map (stoppedObservation n) (commonMeasure.restrict (firstOpenEvent n)) := by
  unfold globalStoppedLaw
  rw [Measure.restrict_sum_of_countable]
  ext A hA
  rw [Measure.sum_apply _ hA]
  have hzero (m : ℕ) (hm : m ≠ n) :
      (Measure.map (stoppedObservation m)
        (commonMeasure.restrict (firstOpenEvent m))).restrict (stopIndex ⁻¹' {n}) A = 0 := by
    rw [Measure.restrict_apply hA, Measure.map_apply (measurable_stoppedObservation m)
      (hA.inter (measurableSet_stopIndex_eq n))]
    have hempty : stoppedObservation m ⁻¹' (A ∩ stopIndex ⁻¹' {n}) = ∅ := by
      ext z
      simp [stoppedObservation, stopIndex, hm]
    rw [hempty]
    simp
  rw [tsum_eq_single n hzero]
  rw [Measure.restrict_apply hA, Measure.map_apply (measurable_stoppedObservation n)
    (hA.inter (measurableSet_stopIndex_eq n)),
    Measure.map_apply (measurable_stoppedObservation n) hA]
  have hpre : stoppedObservation n ⁻¹' (A ∩ stopIndex ⁻¹' {n}) =
      stoppedObservation n ⁻¹' A := by
    ext z
    simp [stoppedObservation, stopIndex]
  rw [hpre]

/-- The mass of the `n`th global stopping-time fibre is its actual geometric
weight, not a renormalized or truncated surrogate. -/
theorem globalStoppedLaw_stopIndex_mass (n : ℕ) :
    globalStoppedLaw (stopIndex ⁻¹' {n}) = commonMeasure (firstOpenEvent n) := by
  have h := congrArg (fun μ : Measure GlobalStoppedObservation => μ Set.univ)
    (restrict_globalStoppedLaw_stopIndex n)
  simpa only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Measure.map_apply (measurable_stoppedObservation n) MeasurableSet.univ,
    Set.preimage_univ] using h

/-- **Normalized global first-open fibre.**  Conditioning the complete stopped
law on its actual positive-mass stopping-time event gives precisely the
point-mass/history/restart product. -/
theorem cond_globalStoppedLaw_stopIndex (n : ℕ) :
    globalStoppedLaw[|stopIndex ⁻¹' {n}] =
      (Measure.dirac n).prod ((paddedFirstOpenLaw n).prod commonMeasure) := by
  have hmass0 : commonMeasure (firstOpenEvent n) ≠ 0 := by
    rw [commonMeasure_firstOpenEvent]
    have h₁ : (((1 / 9 : NNReal) : ℝ≥0∞) ^ n) ≠ 0 := by positivity
    have h₂ : (8 / 9 : ℝ≥0∞) ≠ 0 := by norm_num
    exact mul_ne_zero h₁ h₂
  have hraw : Measure.map (stoppedObservation n)
        (commonMeasure.restrict (firstOpenEvent n)) =
      commonMeasure (firstOpenEvent n) •
        ((Measure.dirac n).prod ((paddedFirstOpenLaw n).prod commonMeasure)) := by
    rw [← map_stoppedObservation_cond_firstOpenEvent, weighted_normalized_term]
  unfold ProbabilityTheory.cond
  rw [globalStoppedLaw_stopIndex_mass, restrict_globalStoppedLaw_stopIndex, hraw,
    smul_smul, ENNReal.inv_mul_cancel hmass0 (measure_ne_top _ _), one_smul]

/-- Swap the two candidate samples in every coordinate of a padded history. -/
def infinitePairSwap (x : LeftInfinite) : LeftInfinite := fun k => Prod.swap (x k)

lemma measurable_infinitePairSwap : Measurable infinitePairSwap :=
  Measurable.of_eval (fun k => measurable_swap.comp (measurable_pi_apply k))

lemma paddedPrefix_pairHistorySwap (n : ℕ) :
    infinitePairSwap ∘ paddedPrefix n = paddedPrefix n ∘ pairHistorySwap := by
  funext u k
  by_cases hk : k ≤ n <;>
    simp [infinitePairSwap, paddedPrefix, pairHistorySwap, closedPair, hk]

/-- The normalized padded first-open law remains exactly interchange invariant. -/
theorem measurePreserving_paddedFirstOpenLaw_swap (n : ℕ) :
    MeasurePreserving infinitePairSwap (paddedFirstOpenLaw n) (paddedFirstOpenLaw n) := by
  refine ⟨measurable_infinitePairSwap, ?_⟩
  unfold paddedFirstOpenLaw
  calc
    Measure.map infinitePairSwap (Measure.map (paddedPrefix n) (firstOpenHistoryLaw n)) =
        Measure.map (infinitePairSwap ∘ paddedPrefix n) (firstOpenHistoryLaw n) :=
      Measure.map_map measurable_infinitePairSwap (measurable_paddedPrefix n)
    _ = Measure.map (paddedPrefix n ∘ pairHistorySwap) (firstOpenHistoryLaw n) := by
      rw [paddedPrefix_pairHistorySwap]
    _ = Measure.map (paddedPrefix n)
        (Measure.map pairHistorySwap (firstOpenHistoryLaw n)) :=
      (Measure.map_map (measurable_paddedPrefix n)
        (measurable_pairHistorySwap (n + 1))).symm
    _ = Measure.map (paddedPrefix n) (firstOpenHistoryLaw n) := by
      have hswap : Measure.map (pairHistorySwap (n := n + 1)) (firstOpenHistoryLaw n) =
          firstOpenHistoryLaw n := by
        simpa only [firstOpenHistoryLaw] using
          (measurePreserving_firstOpenHistory_swap n).map_eq
      rw [hswap]

/-- The two stopped candidate sequences read from one padded pair history. -/
def stoppedFirstCandidate (o : GlobalStoppedObservation) : CandidateInfinite :=
  firstLeft o.2.1

def stoppedSecondCandidate (o : GlobalStoppedObservation) : CandidateInfinite :=
  secondLeft o.2.1

lemma measurable_stoppedFirstCandidate : Measurable stoppedFirstCandidate :=
  measurable_firstLeft.comp (measurable_fst.comp measurable_snd)

lemma measurable_stoppedSecondCandidate : Measurable stoppedSecondCandidate :=
  measurable_secondLeft.comp (measurable_fst.comp measurable_snd)

/-- The two stopped candidate laws agree already on every normalized product fibre. -/
lemma map_stoppedCandidates_fibre (n : ℕ) :
    Measure.map stoppedFirstCandidate
        ((Measure.dirac n).prod ((paddedFirstOpenLaw n).prod commonMeasure)) =
      Measure.map stoppedSecondCandidate
        ((Measure.dirac n).prod ((paddedFirstOpenLaw n).prod commonMeasure)) := by
  have hview : Measure.map (Prod.fst ∘ Prod.snd)
      ((Measure.dirac n).prod ((paddedFirstOpenLaw n).prod commonMeasure)) =
      paddedFirstOpenLaw n := by
    rw [← Measure.map_map measurable_fst measurable_snd]
    simp [Measure.map_fst_prod, Measure.map_snd_prod]
  change Measure.map (firstLeft ∘ (Prod.fst ∘ Prod.snd))
      ((Measure.dirac n).prod ((paddedFirstOpenLaw n).prod commonMeasure)) =
    Measure.map (secondLeft ∘ (Prod.fst ∘ Prod.snd))
      ((Measure.dirac n).prod ((paddedFirstOpenLaw n).prod commonMeasure))
  rw [← Measure.map_map measurable_firstLeft (measurable_fst.comp measurable_snd),
    ← Measure.map_map measurable_secondLeft (measurable_fst.comp measurable_snd), hview]
  calc
    Measure.map firstLeft (paddedFirstOpenLaw n) =
        Measure.map firstLeft (Measure.map infinitePairSwap (paddedFirstOpenLaw n)) := by
      rw [(measurePreserving_paddedFirstOpenLaw_swap n).map_eq]
    _ = Measure.map (firstLeft ∘ infinitePairSwap) (paddedFirstOpenLaw n) :=
      Measure.map_map measurable_firstLeft measurable_infinitePairSwap
    _ = Measure.map secondLeft (paddedFirstOpenLaw n) := rfl

/-- **Complete stopped left interchange.**  Equality holds for the actual global
mixture over all positive first-open times, not only fibre by fibre. -/
theorem map_stoppedCandidates_globalStoppedLaw :
    Measure.map stoppedFirstCandidate globalStoppedLaw =
      Measure.map stoppedSecondCandidate globalStoppedLaw := by
  rw [globalStoppedLaw_eq_weighted_products,
    Measure.map_sum measurable_stoppedFirstCandidate.aemeasurable,
    Measure.map_sum measurable_stoppedSecondCandidate.aemeasurable]
  congr 1
  funext n
  rw [Measure.map_smul _ measurable_stoppedFirstCandidate.aemeasurable,
    Measure.map_smul _ measurable_stoppedSecondCandidate.aemeasurable,
    map_stoppedCandidates_fibre]




/-- Complete stopped candidate agreement also holds on each literal global
normalized stopping-time fibre. -/
theorem map_stoppedCandidates_cond_stopIndex (n : ℕ) :
    Measure.map stoppedFirstCandidate globalStoppedLaw[|stopIndex ⁻¹' {n}] =
      Measure.map stoppedSecondCandidate globalStoppedLaw[|stopIndex ⁻¹' {n}] := by
  rw [cond_globalStoppedLaw_stopIndex, map_stoppedCandidates_fibre]

/-- Read either actual exterior sample from the restarted base. -/
def stoppedFirstExterior (o : GlobalStoppedObservation) : latentRightG.Configuration :=
  firstExterior o.2.2

def stoppedSecondExterior (o : GlobalStoppedObservation) : latentRightG.Configuration :=
  secondExterior o.2.2

lemma measurable_stoppedFirstExterior : Measurable stoppedFirstExterior :=
  measurable_firstExterior.comp measurable_restartedObservation

lemma measurable_stoppedSecondExterior : Measurable stoppedSecondExterior :=
  measurable_secondExterior.comp measurable_restartedObservation

/-- The first exterior law after stopping, on any normalized first-open fibre. -/
theorem map_stoppedFirstExterior_cond_firstOpenEvent (n : ℕ) :
    Measure.map (stoppedFirstExterior ∘ stoppedObservation n)
      (commonMeasure[|firstOpenEvent n]) = mixedFirstExteriorLaw.toMeasure := by
  change Measure.map (firstExterior ∘ restart (n + 1))
    (commonMeasure[|firstOpenEvent n]) = mixedFirstExteriorLaw.toMeasure
  rw [← Measure.map_map measurable_firstExterior (measurable_restart (n + 1)),
    map_restart_cond_firstOpenEvent, map_commonMeasure_firstExterior]

/-- The second exterior law after stopping, on the same normalized fibre. -/
theorem map_stoppedSecondExterior_cond_firstOpenEvent (n : ℕ) :
    Measure.map (stoppedSecondExterior ∘ stoppedObservation n)
      (commonMeasure[|firstOpenEvent n]) = mixedSecondExteriorLaw.toMeasure := by
  change Measure.map (secondExterior ∘ restart (n + 1))
    (commonMeasure[|firstOpenEvent n]) = mixedSecondExteriorLaw.toMeasure
  rw [← Measure.map_map measurable_secondExterior (measurable_restart (n + 1)),
    map_restart_cond_firstOpenEvent, map_commonMeasure_secondExterior]

/-- Global renewal identifies the first exterior marginal exactly. -/
theorem map_stoppedFirstExterior_globalStoppedLaw :
    Measure.map stoppedFirstExterior globalStoppedLaw = mixedFirstExteriorLaw.toMeasure := by
  change Measure.map (firstExterior ∘ restartedObservation) globalStoppedLaw = _
  rw [← Measure.map_map measurable_firstExterior measurable_restartedObservation,
    map_restartedObservation_globalStoppedLaw, map_commonMeasure_firstExterior]

/-- Global renewal identifies the second exterior marginal exactly. -/
theorem map_stoppedSecondExterior_globalStoppedLaw :
    Measure.map stoppedSecondExterior globalStoppedLaw = mixedSecondExteriorLaw.toMeasure := by
  change Measure.map (secondExterior ∘ restartedObservation) globalStoppedLaw = _
  rw [← Measure.map_map measurable_secondExterior measurable_restartedObservation,
    map_restartedObservation_globalStoppedLaw, map_commonMeasure_secondExterior]



/-- The first exterior law on a literal normalized global stopping-time fibre. -/
theorem map_stoppedFirstExterior_cond_stopIndex (n : ℕ) :
    Measure.map stoppedFirstExterior globalStoppedLaw[|stopIndex ⁻¹' {n}] =
      mixedFirstExteriorLaw.toMeasure := by
  rw [cond_globalStoppedLaw_stopIndex]
  change Measure.map (firstExterior ∘ restartedObservation)
    ((Measure.dirac n).prod ((paddedFirstOpenLaw n).prod commonMeasure)) = _
  rw [← Measure.map_map measurable_firstExterior measurable_restartedObservation,
    map_restartedObservation_fibre, map_commonMeasure_firstExterior]

/-- The second exterior law on that same normalized global fibre. -/
theorem map_stoppedSecondExterior_cond_stopIndex (n : ℕ) :
    Measure.map stoppedSecondExterior globalStoppedLaw[|stopIndex ⁻¹' {n}] =
      mixedSecondExteriorLaw.toMeasure := by
  rw [cond_globalStoppedLaw_stopIndex]
  change Measure.map (secondExterior ∘ restartedObservation)
    ((Measure.dirac n).prod ((paddedFirstOpenLaw n).prod commonMeasure)) = _
  rw [← Measure.map_map measurable_secondExterior measurable_restartedObservation,
    map_restartedObservation_fibre, map_commonMeasure_secondExterior]

/-- On the one complete stopped law, the first exterior all-open cylinder has
its actual mass `7/18`. -/
theorem globalStoppedLaw_firstExterior_allOpen :
    globalStoppedLaw (stoppedFirstExterior ⁻¹' {rightAllOpen}) =
      ((7 / 18 : NNReal) : ℝ≥0∞) := by
  rw [← Measure.map_apply measurable_stoppedFirstExterior (measurableSet_singleton _),
    map_stoppedFirstExterior_globalStoppedLaw,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    mixedFirstExteriorLaw_allOpen]

/-- On that same law, the second exterior all-open cylinder has mass `7/24`. -/
theorem globalStoppedLaw_secondExterior_allOpen :
    globalStoppedLaw (stoppedSecondExterior ⁻¹' {rightAllOpen}) =
      ((7 / 24 : NNReal) : ℝ≥0∞) := by
  rw [← Measure.map_apply measurable_stoppedSecondExterior (measurableSet_singleton _),
    map_stoppedSecondExterior_globalStoppedLaw,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    mixedSecondExteriorLaw_allOpen]

/-- The two genuinely different exterior pushforwards are not identified by
complete stopped left-history interchange. -/
theorem map_stoppedExteriors_ne :
    Measure.map stoppedFirstExterior globalStoppedLaw ≠
      Measure.map stoppedSecondExterior globalStoppedLaw := by
  intro h
  have hm := congrArg (fun μ : Measure latentRightG.Configuration => μ {rightAllOpen}) h
  rw [map_stoppedFirstExterior_globalStoppedLaw,
    map_stoppedSecondExterior_globalStoppedLaw,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    mixedFirstExteriorLaw_allOpen, mixedSecondExteriorLaw_allOpen] at hm
  have hm' : (7 / 18 : NNReal) = 7 / 24 := ENNReal.coe_injective hm
  norm_num at hm'

/-- Exact scoped summary: the complete stopped left candidates agree, while
the actual right/exterior conventions retain their distinct positive masses. -/
theorem global_left_agreement_with_distinct_exteriors :
    Measure.map stoppedFirstCandidate globalStoppedLaw =
        Measure.map stoppedSecondCandidate globalStoppedLaw ∧
      globalStoppedLaw (stoppedFirstExterior ⁻¹' {rightAllOpen}) =
        ((7 / 18 : NNReal) : ℝ≥0∞) ∧
      globalStoppedLaw (stoppedSecondExterior ⁻¹' {rightAllOpen}) =
        ((7 / 24 : NNReal) : ℝ≥0∞) :=
  ⟨map_stoppedCandidates_globalStoppedLaw,
    globalStoppedLaw_firstExterior_allOpen, globalStoppedLaw_secondExterior_allOpen⟩

end FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture


/-! ## Principal-conclusion axiom audits -/

#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.sum_firstOpen_restrictions
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.tsum_geometric_firstOpen_weight
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.map_stoppedObservation_cond_firstOpenEvent
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.globalStoppedLaw_eq_weighted_products
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.globalStoppedLaw_isProbabilityMeasure
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.map_restartedObservation_globalStoppedLaw
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.map_stopIndex_globalStoppedLaw
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.restrict_globalStoppedLaw_stopIndex
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.globalStoppedLaw_stopIndex_mass
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.cond_globalStoppedLaw_stopIndex
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.measurePreserving_paddedFirstOpenLaw_swap
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.map_stoppedCandidates_globalStoppedLaw
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.map_stoppedFirstExterior_cond_firstOpenEvent
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.map_stoppedSecondExterior_cond_firstOpenEvent
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.map_stoppedFirstExterior_globalStoppedLaw
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.map_stoppedSecondExterior_globalStoppedLaw
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.globalStoppedLaw_firstExterior_allOpen
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.globalStoppedLaw_secondExterior_allOpen
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.map_stoppedCandidates_cond_stopIndex
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.map_stoppedFirstExterior_cond_stopIndex
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.map_stoppedSecondExterior_cond_stopIndex
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.map_stoppedExteriors_ne
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenGlobalMixture.global_left_agreement_with_distinct_exteriors
