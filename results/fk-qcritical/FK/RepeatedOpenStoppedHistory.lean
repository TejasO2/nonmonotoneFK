import FK.RepeatedOpenProjective
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Process.Basic

/-!
# Normalized stopped histories for the repeated-open projective law

This module conditions the fixed projective probability measure on finite
prefix events.  The key input is independence of a finite left prefix from the
base together with the shifted infinite future.  Conditioning therefore leaves
the restarted law exactly unchanged.  The first-open strata provide explicit
positive-measure stopped histories of mass `(1/9)^n * (8/9)`.  Their normalized
histories are closed point masses followed by one normalized open-pair law, and
candidate interchange identifies the two actual stopped-history laws.  Nothing
here identifies the right/exterior conventions or asserts DLR/tail uniqueness.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory

open FK FK.Finite FK.Finite.LabelledMultigraph
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.DependentMixture
open FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample
open FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent
open FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective
open FK.Finite.MarkovFactorization

/-- A finite initial block and the shifted infinite future are independent
under a countable product of copies of one probability measure. -/
lemma indepFun_prefix_shift {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    IndepFun (fun (x : ℕ → α) (i : Fin n) => x i.1)
      (fun (x : ℕ → α) (k : ℕ) => x (n + k))
      (Measure.infinitePi (fun _ : ℕ => μ)) := by
  have hiid : iIndepFun (fun k (x : ℕ → α) => x k)
      (Measure.infinitePi (fun _ : ℕ => μ)) := by
    simpa using (iIndepFun_infinitePi
      (P := fun _ : ℕ => μ) (X := fun _ (x : α) => x) (fun _ => measurable_id))
  have hblock := hiid.precomp (g := fun i : Fin n ⊕ ℕ => finSumNatEquiv n i)
    (finSumNatEquiv n).injective
  refine IndepFun.process_indepFun_process
    (X := fun (i : Fin n) (x : ℕ → α) => x i.1)
    (Y := fun (k : ℕ) (x : ℕ → α) => x (n + k))
    (fun i => measurable_pi_apply i.1) (fun k => measurable_pi_apply (n + k)) ?_
  intro I J
  let einl : Fin n ↪ (Fin n ⊕ ℕ) := ⟨Sum.inl, Sum.inl_injective⟩
  let einr : ℕ ↪ (Fin n ⊕ ℕ) := ⟨Sum.inr, Sum.inr_injective⟩
  have hdis : Disjoint (I.map einl) (J.map einr) := by
    simp [Finset.disjoint_left, einl, einr]
  have h := hblock.indepFun_finset (I.map einl) (J.map einr) hdis
    (fun i => measurable_pi_apply (finSumNatEquiv n i))
  let eI : ↥I → ↥(I.map einl) := fun i =>
    ⟨Sum.inl i.1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
  let eJ : ↥J → ↥(J.map einr) := fun j =>
    ⟨Sum.inr j.1, Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩
  have hI : Measurable (fun (x : ↥(I.map einl) → α) (i : ↥I) => x (eI i)) :=
    Measurable.of_eval (fun i => measurable_pi_apply (eI i))
  have hJ : Measurable (fun (x : ↥(J.map einr) → α) (j : ↥J) => x (eJ j)) :=
    Measurable.of_eval (fun j => measurable_pi_apply (eJ j))
  have hc := h.comp hI hJ
  simpa only [Function.comp_def, eI, eJ, einl, einr,
    finSumNatEquiv_apply_left, finSumNatEquiv_apply_right] using hc

/-- Shifting an infinite i.i.d. product preserves its law. -/
lemma map_infinitePi_shift {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    Measure.map (fun (x : ℕ → α) (k : ℕ) => x (n + k))
      (Measure.infinitePi (fun _ : ℕ => μ)) =
        Measure.infinitePi (fun _ : ℕ => μ) := by
  simpa using (Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ => μ) (f := fun k : ℕ => n + k)
    (fun _ _ h => Nat.add_left_cancel h))

/-- The observed finite left history. -/
def history (n : ℕ) (z : Base × LeftInfinite) : Fin n → LeftPair :=
  leftPrefix n z.2

/-- Discard the observed left coordinates and retain the latent/right base. -/
def restart (n : ℕ) (z : Base × LeftInfinite) : Base × LeftInfinite :=
  (z.1, fun k => z.2 (n + k))

/-- The joint observation/restart map. -/
def historyRestart (n : ℕ) (z : Base × LeftInfinite) :
    (Fin n → LeftPair) × (Base × LeftInfinite) :=
  (history n z, restart n z)

lemma measurable_history (n : ℕ) : Measurable (history n) :=
  (measurable_leftPrefix n).comp measurable_snd

lemma measurable_shift (n : ℕ) :
    Measurable (fun (z : Base × LeftInfinite) (k : ℕ) => z.2 (n + k)) := by
  exact Measurable.of_eval (fun k => (measurable_pi_apply (n + k)).comp measurable_snd)

lemma measurable_restart (n : ℕ) : Measurable (restart n) :=
  measurable_fst.prodMk (measurable_shift n)

lemma measurable_historyRestart (n : ℕ) : Measurable (historyRestart n) :=
  (measurable_history n).prodMk (measurable_restart n)

/-- Cross a base with a history/future splitting. -/
def baseHistoryFutureRearrange {β η θ : Type*} :
    (β × (η × θ)) → (η × (β × θ)) :=
  fun z => (z.2.1, (z.1, z.2.2))

lemma map_baseHistoryFutureRearrange {β η θ : Type*}
    [MeasurableSpace β] [MeasurableSpace η] [MeasurableSpace θ]
    (μ : Measure β) (ν : Measure η) (ρ : Measure θ)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    Measure.map baseHistoryFutureRearrange (μ.prod (ν.prod ρ)) =
      ν.prod (μ.prod ρ) := by
  have h₁ := (measurePreserving_prodAssoc μ ν ρ).symm MeasurableEquiv.prodAssoc
  have h₂ := (Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod
    (MeasurePreserving.id ρ)
  have h₃ := measurePreserving_prodAssoc ν μ ρ
  have hc := h₃.comp (h₂.comp h₁)
  have heq :
      (MeasurableEquiv.prodAssoc ∘ Prod.map Prod.swap id ∘
        MeasurableEquiv.prodAssoc.symm : β × (η × θ) → η × (β × θ)) =
        baseHistoryFutureRearrange := by
    funext z
    rcases z with ⟨b, h, t⟩
    rfl
  rw [heq] at hc
  exact hc.map_eq

/-- The finite history and the restarted base/future have exact product law. -/
theorem map_commonMeasure_historyRestart (n : ℕ) :
    Measure.map (historyRestart n) commonMeasure =
      (Measure.pi (fun _ : Fin n => leftPairLaw.toMeasure)).prod commonMeasure := by
  have hleft :
      Measure.map (fun x : LeftInfinite => (leftPrefix n x, fun k => x (n + k)))
        (Measure.infinitePi (fun _ : ℕ => leftPairLaw.toMeasure)) =
      (Measure.pi (fun _ : Fin n => leftPairLaw.toMeasure)).prod
        (Measure.infinitePi (fun _ : ℕ => leftPairLaw.toMeasure)) := by
    rw [(indepFun_prefix_shift leftPairLaw.toMeasure n).map_prod_eq_prod_map_map
      (measurable_leftPrefix n).aemeasurable
      (Measurable.of_eval (fun k => measurable_pi_apply (n + k))).aemeasurable,
      map_infinitePi_leftPrefix, map_infinitePi_shift]
  have hprod :
      Measure.map (Prod.map id (fun x : LeftInfinite =>
          (leftPrefix n x, fun k => x (n + k)))) commonMeasure =
        baseLaw.toMeasure.prod
          ((Measure.pi (fun _ : Fin n => leftPairLaw.toMeasure)).prod
            (Measure.infinitePi (fun _ : ℕ => leftPairLaw.toMeasure))) := by
    unfold commonMeasure
    rw [← Measure.map_prod_map baseLaw.toMeasure
      (Measure.infinitePi (fun _ : ℕ => leftPairLaw.toMeasure)) measurable_id
      ((measurable_leftPrefix n).prodMk
        (Measurable.of_eval (fun k => measurable_pi_apply (n + k)))),
      Measure.map_id, hleft]
  have heq : historyRestart n = baseHistoryFutureRearrange ∘
      Prod.map id (fun x : LeftInfinite => (leftPrefix n x, fun k => x (n + k))) := by
    funext z
    rfl
  rw [heq, ← Measure.map_map]
  · rw [hprod]
    exact map_baseHistoryFutureRearrange baseLaw.toMeasure
      (Measure.pi (fun _ : Fin n => leftPairLaw.toMeasure))
      (Measure.infinitePi (fun _ : ℕ => leftPairLaw.toMeasure))
  · exact (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  · exact measurable_id.prodMap ((measurable_leftPrefix n).prodMk
      (Measurable.of_eval (fun k => measurable_pi_apply (n + k))))

/-- Every finite history has its advertised product marginal. -/
theorem map_commonMeasure_history (n : ℕ) :
    Measure.map (history n) commonMeasure =
      Measure.pi (fun _ : Fin n => leftPairLaw.toMeasure) := by
  have h := congrArg (Measure.map Prod.fst) (map_commonMeasure_historyRestart n)
  rw [Measure.map_map measurable_fst (measurable_historyRestart n),
    Measure.map_fst_prod, measure_univ, one_smul] at h
  simpa only [Function.comp_def, historyRestart] using h

/-- Conditioning a product on an event in its first coordinate conditions
that coordinate and leaves the second coordinate untouched. -/
lemma cond_prod_fst_event {η θ : Type*} [MeasurableSpace η] [MeasurableSpace θ]
    (μ : Measure η) (ν : Measure θ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (C : Set η) :
    (μ.prod ν)[|C ×ˢ Set.univ] = (μ[|C]).prod ν := by
  unfold ProbabilityTheory.cond
  rw [Measure.prod_smul_left, ← Measure.restrict_prod_eq_prod_univ,
    Measure.prod_prod, measure_univ, mul_one]

/-- Pushforward commutes with conditioning on a preimage event. -/
lemma map_cond_preimage {η θ : Type*} [MeasurableSpace η] [MeasurableSpace θ]
    (μ : Measure η) (f : η → θ) (hf : Measurable f) (C : Set θ)
    (hC : MeasurableSet C) :
    Measure.map f (μ[|f ⁻¹' C]) = (Measure.map f μ)[|C] := by
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul _ hf.aemeasurable, ← Measure.restrict_map hf hC,
    Measure.map_apply hf hC]

/-- Under any finite-history event, the conditional joint law is the
conditioned finite history times the unchanged restarted law. -/
theorem map_historyRestart_cond (n : ℕ) (C : Set (Fin n → LeftPair))
    (hC : MeasurableSet C) :
    Measure.map (historyRestart n) (commonMeasure[|history n ⁻¹' C]) =
      ((Measure.pi (fun _ : Fin n => leftPairLaw.toMeasure))[|C]).prod
        commonMeasure := by
  have hCpair : MeasurableSet (C ×ˢ (Set.univ : Set (Base × LeftInfinite))) :=
    hC.prod MeasurableSet.univ
  have hpre : historyRestart n ⁻¹' (C ×ˢ Set.univ) = history n ⁻¹' C := by
    ext z
    simp [historyRestart]
  rw [← hpre, map_cond_preimage commonMeasure (historyRestart n)
    (measurable_historyRestart n) _ hCpair, map_commonMeasure_historyRestart,
    cond_prod_fst_event]

/-- The normalized conditional history is exactly the normalized finite
product law on the observed event. -/
theorem map_history_cond (n : ℕ) (C : Set (Fin n → LeftPair))
    (hC : MeasurableSet C) :
    Measure.map (history n) (commonMeasure[|history n ⁻¹' C]) =
      (Measure.pi (fun _ : Fin n => leftPairLaw.toMeasure))[|C] := by
  have h := congrArg (Measure.map Prod.fst) (map_historyRestart_cond n C hC)
  rw [Measure.map_map measurable_fst (measurable_historyRestart n),
    Measure.map_fst_prod, measure_univ, one_smul] at h
  simpa only [Function.comp_def, historyRestart] using h

/-- On a positive-measure finite-history event, the conditional restarted
base-and-future law is exactly the original common projective law. -/
theorem map_restart_cond (n : ℕ) (C : Set (Fin n → LeftPair))
    (hC : MeasurableSet C)
    (hC0 : (Measure.pi (fun _ : Fin n => leftPairLaw.toMeasure)) C ≠ 0) :
    Measure.map (restart n) (commonMeasure[|history n ⁻¹' C]) = commonMeasure := by
  letI : IsProbabilityMeasure
      ((Measure.pi (fun _ : Fin n => leftPairLaw.toMeasure))[|C]) :=
    cond_isProbabilityMeasure hC0
  have h := congrArg (Measure.map Prod.snd) (map_historyRestart_cond n C hC)
  rw [Measure.map_map measurable_snd (measurable_historyRestart n),
    Measure.map_snd_prod, measure_univ, one_smul] at h
  simpa only [Function.comp_def, historyRestart] using h

/-- Conditioning a finite measure on a singleton gives its point mass. -/
lemma cond_singleton {η : Type*} [MeasurableSpace η] [MeasurableSingletonClass η]
    (μ : Measure η) [IsFiniteMeasure μ] (a : η) (ha : μ {a} ≠ 0) :
    μ[|{a}] = Measure.dirac a := by
  ext s hs
  by_cases has : a ∈ s
  · have hinter : {a} ∩ s = {a} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ has⟩⟩
    rw [cond_apply (measurableSet_singleton a), hinter, Measure.dirac_apply]
    simp only [Set.indicator_of_mem has, Pi.one_apply]
    exact ENNReal.inv_mul_cancel ha (measure_ne_top μ _)
  · have hinter : {a} ∩ s = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨rfl, hx⟩
      exact has hx
    rw [cond_apply (measurableSet_singleton a), hinter, measure_empty, mul_zero,
      Measure.dirac_apply]
    simp [has]

/-- Conditioning a finite product on a measurable rectangular event
conditions every coordinate independently. -/
lemma cond_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : (i : ι) → Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] (t : (i : ι) → Set (α i))
    (ht : ∀ i, MeasurableSet (t i)) (ht0 : ∀ i, μ i (t i) ≠ 0) :
    (Measure.pi μ)[|Set.pi Set.univ t] = Measure.pi (fun i => (μ i)[|t i]) := by
  letI (i : ι) : IsProbabilityMeasure ((μ i)[|t i]) :=
    cond_isProbabilityMeasure (ht0 i)
  symm
  apply Measure.pi_eq
  intro s hs
  have hT : MeasurableSet (Set.pi Set.univ t) :=
    MeasurableSet.pi Set.countable_univ (fun i _ => ht i)
  calc
    (Measure.pi μ)[Set.pi Set.univ s | Set.pi Set.univ t] =
        (∏ i, μ i (t i))⁻¹ * ∏ i, μ i (t i ∩ s i) := by
      rw [cond_apply hT, ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi]
    _ = (∏ i, (μ i (t i))⁻¹) * ∏ i, μ i (t i ∩ s i) := by
      congr 1
      apply ENNReal.prod_inv_distrib
      intro i _ j _ _
      exact Or.inl (ht0 i)
    _ = ∏ i, ((μ i (t i))⁻¹ * μ i (t i ∩ s i)) := by
      rw [Finset.prod_mul_distrib]
    _ = ∏ i, (μ i)[s i | t i] := by
      apply Finset.prod_congr rfl
      intro i _
      rw [cond_apply (ht i)]

/-- The unique pair in which both one-edge candidates are closed. -/
def closedPair : LeftPair := (interiorG.allClosed, interiorG.allClosed)

lemma closedPairEvent_eq_singleton : closedPairEvent = {closedPair} := by
  rw [closedPairEvent_eq, Set.singleton_prod_singleton]
  rfl

/-- Histories whose every coordinate is closed in both candidates. -/
def closedPrefix (n : ℕ) : Set (Fin n → LeftPair) :=
  {u | ∀ i, u i ∈ closedPairEvent}

lemma closedPrefix_eq_pi (n : ℕ) :
    closedPrefix n = Set.pi Set.univ (fun _ => closedPairEvent) := by
  ext u
  simp [closedPrefix]

lemma closedPrefix_eq_singleton (n : ℕ) :
    closedPrefix n = {fun _ => closedPair} := by
  ext u
  simp only [closedPrefix, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hu
    funext i
    have hi := hu i
    rw [closedPairEvent_eq_singleton, Set.mem_singleton_iff] at hi
    exact hi
  · intro hu i
    rw [hu, closedPairEvent_eq_singleton]
    rfl

lemma measurableSet_closedPrefix (n : ℕ) : MeasurableSet (closedPrefix n) := by
  rw [closedPrefix_eq_pi]
  exact MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_closedPairEvent)

lemma closedPrefix_mass (n : ℕ) :
    (Measure.pi (fun _ : Fin n => leftPairLaw.toMeasure)) (closedPrefix n) =
      ((1 / 9 : NNReal) : ℝ≥0∞) ^ n := by
  rw [closedPrefix_eq_pi, Measure.pi_pi]
  simp only [leftPairLaw_closed_mass, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

lemma history_preimage_closedPrefix (n : ℕ) :
    history n ⁻¹' closedPrefix n = finiteNonenclosed n := by
  ext z
  simp only [history, leftPrefix, closedPrefix, finiteNonenclosed, Set.mem_preimage,
    Set.mem_ofPred_eq]
  exact ⟨fun h k hk => h ⟨k, hk⟩, fun h i => h i.1 i.2⟩

lemma cond_finiteNonenclosed_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (commonMeasure[|finiteNonenclosed n]) := by
  apply cond_isProbabilityMeasure
  rw [commonMeasure_finiteNonenclosed]
  positivity

/-- Conditional on the all-closed residual, the whole observed history is
the deterministic all-closed prefix. -/
theorem map_history_cond_finiteNonenclosed (n : ℕ) :
    Measure.map (history n) (commonMeasure[|finiteNonenclosed n]) =
      Measure.dirac (fun _ => closedPair) := by
  rw [← history_preimage_closedPrefix, map_history_cond n (closedPrefix n)
    (measurableSet_closedPrefix n), closedPrefix_eq_singleton]
  apply cond_singleton
  rw [← closedPrefix_eq_singleton, closedPrefix_mass]
  positivity

/-- Exact renewal after an all-closed prefix: deleting that prefix from the
normalized conditional measure restores the original common law. -/
theorem map_restart_cond_finiteNonenclosed (n : ℕ) :
    Measure.map (restart n) (commonMeasure[|finiteNonenclosed n]) = commonMeasure := by
  rw [← history_preimage_closedPrefix]
  apply map_restart_cond
  · exact measurableSet_closedPrefix n
  · rw [closedPrefix_mass]
    positivity

lemma coe_one_ninth : ((1 / 9 : NNReal) : ℝ≥0∞) = (1 / 9 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num)]
  norm_num

lemma one_sub_one_ninth : (1 : ℝ≥0∞) - ((1 / 9 : NNReal) : ℝ≥0∞) =
    (8 / 9 : ℝ≥0∞) := by
  rw [coe_one_ninth]
  apply ENNReal.sub_eq_of_eq_add (by norm_num)
  rw [ENNReal.div_add_div_same]
  norm_num
  exact (ENNReal.div_self (by norm_num) (by norm_num)).symm

lemma one_ninth_pow_sub (n : ℕ) :
    ((1 / 9 : NNReal) : ℝ≥0∞) ^ n -
      ((1 / 9 : NNReal) : ℝ≥0∞) ^ n * ((1 / 9 : NNReal) : ℝ≥0∞) =
    ((1 / 9 : NNReal) : ℝ≥0∞) ^ n * (8 / 9 : ℝ≥0∞) := by
  calc
    _ = ((1 / 9 : NNReal) : ℝ≥0∞) ^ n * 1 -
        ((1 / 9 : NNReal) : ℝ≥0∞) ^ n * ((1 / 9 : NNReal) : ℝ≥0∞) := by rw [mul_one]
    _ = ((1 / 9 : NNReal) : ℝ≥0∞) ^ n *
        (1 - ((1 / 9 : NNReal) : ℝ≥0∞)) := by
      symm
      apply ENNReal.mul_sub
      intro _ _
      finiteness
    _ = _ := by rw [one_sub_one_ninth]

/-- The mass of a left pair in which at least one dominant bit is open. -/
lemma leftPairLaw_open_mass :
    leftPairLaw.toMeasure closedPairEventᶜ = (8 / 9 : ℝ≥0∞) := by
  rw [prob_compl_eq_one_sub measurableSet_closedPairEvent, leftPairLaw_closed_mass]
  exact one_sub_one_ninth

/-- The normalized terminal law, conditioned on at least one open bit. -/
noncomputable def openPairLaw : Measure LeftPair :=
  leftPairLaw.toMeasure[|closedPairEventᶜ]

instance : IsProbabilityMeasure openPairLaw := by
  apply cond_isProbabilityMeasure
  rw [leftPairLaw_open_mass]
  norm_num

/-- At a first-open history cell, coordinates before `n` are closed and the
last coordinate contains an open dominant bit. -/
def firstOpenCell (n : ℕ) (i : Fin (n + 1)) : Set LeftPair :=
  if (i : ℕ) < n then closedPairEvent else closedPairEventᶜ

lemma measurableSet_firstOpenCell (n : ℕ) (i : Fin (n + 1)) :
    MeasurableSet (firstOpenCell n i) := by
  by_cases hi : (i : ℕ) < n
  · simp [firstOpenCell, hi, measurableSet_closedPairEvent]
  · simp [firstOpenCell, hi, measurableSet_closedPairEvent]

lemma leftPairLaw_firstOpenCell_ne_zero (n : ℕ) (i : Fin (n + 1)) :
    leftPairLaw.toMeasure (firstOpenCell n i) ≠ 0 := by
  by_cases hi : (i : ℕ) < n
  · simp only [firstOpenCell, hi, ↓reduceIte]
    rw [leftPairLaw_closed_mass]
    positivity
  · simp only [firstOpenCell, hi, ↓reduceIte]
    rw [leftPairLaw_open_mass]
    norm_num

/-- Conditional first-open cell laws are closed point masses until `n`,
followed by the normalized open-pair law. -/
lemma cond_firstOpenCell (n : ℕ) (i : Fin (n + 1)) :
    leftPairLaw.toMeasure[|firstOpenCell n i] =
      if (i : ℕ) < n then Measure.dirac closedPair else openPairLaw := by
  by_cases hi : (i : ℕ) < n
  · simp only [firstOpenCell, hi, ↓reduceIte]
    rw [closedPairEvent_eq_singleton]
    apply cond_singleton
    rw [← closedPairEvent_eq_singleton, leftPairLaw_closed_mass]
    positivity
  · simp [firstOpenCell, hi, openPairLaw]

/-- The rectangular finite history in which the first open occurs at `n`. -/
def firstOpenPrefix (n : ℕ) : Set (Fin (n + 1) → LeftPair) :=
  Set.pi Set.univ (firstOpenCell n)

lemma measurableSet_firstOpenPrefix (n : ℕ) : MeasurableSet (firstOpenPrefix n) := by
  exact MeasurableSet.pi Set.countable_univ
    (fun i _ => measurableSet_firstOpenCell n i)

/-- The normalized first-open history has an exact finite product law. -/
theorem cond_firstOpenPrefix (n : ℕ) :
    (Measure.pi (fun _ : Fin (n + 1) => leftPairLaw.toMeasure))[|firstOpenPrefix n] =
      Measure.pi (fun i : Fin (n + 1) =>
        if (i : ℕ) < n then Measure.dirac closedPair else openPairLaw) := by
  unfold firstOpenPrefix
  rw [cond_pi (fun _ : Fin (n + 1) => leftPairLaw.toMeasure) (firstOpenCell n)
    (measurableSet_firstOpenCell n) (leftPairLaw_firstOpenCell_ne_zero n)]
  simp_rw [cond_firstOpenCell]

/-- The common-space event that the first open dominant pair occurs at `n`. -/
def firstOpenEvent (n : ℕ) : Set (Base × LeftInfinite) :=
  finiteNonenclosed n ∩ {z | PairOpen (z.2 n)}

lemma measurableSet_firstOpenEvent (n : ℕ) : MeasurableSet (firstOpenEvent n) :=
  (measurableSet_finiteNonenclosed n).inter (measurableSet_pairOpen_eval n)

/-- First-open events agree with their finite rectangular history events. -/
lemma history_preimage_firstOpenPrefix (n : ℕ) :
    history (n + 1) ⁻¹' firstOpenPrefix n = firstOpenEvent n := by
  ext z
  simp only [firstOpenPrefix, history, leftPrefix, Set.mem_preimage, Set.mem_pi,
    Set.mem_univ, forall_true_left, firstOpenEvent, finiteNonenclosed,
    Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    constructor
    · intro k hk
      have h' := h ⟨k, Nat.lt_succ_of_lt hk⟩
      simpa [firstOpenCell, hk] using h'
    · have h' := h ⟨n, Nat.lt_succ_self n⟩
      apply (pairOpen_iff_not_closed (z.2 n)).mpr
      simpa [firstOpenCell] using h'
  · rintro ⟨hc, ho⟩ i
    by_cases hi : (i : ℕ) < n
    · simp only [firstOpenCell, hi, ↓reduceIte]
      exact hc i.1 hi
    · have hin : (i : ℕ) = n := Nat.eq_of_lt_succ_of_not_lt i.2 hi
      have hopen : z.2 i.1 ∈ closedPairEventᶜ := by
        rw [hin]
        exact (pairOpen_iff_not_closed (z.2 n)).mp ho
      simp [firstOpenCell, hi, hopen]

/-- Consecutive residuals cut out the first-open stratum. -/
lemma firstOpenEvent_eq_diff (n : ℕ) :
    firstOpenEvent n = finiteNonenclosed n \ finiteNonenclosed (n + 1) := by
  ext z
  simp only [firstOpenEvent, finiteNonenclosed, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_sdiff]
  constructor
  · rintro ⟨hc, ho⟩
    refine ⟨hc, fun hn => ?_⟩
    exact (pairOpen_iff_not_closed (z.2 n)).mp ho (hn n (Nat.lt_succ_self n))
  · rintro ⟨hc, hn⟩
    refine ⟨hc, (pairOpen_iff_not_closed (z.2 n)).mpr ?_⟩
    intro hclosed
    apply hn
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkn | rfl
    · exact hc k hkn
    · exact hclosed

/-- The exact geometric law of the first-open time. -/
theorem commonMeasure_firstOpenEvent (n : ℕ) :
    commonMeasure (firstOpenEvent n) =
      ((1 / 9 : NNReal) : ℝ≥0∞) ^ n * (8 / 9 : ℝ≥0∞) := by
  rw [firstOpenEvent_eq_diff,
    measure_sdiff (antitone_finiteNonenclosed (Nat.le_succ n))
      (measurableSet_finiteNonenclosed (n + 1)).nullMeasurableSet (measure_ne_top _ _),
    commonMeasure_finiteNonenclosed, commonMeasure_finiteNonenclosed, pow_succ]
  exact one_ninth_pow_sub n

/-- Every first-open conditional law is genuinely normalized. -/
lemma cond_firstOpenEvent_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (commonMeasure[|firstOpenEvent n]) := by
  apply cond_isProbabilityMeasure
  rw [commonMeasure_firstOpenEvent]
  have h₁ : (((1 / 9 : NNReal) : ℝ≥0∞) ^ n) ≠ 0 := by positivity
  have h₂ : (8 / 9 : ℝ≥0∞) ≠ 0 := by norm_num
  exact mul_ne_zero h₁ h₂

lemma firstOpenPrefix_mass (n : ℕ) :
    (Measure.pi (fun _ : Fin (n + 1) => leftPairLaw.toMeasure)) (firstOpenPrefix n) =
      ((1 / 9 : NNReal) : ℝ≥0∞) ^ n * (8 / 9 : ℝ≥0∞) := by
  rw [← map_commonMeasure_history (n + 1),
    Measure.map_apply (measurable_history (n + 1)) (measurableSet_firstOpenPrefix n),
    history_preimage_firstOpenPrefix, commonMeasure_firstOpenEvent]

/-- Normalized first-open histories are closed point masses before the
terminal normalized open pair, with no arbitrary future kernel supplied. -/
theorem map_history_cond_firstOpenEvent (n : ℕ) :
    Measure.map (history (n + 1)) (commonMeasure[|firstOpenEvent n]) =
      Measure.pi (fun i : Fin (n + 1) =>
        if (i : ℕ) < n then Measure.dirac closedPair else openPairLaw) := by
  rw [← history_preimage_firstOpenPrefix, map_history_cond (n + 1) (firstOpenPrefix n)
    (measurableSet_firstOpenPrefix n), cond_firstOpenPrefix]

/-- Strong renewal at the first-open stopping time: after deleting the
stopped history, the normalized conditional law is the original common law. -/
theorem map_restart_cond_firstOpenEvent (n : ℕ) :
    Measure.map (restart (n + 1)) (commonMeasure[|firstOpenEvent n]) = commonMeasure := by
  rw [← history_preimage_firstOpenPrefix]
  apply map_restart_cond
  · exact measurableSet_firstOpenPrefix n
  · rw [firstOpenPrefix_mass]
    have h₁ : (((1 / 9 : NNReal) : ℝ≥0∞) ^ n) ≠ 0 := by positivity
    have h₂ : (8 / 9 : ℝ≥0∞) ≠ 0 := by norm_num
    exact mul_ne_zero h₁ h₂

lemma swap_preimage_closedPairEvent : Prod.swap ⁻¹' closedPairEvent = closedPairEvent := by
  ext u
  constructor
  · intro h e
    have he := h e
    exact ⟨he.2, he.1⟩
  · intro h e
    have he := h e
    exact ⟨he.2, he.1⟩

/-- The normalized open-pair law remains exactly invariant under candidate
interchange; this uses only the left-pair law, not an exterior convention. -/
theorem measurePreserving_openPairLaw_swap :
    MeasurePreserving Prod.swap openPairLaw openPairLaw := by
  refine ⟨measurable_swap, ?_⟩
  unfold openPairLaw
  have hpre : Prod.swap ⁻¹' closedPairEventᶜ = closedPairEventᶜ := by
    rw [preimage_compl, swap_preimage_closedPairEvent]
  conv_lhs => rw [← hpre]
  rw [map_cond_preimage leftPairLaw.toMeasure Prod.swap measurable_swap
    closedPairEventᶜ measurableSet_closedPairEvent.compl, map_leftPairLaw_swap]

/-- Swap the two candidates in every coordinate of a finite pair history. -/
def pairHistorySwap {n : ℕ} (u : Fin n → LeftPair) : Fin n → LeftPair :=
  fun i => Prod.swap (u i)

lemma measurable_pairHistorySwap (n : ℕ) : Measurable (pairHistorySwap (n := n)) := by
  exact Measurable.of_eval (fun i => measurable_swap.comp (measurable_pi_apply i))

/-- The exact normalized first-open history law is invariant under swapping
its pair coordinates. -/
theorem measurePreserving_firstOpenHistory_swap (n : ℕ) :
    MeasurePreserving (pairHistorySwap (n := n + 1))
      (Measure.pi (fun i : Fin (n + 1) =>
        if (i : ℕ) < n then Measure.dirac closedPair else openPairLaw))
      (Measure.pi (fun i : Fin (n + 1) =>
        if (i : ℕ) < n then Measure.dirac closedPair else openPairLaw)) := by
  apply measurePreserving_pi
  intro i
  by_cases hi : (i : ℕ) < n
  · simp only [hi, ↓reduceIte]
    refine ⟨measurable_swap, ?_⟩
    rw [Measure.map_dirac' measurable_swap]
    rfl
  · simpa only [hi, ↓reduceIte] using measurePreserving_openPairLaw_swap

/-- First candidate configurations in a first-open history. -/
def firstStoppedHistory (n : ℕ) (z : Base × LeftInfinite) :
    Fin (n + 1) → interiorG.Configuration :=
  fun i => (history (n + 1) z i).1

/-- Second candidate configurations in a first-open history. -/
def secondStoppedHistory (n : ℕ) (z : Base × LeftInfinite) :
    Fin (n + 1) → interiorG.Configuration :=
  fun i => (history (n + 1) z i).2

lemma measurable_firstStoppedHistory (n : ℕ) : Measurable (firstStoppedHistory n) := by
  exact Measurable.of_eval (fun i => measurable_fst.comp
    ((measurable_pi_apply i).comp (measurable_history (n + 1))))

lemma measurable_secondStoppedHistory (n : ℕ) : Measurable (secondStoppedHistory n) := by
  exact Measurable.of_eval (fun i => measurable_snd.comp
    ((measurable_pi_apply i).comp (measurable_history (n + 1))))

/-- On every normalized first-open fibre, the two candidates have the same
actual stopped-history law.  No law is asserted for the right conventions. -/
theorem map_firstStoppedHistory_cond_firstOpenEvent (n : ℕ) :
    Measure.map (firstStoppedHistory n) (commonMeasure[|firstOpenEvent n]) =
      Measure.map (secondStoppedHistory n) (commonMeasure[|firstOpenEvent n]) := by
  let μ := commonMeasure[|firstOpenEvent n]
  let F : (Fin (n + 1) → LeftPair) → (Fin (n + 1) → interiorG.Configuration) :=
    fun u i => (u i).1
  have hF : Measurable F := Measurable.of_eval (fun i =>
    measurable_fst.comp (measurable_pi_apply i))
  let G : (Fin (n + 1) → LeftPair) → (Fin (n + 1) → interiorG.Configuration) :=
    fun u i => (u i).2
  have hG : Measurable G := Measurable.of_eval (fun i =>
    measurable_snd.comp (measurable_pi_apply i))
  have hS := (measurePreserving_firstOpenHistory_swap n).map_eq
  have hcomp : F ∘ pairHistorySwap (n := n + 1) = G := rfl
  have hfirst : firstStoppedHistory n = F ∘ history (n + 1) := rfl
  have hsecond : secondStoppedHistory n = G ∘ history (n + 1) := rfl
  have hFG : Measure.map F (Measure.map (history (n + 1)) μ) =
      Measure.map G (Measure.map (history (n + 1)) μ) := by
    rw [map_history_cond_firstOpenEvent]
    calc
      Measure.map F (Measure.pi (fun i : Fin (n + 1) =>
          if (i : ℕ) < n then Measure.dirac closedPair else openPairLaw)) =
          Measure.map F (Measure.map (pairHistorySwap (n := n + 1))
            (Measure.pi (fun i : Fin (n + 1) =>
              if (i : ℕ) < n then Measure.dirac closedPair else openPairLaw))) := by rw [hS]
      _ = Measure.map (F ∘ pairHistorySwap (n := n + 1))
          (Measure.pi (fun i : Fin (n + 1) =>
            if (i : ℕ) < n then Measure.dirac closedPair else openPairLaw)) :=
        Measure.map_map hF (measurable_pairHistorySwap (n + 1))
      _ = _ := by rw [hcomp]
  rw [hfirst, hsecond]
  rw [Measure.map_map hF (measurable_history (n + 1)),
    Measure.map_map hG (measurable_history (n + 1))] at hFG
  exact hFG

end FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory

#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.indepFun_prefix_shift
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.map_commonMeasure_historyRestart
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.map_historyRestart_cond
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.map_history_cond
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.map_restart_cond
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.map_commonMeasure_history
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.cond_pi
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.map_history_cond_finiteNonenclosed
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.map_restart_cond_finiteNonenclosed
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.commonMeasure_firstOpenEvent
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.cond_firstOpenPrefix
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.map_history_cond_firstOpenEvent
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.map_restart_cond_firstOpenEvent
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.measurePreserving_openPairLaw_swap
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.measurePreserving_firstOpenHistory_swap
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.map_firstStoppedHistory_cond_firstOpenEvent
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.cond_firstOpenEvent_isProbabilityMeasure
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenStoppedHistory.cond_finiteNonenclosed_isProbabilityMeasure
