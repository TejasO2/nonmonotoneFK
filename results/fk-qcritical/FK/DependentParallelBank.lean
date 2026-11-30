import FK.DisjointParallelStateDependent
import FK.MargulisRussoFinite

/-!
# Exact state-dependent enhancement on a dependent parallel bank

A finite nonempty set `E` labels parallel edges between the same two free
vertices. Exactly one edge `e` is enhanced. Unlike a disjoint union of
parallel pairs, every other edge is an alternative connection for `e`, and the
finite FK normalization depends on all of them.

The closed-cutset certificate is exactly the event that every auxiliary edge
is closed. Hence the lower enhanced rate is
`p + (p' - p) * (1 - p') ^ (|E| - 1)`. The actual normalized FK open marginal
is computed explicitly from the two possible component counts. At the half
parameters it is `2^|E| / (2^(|E|+1)-1)`, whereas the lower rate is
`1/2 + 1/(2*3^|E|)`. They agree for `|E|=1` and the lower rate is strictly
smaller whenever `|E|≥2`.

The lower ordered product is invariant for the genuine certificate-dependent
modified jump. This remains a finite one-enhanced-edge product construction:
no infinite-volume, DLR, essential-enhancement, or AG conclusion is asserted.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal unitInterval Classical

namespace FK.DependentParallelBank

open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.Conditional
open Glauber OpenPath FKEnhancement
open FK.ParallelCutsetStateDependent

noncomputable section

attribute [-instance] FK.Finite.LabelledMultigraph.instFintypeConfiguration

/-- All labelled edges join the same two distinct free vertices. -/
abbrev bank (E : Type*) [Fintype E] : LabelledMultigraph where
  Vertex := Bool
  Edge := E
  fintypeVertex := inferInstance
  fintypeEdge := inferInstance
  source := fun _ => false
  target := fun _ => true

/-- The actual singleton connection predicate on the bank. -/
abbrev bankK (E : Type*) [Fintype E] : E → Configuration E → Prop :=
  graphConnectionEvent (bank E) (bank E).freeBoundary

/-- Only the distinguished edge is enhanced; every other edge is auxiliary. -/
def enhancedEdge {E : Type*} (e : E) : Set E := {e}

/-- The auxiliary edges are precisely the other labels. -/
def auxiliaries {E : Type*} [Fintype E] [DecidableEq E] (e : E) : Finset E :=
  Finset.univ.erase e

/-- Any open edge different from `e` connects its endpoints without `e`, and
nothing else can. -/
theorem bank_connection_iff_other_open {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) (ω : Configuration E) :
    bankK E e ω ↔ ∃ a, a ≠ e ∧ ω a = true := by
  constructor
  · intro hconn
    by_contra h
    push Not at h
    have hwith : @FK.FiniteFiber.withEdge E (fun _ _ => Classical.propDecidable _)
        e false ω = (bank E).allClosed := by
      funext a
      by_cases hae : a = e
      · subst a
        simp [FK.FiniteFiber.withEdge, LabelledMultigraph.allClosed]
      · have hclosed : ω a = false := by
          cases hω : ω a with
          | false => rfl
          | true => exact (h a hae hω).elim
        simpa [FK.FiniteFiber.withEdge, LabelledMultigraph.allClosed, hae] using hclosed
    unfold bankK graphConnectionEvent endpointsConnectedWithout at hconn
    rw [hwith, connectionGraph_free_allClosed] at hconn
    have h := SimpleGraph.reachable_bot.mp hconn
    simp at h
  · rintro ⟨a, hae, ha⟩
    unfold bankK graphConnectionEvent endpointsConnectedWithout
    apply SimpleGraph.Adj.reachable
    refine ⟨Bool.false_ne_true, Or.inr ⟨a, ?_, Or.inl ⟨rfl, rfl⟩⟩⟩
    simpa [FK.FiniteFiber.withEdge, hae] using ha

/-- The whole auxiliary complement is a permitted closed cutset. -/
theorem auxiliaries_mem_cutset {E : Type*} [Fintype E] [DecidableEq E] (e : E) :
    (auxiliaries e : Set E) ∈ CutsetFamily (bankK E) (enhancedEdge e) e := by
  constructor
  · intro a ha
    have hae : a ≠ e := by
      simpa [auxiliaries] using ha
    exact ⟨by simpa [enhancedEdge], hae⟩
  · intro ω hclosed hconn
    obtain ⟨a, hae, ha⟩ := (bank_connection_iff_other_open e ω).1 hconn
    have hac : ω a = false := hclosed a (by simpa [auxiliaries] using hae)
    rw [hac] at ha
    contradiction

/-- The closed-cutset event is exactly simultaneous closure of all auxiliary
edges; there is no smaller geometric alternative hidden in the bank. -/
theorem hasClosedCutset_iff_all_aux_closed {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) (ω : Configuration E) :
    HasClosedCutset (bankK E) (enhancedEdge e) e ω ↔
      ∀ a ∈ auxiliaries e, ω a = false := by
  constructor
  · rintro ⟨χ, hχ, hclosed⟩
    intro a ha
    by_contra hne
    cases hω : ω a with
    | false => exact hne hω
    | true =>
      have hae : a ≠ e := by simpa [auxiliaries] using ha
      exact hχ.2 ω hclosed ((bank_connection_iff_other_open e ω).2 ⟨a, hae, hω⟩)
  · intro hclosed
    exact ⟨auxiliaries e, auxiliaries_mem_cutset e, hclosed⟩

/-- Exact certificate cylinder. -/
theorem certificateEvent_eq_closedCylinder {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) :
    certificateEvent (bankK E) (enhancedEdge e) e = closedCylinder (auxiliaries e) := by
  ext ω
  change HasClosedCutset (bankK E) (enhancedEdge e) e ω ↔
    ∀ a ∈ auxiliaries e, ω a = false
  exact hasClosedCutset_iff_all_aux_closed e ω

/-- Exact independent reference mass of the auxiliary cutset event. -/
theorem certificateProbability_eq_pow {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) (r : E → unitInterval) :
    certificateProbability (bankK E) (enhancedEdge e) e r =
      ∏ a ∈ auxiliaries e, (1 - (r a : ℝ)) := by
  unfold certificateProbability
  rw [certificateEvent_eq_closedCylinder, bernoulliProduct_closedCylinder,
    ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro a _
  simp [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

/-- The certificate probability is a power of the common closed probability. -/
theorem certificateProbability_const {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) (r : unitInterval) :
    certificateProbability (bankK E) (enhancedEdge e) e (fun _ => r) =
      (1 - (r : ℝ)) ^ (Fintype.card E - 1) := by
  rw [certificateProbability_eq_pow]
  simp [auxiliaries, Finset.card_erase_of_mem]

/-- Exact lower enhanced rate on the bank. -/
theorem lowerEnhancedRate_bank {E : Type*} [Fintype E] [DecidableEq E]
    (p p' : unitInterval) (hp : p ≤ p') (e : E) :
    lowerEnhancedRate (bankK E) (enhancedEdge e) p p' e =
      (p : ℝ) + ((p' : ℝ) - p) *
        (1 - (p' : ℝ)) ^ (Fintype.card E - 1) := by
  classical
  rw [lowerEnhancedRate, if_pos (show e ∈ enhancedEdge e by rfl),
    cutsetEpsilon, cutsetWeight, certificateProbability_const,
    max_eq_right hp, closedCutsetEnhancement_of_le hp]

/-- An auxiliary coordinate retains the base rate. -/
theorem lowerEnhancedRate_auxiliary {E : Type*} [Fintype E] [DecidableEq E]
    (p p' : unitInterval) {e a : E} (hae : a ≠ e) :
    lowerEnhancedRate (bankK E) (enhancedEdge e) p p' a = (p : ℝ) := by
  classical
  rw [lowerEnhancedRate, if_neg]
  simpa [enhancedEdge, Ne.symm hae]

/-- With at least one open edge the two vertices lie in one free component. -/
lemma bank_componentCount_of_open {E : Type*} [Fintype E]
    {ω : (bank E).Configuration} (h : ∃ e, ω e = true) :
    (bank E).componentCount (bank E).freeBoundary ω = 1 := by
  classical
  haveI : Nonempty (bank E).Vertex := ⟨false⟩
  have hpre : ((bank E).connectionGraph (bank E).freeBoundary ω).Preconnected := by
    intro u v
    obtain ⟨e, he⟩ := h
    have hadj : ((bank E).connectionGraph (bank E).freeBoundary ω).Adj false true := by
      unfold LabelledMultigraph.connectionGraph
      exact And.intro (fun h => by cases h) (Or.inr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)
    rcases u with _ | _ <;> rcases v with _ | _
    · exact SimpleGraph.Reachable.refl _
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  unfold LabelledMultigraph.componentCount
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨hpre.subsingleton_connectedComponent, inferInstance⟩

/-- If every edge is closed there are two free components. -/
lemma bank_componentCount_allClosed {E : Type*} [Fintype E] :
    (bank E).componentCount (bank E).freeBoundary (bank E).allClosed = 2 := by
  rw [LabelledMultigraph.componentCount_free_allClosed]
  simp

/-- Every configuration other than the all-closed one has one component. -/
lemma bank_componentCount_of_ne_allClosed {E : Type*} [Fintype E]
    {ω : (bank E).Configuration} (hω : ω ≠ (bank E).allClosed) :
    (bank E).componentCount (bank E).freeBoundary ω = 1 :=
  bank_componentCount_of_open ((bank E).exists_open_of_ne_allClosed hω)

/-- Real Bernoulli mass of the all-closed configuration. -/
lemma bank_edgeWeight_allClosed_toReal {E : Type*} [Fintype E]
    {p : NNReal} (hp : p ≤ 1) :
    ((bank E).edgeWeight p (bank E).allClosed : ℝ) =
      (1 - (p : ℝ)) ^ Fintype.card E := by
  rw [(bank E).edgeWeight_coe_eq hp]
  simp [LabelledMultigraph.allClosed]

/-- The independent product masses away from all-closed add to the complement
of the all-closed mass. -/
lemma bank_sum_edgeWeight_erase {E : Type*} [Fintype E]
    {p : NNReal} (hp : p ≤ 1) :
    (∑ ω ∈ Finset.univ.erase (bank E).allClosed,
      ((bank E).edgeWeight p ω : ℝ)) = 1 - (1 - (p : ℝ)) ^ Fintype.card E := by
  classical
  have htotal : (∑ ω : (bank E).Configuration, ((bank E).edgeWeight p ω : ℝ)) = 1 := by
    have h := congrArg (fun x : NNReal => (x : ℝ)) ((bank E).sum_edgeWeight hp)
    simpa using h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (bank E).allClosed),
    bank_edgeWeight_allClosed_toReal hp] at htotal
  linarith

/-- Exact real partition function of the dependent bank. -/
lemma bank_partitionFunction_toReal {E : Type*} [Fintype E]
    {q p : NNReal} (hp : p ≤ 1) :
    ((bank E).partitionFunction q p (bank E).freeBoundary : ℝ) =
      (q : ℝ) * (1 - (1 - (p : ℝ)) ^ Fintype.card E) +
        (q : ℝ) ^ 2 * (1 - (p : ℝ)) ^ Fintype.card E := by
  classical
  rw [LabelledMultigraph.partitionFunction, NNReal.coe_sum,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (bank E).allClosed)]
  have hnon : ∀ ω ∈ Finset.univ.erase (bank E).allClosed,
      (((bank E).fkWeight q p (bank E).freeBoundary ω : NNReal) : ℝ) =
        (q : ℝ) * ((bank E).edgeWeight p ω : ℝ) := by
    intro ω hω
    have hne : ω ≠ (bank E).allClosed := Finset.ne_of_mem_erase hω
    simp [LabelledMultigraph.fkWeight, bank_componentCount_of_ne_allClosed hne,
      mul_comm]
  rw [Finset.sum_congr rfl hnon, ← Finset.mul_sum, bank_sum_edgeWeight_erase hp]
  have hall : (((bank E).fkWeight q p (bank E).freeBoundary
      (bank E).allClosed : NNReal) : ℝ) =
      (q : ℝ) ^ 2 * (1 - (p : ℝ)) ^ Fintype.card E := by
    rw [LabelledMultigraph.fkWeight, bank_componentCount_allClosed]
    simp only [NNReal.coe_mul, NNReal.coe_pow]
    rw [bank_edgeWeight_allClosed_toReal hp]
    ring
  rw [hall]

/-- Independent mass of the configurations with a prescribed edge open. -/
lemma bank_sum_open_edgeWeight {E : Type*} [Fintype E] [DecidableEq E]
    {p : NNReal} (hp : p ≤ 1) (e : E) :
    (∑ ω : (bank E).Configuration,
      if ω e = true then ((bank E).edgeWeight p ω : ℝ) else 0) = (p : ℝ) := by
  classical
  let A : Set (E → Bool) := {ω | ω e = true}
  let r : E → ℝ := fun _ => (p : ℝ)
  calc
    (∑ ω : (bank E).Configuration,
        if ω e = true then ((bank E).edgeWeight p ω : ℝ) else 0) =
        FK.MargulisRussoFinite.eventWeight r A := by
      unfold FK.MargulisRussoFinite.eventWeight
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hω : ω e = true
      · simp only [hω, if_pos, A, Set.mem_setOf_eq]
        simpa [r, FK.MargulisRussoFinite.configurationWeight,
          FK.MargulisRussoFinite.coordinateWeight] using
            (bank E).edgeWeight_coe_eq hp ω
      · simp [hω, A]
    _ = (p : ℝ) := by
      rw [FK.MargulisRussoFinite.eventWeight_eq_coordinate r A e]
      simp [A, r, FK.MargulisRussoFinite.offEventWeight,
        FK.MargulisRussoFinite.sum_offConfigurationWeight]

/-- Exact unnormalised FK mass with the distinguished edge open. -/
lemma bank_sum_open_fkWeight {E : Type*} [Fintype E] [DecidableEq E]
    {q p : NNReal} (hp : p ≤ 1) (e : E) :
    (∑ ω : (bank E).Configuration,
      if ω e = true then
        (((bank E).fkWeight q p (bank E).freeBoundary ω : NNReal) : ℝ) else 0) =
      (q : ℝ) * (p : ℝ) := by
  classical
  calc
    (∑ ω : (bank E).Configuration,
        if ω e = true then
          (((bank E).fkWeight q p (bank E).freeBoundary ω : NNReal) : ℝ) else 0) =
        (q : ℝ) * ∑ ω : (bank E).Configuration,
          if ω e = true then ((bank E).edgeWeight p ω : ℝ) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hω : ω e = true
      · simp [hω, LabelledMultigraph.fkWeight,
          bank_componentCount_of_open ⟨e, hω⟩, mul_comm]
      · simp [hω]
    _ = (q : ℝ) * (p : ℝ) := by rw [bank_sum_open_edgeWeight hp e]

/-- Exact open marginal of the genuine normalized FK law. -/
theorem bank_fkFinProb_open_event {E : Type*} [Fintype E] [DecidableEq E]
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) (e : E) :
    (Glauber.ofPMF ((bank E).fkPMF hq hp (bank E).freeBoundary)).event
        {ω | ω e = true} =
      (p : ℝ) / ((1 - (1 - (p : ℝ)) ^ Fintype.card E) +
        (q : ℝ) * (1 - (p : ℝ)) ^ Fintype.card E) := by
  classical
  unfold OpenPath.FinProb.event
  calc
    _ = (∑ ω : (bank E).Configuration,
          if ω e = true then
            (((bank E).fkWeight q p (bank E).freeBoundary ω : NNReal) : ℝ) else 0) /
          ((bank E).partitionFunction q p (bank E).freeBoundary : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hω : ω e = true
      · simp only [Set.mem_setOf_eq, hω, if_pos]
        exact Glauber.FKBridge.fkFinProb_mass (bank E) hq hp
          (bank E).freeBoundary ω
      · simp [hω]
    _ = ((q : ℝ) * (p : ℝ)) /
          ((bank E).partitionFunction q p (bank E).freeBoundary : ℝ) := by
      rw [bank_sum_open_fkWeight hp e]
    _ = _ := by
      rw [bank_partitionFunction_toReal hp]
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      rw [show (q : ℝ) * (1 - (1 - (p : ℝ)) ^ Fintype.card E) +
          (q : ℝ) ^ 2 * (1 - (p : ℝ)) ^ Fintype.card E =
          (q : ℝ) * ((1 - (1 - (p : ℝ)) ^ Fintype.card E) +
            (q : ℝ) * (1 - (p : ℝ)) ^ Fintype.card E) by ring]
      exact mul_div_mul_left _ _ hq0

/-- Measure-valued form of the exact normalized FK marginal. -/
theorem bank_fkMeasure_open_toReal {E : Type*} [Fintype E] [DecidableEq E]
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) (e : E) :
    (((bank E).fkMeasure hq hp (bank E).freeBoundary) {ω | ω e = true}).toReal =
      (p : ℝ) / ((1 - (1 - (p : ℝ)) ^ Fintype.card E) +
        (q : ℝ) * (1 - (p : ℝ)) ^ Fintype.card E) := by
  let μ := Glauber.ofPMF ((bank E).fkPMF hq hp (bank E).freeBoundary)
  have hmeasure : μ.toPMF.toMeasure = (bank E).fkMeasure hq hp (bank E).freeBoundary := by
    dsimp [μ]
    rw [OpenPath.FinProb.toPMF_Glauber_ofPMF]
    rfl
  rw [← hmeasure, OpenPath.FinProb.toPMF_toMeasure_toReal]
  exact bank_fkFinProb_open_event hq hp e

/-- Rational-power form of the half-parameter FK denominator. -/
lemma half_open_formula (m : ℕ) :
    (1 / 2 : ℝ) / ((1 - (1 - (1 / 2 : ℝ)) ^ m) +
      (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) ^ m) =
      (2 : ℝ) ^ m / (2 ^ (m + 1) - 1) := by
  have hB : 1 < (2 : ℝ) ^ (m + 1) :=
    one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero m)
  have hB0 : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  have hB1 : (2 : ℝ) ^ (m + 1) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hB)
  have hden : (1 - (1 - (1 / 2 : ℝ)) ^ m) +
      (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) ^ m =
      ((2 : ℝ) ^ (m + 1) - 1) / 2 ^ (m + 1) := by
    norm_num [div_pow]
    rw [pow_succ]
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h2m]
    ring
  rw [hden]
  field_simp [hB0, hB1]
  ring

/-- Rational-power form of the lower enhanced rate at half parameters. -/
lemma lower_half_formula {m : ℕ} (hm : 0 < m) :
    (1 / 2 : ℝ) + ((2 / 3 : ℝ) - 1 / 2) * (1 - (2 / 3 : ℝ)) ^ (m - 1) =
      ((3 : ℝ) ^ m + 1) / (2 * 3 ^ m) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  simp only [Nat.succ_sub_one]
  norm_num [div_pow]
  rw [pow_succ]
  have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h3]
  ring

/-- At `q=p=1/2`, the actual normalized FK open marginal on an `m`-edge
bank is `2^m/(2^(m+1)-1)`. -/
theorem bank_fkMeasure_open_half_toReal {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) :
    (((bank E).fkMeasure (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) (bank E).freeBoundary) {ω | ω e = true}).toReal =
      (2 : ℝ) ^ Fintype.card E / (2 ^ (Fintype.card E + 1) - 1) := by
  rw [bank_fkMeasure_open_toReal (by norm_num) (by norm_num) e]
  exact half_open_formula (Fintype.card E)

/-- At `q=p=1/2`, the exact enhanced lower rate is
`(3^m+1)/(2*3^m)`, equivalently `1/2+1/(2*3^m)`. -/
theorem lowerEnhancedRate_bank_half {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) :
    lowerEnhancedRate (bankK E) (enhancedEdge e) pHalf primeHalf e =
      ((3 : ℝ) ^ Fintype.card E + 1) / (2 * 3 ^ Fintype.card E) := by
  rw [lowerEnhancedRate_bank pHalf primeHalf pHalf_le_primeHalf e]
  simpa only [coe_pHalf, coe_primeHalf] using
    lower_half_formula (m := Fintype.card E) (Fintype.card_pos_iff.mpr ⟨e⟩)

/-- The elementary exponential inequality behind strict separation. -/
lemma two_pow_succ_le_three_pow {m : ℕ} (hm : 2 ≤ m) :
    (2 : ℕ) ^ (m + 1) ≤ 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      calc
        (2 : ℕ) ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
        _ ≤ 2 * 3 ^ m := by gcongr
        _ ≤ 3 * 3 ^ m := by gcongr; norm_num
        _ = 3 ^ (m + 1) := by rw [pow_succ]; ring

/-- Strict comparison of the two explicit rational-power formulas. -/
lemma lower_lt_fk_formula {m : ℕ} (hm : 2 ≤ m) :
    ((3 : ℝ) ^ m + 1) / (2 * 3 ^ m) <
      (2 : ℝ) ^ m / (2 ^ (m + 1) - 1) := by
  have hB : 1 < (2 : ℝ) ^ (m + 1) :=
    one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero m)
  have hden : 0 < (2 : ℝ) ^ (m + 1) - 1 := sub_pos.mpr hB
  have h3 : 0 < 2 * (3 : ℝ) ^ m := by positivity
  have hkeyNat : (2 : ℕ) ^ (m + 1) < 3 ^ m + 1 :=
    Nat.lt_succ_of_le (two_pow_succ_le_three_pow hm)
  have hkey : (2 : ℝ) ^ (m + 1) < 3 ^ m + 1 := by exact_mod_cast hkeyNat
  rw [div_lt_div_iff₀ h3 hden]
  rw [show (2 : ℝ) ^ m * (2 * 3 ^ m) = 2 ^ (m + 1) * 3 ^ m by
    rw [pow_succ]; ring]
  nlinarith

/-- On every bank with at least two edges, the exact lower enhanced rate is
strictly below the actual normalized FK open marginal at half parameters. -/
theorem bank_lowerRate_lt_fkOpen_half {E : Type*} [Fintype E] [DecidableEq E]
    (hcard : 2 ≤ Fintype.card E) (e : E) :
    lowerEnhancedRate (bankK E) (enhancedEdge e) pHalf primeHalf e <
      (((bank E).fkMeasure (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal))
        (by norm_num) (by norm_num) (bank E).freeBoundary) {ω | ω e = true}).toReal := by
  rw [lowerEnhancedRate_bank_half, bank_fkMeasure_open_half_toReal]
  exact lower_lt_fk_formula hcard

/-- On a one-edge bank both formulas equal the prime rate `2/3`; the strict
comparison genuinely starts at two edges. -/
theorem bank_lowerRate_eq_fkOpen_half_of_card_one
    {E : Type*} [Fintype E] [DecidableEq E]
    (hcard : Fintype.card E = 1) (e : E) :
    lowerEnhancedRate (bankK E) (enhancedEdge e) pHalf primeHalf e =
      (((bank E).fkMeasure (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal))
        (by norm_num) (by norm_num) (bank E).freeBoundary) {ω | ω e = true}).toReal := by
  rw [lowerEnhancedRate_bank_half, bank_fkMeasure_open_half_toReal, hcard]
  norm_num

/-- A genuinely new three-edge instance: the exact lower rate is `14/27`. -/
theorem threeEdge_lowerRate :
    lowerEnhancedRate (bankK (Fin 3)) (enhancedEdge (0 : Fin 3))
      pHalf primeHalf 0 = 14 / 27 := by
  rw [lowerEnhancedRate_bank_half]
  norm_num

/-- The three-edge normalized FK open marginal is `8/15`. -/
theorem threeEdge_fkOpen :
    (((bank (Fin 3)).fkMeasure (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) (bank (Fin 3)).freeBoundary)
      {ω | ω (0 : Fin 3) = true}).toReal = 8 / 15 := by
  rw [bank_fkMeasure_open_half_toReal]
  norm_num

/-- Explicit three-edge separation `14/27 < 8/15`. -/
theorem threeEdge_lowerRate_lt_fkOpen :
    lowerEnhancedRate (bankK (Fin 3)) (enhancedEdge (0 : Fin 3))
      pHalf primeHalf 0 <
      (((bank (Fin 3)).fkMeasure (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal))
        (by norm_num) (by norm_num) (bank (Fin 3)).freeBoundary)
        {ω | ω (0 : Fin 3) = true}).toReal := by
  rw [threeEdge_lowerRate, threeEdge_fkOpen]
  norm_num

/-- The actual FK threshold is `p` exactly when at least one other edge is
open, and is the prime rate exactly when all auxiliary edges are closed. -/
theorem bank_fkRate {E : Type*} [Fintype E] [DecidableEq E]
    (p p' : ℝ) (e : E) (ω : Configuration E) :
    FKEnhancement.fkRate (bankK E) e p p' ω =
      if ∃ a, a ≠ e ∧ ω a = true then p else p' := by
  unfold FKEnhancement.fkRate
  by_cases h : bankK E e ω
  · have h' := (bank_connection_iff_other_open e ω).1 h
    simp [h, h']
  · have h' : ¬ ∃ a, a ≠ e ∧ ω a = true := by
      intro h'
      exact h ((bank_connection_iff_other_open e ω).2 h')
    simp [h, h']

/-- Direct formula for the genuine FK heat-bath open rate on an off-edge
restriction: one open auxiliary gives `p`; otherwise the rate is `prime q p`. -/
theorem bank_openRate {E : Type*} [Fintype E] [DecidableEq E]
    {q p : NNReal} (e : E) (off : Glauber.OffConfig Bool E e) :
    Glauber.FKBridge.openRate (bank E) (q := q) (p := p)
        (bank E).freeBoundary e off =
      if ∃ a : {a : E // a ≠ e}, off a = true then
        (p : ℝ) else FK.prime (q : ℝ) (p : ℝ) := by
  have hconn : endpointsConnectedWithout (bank E) (bank E).freeBoundary e
      (Glauber.FKBridge.offConfiguration (bank E) (bank E).freeBoundary e off) ↔
      ∃ a : {a : E // a ≠ e}, off a = true := by
    change bankK E e
      (Glauber.FKBridge.offConfiguration (bank E) (bank E).freeBoundary e off) ↔ _
    rw [bank_connection_iff_other_open]
    constructor
    · rintro ⟨a, hae, ha⟩
      refine ⟨⟨a, hae⟩, ?_⟩
      simpa [Glauber.FKBridge.offConfiguration, Glauber.configSplit,
        Equiv.funSplitAt_symm_apply, hae] using ha
    · rintro ⟨a, ha⟩
      refine ⟨a.1, a.2, ?_⟩
      simpa [Glauber.FKBridge.offConfiguration, Glauber.configSplit,
        Equiv.funSplitAt_symm_apply, a.2] using ha
  by_cases h : ∃ a : {a : E // a ≠ e}, off a = true
  · have hends := hconn.2 h
    simp [Glauber.FKBridge.openRate, hends, h]
  · have hends : ¬ endpointsConnectedWithout (bank E) (bank E).freeBoundary e
        (Glauber.FKBridge.offConfiguration (bank E) (bank E).freeBoundary e off) := by
      intro hends
      exact h (hconn.1 hends)
    simp [Glauber.FKBridge.openRate, hends, h]

/-- The enhanced lower product assigns the explicit rational mass to the
selected-open event. -/
theorem bank_lowerLaw_open_half_toReal {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) :
    (lowerEnhancedLaw (bankK E) (enhancedEdge e) pHalf_le_primeHalf
      {ω | ω e = true}).toReal =
      ((3 : ℝ) ^ Fintype.card E + 1) / (2 * 3 ^ Fintype.card E) := by
  rw [lowerEnhancedLaw, bernoulliProduct_apply_open]
  simpa [unitInterval.coe_toNNReal, lowerEnhancedRates] using
    lowerEnhancedRate_bank_half e

/-- Direct strict separation of the lower product and actual FK measure on the
same selected-open event, for every bank with at least two edges. -/
theorem bank_lowerLaw_open_lt_fk_half {E : Type*} [Fintype E] [DecidableEq E]
    (hcard : 2 ≤ Fintype.card E) (e : E) :
    (lowerEnhancedLaw (bankK E) (enhancedEdge e) pHalf_le_primeHalf
      {ω | ω e = true}).toReal <
      (((bank E).fkMeasure (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal))
        (by norm_num) (by norm_num) (bank E).freeBoundary) {ω | ω e = true}).toReal := by
  rw [bank_lowerLaw_open_half_toReal, bank_fkMeasure_open_half_toReal]
  exact lower_lt_fk_formula hcard

/-- The certificate-dependent IID ordered lower pair is invariant for the real
modified jump on every dependent bank and for every ordered parameter pair. -/
theorem bank_stationary_lowerPair_modifiedJump_parameters
    (E : Type*) [Fintype E] [Nonempty E]
    (e : E) (p p' : unitInterval) (hp : p ≤ p') :
    Invariant (lowerCutsetPairLaw (bankK E) (enhancedEdge e) hp)
      (Glauber.modifiedJump
        (CanonicalDynamics.uniformClock E)
        (lowerCutsetPairConditionals (bankK E) (enhancedEdge e) hp)
        (enhancedEdge e).toFinset
        (CanonicalDynamics.auxiliaryList (enhancedEdge e).toFinset)) := by
  classical
  exact lowerCutsetPairLaw_modifiedJump_invariant (bankK E) (enhancedEdge e)
    hp (CanonicalDynamics.uniformClock E)
    (CanonicalDynamics.auxiliaryList (enhancedEdge e).toFinset)
    (CanonicalDynamics.auxiliaryList_spec (enhancedEdge e).toFinset)

/-- Every genuine singleton FK conditional refresh preserves the normalized
bank FK law at arbitrary admissible parameters. -/
theorem bank_actualFKRefresh_invariant_parameters
    {E : Type*} [Fintype E]
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) (e : E) :
    Invariant (Glauber.ofPMF ((bank E).fkPMF hq hp (bank E).freeBoundary))
      (edgeUpdate (Glauber.FKBridge.edgeConditionals (bank E)
        hq hp (bank E).freeBoundary) e) := by
  classical
  apply edgeUpdate_invariant
  exact Glauber.FKBridge.fk_hasEdgeConditional (bank E) hq hp
    (bank E).freeBoundary e

/-- The genuine `q<1` comparison is valid on every finite nonempty bank. -/
theorem bank_lower_comparison_interior
    (E : Type*) [Fintype E] [Nonempty E] (e : E)
    {q r : NNReal} (hq : 0 < q) (hr0 : 0 < r) (hr1 : r < 1) (hq1 : q < 1) :
    StochasticallyDominates
      (lowerEnhancedLaw (bankK E) (enhancedEdge e)
        (actualLower_le_prime hq hr0 hr1 hq1))
      ((bank E).fkMeasure hq hr1.le (bank E).freeBoundary) := by
  exact graphConnectionEvent_lower_comparison_canonical (bank E)
    hq hr0 hr1 hq1 (bank E).freeBoundary (enhancedEdge e) inferInstance

end

end FK.DependentParallelBank

#print axioms FK.DependentParallelBank.bank
#print axioms FK.DependentParallelBank.bankK
#print axioms FK.DependentParallelBank.enhancedEdge
#print axioms FK.DependentParallelBank.auxiliaries
#print axioms FK.DependentParallelBank.bank_connection_iff_other_open
#print axioms FK.DependentParallelBank.auxiliaries_mem_cutset
#print axioms FK.DependentParallelBank.hasClosedCutset_iff_all_aux_closed
#print axioms FK.DependentParallelBank.certificateEvent_eq_closedCylinder
#print axioms FK.DependentParallelBank.certificateProbability_eq_pow
#print axioms FK.DependentParallelBank.certificateProbability_const
#print axioms FK.DependentParallelBank.lowerEnhancedRate_bank
#print axioms FK.DependentParallelBank.lowerEnhancedRate_auxiliary
#print axioms FK.DependentParallelBank.bank_componentCount_of_open
#print axioms FK.DependentParallelBank.bank_componentCount_allClosed
#print axioms FK.DependentParallelBank.bank_componentCount_of_ne_allClosed
#print axioms FK.DependentParallelBank.bank_edgeWeight_allClosed_toReal
#print axioms FK.DependentParallelBank.bank_sum_edgeWeight_erase
#print axioms FK.DependentParallelBank.bank_partitionFunction_toReal
#print axioms FK.DependentParallelBank.bank_sum_open_edgeWeight
#print axioms FK.DependentParallelBank.bank_sum_open_fkWeight
#print axioms FK.DependentParallelBank.bank_fkFinProb_open_event
#print axioms FK.DependentParallelBank.bank_fkMeasure_open_toReal
#print axioms FK.DependentParallelBank.half_open_formula
#print axioms FK.DependentParallelBank.lower_half_formula
#print axioms FK.DependentParallelBank.bank_fkMeasure_open_half_toReal
#print axioms FK.DependentParallelBank.lowerEnhancedRate_bank_half
#print axioms FK.DependentParallelBank.two_pow_succ_le_three_pow
#print axioms FK.DependentParallelBank.lower_lt_fk_formula
#print axioms FK.DependentParallelBank.bank_lowerRate_lt_fkOpen_half
#print axioms FK.DependentParallelBank.bank_lowerRate_eq_fkOpen_half_of_card_one
#print axioms FK.DependentParallelBank.threeEdge_lowerRate
#print axioms FK.DependentParallelBank.threeEdge_fkOpen
#print axioms FK.DependentParallelBank.threeEdge_lowerRate_lt_fkOpen
#print axioms FK.DependentParallelBank.bank_fkRate
#print axioms FK.DependentParallelBank.bank_openRate
#print axioms FK.DependentParallelBank.bank_lowerLaw_open_half_toReal
#print axioms FK.DependentParallelBank.bank_lowerLaw_open_lt_fk_half
#print axioms FK.DependentParallelBank.bank_stationary_lowerPair_modifiedJump_parameters
#print axioms FK.DependentParallelBank.bank_actualFKRefresh_invariant_parameters
#print axioms FK.DependentParallelBank.bank_lower_comparison_interior
