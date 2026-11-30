import FK.DependentParallelBank

/-!
# Multiple enhancements on a shared parallel bank

The closed cutsets used by the lower enhanced product must avoid every
enhanced edge.  Consequently, two enhanced edges joining the same pair of
vertices make each other's certificate impossible: either edge is an open
alternative which no permitted cutset is allowed to contain.

This module proves the resulting sharp multi-device collapse.  If the enhanced
set is not a subsingleton, every certificate probability at an enhanced edge is
zero, every lower enhanced rate is the base rate, and the whole lower enhanced
law is the ordinary Bernoulli product.  In contrast, the actual normalized FK
open marginal is strictly larger than the base rate at every interior
`0 < q < 1` and `0 < p < 1`.  A subsingleton enhanced set recovers exactly the
existing singleton positive-certificate formula.

This is a finite shared-device obstruction, not an infinite-volume, AG,
DLR, or essential-enhancement theorem for general graphs.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal unitInterval Classical

namespace FK.ParallelMultiEnhancementObstruction

open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.Conditional
open Glauber OpenPath FKEnhancement
open FK.DependentParallelBank

noncomputable section

attribute [-instance] FK.Finite.LabelledMultigraph.instFintypeConfiguration

/-- The configuration in which exactly `a` is open. -/
def singleOpen {E : Type*} [DecidableEq E] (a : E) : Configuration E :=
  fun x => decide (x = a)

@[simp] lemma singleOpen_same {E : Type*} [DecidableEq E] (a : E) :
    singleOpen a a = true := by simp [singleOpen]

@[simp] lemma singleOpen_of_ne {E : Type*} [DecidableEq E] {a x : E}
    (hx : x ≠ a) : singleOpen a x = false := by simp [singleOpen, hx]

/-- Graph-independent sole-open obstruction.  If opening the enhanced edge
`a` alone connects the endpoints of `e` without `e`, then no cutset required
to avoid `a` can certify disconnection of `e`. -/
theorem not_hasClosedCutset_of_soleOpenConnection
    {E : Type*} {K : E → Configuration E → Prop} {A : Set E} {e a : E}
    (ha : a ∈ A) {η : Configuration E}
    (hconn : K e η) (hη : ∀ x, x ≠ a → η x = false) (ω : Configuration E) :
    ¬ HasClosedCutset K A e ω := by
  rintro ⟨χ, hχ, _⟩
  have haχ : a ∉ χ := by
    intro haχ
    exact (hχ.1 haχ).1 ha
  apply hχ.2 η ?_ hconn
  intro x hx
  exact hη x (fun hxa => haχ (hxa ▸ hx))

/-- An enhanced parallel partner is an unblockable connection certificate.
No permitted closed cutset can exist for the original enhanced edge. -/
theorem not_hasClosedCutset_of_enhanced_partner
    {E : Type*} [Fintype E] [DecidableEq E] {A : Set E} {e a : E}
    (ha : a ∈ A) (hae : a ≠ e) (ω : Configuration E) :
    ¬ HasClosedCutset (bankK E) A e ω := by
  have hconn : bankK E e (singleOpen a) :=
    (bank_connection_iff_other_open e (singleOpen a)).2
      ⟨a, hae, singleOpen_same a⟩
  exact not_hasClosedCutset_of_soleOpenConnection ha hconn
    (fun _ hx => singleOpen_of_ne hx) ω

/-- With two distinct enhanced edges, the certificate event of either enhanced
edge is literally empty, independently of the current configuration. -/
theorem certificateEvent_eq_empty_of_enhanced_partner
    {E : Type*} [Fintype E] [DecidableEq E] {A : Set E} {e a : E}
    (ha : a ∈ A) (hae : a ≠ e) :
    certificateEvent (bankK E) A e = ∅ := by
  ext ω
  simp only [certificateEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact not_hasClosedCutset_of_enhanced_partner ha hae ω

/-- The certificate probability vanishes at an enhanced edge having another
enhanced parallel partner. -/
theorem certificateProbability_eq_zero_of_enhanced_partner
    {E : Type*} [Fintype E] [DecidableEq E] {A : Set E} {e a : E}
    (ha : a ∈ A) (hae : a ≠ e) (r : E → unitInterval) :
    certificateProbability (bankK E) A e r = 0 := by
  unfold certificateProbability
  rw [certificateEvent_eq_empty_of_enhanced_partner ha hae]
  simp

/-- The lower cutset weight vanishes at an enhanced edge having another
enhanced parallel partner. -/
theorem cutsetWeight_eq_zero_of_enhanced_partner
    {E : Type*} [Fintype E] [DecidableEq E] {A : Set E} {e a : E}
    (ha : a ∈ A) (hae : a ≠ e) (p p' : unitInterval) :
    cutsetWeight (bankK E) A p p' e = 0 := by
  exact certificateProbability_eq_zero_of_enhanced_partner ha hae _

/-- There is no local lower-product enhancement at an edge with another
enhanced parallel partner.  This identity needs no order assumption on `p,p'`. -/
theorem lowerEnhancedRate_eq_base_of_enhanced_partner
    {E : Type*} [Fintype E] [DecidableEq E] {A : Set E} {e a : E}
    (he : e ∈ A) (ha : a ∈ A) (hae : a ≠ e) (p p' : unitInterval) :
    lowerEnhancedRate (bankK E) A p p' e = (p : ℝ) := by
  classical
  simp only [lowerEnhancedRate, he, ite_true]
  rw [cutsetEpsilon, cutsetWeight_eq_zero_of_enhanced_partner ha hae,
    closedCutsetEnhancement]
  simp

/-- Every edge in a non-subsingleton enhanced set has an enhanced partner. -/
lemma exists_enhanced_partner {E : Type*} {A : Set E}
    (hA : ¬ A.Subsingleton) {e : E} :
    ∃ a ∈ A, a ≠ e := by
  exact (Set.not_subsingleton_iff.mp hA).exists_ne e

/-- As soon as at least two bank edges are enhanced, all enhanced and all
unenhanced lower product rates equal the base rate. -/
theorem lowerEnhancedRate_eq_base_of_not_subsingleton
    {E : Type*} [Fintype E] [DecidableEq E] {A : Set E}
    (hA : ¬ A.Subsingleton) (p p' : unitInterval) (e : E) :
    lowerEnhancedRate (bankK E) A p p' e = (p : ℝ) := by
  classical
  by_cases he : e ∈ A
  · obtain ⟨a, ha, hae⟩ := exists_enhanced_partner hA
    exact lowerEnhancedRate_eq_base_of_enhanced_partner he ha hae p p'
  · simp [lowerEnhancedRate, he]

/-- The entire lower enhanced rate profile collapses on a non-subsingleton
shared-bank enhanced set. -/
theorem lowerEnhancedRates_eq_const_of_not_subsingleton
    {E : Type*} [Fintype E] [DecidableEq E] {A : Set E}
    (hA : ¬ A.Subsingleton) {p p' : unitInterval} (hp : p ≤ p') :
    lowerEnhancedRates (bankK E) A hp = fun _ => p := by
  funext e
  apply Subtype.ext
  exact lowerEnhancedRate_eq_base_of_not_subsingleton hA p p' e

/-- The lower enhanced law itself, not just its one-point marginals, is the
ordinary base Bernoulli product whenever at least two edges are enhanced. -/
theorem lowerEnhancedLaw_eq_bernoulli_of_not_subsingleton
    {E : Type*} [Fintype E] [DecidableEq E] {A : Set E}
    (hA : ¬ A.Subsingleton) {p p' : unitInterval} (hp : p ≤ p') :
    lowerEnhancedLaw (bankK E) A hp = bernoulliProduct (fun _ => p) := by
  unfold lowerEnhancedLaw
  rw [lowerEnhancedRates_eq_const_of_not_subsingleton hA hp]

/-- At interior `q,p`, the normalized parallel-bank FK denominator lies
strictly between zero and one. -/
lemma bank_denominator_pos_and_lt_one {E : Type*} [Fintype E]
    {q p : NNReal} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < 1 - (1 - (q : ℝ)) * (1 - (p : ℝ)) ^ Fintype.card E ∧
      1 - (1 - (q : ℝ)) * (1 - (p : ℝ)) ^ Fintype.card E < 1 := by
  have hq0R : (0 : ℝ) < q := by exact_mod_cast hq0
  have hq1R : (q : ℝ) < 1 := by exact_mod_cast hq1
  have hp0R : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp1R : (p : ℝ) < 1 := by exact_mod_cast hp1
  have ha0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1R
  have ha1 : 1 - (p : ℝ) ≤ 1 := by linarith
  have hpos : 0 < (1 - (p : ℝ)) ^ Fintype.card E := pow_pos ha0 _
  have hle : (1 - (p : ℝ)) ^ Fintype.card E ≤ 1 := pow_le_one₀ ha0.le ha1
  have hmul : (1 - (q : ℝ)) * (1 - (p : ℝ)) ^ Fintype.card E ≤ 1 - q := by
    exact mul_le_of_le_one_right (sub_nonneg.mpr hq1R.le) hle
  have hmulpos : 0 < (1 - (q : ℝ)) * (1 - (p : ℝ)) ^ Fintype.card E :=
    mul_pos (sub_pos.mpr hq1R) hpos
  constructor <;> linarith

/-- The genuine normalized FK open marginal is strictly above the ordinary
base rate on every parallel bank at `0 < q < 1` and `0 < p < 1`. -/
theorem baseRate_lt_bank_fkMeasure_open
    {E : Type*} [Fintype E] [DecidableEq E]
    {q p : NNReal} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (e : E) :
    (p : ℝ) <
      (((bank E).fkMeasure hq0 hp1.le (bank E).freeBoundary)
        {ω | ω e = true}).toReal := by
  rw [bank_fkMeasure_open_toReal hq0 hp1.le e]
  have hden := bank_denominator_pos_and_lt_one (E := E) hq0 hq1 hp0 hp1
  have hrewrite :
      1 - (1 - (p : ℝ)) ^ Fintype.card E +
          (q : ℝ) * (1 - (p : ℝ)) ^ Fintype.card E =
        1 - (1 - (q : ℝ)) * (1 - (p : ℝ)) ^ Fintype.card E := by ring
  rw [hrewrite, lt_div_iff₀ hden.1]
  have hp0R : (0 : ℝ) < p := by exact_mod_cast hp0
  calc
    (p : ℝ) * (1 - (1 - (q : ℝ)) * (1 - (p : ℝ)) ^ Fintype.card E) < p * 1 :=
      mul_lt_mul_of_pos_left hden.2 hp0R
    _ = p := mul_one _

/-- Two enhanced parallel edges therefore give a strict enhancement failure:
the lower rate remains `p`, while the actual FK open marginal is larger. -/
theorem lowerEnhancedRate_lt_bank_fkMeasure_open_of_partner
    {E : Type*} [Fintype E] [DecidableEq E] {A : Set E} {e a : E}
    (he : e ∈ A) (ha : a ∈ A) (hae : a ≠ e)
    {q p : NNReal} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (p' : unitInterval) :
    lowerEnhancedRate (bankK E) A
        (⟨(p : ℝ), p.coe_nonneg, by exact_mod_cast hp1.le⟩ : unitInterval) p' e <
      (((bank E).fkMeasure hq0 hp1.le (bank E).freeBoundary)
        {ω | ω e = true}).toReal := by
  rw [lowerEnhancedRate_eq_base_of_enhanced_partner he ha hae]
  exact baseRate_lt_bank_fkMeasure_open hq0 hq1 hp0 hp1 e

/-- The collapsed multi-edge lower law assigns only base mass to an open edge,
strictly below the genuine normalized FK mass. -/
theorem lowerEnhancedLaw_open_lt_bank_fkMeasure_of_not_subsingleton
    {E : Type*} [Fintype E] [DecidableEq E] {A : Set E}
    (hA : ¬ A.Subsingleton) {p' : unitInterval}
    {q p : NNReal} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : (⟨(p : ℝ), p.coe_nonneg, by exact_mod_cast hp1.le⟩ : unitInterval) ≤ p') (e : E) :
    (lowerEnhancedLaw (bankK E) A hp {ω | ω e = true}).toReal <
      (((bank E).fkMeasure hq0 hp1.le (bank E).freeBoundary)
        {ω | ω e = true}).toReal := by
  rw [lowerEnhancedLaw_eq_bernoulli_of_not_subsingleton hA hp,
    bernoulliProduct_apply_open]
  change (p : ℝ) < _
  exact baseRate_lt_bank_fkMeasure_open hq0 hq1 hp0 hp1 e

/-- A subsingleton enhanced set containing `e` is exactly the singleton. -/
lemma eq_enhancedEdge_of_subsingleton {E : Type*} {A : Set E}
    (hA : A.Subsingleton) {e : E} (he : e ∈ A) : A = enhancedEdge e := by
  ext a
  constructor
  · intro ha
    have hae : a = e := hA ha he
    simpa [enhancedEdge] using hae
  · intro ha
    have hae : a = e := by simpa [enhancedEdge] using ha
    rwa [hae]

/-- Sharp alternative to the multi-edge collapse: a subsingleton enhanced set
recovers the singleton closed-certificate rate exactly. -/
theorem lowerEnhancedRate_of_subsingleton
    {E : Type*} [Fintype E] [DecidableEq E] {A : Set E}
    (hA : A.Subsingleton) {p p' : unitInterval} (hp : p ≤ p')
    {e : E} (he : e ∈ A) :
    lowerEnhancedRate (bankK E) A p p' e =
      (p : ℝ) + ((p' : ℝ) - p) *
        (1 - (p' : ℝ)) ^ (Fintype.card E - 1) := by
  rw [eq_enhancedEdge_of_subsingleton hA he]
  exact lowerEnhancedRate_bank p p' hp e

/-- With strict ordered rates and a nonzero cutoff, the singleton branch is
strictly enhanced.  This is the positive alternative to the multi-edge
collapse, not an asymptotic comparison. -/
theorem baseRate_lt_lowerEnhancedRate_of_subsingleton
    {E : Type*} [Fintype E] [DecidableEq E] {A : Set E}
    (hA : A.Subsingleton) {p p' : unitInterval} (hp : p < p') (hp' : p' < 1)
    {e : E} (he : e ∈ A) :
    (p : ℝ) < lowerEnhancedRate (bankK E) A p p' e := by
  rw [lowerEnhancedRate_of_subsingleton hA hp.le he]
  have hpR : (p : ℝ) < p' := by exact_mod_cast hp
  have hp'R : (p' : ℝ) < 1 := by exact_mod_cast hp'
  have hpos : 0 < ((p' : ℝ) - p) *
      (1 - (p' : ℝ)) ^ (Fintype.card E - 1) :=
    mul_pos (sub_pos.mpr hpR) (pow_pos (sub_pos.mpr hp'R) _)
  linarith

/-- The cutoff on that singleton branch is genuinely nonzero when `p' < 1`. -/
theorem singleton_certificateProbability_pos
    {E : Type*} [Fintype E] [DecidableEq E] {p' : unitInterval}
    (hp' : p' < 1) (e : E) :
    0 < certificateProbability (bankK E) (enhancedEdge e) e (fun _ => p') := by
  rw [certificateProbability_const]
  have hp'R : (p' : ℝ) < 1 := by exact_mod_cast hp'
  exact pow_pos (sub_pos.mpr hp'R) _

end
end FK.ParallelMultiEnhancementObstruction

#print axioms FK.ParallelMultiEnhancementObstruction.singleOpen
#print axioms FK.ParallelMultiEnhancementObstruction.singleOpen_same
#print axioms FK.ParallelMultiEnhancementObstruction.singleOpen_of_ne
#print axioms FK.ParallelMultiEnhancementObstruction.not_hasClosedCutset_of_soleOpenConnection
#print axioms FK.ParallelMultiEnhancementObstruction.not_hasClosedCutset_of_enhanced_partner
#print axioms FK.ParallelMultiEnhancementObstruction.certificateEvent_eq_empty_of_enhanced_partner
#print axioms FK.ParallelMultiEnhancementObstruction.certificateProbability_eq_zero_of_enhanced_partner
#print axioms FK.ParallelMultiEnhancementObstruction.cutsetWeight_eq_zero_of_enhanced_partner
#print axioms FK.ParallelMultiEnhancementObstruction.lowerEnhancedRate_eq_base_of_enhanced_partner
#print axioms FK.ParallelMultiEnhancementObstruction.exists_enhanced_partner
#print axioms FK.ParallelMultiEnhancementObstruction.lowerEnhancedRate_eq_base_of_not_subsingleton
#print axioms FK.ParallelMultiEnhancementObstruction.lowerEnhancedRates_eq_const_of_not_subsingleton
#print axioms FK.ParallelMultiEnhancementObstruction.lowerEnhancedLaw_eq_bernoulli_of_not_subsingleton
#print axioms FK.ParallelMultiEnhancementObstruction.bank_denominator_pos_and_lt_one
#print axioms FK.ParallelMultiEnhancementObstruction.baseRate_lt_bank_fkMeasure_open
#print axioms FK.ParallelMultiEnhancementObstruction.lowerEnhancedRate_lt_bank_fkMeasure_open_of_partner
#print axioms FK.ParallelMultiEnhancementObstruction.lowerEnhancedLaw_open_lt_bank_fkMeasure_of_not_subsingleton
#print axioms FK.ParallelMultiEnhancementObstruction.eq_enhancedEdge_of_subsingleton
#print axioms FK.ParallelMultiEnhancementObstruction.lowerEnhancedRate_of_subsingleton
#print axioms FK.ParallelMultiEnhancementObstruction.baseRate_lt_lowerEnhancedRate_of_subsingleton
#print axioms FK.ParallelMultiEnhancementObstruction.singleton_certificateProbability_pos
