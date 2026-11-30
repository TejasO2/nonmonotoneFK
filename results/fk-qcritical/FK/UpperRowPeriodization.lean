import FK.PeriodizedMeanObstruction
import FK.SquareLatticePhaseObstruction

/-!
# Infinite-volume periodization of the actual FK upper profile

The cycle-thinned set consists of the horizontal bonds on one residue class
of rows.  Uniformly randomizing that residue gives an infinite-volume,
translation-invariant mixture of the actual `FK.Phases.upperWeights` product
laws.  We prove the transport formula, exact component and mixture edge rates,
and the nonpercolation conclusion supplied by a common subcritical majorant.
No essential-enhancement critical shift is inferred from the averaged rate.
-/

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal NNReal unitInterval Classical Topology BigOperators Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.UpperRowPeriodization

open FK.PlaneTopology.GridFrontier
open FK.BernoulliShift FK.BernoulliShift.SquareGrid
open FK.PeriodizedMean
open FK.Enhancement FK.Phases

/-- `upperWeights` is covariant under every edge equivalence, with both
enhancement sets transported by their actual images. -/
lemma upperWeights_apply_equiv {E F : Type*} (T : E ≃ F) (Eb Ee : Set E)
    (n m : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q) (f : F) :
    upperWeights Eb Ee n m hp0 hp1 hq (T.symm f) =
      upperWeights (T '' Eb) (T '' Ee) n m hp0 hp1 hq f := by
  apply Subtype.ext
  change upperWeightsReal Eb Ee n m p q (T.symm f) =
    upperWeightsReal (T '' Eb) (T '' Ee) n m p q f
  have hb : T.symm f ∈ Eb ↔ f ∈ T '' Eb := by
    constructor
    · intro h
      exact ⟨T.symm f, h, T.apply_symm_apply f⟩
    · rintro ⟨e, he, rfl⟩
      simpa
  have he : T.symm f ∈ Ee ↔ f ∈ T '' Ee := by
    constructor
    · intro h
      exact ⟨T.symm f, h, T.apply_symm_apply f⟩
    · rintro ⟨e, he, rfl⟩
      simpa
  simp only [upperWeightsReal, hb, he]

/-- The infinite inhomogeneous Bernoulli product has the same exact covariance
under every edge automorphism. -/
lemma map_upperWeights_product_equiv {E : Type*} (T : E ≃ E) (Eb Ee : Set E)
    (n m : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q) :
    Measure.map (coordShift (X := Bool) T)
      (FKLimit.bernoulliProduct (upperWeights Eb Ee n m hp0 hp1 hq) :
        Measure (FKLimit.Configuration E)) =
      (FKLimit.bernoulliProduct (upperWeights (T '' Eb) (T '' Ee) n m hp0 hp1 hq) :
        Measure (FKLimit.Configuration E)) := by
  rw [map_coordShift_bernoulliProduct]
  apply congrArg (fun r : E → unitInterval =>
    (FKLimit.bernoulliProduct r : Measure (FKLimit.Configuration E)))
  funext f
  exact upperWeights_apply_equiv T Eb Ee n m hp0 hp1 hq f

/-- Bonds whose two endpoints lie in the distinguished residue class of rows.
For `k > 1` these are horizontal bonds; for `k = 1` the predicate includes all
bonds, which is harmless for the horizontal test-edge formulas below. -/
def selectedRowSet {k : ℕ} (j : ZMod k) : Set gridGraph.edgeSet :=
  {e | OnPeriodRow j e}

/-- The actual Proposition 4.2 upper product profile with a periodic cycle set. -/
def upperRowProfile {k : ℕ} (j : ShiftIndex k) (n m : ℕ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q) :
    gridGraph.edgeSet → unitInterval :=
  upperWeights ∅ (selectedRowSet j.2) n m hp0 hp1 hq

/-- Translating the profile shifts precisely the residue class of its cycle set. -/
lemma upperRowProfile_translate_symm {k : ℕ} (a : GridV) (j : ShiftIndex k)
    (n m : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q)
    (e : gridGraph.edgeSet) :
    upperRowProfile j n m hp0 hp1 hq ((edgeTranslation a).symm e) =
      upperRowProfile (j + (0, (a.2 : ZMod k))) n m hp0 hp1 hq e := by
  apply Subtype.ext
  change upperWeightsReal ∅ (selectedRowSet j.2) n m p q
      ((edgeTranslation a).symm e) =
    upperWeightsReal ∅ (selectedRowSet (j.2 + (a.2 : ZMod k))) n m p q e
  simp only [upperWeightsReal, selectedRowSet, Set.mem_setOf_eq,
    onPeriodRow_translate_symm, Set.mem_empty_iff_false, ↓reduceIte]

/-- An inhomogeneous upper product transports to the shifted residue class. -/
lemma map_upperRowProfile_translation {k : ℕ} (a : GridV) (j : ShiftIndex k)
    (n m : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q) :
    Measure.map (coordShift (X := Bool) (edgeTranslation a))
      (FKLimit.bernoulliProduct (upperRowProfile j n m hp0 hp1 hq) :
        Measure (FKLimit.Configuration gridGraph.edgeSet)) =
      FKLimit.bernoulliProduct
        (upperRowProfile (j + (0, (a.2 : ZMod k))) n m hp0 hp1 hq) := by
  rw [map_coordShift_bernoulliProduct]
  apply congrArg (fun r : gridGraph.edgeSet → unitInterval =>
    (FKLimit.bernoulliProduct r : Measure (FKLimit.Configuration gridGraph.edgeSet)))
  funext e
  exact upperRowProfile_translate_symm a j n m hp0 hp1 hq e

/-- The genuine infinite-volume uniform-phase mixture of upper FK products. -/
noncomputable def upperRowMixture (k : ℕ) [NeZero k] (n m : ℕ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q) :
    ProbabilityMeasure (FKLimit.Configuration gridGraph.edgeSet) :=
  uniformProductMixture (fun j : ShiftIndex k => upperRowProfile j n m hp0 hp1 hq)

/-- The infinite-volume upper mixture is invariant under every grid translation. -/
theorem map_upperRowMixture_translation (k : ℕ) [NeZero k] (a : GridV)
    (n m : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q) :
    Measure.map (coordShift (X := Bool) (edgeTranslation a))
      (upperRowMixture k n m hp0 hp1 hq : Measure
        (FKLimit.Configuration gridGraph.edgeSet)) =
      (upperRowMixture k n m hp0 hp1 hq : Measure
        (FKLimit.Configuration gridGraph.edgeSet)) := by
  let e : ShiftIndex k ≃ ShiftIndex k :=
    Equiv.addRight (0, (a.2 : ZMod k))
  exact map_uniformProductMixture
    (fun j : ShiftIndex k => upperRowProfile j n m hp0 hp1 hq)
    (coordShift (X := Bool) (edgeTranslation a))
    (measurable_coordShift (edgeTranslation a)) e
    (fun j => map_upperRowProfile_translation a j n m hp0 hp1 hq)

@[simp] lemma upperRowProfile_testEdge_q_le {k : ℕ} (j : ShiftIndex k)
    (n m : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q)
    (hple : p ≤ fkPrime p q) :
    (upperRowProfile j n m hp0 hp1 hq testEdge : ℝ) =
      if j.2 = 0 then fkPrime p q - pathEnhancement p q m else fkPrime p q := by
  change upperWeightsReal ∅ (selectedRowSet j.2) n m p q testEdge = _
  rw [upperWeightsReal_of_le hple]
  have hP : OnPeriodRow j.2 testEdge ↔ j.2 = 0 := by
    unfold OnPeriodRow testEdge
    rw [Sym2.lift_mk]
    simp [eq_comm]
  simp only [selectedRowSet, Set.mem_setOf_eq]
  by_cases hm : OnPeriodRow j.2 testEdge
  · rw [if_pos hm, if_pos (hP.mp hm)]
  · rw [if_neg hm, if_neg (fun hj => hm (hP.mpr hj)), sub_zero]

/-- Exact open-edge probability in each phase of the actual upper profile. -/
lemma upperRowProfile_testEdge_measure_q_le {k : ℕ} (j : ShiftIndex k)
    (n m : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q)
    (hple : p ≤ fkPrime p q) :
    (FKLimit.bernoulliProduct (upperRowProfile j n m hp0 hp1 hq) :
      Measure (FKLimit.Configuration gridGraph.edgeSet)) {ω | ω testEdge = true} =
      if j.2 = 0 then ENNReal.ofReal (fkPrime p q - pathEnhancement p q m)
        else ENNReal.ofReal (fkPrime p q) := by
  change (FK.Phases.bernoulliProduct (upperRowProfile j n m hp0 hp1 hq) :
    Measure (FKLimit.Configuration gridGraph.edgeSet)) {ω | ω testEdge = true} = _
  rw [FK.Phases.bernoulliProduct_apply_open, upperRowProfile_testEdge_q_le j n m hp0 hp1 hq hple]
  split_ifs <;> rfl

/-- The pointwise form of the common homogeneous upper bound. -/
lemma upperRowProfile_le_prime {k : ℕ} (j : ShiftIndex k) (n m : ℕ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q)
    (hple : p ≤ fkPrime p q) (e : gridGraph.edgeSet) :
    upperRowProfile j n m hp0 hp1 hq e ≤
      (⟨fkPrime p q, fkPrime_nonneg hp0 hp1 hq, fkPrime_le_one hp0 hp1 hq⟩ : unitInterval) := by
  change upperWeightsReal ∅ (selectedRowSet j.2) n m p q e ≤ fkPrime p q
  rw [upperWeightsReal_of_le hple]
  by_cases he : e ∈ selectedRowSet j.2
  · simp only [if_pos he]
    exact sub_le_self _ (pathEnhancement_nonneg hp0 hp1 hq m)
  · simp [he]

/-- Every upper component is majorized by the homogeneous `fkPrime` product. -/
theorem upperRowMixture_upper_bound (k : ℕ) [NeZero k] (n m : ℕ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q)
    (hple : p ≤ fkPrime p q) :
    FKLimit.StochasticallyDominates
      (FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet =>
        (⟨fkPrime p q, fkPrime_nonneg hp0 hp1 hq, fkPrime_le_one hp0 hp1 hq⟩ : unitInterval)))
      (upperRowMixture k n m hp0 hp1 hq) := by
  exact uniformProductMixture_bernoulli_upper_bound _ _
    (fun j e => upperRowProfile_le_prime j n m hp0 hp1 hq hple e)

/-- The common-majorant criterion gives actual infinite-volume nonpercolation
when the unthinned rate `fkPrime p q` is subcritical. -/
theorem upperRowMixture_nonpercolating_of_prime_subcritical
    (k : ℕ) [NeZero k] (n m : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q) (hple : p ≤ fkPrime p q)
    (hpc : fkPrime p q < criticalProb gridGraph FK.SquareLatticeStar.origin) :
    (upperRowMixture k n m hp0 hp1 hq : Measure
      (FKLimit.Configuration gridGraph.edgeSet))
      (FK.EssentialWindow.Percolating gridGraph) = 0 := by
  exact uniformProductMixture_nonpercolating_of_const_subcritical
    (G := gridGraph) FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin
    (fun j : ShiftIndex k => upperRowProfile j n m hp0 hp1 hq)
    (⟨fkPrime p q, fkPrime_nonneg hp0 hp1 hq, fkPrime_le_one hp0 hp1 hq⟩ : unitInterval)
    (fun j e => upperRowProfile_le_prime j n m hp0 hp1 hq hple e) hpc

/-- Averaging over `k` horizontal phases decrements one part in `k`. -/
lemma periodicPhase_average (k : ℕ) [NeZero k] (a b : ℝ) :
    (∑ j : ShiftIndex k, (Fintype.card (ShiftIndex k) : ℝ)⁻¹ *
      (if j.2 = 0 then b else a)) = a - (k : ℝ)⁻¹ * (a - b) := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  simp only [Fintype.sum_prod_type, Fintype.card_prod, ZMod.card, Nat.cast_mul]
  have hrow (x : ZMod k) :
      (∑ y : ZMod k, ((k : ℝ) * (k : ℝ))⁻¹ * (if y = 0 then b else a)) =
        ((k : ℝ) * (k : ℝ))⁻¹ * ((k : ℝ) * a + (b - a)) := by
    calc
      _ = ∑ y : ZMod k, (((k : ℝ) * (k : ℝ))⁻¹ * a +
          if y = 0 then ((k : ℝ) * (k : ℝ))⁻¹ * (b - a) else 0) := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : y = 0
        · simp [hy]
          ring
        · simp [hy]
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          ZMod.card, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
  calc
    _ = ∑ _x : ZMod k, ((k : ℝ) * (k : ℝ))⁻¹ * ((k : ℝ) * a + (b - a)) :=
      Finset.sum_congr rfl (fun x _ => hrow x)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp [hk]
      ring

/-- Exact stationary horizontal-edge rate of the infinite-volume upper mixture. -/
theorem upperRowMixture_testEdge_measure_q_le (k : ℕ) [NeZero k] (n m : ℕ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q)
    (hple : p ≤ fkPrime p q) (hεle : pathEnhancement p q m ≤ fkPrime p q) :
    (upperRowMixture k n m hp0 hp1 hq : Measure
      (FKLimit.Configuration gridGraph.edgeSet)) {ω | ω testEdge = true} =
      ENNReal.ofReal (fkPrime p q - (k : ℝ)⁻¹ * pathEnhancement p q m) := by
  have hm : MeasurableSet {ω : FKLimit.Configuration gridGraph.edgeSet |
      ω testEdge = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply testEdge)
  change ((clockLaw (G := ShiftIndex k) : Measure (ShiftIndex k)).bind
    (productKernel (fun j : ShiftIndex k => upperRowProfile j n m hp0 hp1 hq)))
      {ω | ω testEdge = true} = _
  rw [Measure.bind_apply hm
    (productKernel (fun j : ShiftIndex k => upperRowProfile j n m hp0 hp1 hq)).aemeasurable,
    lintegral_fintype]
  have hterm (j : ShiftIndex k) :
      (productKernel (fun j : ShiftIndex k => upperRowProfile j n m hp0 hp1 hq) j)
        {ω | ω testEdge = true} =
        if j.2 = 0 then ENNReal.ofReal (fkPrime p q - pathEnhancement p q m)
          else ENNReal.ofReal (fkPrime p q) := by
    exact upperRowProfile_testEdge_measure_q_le j n m hp0 hp1 hq hple
  simp_rw [hterm, clockLaw_apply_singleton]
  have hw : 0 ≤ (Fintype.card (ShiftIndex k) : ℝ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (ShiftIndex k)),
      0 ≤ (Fintype.card (ShiftIndex k) : ℝ)⁻¹ *
        (if j.2 = 0 then fkPrime p q - pathEnhancement p q m else fkPrime p q) := by
    intro j _
    apply mul_nonneg hw
    by_cases hj : j.2 = 0
    · simpa [hj] using sub_nonneg.mpr hεle
    · simpa [hj] using fkPrime_nonneg hp0 hp1 hq
  have harith : fkPrime p q - (k : ℝ)⁻¹ *
      (fkPrime p q - (fkPrime p q - pathEnhancement p q m)) =
      fkPrime p q - (k : ℝ)⁻¹ * pathEnhancement p q m := by ring
  rw [← harith, ← periodicPhase_average k (fkPrime p q)
    (fkPrime p q - pathEnhancement p q m), ENNReal.ofReal_sum_of_nonneg hnonneg]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.2 = 0
  · simp only [hj, ite_true]
    rw [mul_comm, ← ENNReal.ofReal_mul hw]
  · simp only [hj, ite_false]
    rw [mul_comm, ← ENNReal.ofReal_mul hw]

/-- The decrement in the stationary edge rate is strict when the path
enhancement is positive. -/
theorem upperRowMixture_testEdge_measure_lt_prime (k : ℕ) [NeZero k] (n m : ℕ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q)
    (hple : p ≤ fkPrime p q) (hεpos : 0 < pathEnhancement p q m)
    (hεle : pathEnhancement p q m ≤ fkPrime p q) :
    (upperRowMixture k n m hp0 hp1 hq : Measure
      (FKLimit.Configuration gridGraph.edgeSet)) {ω | ω testEdge = true} <
      ENNReal.ofReal (fkPrime p q) := by
  rw [upperRowMixture_testEdge_measure_q_le k n m hp0 hp1 hq hple hεle]
  apply (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le hεpos hεle)).mpr
  have hk : 0 < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne k))
  have hdrop : 0 < (k : ℝ)⁻¹ * pathEnhancement p q m :=
    mul_pos (inv_pos.mpr hk) hεpos
  linarith

/-- A common lower law majorizes every mixture component in the stochastic
order, so it is dominated by the full mixture. -/
theorem uniformProductMixture_lower_bound {G E : Type*} [Fintype G] [Nonempty G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] (r : G → E → unitInterval)
    {ν : ProbabilityMeasure (FKLimit.Configuration E)}
    (hdom : ∀ g, FKLimit.StochasticallyDominates (FKLimit.bernoulliProduct (r g)) ν) :
    FKLimit.StochasticallyDominates (uniformProductMixture r) ν := by
  exact FKLimit.kernelMixture_lower_bound (clockLaw (G := G)) (productKernel r) hdom

/-- The complementary pointwise lower bound for every actual upper profile. -/
lemma prime_sub_path_le_upperRowProfile {k : ℕ} (j : ShiftIndex k) (n m : ℕ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q)
    (hple : p ≤ fkPrime p q) (hεle : pathEnhancement p q m ≤ fkPrime p q)
    (e : gridGraph.edgeSet) :
    (⟨fkPrime p q - pathEnhancement p q m, sub_nonneg.mpr hεle,
      (sub_le_self _ (pathEnhancement_nonneg hp0 hp1 hq m)).trans
        (fkPrime_le_one hp0 hp1 hq)⟩ : unitInterval) ≤
      upperRowProfile j n m hp0 hp1 hq e := by
  change fkPrime p q - pathEnhancement p q m ≤
    upperWeightsReal ∅ (selectedRowSet j.2) n m p q e
  rw [upperWeightsReal_of_le hple]
  by_cases he : e ∈ selectedRowSet j.2
  · simp [he]
  · simp only [if_neg he, sub_zero]
    exact sub_le_self _ (pathEnhancement_nonneg hp0 hp1 hq m)

/-- Every phase, hence the full stationary mixture, percolates with probability
one when the uniformly thinned lower rate is supercritical. -/
theorem upperRowMixture_percolating_of_prime_sub_path_supercritical
    (k : ℕ) [NeZero k] (n m : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q) (hple : p ≤ fkPrime p q)
    (hεle : pathEnhancement p q m ≤ fkPrime p q)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin <
      fkPrime p q - pathEnhancement p q m) :
    (upperRowMixture k n m hp0 hp1 hq : Measure
      (FKLimit.Configuration gridGraph.edgeSet))
      (FK.EssentialWindow.Percolating gridGraph) = 1 := by
  let B : unitInterval := ⟨fkPrime p q - pathEnhancement p q m,
    sub_nonneg.mpr hεle,
    (sub_le_self _ (pathEnhancement_nonneg hp0 hp1 hq m)).trans
      (fkPrime_le_one hp0 hp1 hq)⟩
  have hdom : FKLimit.StochasticallyDominates (upperRowMixture k n m hp0 hp1 hq)
      (FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet => B)) := by
    apply uniformProductMixture_lower_bound
    intro j
    apply FK.EssentialWindow.stochasticallyDominates_bernoulliProduct_of_le
    intro e
    exact prime_sub_path_le_upperRowProfile j n m hp0 hp1 hq hple hεle e
  apply FK.EssentialWindow.measure_eq_one_of_stochasticallyDominates hdom
    (FK.EssentialWindow.measurableSet_percolating gridGraph
      FK.SquareLatticeStar.grid_connected)
    (FK.EssentialWindow.isUpperSet_percolating gridGraph)
  exact FK.ReferenceBaseline.percolation_percolating_eq_one gridGraph
    FK.SquareLatticeStar.origin hpc

/-- Paper-regime form: all scalar side conditions follow from
`0 < p < 1` and `0 < q < 1`. -/
theorem upperRowMixture_testEdge_measure_q_lt_one (k : ℕ) [NeZero k] (n m : ℕ)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1) :
    (upperRowMixture k n m hp0.le hp1.le hq : Measure
      (FKLimit.Configuration gridGraph.edgeSet)) {ω | ω testEdge = true} =
      ENNReal.ofReal (fkPrime p q - (k : ℝ)⁻¹ * pathEnhancement p q m) := by
  have hple : p ≤ fkPrime p q := le_fkPrime_of_q_le_one hp0.le hp1.le hq hq1.le
  have hεle : pathEnhancement p q m ≤ fkPrime p q := by
    have h := pathEnhancement_le_gap hp0.le hp1.le hq m
    rw [abs_of_nonneg (sub_nonneg.mpr hple)] at h
    linarith
  exact upperRowMixture_testEdge_measure_q_le k n m hp0.le hp1.le hq hple hεle

/-- In the paper regime the stationary horizontal rate is strictly below the
unthinned rate `fkPrime p q`; this is an edge-rate statement, not a critical
point assertion. -/
theorem upperRowMixture_testEdge_measure_lt_prime_q_lt_one
    (k : ℕ) [NeZero k] (n m : ℕ) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1) :
    (upperRowMixture k n m hp0.le hp1.le hq : Measure
      (FKLimit.Configuration gridGraph.edgeSet)) {ω | ω testEdge = true} <
      ENNReal.ofReal (fkPrime p q) := by
  have hple : p ≤ fkPrime p q := le_fkPrime_of_q_le_one hp0.le hp1.le hq hq1.le
  have hεle : pathEnhancement p q m ≤ fkPrime p q := by
    have h := pathEnhancement_le_gap hp0.le hp1.le hq m
    rw [abs_of_nonneg (sub_nonneg.mpr hple)] at h
    linarith
  have hεpos : 0 < pathEnhancement p q m :=
    pathEnhancement_pos hp0 hp1 hq (ne_of_lt hq1) m
  exact upperRowMixture_testEdge_measure_lt_prime k n m hp0.le hp1.le hq
    hple hεpos hεle

/-- At the source obstruction's parameters `p = q = 1/2`, `m = 1`, a selected
horizontal phase has rate `7/12` and every other phase has rate `2/3`. -/
lemma upperRowProfile_half_testEdge_rate {k : ℕ} (j : ShiftIndex k) :
    (upperRowProfile j 0 1 (p := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) testEdge : ℝ) =
      if j.2 = 0 then 7 / 12 else 2 / 3 := by
  have hple : (1 / 2 : ℝ) ≤ fkPrime (1 / 2) (1 / 2) := by
    norm_num [fkPrime]
  rw [upperRowProfile_testEdge_q_le j 0 1 (by norm_num) (by norm_num)
    (by norm_num) hple, pathEnhancement_of_le hple]
  norm_num [fkPrime]

/-- The exact stationary horizontal-edge mass at `p = q = 1/2`, `m = 1` is
`2/3 - 1/(12k)`. -/
theorem upperRowMixture_half_testEdge_measure (k : ℕ) [NeZero k] :
    (upperRowMixture k 0 1 (p := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) : Measure
        (FKLimit.Configuration gridGraph.edgeSet)) {ω | ω testEdge = true} =
      ENNReal.ofReal (2 / 3 - (k : ℝ)⁻¹ * (1 / 12)) := by
  have hple : (1 / 2 : ℝ) ≤ fkPrime (1 / 2) (1 / 2) := by
    norm_num [fkPrime]
  rw [upperRowMixture_testEdge_measure_q_lt_one k 0 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), pathEnhancement_of_le hple]
  norm_num [fkPrime]

end FK.UpperRowPeriodization

-- 01
#print axioms FK.UpperRowPeriodization.upperRowProfile_translate_symm
-- 02
#print axioms FK.UpperRowPeriodization.map_upperRowProfile_translation
-- 03
#print axioms FK.UpperRowPeriodization.map_upperRowMixture_translation
-- 04
#print axioms FK.UpperRowPeriodization.upperRowProfile_testEdge_measure_q_le
-- 05
#print axioms FK.UpperRowPeriodization.upperRowProfile_le_prime
-- 06
#print axioms FK.UpperRowPeriodization.upperRowMixture_upper_bound
-- 07
#print axioms FK.UpperRowPeriodization.upperRowMixture_nonpercolating_of_prime_subcritical
-- 08
#print axioms FK.UpperRowPeriodization.periodicPhase_average
-- 09
#print axioms FK.UpperRowPeriodization.upperRowMixture_testEdge_measure_q_le
-- 10
#print axioms FK.UpperRowPeriodization.upperRowMixture_testEdge_measure_lt_prime
-- 11
#print axioms FK.UpperRowPeriodization.uniformProductMixture_lower_bound
-- 12
#print axioms FK.UpperRowPeriodization.prime_sub_path_le_upperRowProfile
-- 13
#print axioms FK.UpperRowPeriodization.upperRowMixture_percolating_of_prime_sub_path_supercritical
-- 14
#print axioms FK.UpperRowPeriodization.upperRowMixture_testEdge_measure_q_lt_one
-- 15
#print axioms FK.UpperRowPeriodization.upperRowMixture_testEdge_measure_lt_prime_q_lt_one

-- 16
#print axioms FK.UpperRowPeriodization.upperWeights_apply_equiv
-- 17
#print axioms FK.UpperRowPeriodization.map_upperWeights_product_equiv

-- 18
#print axioms FK.UpperRowPeriodization.upperRowProfile_half_testEdge_rate
-- 19
#print axioms FK.UpperRowPeriodization.upperRowMixture_half_testEdge_measure
