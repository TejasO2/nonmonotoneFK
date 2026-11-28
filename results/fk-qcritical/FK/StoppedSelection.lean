import FK.StoppedConditionalObstruction
import Mathlib.Probability.ConditionalProbability

/-!
# Joint stopped-region fibres and their exact obstruction

A random region does not, by itself, define a probability on an attained
fibre.  This module uses the actual normalized conditional measure on each
fibre of a countable stopped history.  Null fibres are zero, positive fibres
are probability measures, and the law of total probability is proved without
discarding either case.  Consequently, equality of the conditionals of two
observables on every attained history fibre implies equality of their masses.

The second part gives a sharp finite countermodel to the stronger assertion
that the conditionally independent ordered coupling supplies this hypothesis.
Both candidates have the same fair one-coordinate marginal and are independent
conditional on the dominant.  The full-region stopped fibre nevertheless has
conditional open probability `2/3`, while the fixed-region free law is fair.
The empty fibre is also computed.  Thus region-dependent reweighting of the
conditional kernels, not a lack of conditional independence or a null-fibre
convention, is the remaining obstruction.

The last section makes that reweighting exact.  On the open candidate fibre,
normalized likelihoods recover the fair law iff `2ℓ(1)=ℓ(0)`; expectation-one
normalization gives `(ℓ(1),ℓ(0))=(3/4,3/2)`.  The actual joint PMF and the
corresponding four joint weights are constructed.  A separate theorem records
the additional history-mixture condition needed for global original-marginal
recovery, so no fibre-to-global implication is smuggled into the correction.

No infinite-volume uniqueness, DLR implication, or Theorem 5.1 claim is made.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators

noncomputable section

namespace FKLimit.JointStoppedRegion

universe u v

/-- The fibre of a joint stopped history. -/
abbrev historyFibre {Ω : Type u} {ι : Type v} [MeasurableSpace ι]
    (H : Ω → ι) (i : ι) : Set Ω := H ⁻¹' {i}

/-- The genuine normalized joint law on a history fibre.  On a null fibre this
is zero by the standard conditional-measure convention; it is never presented
as an arbitrary normalized law. -/
noncomputable def historyCond {Ω : Type u} {ι : Type v}
    [MeasurableSpace Ω] [MeasurableSpace ι] (ν : Measure Ω) (H : Ω → ι) (i : ι) :
    Measure Ω := ν[|historyFibre H i]

lemma measurable_historyFibre {Ω : Type u} {ι : Type v}
    [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {H : Ω → ι} (hH : Measurable H) (i : ι) :
    MeasurableSet (historyFibre H i) := hH (measurableSet_singleton i)

lemma historyCond_apply {Ω : Type u} {ι : Type v}
    [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ν : Measure Ω) {H : Ω → ι} (hH : Measurable H) (i : ι) (A : Set Ω) :
    historyCond ν H i A = (ν (historyFibre H i))⁻¹ * ν (historyFibre H i ∩ A) := by
  exact ProbabilityTheory.cond_apply (measurable_historyFibre hH i) ν A

lemma historyCond_eq_zero_of_null {Ω : Type u} {ι : Type v}
    [MeasurableSpace Ω] [MeasurableSpace ι] (ν : Measure Ω) (H : Ω → ι) {i : ι}
    (hi : ν (historyFibre H i) = 0) : historyCond ν H i = 0 := by
  exact ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hi

lemma historyCond_isProbabilityMeasure_of_nonzero {Ω : Type u} {ι : Type v}
    [MeasurableSpace Ω] [MeasurableSpace ι] (ν : Measure Ω) [IsFiniteMeasure ν]
    (H : Ω → ι) {i : ι} (hi : ν (historyFibre H i) ≠ 0) :
    IsProbabilityMeasure (historyCond ν H i) := by
  exact ProbabilityTheory.cond_isProbabilityMeasure hi

/-- **Countable joint stopped-history disintegration.**  Both attained and null
fibres are included.  No product coupling, conditional independence, order, or
DLR hypothesis is used. -/
theorem measure_sum_weighted_historyCond {Ω : Type u} {ι : Type v}
    [MeasurableSpace Ω] [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] (ν : Measure Ω) [IsFiniteMeasure ν]
    {H : Ω → ι} (hH : Measurable H) :
    Measure.sum (fun i ↦ ν (historyFibre H i) • historyCond ν H i) = ν := by
  ext A hA
  rw [Measure.sum_apply _ hA]
  have hfibre : ∀ i, ν (historyFibre H i) * historyCond ν H i A =
      ν (historyFibre H i ∩ A) := by
    intro i
    rw [historyCond, mul_comm, ProbabilityTheory.cond_mul_eq_inter
      (measurable_historyFibre hH i)]
  simp only [Measure.coe_smul, Pi.smul_apply, smul_eq_mul, hfibre]
  rw [← measure_iUnion]
  · congr 1
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨i, hi, hωA⟩ ↦ by simpa [hi] using hωA,
      fun hωA ↦ ⟨H ω, rfl, hωA⟩⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hωi hωj
    exact hij (hωi.1.symm.trans hωj.1)
  · intro i
    exact (measurable_historyFibre hH i).inter hA

/-- Equality on every attained joint-history fibre is exactly enough to compare
two event masses.  Equality on null fibres need not be assumed separately. -/
theorem measure_eq_of_historyCond_eq_on_attained {Ω : Type u} {ι : Type v}
    [MeasurableSpace Ω] [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] (ν : Measure Ω) [IsFiniteMeasure ν]
    {H : Ω → ι} (hH : Measurable H) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ i, ν (historyFibre H i) ≠ 0 → historyCond ν H i A = historyCond ν H i B) :
    ν A = ν B := by
  have hdecomp := measure_sum_weighted_historyCond (ν := ν) hH
  have hdecompA := congrArg (fun μ : Measure Ω ↦ μ A) hdecomp
  have hdecompB := congrArg (fun μ : Measure Ω ↦ μ B) hdecomp
  rw [Measure.sum_apply _ hA] at hdecompA
  rw [Measure.sum_apply _ hB] at hdecompB
  rw [← hdecompA, ← hdecompB]
  apply tsum_congr
  intro i
  simp only [Measure.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hi : ν (historyFibre H i) = 0
  · simp [hi]
  · rw [h i hi]

/-- Real-valued event form of the attained-fibre criterion. -/
theorem measure_real_eq_of_historyCond_eq_on_attained {Ω : Type u} {ι : Type v}
    [MeasurableSpace Ω] [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] (ν : Measure Ω) [IsFiniteMeasure ν]
    {H : Ω → ι} (hH : Measurable H) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ i, ν (historyFibre H i) ≠ 0 → historyCond ν H i A = historyCond ν H i B) :
    ν.real A = ν.real B := by
  rw [Measure.real, Measure.real,
    measure_eq_of_historyCond_eq_on_attained ν hH hA hB h]

/-- **Cofinal joint-stage mechanism.**  If two genuine stopped conditional
stages have integrable asymptotic `L¹` deviation zero, then the two observable
integrals agree.  Each stage is required to be the actual joint conditional
expectation, not merely a fixed-region marginal calculation. -/
theorem integral_eq_of_joint_stopped_deviation_tendsto_zero
    {Ω : Type u} {m₀ : MeasurableSpace Ω} (ν : Measure[m₀] Ω)
    [IsProbabilityMeasure ν] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ m₀) {f₁ f₂ : Ω → ℝ}
    (hf₁ : Integrable f₁ ν) (hf₂ : Integrable f₂ ν)
    (g₁ g₂ : ℕ → Ω → ℝ)
    (hg₁ : ∀ n, Integrable (g₁ n) ν) (hg₂ : ∀ n, Integrable (g₂ n) ν)
    (h₁ : ∀ n, g₁ n =ᵐ[ν] ν[f₁ | m n])
    (h₂ : ∀ n, g₂ n =ᵐ[ν] ν[f₂ | m n])
    (hdev : Tendsto (fun n ↦ ∫ ω, |g₁ n ω - g₂ n ω| ∂ν) atTop (𝓝 0)) :
    (∫ ω, f₁ ω ∂ν) = ∫ ω, f₂ ω ∂ν := by
  have htower₁ : ∀ n, (∫ ω, g₁ n ω ∂ν) = ∫ ω, f₁ ω ∂ν := by
    intro n
    exact FKLimit.StoppedConditionalObstruction.integral_stage_eq_integral_observable_of_ae_eq_condExp
      (hm n) (h₁ n)
  have htower₂ : ∀ n, (∫ ω, g₂ n ω ∂ν) = ∫ ω, f₂ ω ∂ν := by
    intro n
    exact FKLimit.StoppedConditionalObstruction.integral_stage_eq_integral_observable_of_ae_eq_condExp
      (hm n) (h₂ n)
  have hbound : ∀ n, |(∫ ω, g₁ n ω ∂ν) - ∫ ω, g₂ n ω ∂ν| ≤
      ∫ ω, |g₁ n ω - g₂ n ω| ∂ν := by
    intro n
    rw [← integral_sub (hg₁ n) (hg₂ n)]
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (fun ω ↦ g₁ n ω - g₂ n ω) (μ := ν))
  have hzero : Tendsto (fun n ↦ |(∫ ω, g₁ n ω ∂ν) - ∫ ω, g₂ n ω ∂ν|)
      atTop (𝓝 0) := squeeze_zero (fun n ↦ abs_nonneg _) hbound hdev
  have hconst : (fun n ↦ |(∫ ω, g₁ n ω ∂ν) - ∫ ω, g₂ n ω ∂ν|) =
      fun _ : ℕ ↦ |(∫ ω, f₁ ω ∂ν) - ∫ ω, f₂ ω ∂ν| := by
    funext n
    rw [htower₁ n, htower₂ n]
  rw [hconst] at hzero
  have heq : |(∫ ω, f₁ ω ∂ν) - ∫ ω, f₂ ω ∂ν| = 0 := by
    exact tendsto_nhds_unique tendsto_const_nhds hzero
  exact sub_eq_zero.mp (abs_eq_zero.mp heq)

end FKLimit.JointStoppedRegion

namespace FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction

open FKLimit.JointStoppedRegion

/-- `(first candidate, second candidate, common dominant)`. -/
abbrev Triple := Bool × Bool × Bool

/-- The conditional candidate law: fair marginals arise by averaging a
`2/3` law on the upper-open dominant stratum with a point mass on the
upper-closed stratum. -/
def fibreWeight : Bool → Bool → ℝ≥0∞
  | true, true => 2 / 3
  | true, false => 1 / 3
  | false, true => 0
  | false, false => 1

lemma fibreWeight_sum (η : Bool) : ∑ a, fibreWeight η a = 1 := by
  cases η <;>
    simp only [fibreWeight, Fintype.sum_bool] <;>
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp <;>
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)] <;>
    norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]

/-- Each candidate fibre is a genuine PMF. -/
noncomputable def fibreLaw (η : Bool) : PMF Bool :=
  PMF.ofFintype (fibreWeight η) (fibreWeight_sum η)

/-- Dominant point masses. -/
def dominantWeight : Bool → ℝ≥0∞
  | true => 3 / 4
  | false => 1 / 4

lemma dominantWeight_sum : ∑ η, dominantWeight η = 1 := by
  simp only [dominantWeight, Fintype.sum_bool]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]

noncomputable def dominantLaw : PMF Bool :=
  PMF.ofFintype dominantWeight dominantWeight_sum

/-- The independently coupled triple.  At fixed `η`, its weight factors as
`dominantWeight η * fibreWeight η a * fibreWeight η b`. -/
def weight : Triple → ℝ≥0∞
  | (true, true, true) => 1 / 3
  | (true, false, true) => 1 / 6
  | (false, true, true) => 1 / 6
  | (false, false, true) => 1 / 12
  | (false, false, false) => 1 / 4
  | _ => 0

lemma weight_ne_top (z : Triple) : weight z ≠ ∞ := by
  rcases z with ⟨a, b, η⟩
  cases a <;> cases b <;> cases η <;> simp [weight]

lemma weight_sum : ∑ z, weight z = 1 := by
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.sum_ne_top.2 (fun z _ => weight_ne_top z)) (by finiteness)).mp
  rw [ENNReal.toReal_sum (by intro z hz; exact weight_ne_top z)]
  simp only [weight, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]

noncomputable def law : PMF Triple := PMF.ofFintype weight weight_sum

lemma indicator_law_ne_top (A : Set Triple) (z : Triple) :
    A.indicator law z ≠ ∞ := by
  simp only [Set.indicator]
  split
  · exact law.apply_ne_top z
  · exact ENNReal.zero_ne_top

lemma law_sum_indicator_ne_top (A : Set Triple) :
    ∑ z, A.indicator law z ≠ ∞ := by
  exact ENNReal.sum_ne_top.2 (fun z _ => indicator_law_ne_top A z)

@[simp] lemma law_ttt : law (true, true, true) = 1 / 3 := by simp [law, weight]
@[simp] lemma law_tft : law (true, false, true) = 1 / 6 := by simp [law, weight]
@[simp] lemma law_ftt : law (false, true, true) = 1 / 6 := by simp [law, weight]
@[simp] lemma law_fft : law (false, false, true) = 1 / 12 := by simp [law, weight]
@[simp] lemma law_fff : law (false, false, false) = 1 / 4 := by simp [law, weight]
@[simp] lemma law_ttf : law (true, true, false) = 0 := by simp [law, weight]
@[simp] lemma law_tff : law (true, false, false) = 0 := by simp [law, weight]
@[simp] lemma law_ftf : law (false, true, false) = 0 := by simp [law, weight]

@[simp] lemma fibreLaw_apply (η a : Bool) : fibreLaw η a = fibreWeight η a := rfl
@[simp] lemma dominantLaw_apply (η : Bool) : dominantLaw η = dominantWeight η := rfl

/-- Exact conditional independence, pointwise and hence for every set. -/
theorem weight_eq_dominant_mul_fibres (a b η : Bool) :
    law (a, b, η) = dominantLaw η * fibreLaw η a * fibreLaw η b := by
  cases a <;> cases b <;> cases η <;>
    simp only [law, weight, dominantLaw, dominantWeight, fibreLaw, fibreWeight,
      PMF.ofFintype_apply] <;>
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp <;>
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

lemma first_open : law.toMeasure {z | z.1 = true} = 1 / 2 := by
  rw [PMF.toMeasure_apply_fintype]
  apply (ENNReal.toReal_eq_toReal_iff'
    (law_sum_indicator_ne_top _) (by finiteness)).mp
  rw [ENNReal.toReal_sum (fun z _ => indicator_law_ne_top _ z)]
  simp [Set.indicator, Fintype.sum_prod_type, Fintype.sum_bool,
    law_ttt, law_tft, law_ttf, law_tff] <;>
    norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]

lemma second_open : law.toMeasure {z | z.2.1 = true} = 1 / 2 := by
  rw [PMF.toMeasure_apply_fintype]
  apply (ENNReal.toReal_eq_toReal_iff'
    (law_sum_indicator_ne_top _) (by finiteness)).mp
  rw [ENNReal.toReal_sum (fun z _ => indicator_law_ne_top _ z)]
  simp [Set.indicator, Fintype.sum_prod_type, Fintype.sum_bool,
    law_ttt, law_ftt, law_ttf, law_ftf] <;>
    norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]

lemma dominant_open : law.toMeasure {z | z.2.2 = true} = 3 / 4 := by
  rw [PMF.toMeasure_apply_fintype]
  apply (ENNReal.toReal_eq_toReal_iff'
    (law_sum_indicator_ne_top _) (by finiteness)).mp
  rw [ENNReal.toReal_sum (fun z _ => indicator_law_ne_top _ z)]
  simp [Set.indicator, Fintype.sum_prod_type, Fintype.sum_bool,
    law_ttt, law_tft, law_ftt, law_fft] <;>
    norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]

lemma dominant_closed : law.toMeasure {z | z.2.2 = false} = 1 / 4 := by
  rw [PMF.toMeasure_apply_fintype]
  apply (ENNReal.toReal_eq_toReal_iff'
    (law_sum_indicator_ne_top _) (by finiteness)).mp
  rw [ENNReal.toReal_sum (fun z _ => indicator_law_ne_top _ z)]
  simp [Set.indicator, Fintype.sum_prod_type, Fintype.sum_bool,
    law_fff, law_ttf, law_tff, law_ftf] <;>
    norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]

lemma first_order_violation : law.toMeasure {z | ¬ z.1 ≤ z.2.2} = 0 := by
  rw [PMF.toMeasure_apply_fintype]
  simp [Set.indicator, Fintype.sum_prod_type, Fintype.sum_bool]

lemma second_order_violation : law.toMeasure {z | ¬ z.2.1 ≤ z.2.2} = 0 := by
  rw [PMF.toMeasure_apply_fintype]
  simp [Set.indicator, Fintype.sum_prod_type, Fintype.sum_bool]

theorem first_le_dominant_ae : ∀ᵐ z ∂law.toMeasure, z.1 ≤ z.2.2 := by
  rw [ae_iff]
  exact first_order_violation

theorem second_le_dominant_ae : ∀ᵐ z ∂law.toMeasure, z.2.1 ≤ z.2.2 := by
  rw [ae_iff]
  exact second_order_violation

/-- The intended one-coordinate original law on the full selected region. -/
def fairWeight : Bool → ℝ≥0∞
  | _ => 1 / 2

lemma fairWeight_sum : ∑ a, fairWeight a = 1 := by
  simp only [fairWeight, Fintype.sum_bool]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div]

noncomputable def fairLaw : PMF Bool := PMF.ofFintype fairWeight fairWeight_sum

@[simp] lemma fairLaw_apply (a : Bool) : fairLaw a = 1 / 2 := by
  cases a <;> rfl

/-- Both coordinates really have the original, rather than the dominant-fibre,
margin. -/
theorem original_first_marginal : law.map (fun z => z.1) = fairLaw := by
  ext a
  cases a <;>
    simp [PMF.map_apply, tsum_fintype, fairLaw, fairWeight, law, weight,
      Fintype.sum_prod_type, Finset.sum_filter] <;>
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp <;>
    norm_num [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_inv]

theorem original_second_marginal : law.map (fun z => z.2.1) = fairLaw := by
  ext a
  cases a <;>
    simp [PMF.map_apply, tsum_fintype, fairLaw, fairWeight, law, weight,
      Fintype.sum_prod_type, Finset.sum_filter] <;>
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp <;>
    norm_num [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_inv]

theorem original_dominant_marginal : law.map (fun z => z.2.2) = dominantLaw := by
  ext η
  cases η <;>
    simp [PMF.map_apply, tsum_fintype, dominantLaw, dominantWeight, law, weight,
      Fintype.sum_prod_type, Finset.sum_filter] <;>
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp <;>
    norm_num [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_inv]

/-- The integral form of conditional independence given the dominant, with an
arbitrary real-valued dominant observable. -/
theorem conditional_independence_integral (f g k : Bool → ℝ) :
    (∫ z, f z.1 * g z.2.1 * k z.2.2 ∂law.toMeasure) =
      ∫ η, (∫ a, f a ∂(fibreLaw η).toMeasure) *
        (∫ b, g b ∂(fibreLaw η).toMeasure) * k η ∂dominantLaw.toMeasure := by
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp_rw [PMF.integral_eq_sum]
  simp [law, weight, dominantLaw, dominantWeight, fibreLaw, fibreWeight,
    Fintype.sum_bool, ENNReal.toReal_div, ENNReal.toReal_inv]
  ring

/-- The two candidate coordinates, selected by one Boolean tag. -/
def candidateBit (side : Bool) (z : Triple) : Bool :=
  if side then z.1 else z.2.1

/-- The genuine joint stopped history.  On the open-dominant atom the full
region leaves both candidates unrevealed, represented by dummy `true` bits.
On the closed-dominant atom both candidates are revealed. -/
def history (z : Triple) : Triple :=
  (z.2.2, if z.2.2 then true else z.1,
    if z.2.2 then true else z.2.1)

def historyCandidate (side : Bool) (h : Triple) : Bool :=
  if side then h.2.1 else h.2.2

abbrev stoppedSigma : MeasurableSpace Triple :=
  MeasurableSpace.comap history inferInstance

def observable (side : Bool) (z : Triple) : ℝ :=
  if candidateBit side z then 1 else 0

def stoppedStage (side : Bool) (z : Triple) : ℝ :=
  if z.2.2 then 2 / 3 else observable side z

def historyStage (side : Bool) (h : Triple) : ℝ :=
  if h.1 then 2 / 3 else if historyCandidate side h then 1 else 0

/-- The common value obtained by incorrectly inserting the original free full-
region marginal into the random stopped stage. -/
def originalStage (z : Triple) : ℝ := if z.2.2 then 1 / 2 else 0

lemma measurable_history : Measurable history := measurable_of_finite _

lemma stoppedSigma_le : stoppedSigma ≤ (inferInstance : MeasurableSpace Triple) := by
  exact measurable_history.comap_le

lemma stoppedStage_eq_comp (side : Bool) :
    stoppedStage side = historyStage side ∘ history := by
  funext z
  rcases z with ⟨a, b, η⟩
  cases side <;> cases a <;> cases b <;> cases η <;> rfl

lemma measurable_stoppedStage (side : Bool) : Measurable[stoppedSigma] (stoppedStage side) := by
  rw [stoppedStage_eq_comp]
  exact (measurable_of_finite _).comp (comap_measurable history)

lemma stronglyMeasurable_stoppedStage (side : Bool) :
    StronglyMeasurable[stoppedSigma] (stoppedStage side) :=
  (measurable_stoppedStage side).stronglyMeasurable

lemma integrable_observable (side : Bool) : Integrable (observable side) law.toMeasure :=
  Integrable.of_finite

lemma integrableOn_stoppedStage (side : Bool) (s : Set Triple) :
    IntegrableOn (stoppedStage side) s law.toMeasure := Integrable.of_finite

/-- The full joint stopped conditional has the defining set-integral identity
for either candidate.  All five possible history values occur in this finite
enumeration; the three inconsistent closed histories have zero mass. -/
theorem setIntegral_stoppedStage (side : Bool) {s : Set Triple}
    (hs : MeasurableSet[stoppedSigma] s) :
    (∫ z in s, stoppedStage side z ∂law.toMeasure) =
      ∫ z in s, observable side z ∂law.toMeasure := by
  rcases hs with ⟨t, ht, rfl⟩
  rw [← integral_indicator (MeasurableSet.of_discrete),
    ← integral_indicator (MeasurableSet.of_discrete)]
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum]
  by_cases h000 : (false, false, false) ∈ t <;>
    by_cases h010 : (false, true, false) ∈ t <;>
    by_cases h001 : (false, false, true) ∈ t <;>
    by_cases h011 : (false, true, true) ∈ t <;>
    by_cases h111 : (true, true, true) ∈ t <;>
    cases side <;>
    simp [Set.indicator, history, stoppedStage, observable, candidateBit,
      Fintype.sum_prod_type, h000, h010, h001, h011, h111] <;>
    norm_num [ENNReal.toReal_div]

 theorem stoppedStage_ae_eq_condExp (side : Bool) :
    stoppedStage side =ᵐ[law.toMeasure]
      law.toMeasure[observable side | stoppedSigma] := by
  exact ae_eq_condExp_of_forall_setIntegral_eq stoppedSigma_le
    (integrable_observable side) (fun s _ _ => integrableOn_stoppedStage side s)
    (fun s hs _ => setIntegral_stoppedStage side hs)
    (stronglyMeasurable_stoppedStage side).aestronglyMeasurable

/-- Almost-everywhere equality upgrades to a point identity on the positive-
mass open history fibre. -/
theorem condExp_observable_at_open (side : Bool) :
    law.toMeasure[observable side | stoppedSigma] (false, false, true) = 2 / 3 := by
  have hpoint : stoppedStage side (false, false, true) =
      law.toMeasure[observable side | stoppedSigma] (false, false, true) := by
    by_contra hne
    have hnull : law.toMeasure {z | ¬ stoppedStage side z =
        law.toMeasure[observable side | stoppedSigma] z} = 0 :=
      ae_iff.mp (stoppedStage_ae_eq_condExp side)
    have hsub : ({(false, false, true)} : Set Triple) ⊆
        {z | ¬ stoppedStage side z =
          law.toMeasure[observable side | stoppedSigma] z} := by
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst z
      exact hne
    have hle := measure_mono (μ := law.toMeasure) hsub
    rw [hnull, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete] at hle
    simp only [law_fft] at hle
    norm_num at hle
  rw [← hpoint]
  simp [stoppedStage]

abbrev firstObservable (z : Triple) : ℝ := observable true z
abbrev secondObservable (z : Triple) : ℝ := observable false z

theorem condExp_first_open :
    law.toMeasure[firstObservable | stoppedSigma] (false, false, true) = 2 / 3 := by
  simpa [firstObservable] using condExp_observable_at_open true

theorem condExp_second_open :
    law.toMeasure[secondObservable | stoppedSigma] (false, false, true) = 2 / 3 := by
  simpa [secondObservable] using condExp_observable_at_open false

theorem integral_observable (side : Bool) :
    (∫ z, observable side z ∂law.toMeasure) = 1 / 2 := by
  cases side <;>
    rw [PMF.integral_eq_sum] <;>
    simp [observable, candidateBit, Fintype.sum_prod_type,
      ENNReal.toReal_div, ENNReal.toReal_inv] <;>
    norm_num

/-- The genuine stopped conditionals have the tower integral, despite their
`2/3` value on the open history. -/
theorem integral_stoppedStage (side : Bool) :
    (∫ z, stoppedStage side z ∂law.toMeasure) = 1 / 2 := by
  have h := FKLimit.StoppedConditionalObstruction.integral_stage_eq_integral_observable_of_ae_eq_condExp
    (m := stoppedSigma) stoppedSigma_le (stoppedStage_ae_eq_condExp side)
  rw [integral_observable] at h
  exact h

 theorem integral_originalStage :
    (∫ z, originalStage z ∂law.toMeasure) = 3 / 8 := by
  rw [PMF.integral_eq_sum]
  simp [originalStage, Fintype.sum_prod_type, ENNReal.toReal_div,
    ENNReal.toReal_inv]
  norm_num

theorem originalStage_not_ae_eq_condExp (side : Bool) :
    ¬ originalStage =ᵐ[law.toMeasure]
      law.toMeasure[observable side | stoppedSigma] := by
  intro h
  have hint := FKLimit.StoppedConditionalObstruction.integral_stage_eq_integral_observable_of_ae_eq_condExp
    (m := stoppedSigma) stoppedSigma_le h
  rw [integral_originalStage, integral_observable] at hint
  norm_num at hint

/-- The original fixed-region substitution has exactly the old `1/8` defect,
now with conditionally independent candidates. -/
theorem original_conditional_independent_stage_mass_defect (side : Bool) :
    (∫ z, observable side z ∂law.toMeasure) -
      (∫ z, originalStage z ∂law.toMeasure) = 1 / 8 := by
  rw [integral_observable, integral_originalStage]
  norm_num

lemma open_history_fibre_eq :
    historyFibre history (true, true, true) = {z | z.2.2 = true} := by
  ext z
  rcases z with ⟨a, b, η⟩
  cases a <;> cases b <;> cases η <;> simp [historyFibre, history]

lemma closed_history_fibre_eq :
    historyFibre history (false, false, false) = {(false, false, false)} := by
  ext z
  rcases z with ⟨a, b, η⟩
  cases a <;> cases b <;> cases η <;> simp [historyFibre, history]

lemma open_history_fibre_mass :
    law.toMeasure (historyFibre history (true, true, true)) = 3 / 4 := by
  rw [open_history_fibre_eq]
  exact dominant_open

lemma closed_history_fibre_mass :
    law.toMeasure (historyFibre history (false, false, false)) = 1 / 4 := by
  rw [closed_history_fibre_eq,
    PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
  exact law_fff

lemma open_history_fibre_first_mass :
    law.toMeasure (historyFibre history (true, true, true) ∩ {z | z.1 = true}) =
      1 / 2 := by
  rw [PMF.toMeasure_apply_fintype]
  apply (ENNReal.toReal_eq_toReal_iff'
    (law_sum_indicator_ne_top _) (by finiteness)).mp
  rw [ENNReal.toReal_sum (fun z _ => indicator_law_ne_top _ z)]
  simp [Set.indicator, historyFibre, history, Fintype.sum_prod_type,
    ENNReal.toReal_div, ENNReal.toReal_inv]
  norm_num

lemma open_history_fibre_second_mass :
    law.toMeasure (historyFibre history (true, true, true) ∩ {z | z.2.1 = true}) =
      1 / 2 := by
  rw [PMF.toMeasure_apply_fintype]
  apply (ENNReal.toReal_eq_toReal_iff'
    (law_sum_indicator_ne_top _) (by finiteness)).mp
  rw [ENNReal.toReal_sum (fun z _ => indicator_law_ne_top _ z)]
  simp [Set.indicator, historyFibre, history, Fintype.sum_prod_type,
    ENNReal.toReal_div, ENNReal.toReal_inv]
  norm_num

/-- The normalized open stopped fibre really gives each candidate conditional
open mass `2/3`. -/
theorem open_historyCond_first :
    historyCond law.toMeasure history (true, true, true) {z | z.1 = true} =
      2 / 3 := by
  rw [historyCond_apply law.toMeasure measurable_history,
    open_history_fibre_mass, open_history_fibre_first_mass]
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by norm_num)) (by norm_num))
    (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div]

 theorem open_historyCond_second :
    historyCond law.toMeasure history (true, true, true) {z | z.2.1 = true} =
      2 / 3 := by
  rw [historyCond_apply law.toMeasure measurable_history,
    open_history_fibre_mass, open_history_fibre_second_mass]
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by norm_num)) (by norm_num))
    (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div]

theorem closed_historyCond_first :
    historyCond law.toMeasure history (false, false, false) {z | z.1 = true} = 0 := by
  rw [historyCond_apply law.toMeasure measurable_history, closed_history_fibre_eq]
  simp [Set.indicator]

theorem closed_historyCond_second :
    historyCond law.toMeasure history (false, false, false) {z | z.2.1 = true} = 0 := by
  rw [historyCond_apply law.toMeasure measurable_history, closed_history_fibre_eq]
  simp [Set.indicator]

/-- Every history other than the two attained histories is null, including the
three possible but order-inconsistent stopped readouts.  The standard
conditional measure on each such fibre is the zero measure, not an arbitrary
normalized choice. -/
lemma history_fibre_mass_eq_zero_of_ne_attained (h : Triple)
    (hopen : h ≠ (true, true, true)) (hclosed : h ≠ (false, false, false)) :
    law.toMeasure (historyFibre history h) = 0 := by
  rw [PMF.toMeasure_apply_fintype]
  rcases h with ⟨c, a, b⟩
  cases c <;> cases a <;> cases b <;>
    simp_all [Set.indicator, historyFibre, history, Fintype.sum_prod_type,
      law, weight]

theorem historyCond_eq_zero_of_ne_attained (h : Triple)
    (hopen : h ≠ (true, true, true)) (hclosed : h ≠ (false, false, false)) :
    historyCond law.toMeasure history h = 0 := by
  exact historyCond_eq_zero_of_null law.toMeasure history
    (history_fibre_mass_eq_zero_of_ne_attained h hopen hclosed)

lemma open_historyCond_isProbabilityMeasure :
    IsProbabilityMeasure
      (historyCond law.toMeasure history (true, true, true)) := by
  apply historyCond_isProbabilityMeasure_of_nonzero law.toMeasure history
  rw [open_history_fibre_mass]
  norm_num

lemma closed_historyCond_isProbabilityMeasure :
    IsProbabilityMeasure
      (historyCond law.toMeasure history (false, false, false)) := by
  apply historyCond_isProbabilityMeasure_of_nonzero law.toMeasure history
  rw [closed_history_fibre_mass]
  norm_num

/-- A pointwise likelihood on a two-point open-history candidate fibre. -/
def openBaseMass (a : Bool) : ℝ := (fibreWeight true a).toReal

def targetFairMass (a : Bool) : ℝ := (fairWeight a).toReal

noncomputable def openSelectionNormalizer (ell : Bool → ℝ) : ℝ :=
  ∑ a, ell a * openBaseMass a

noncomputable def openSelectedProbability (ell : Bool → ℝ) (a : Bool) : ℝ :=
  ell a * openBaseMass a / openSelectionNormalizer ell

@[simp] lemma openBaseMass_true : openBaseMass true = 2 / 3 := by
  norm_num [openBaseMass, fibreWeight, ENNReal.toReal_div]

@[simp] lemma openBaseMass_false : openBaseMass false = 1 / 3 := by
  norm_num [openBaseMass, fibreWeight, ENNReal.toReal_div]

@[simp] lemma targetFairMass_true : targetFairMass true = 1 / 2 := by
  norm_num [targetFairMass, fairWeight, ENNReal.toReal_div]

@[simp] lemma targetFairMass_false : targetFairMass false = 1 / 2 := by
  norm_num [targetFairMass, fairWeight, ENNReal.toReal_div]

lemma openSelectionNormalizer_eq (ell : Bool → ℝ) :
    openSelectionNormalizer ell = (2 * ell true + ell false) / 3 := by
  simp [openSelectionNormalizer, Fintype.sum_bool]
  ring

/-- **Exact open-fibre selection likelihood hypothesis.**  For any real
likelihood weights with nonzero normalizer (in particular, for nonnegative
likelihood weights), their normalized reweighting of the actual stopped fibre
`(2/3,1/3)` is the intended fair law `(1/2,1/2)` iff `2ℓ(1)=ℓ(0)`.
This is an if-and-only-if statement, not an appending of an arbitrary
reweighted-kernel assumption. -/
theorem open_selection_likelihood_ratio_iff (ell : Bool → ℝ)
    (hnorm : openSelectionNormalizer ell ≠ 0) :
    (∀ a, openSelectedProbability ell a = targetFairMass a) ↔
      2 * ell true = ell false := by
  have hN := openSelectionNormalizer_eq ell
  rw [hN] at hnorm
  have hden : ell true * 2 + ell false ≠ 0 := by
    intro hzero
    apply hnorm
    have hzero' : 2 * ell true + ell false = 0 := by linarith
    rw [hzero']
    norm_num
  have hden' : 2 * ell true + ell false ≠ 0 := by
    intro hzero
    apply hden
    linarith
  constructor
  · intro h
    have ht := h true
    have hf := h false
    simp only [openSelectedProbability, openBaseMass_true, openBaseMass_false,
      targetFairMass_true, targetFairMass_false] at ht hf
    rw [hN] at ht hf
    field_simp [hden, hden'] at ht hf
    linarith
  · intro hr a
    cases a <;>
      simp only [openSelectedProbability, openBaseMass_true, openBaseMass_false,
        targetFairMass_true, targetFairMass_false] <;>
      rw [hN] <;>
      field_simp [hden, hden'] <;>
      linarith

/-- The unique choice already normalized to have expectation one under the
actual open stopped fibre. -/
def openSelectionLikelihood : Bool → ℝ
  | true => 3 / 4
  | false => 3 / 2

lemma openSelectionLikelihood_normalizer :
    openSelectionNormalizer openSelectionLikelihood = 1 := by
  rw [openSelectionNormalizer_eq]
  norm_num [openSelectionLikelihood]

theorem openSelectionLikelihood_recovers_fair (a : Bool) :
    openSelectedProbability openSelectionLikelihood a = targetFairMass a := by
  have hnorm : openSelectionNormalizer openSelectionLikelihood ≠ 0 := by
    rw [openSelectionLikelihood_normalizer]
    norm_num
  apply (open_selection_likelihood_ratio_iff _ hnorm).2
  norm_num [openSelectionLikelihood]

/-- ENNReal form of the same normalized likelihood density, used to construct
an actual probability mass function. -/
def openSelectionWeight : Bool → ℝ≥0∞
  | true => 3 / 4
  | false => 3 / 2

def selectedOpenWeight (a : Bool) : ℝ≥0∞ :=
  openSelectionWeight a * fibreWeight true a

lemma selectedOpenWeight_ne_top (a : Bool) : selectedOpenWeight a ≠ ∞ := by
  cases a <;> simp [selectedOpenWeight, openSelectionWeight, fibreWeight,
    ENNReal.mul_ne_top, ENNReal.div_ne_top]

lemma selectedOpenWeight_sum : ∑ a, selectedOpenWeight a = 1 := by
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.sum_ne_top.2 (fun a _ => selectedOpenWeight_ne_top a)) (by finiteness)).mp
  rw [ENNReal.toReal_sum (fun a _ => selectedOpenWeight_ne_top a)]
  simp only [selectedOpenWeight, openSelectionWeight, fibreWeight, Fintype.sum_bool]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

noncomputable def selectedOpenLaw : PMF Bool :=
  PMF.ofFintype selectedOpenWeight selectedOpenWeight_sum

/-- The normalized stopped fibre weighted by `3/4` at open and `3/2` at closed
is exactly the original fair PMF. -/
theorem selectedOpenLaw_eq_fairLaw : selectedOpenLaw = fairLaw := by
  ext a
  cases a <;>
    simp only [selectedOpenLaw, selectedOpenWeight, openSelectionWeight, fibreWeight,
      fairLaw, fairWeight, PMF.ofFintype_apply] <;>
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp <;>
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

/-- If a conditionally independent joint stopped kernel applies the two
candidate likelihoods separately, these are the literal weights to use on the
open history.  The factor `4/3` is normalization by the open fibre mass. -/
def selectedOpenJointWeight (a b : Bool) : ℝ≥0∞ :=
  (openSelectionWeight a * openSelectionWeight b) *
    ((4 / 3) * weight (a, b, true))

theorem selectedOpenJointWeight_eq_fair_mul_fair (a b : Bool) :
    selectedOpenJointWeight a b = fairWeight a * fairWeight b := by
  cases a <;> cases b <;>
    simp only [selectedOpenJointWeight, openSelectionWeight, weight, fairWeight] <;>
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp <;>
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

/-- A fibre-wise correction is not itself a global-marginal theorem.  If the
original per-history values are `1/2` on the open fibre and `0` on the closed
fibre, recovering total original open mass `1/2` from a two-history mixture
forces the additional weights `(1,0)`. -/
theorem original_marginal_history_mixture_iff (wOpen wClosed : ℝ)
    (hsum : wOpen + wClosed = 1) :
    wOpen * (1 / 2) + wClosed * 0 = 1 / 2 ↔ wOpen = 1 ∧ wClosed = 0 := by
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

end FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction

/-! Main declaration types, deliberately printed with unique fully qualified names. -/
#check FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.law
#check FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.history
#check FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.original_first_marginal
#check FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.conditional_independence_integral
#check FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.first_le_dominant_ae
#check FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.setIntegral_stoppedStage
#check FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.condExp_first_open
#check FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.condExp_second_open
#check FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.open_historyCond_first
#check FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.historyCond_eq_zero_of_ne_attained
#check FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.original_conditional_independent_stage_mass_defect
#check FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.open_selection_likelihood_ratio_iff
#check FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.openSelectionLikelihood_recovers_fair
#check FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.selectedOpenLaw
#check FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.selectedOpenLaw_eq_fairLaw
#check FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.selectedOpenJointWeight_eq_fair_mul_fair
#check FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.original_marginal_history_mixture_iff
#check FKLimit.JointStoppedRegion.measure_sum_weighted_historyCond

/-! One axiom audit for each proved declaration in this file. -/
#print axioms FKLimit.JointStoppedRegion.measurable_historyFibre
#print axioms FKLimit.JointStoppedRegion.historyCond_apply
#print axioms FKLimit.JointStoppedRegion.historyCond_eq_zero_of_null
#print axioms FKLimit.JointStoppedRegion.historyCond_isProbabilityMeasure_of_nonzero
#print axioms FKLimit.JointStoppedRegion.measure_sum_weighted_historyCond
#print axioms FKLimit.JointStoppedRegion.measure_eq_of_historyCond_eq_on_attained
#print axioms FKLimit.JointStoppedRegion.measure_real_eq_of_historyCond_eq_on_attained
#print axioms FKLimit.JointStoppedRegion.integral_eq_of_joint_stopped_deviation_tendsto_zero
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.fibreWeight_sum
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.dominantWeight_sum
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.weight_ne_top
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.weight_sum
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.indicator_law_ne_top
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.law_sum_indicator_ne_top
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.weight_eq_dominant_mul_fibres
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.first_open
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.second_open
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.dominant_open
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.dominant_closed
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.first_order_violation
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.second_order_violation
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.first_le_dominant_ae
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.second_le_dominant_ae
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.fairWeight_sum
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.original_first_marginal
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.original_second_marginal
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.original_dominant_marginal
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.conditional_independence_integral
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.measurable_history
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.stoppedSigma_le
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.stoppedStage_eq_comp
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.measurable_stoppedStage
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.stronglyMeasurable_stoppedStage
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.integrable_observable
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.integrableOn_stoppedStage
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.setIntegral_stoppedStage
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.stoppedStage_ae_eq_condExp
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.condExp_observable_at_open
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.condExp_first_open
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.condExp_second_open
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.integral_observable
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.integral_stoppedStage
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.integral_originalStage
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.originalStage_not_ae_eq_condExp
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.original_conditional_independent_stage_mass_defect
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.open_history_fibre_eq
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.closed_history_fibre_eq
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.open_history_fibre_mass
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.closed_history_fibre_mass
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.open_history_fibre_first_mass
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.open_history_fibre_second_mass
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.open_historyCond_first
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.open_historyCond_second
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.closed_historyCond_first
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.closed_historyCond_second
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.history_fibre_mass_eq_zero_of_ne_attained
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.historyCond_eq_zero_of_ne_attained
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.open_historyCond_isProbabilityMeasure
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.closed_historyCond_isProbabilityMeasure
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.openSelectionNormalizer_eq
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.open_selection_likelihood_ratio_iff
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.openSelectionLikelihood_normalizer
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.openSelectionLikelihood_recovers_fair
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.selectedOpenWeight_ne_top
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.selectedOpenWeight_sum
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.selectedOpenLaw_eq_fairLaw
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.selectedOpenJointWeight_eq_fair_mul_fair
#print axioms FKLimit.JointStoppedRegion.ConditionallyIndependentObstruction.original_marginal_history_mixture_iff
