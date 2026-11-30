import FK.QuantitativeStoppedMixture

/-!
# Approximate interchange through shared-latent mixtures

A `PMF.bind` mixture averages the component interchange defects with the
latent weights.  This gives a residual-plus-weighted-defect estimate for the
actual dependent joint law.  Pointwise vanishing of uniformly bounded
component defects suffices by dominated convergence; no rate uniform in the
latent index is required.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture

open FK FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.StoppedFKAssembly
open FKLimit.JointStoppedKernel.QuantitativeStopped

universe u v

/-- Real masses under a `PMF.bind` are the corresponding real weighted sums. -/
lemma measureReal_bind_apply {ι : Type u} {α : Type v} [MeasurableSpace α]
    (τ : PMF ι) (L : ι → PMF α) {B : Set α} (hB : MeasurableSet B) :
    (τ.bind L).toMeasure.real B =
      ∑' i, (τ i).toReal * (L i).toMeasure.real B := by
  unfold Measure.real
  rw [PMF.toMeasure_bind_apply _ _ _ hB,
    ENNReal.tsum_toReal_eq (fun i ↦ ENNReal.mul_ne_top
      (τ.apply_ne_top i) (measure_ne_top _ _))]
  apply tsum_congr
  intro i
  exact ENNReal.toReal_mul

/-- Triangle inequality for a fibre-wise comparison of two `PMF.bind`
mixtures.  The right side uses the actual latent weights rather than a
supremum over the fibres. -/
theorem abs_measureReal_bind_sub_bind_le_weighted_error
    {ι : Type u} {α : Type v} [MeasurableSpace α]
    (τ : PMF ι) (L M : ι → PMF α) (δ : ι → ℝ)
    (hδsum : Summable fun i ↦ (τ i).toReal * δ i)
    {B : Set α} (hB : MeasurableSet B)
    (hdefect : ∀ i, |(L i).toMeasure.real B - (M i).toMeasure.real B| ≤ δ i) :
    |(τ.bind L).toMeasure.real B - (τ.bind M).toMeasure.real B| ≤
      ∑' i, (τ i).toReal * δ i := by
  let w : ι → ℝ := fun i ↦ (τ i).toReal
  have hw : Summable w := ENNReal.summable_toReal τ.tsum_coe_ne_top
  have hmass (N : ι → PMF α) : Summable fun i ↦ w i * (N i).toMeasure.real B := by
    refine Summable.of_nonneg_of_le (f := w)
      (fun i ↦ mul_nonneg (ENNReal.toReal_nonneg) measureReal_nonneg) ?_ hw
    intro i
    simpa using mul_le_mul_of_nonneg_left
      (measureReal_le_one (μ := (N i).toMeasure) (s := B)) ENNReal.toReal_nonneg
  have hnorm₀ : ∀ i, ‖w i * ((L i).toMeasure.real B - (M i).toMeasure.real B)‖ ≤
      w i * δ i := by
    intro i
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hdefect i) ENNReal.toReal_nonneg
  have hdiff : Summable fun i ↦
      w i * ((L i).toMeasure.real B - (M i).toMeasure.real B) :=
    Summable.of_norm_bounded hδsum hnorm₀
  have hnorm : Summable fun i ↦
      ‖w i * ((L i).toMeasure.real B - (M i).toMeasure.real B)‖ := by
    simpa only [Real.norm_eq_abs] using hdiff.abs
  rw [measureReal_bind_apply τ L hB, measureReal_bind_apply τ M hB]
  change |(∑' i, w i * (L i).toMeasure.real B) -
    (∑' i, w i * (M i).toMeasure.real B)| ≤ ∑' i, w i * δ i
  rw [← (hmass L).tsum_sub (hmass M)]
  have hrewrite : (fun i ↦ w i * (L i).toMeasure.real B -
      w i * (M i).toMeasure.real B) = (fun i ↦
      w i * ((L i).toMeasure.real B - (M i).toMeasure.real B)) := by
    funext i
    ring
  rw [hrewrite]
  exact (norm_tsum_le_tsum_norm hnorm).trans
    (Summable.tsum_le_tsum hnorm₀ hnorm hδsum)

/-- The total-variation defect of a mapped `PMF.bind` is at most the weighted
sum of its component defects. -/
theorem abs_measureReal_bind_sub_map_le_weighted_error
    {ι : Type u} {α : Type v} [MeasurableSpace α]
    (τ : PMF ι) (L : ι → PMF α) (σ : α → α) (hσ : Measurable σ) (δ : ι → ℝ)
    (hδsum : Summable fun i ↦ (τ i).toReal * δ i)
    (hdefect : ∀ i (B : Set α), MeasurableSet B →
      |(L i).toMeasure.real B - (Measure.map σ (L i).toMeasure).real B| ≤ δ i)
    {B : Set α} (hB : MeasurableSet B) :
    |(τ.bind L).toMeasure.real B -
        (Measure.map σ (τ.bind L).toMeasure).real B| ≤
      ∑' i, (τ i).toReal * δ i := by
  have hmap : Measure.map σ (τ.bind L).toMeasure =
      (τ.bind fun i ↦ (L i).map σ).toMeasure := by
    rw [PMF.toMeasure_map _ _ hσ, PMF.map_bind]
  rw [hmap]
  apply abs_measureReal_bind_sub_bind_le_weighted_error τ L
    (fun i ↦ (L i).map σ) δ hδsum hB
  intro i
  rw [← PMF.toMeasure_map _ _ hσ]
  exact hdefect i B hB

/-- A mapped PMF has event-wise real defect at most one. -/
lemma abs_measureReal_sub_map_le_one {α : Type v} [MeasurableSpace α]
    (p : PMF α) (σ : α → α) (hσ : Measurable σ) (B : Set α) :
    |p.toMeasure.real B - (Measure.map σ p.toMeasure).real B| ≤ 1 := by
  rw [PMF.toMeasure_map σ p hσ]
  have hL₀ : 0 ≤ p.toMeasure.real B := measureReal_nonneg
  have hL₁ : p.toMeasure.real B ≤ 1 := measureReal_le_one
  have hM₀ : 0 ≤ (p.map σ).toMeasure.real B := measureReal_nonneg
  have hM₁ : (p.map σ).toMeasure.real B ≤ 1 := measureReal_le_one
  apply abs_le.mpr
  constructor <;> linarith

/-- A uniformly bounded family of errors has summable latent-weighted error. -/
lemma summable_weighted_error {ι : Type u} (τ : PMF ι) (δ : ι → ℝ)
    (hδ₀ : ∀ i, 0 ≤ δ i) (hδ₁ : ∀ i, δ i ≤ 1) :
    Summable fun i ↦ (τ i).toReal * δ i := by
  let w : ι → ℝ := fun i ↦ (τ i).toReal
  have hw : Summable w := ENNReal.summable_toReal τ.tsum_coe_ne_top
  refine Summable.of_nonneg_of_le (f := w)
    (fun i ↦ mul_nonneg ENNReal.toReal_nonneg (hδ₀ i)) ?_ hw
  intro i
  simpa using mul_le_mul_of_nonneg_left (hδ₁ i) ENNReal.toReal_nonneg

/-- Dominated convergence for latent-weighted errors.  The convergence can be
arbitrarily nonuniform in the latent index. -/
theorem tendsto_weighted_error_of_pointwise {ι : Type u} (τ : PMF ι)
    (δ : ℕ → ι → ℝ) (hδ₀ : ∀ n i, 0 ≤ δ n i) (hδ₁ : ∀ n i, δ n i ≤ 1)
    (hδ : ∀ i, Tendsto (fun n ↦ δ n i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑' i, (τ i).toReal * δ n i) atTop (𝓝 0) := by
  let w : ι → ℝ := fun i ↦ (τ i).toReal
  have hw : Summable w := ENNReal.summable_toReal τ.tsum_coe_ne_top
  have hpoint : ∀ i, Tendsto (fun n ↦ w i * δ n i) atTop (𝓝 (w i * 0)) :=
    fun i ↦ tendsto_const_nhds.mul (hδ i)
  have hbound : ∀ᶠ n in atTop, ∀ i, ‖w i * δ n i‖ ≤ w i := by
    filter_upwards [] with n
    intro i
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg (hδ₀ n i)]
    simpa using mul_le_mul_of_nonneg_left (hδ₁ n i) ENNReal.toReal_nonneg
  have hlim := tendsto_tsum_of_dominated_convergence hw hpoint hbound
  simpa only [mul_zero, tsum_zero] using hlim

end FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture

namespace FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.Finite

open FK FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.StoppedFKAssembly
open FKLimit.JointStoppedKernel.QuantitativeStopped
open FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture

universe u v

variable {E : Type u} [Fintype E]

/-- Approximate stopped uniqueness for an arbitrary finite joint PMF. -/
theorem pmf_map_first_eq_map_second_of_tendsto_nonenclosed_and_defect
    (p : PMF (Triple E)) (T : ℕ → Configuration E → Finset E) (δ : ℕ → ℝ)
    (hdefect : ∀ n (B : Set (Triple E)), MeasurableSet B →
      |p.toMeasure.real B - (Measure.map (adaptiveSwap (T n)) p.toMeasure).real B| ≤ δ n)
    (hvanish : ∀ S : Finset E, Tendsto (fun n ↦
      p.toMeasure.real (supportEnclosure S (T n))ᶜ) atTop (𝓝 0))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    p.map Prod.fst = p.map (fun z ↦ z.2.1) := by
  let γ : ProbabilityMeasure (Triple E) := ⟨p.toMeasure, inferInstance⟩
  let μ₁ : ProbabilityMeasure (Configuration E) :=
    ⟨(p.map Prod.fst).toMeasure, inferInstance⟩
  let μ₂ : ProbabilityMeasure (Configuration E) :=
    ⟨(p.map (fun z ↦ z.2.1)).toMeasure, inferInstance⟩
  have hm₁ : γ.map (fun z ↦ z.1) = μ₁ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact PMF.toMeasure_map Prod.fst p (measurable_of_finite _)
  have hm₂ : γ.map (fun z ↦ z.2.1) = μ₂ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact PMF.toMeasure_map (fun z : Triple E ↦ z.2.1) p (measurable_of_finite _)
  have heq : μ₁ = μ₂ := by
    apply probabilityMeasure_eq_of_tendsto_nonenclosed_and_defect
      γ μ₁ μ₂ hm₁ hm₂ T (fun _ ↦ measurable_of_finite _)
        (fun _ ↦ measurable_of_finite _) δ
    · intro n B hB
      exact hdefect n B hB
    · exact hvanish
    · exact hδ
  apply PMF.toMeasure_injective
  exact congrArg (fun P : ProbabilityMeasure (Configuration E) ↦
    (P : Measure (Configuration E))) heq

/-- **Residual plus latent-weighted defect for a dependent mixture.**  The
mixture need not have independent candidates and the interchange need not be
exact on any fibre. -/
theorem measureReal_abs_first_sub_second_le_nonenclosed_add_weightedDefect
    {ι : Type v} (τ : PMF ι) (L : ι → PMF (Triple E))
    (R : Configuration E → Finset E) (δ : ι → ℝ)
    (hδsum : Summable fun i ↦ (τ i).toReal * δ i)
    (hdefect : ∀ i (B : Set (Triple E)), MeasurableSet B →
      |(L i).toMeasure.real B -
        (Measure.map (adaptiveSwap R) (L i).toMeasure).real B| ≤ δ i)
    {S : Finset E} {A : Set (Configuration E)}
    (hAS : FKLimit.DependsOnCoordinates A S) :
    |(τ.bind L).toMeasure.real (firstEvent A) -
        (τ.bind L).toMeasure.real (secondEvent A)| ≤
      (τ.bind L).toMeasure.real (supportEnclosure S R)ᶜ +
        ∑' i, (τ i).toReal * δ i := by
  let γ : ProbabilityMeasure (Triple E) := ⟨(τ.bind L).toMeasure, inferInstance⟩
  apply measureReal_abs_first_sub_second_le_nonenclosed_add_error
    γ R (measurable_of_finite _) (measurable_of_finite _)
      (∑' i, (τ i).toReal * δ i) _ hAS
  intro B hB
  exact abs_measureReal_bind_sub_map_le_weighted_error
    τ L (adaptiveSwap R) (measurable_of_finite _) δ hδsum hdefect hB

/-- Nonmonotone stopped uniqueness from vanishing residual and vanishing
latent-weighted defect. -/
theorem pmf_map_first_eq_map_second_bind_of_tendsto_nonenclosed_and_weightedDefect
    {ι : Type v} (τ : PMF ι) (L : ι → PMF (Triple E))
    (T : ℕ → Configuration E → Finset E) (δ : ℕ → ι → ℝ)
    (hδsum : ∀ n, Summable fun i ↦ (τ i).toReal * δ n i)
    (hdefect : ∀ n i (B : Set (Triple E)), MeasurableSet B →
      |(L i).toMeasure.real B -
        (Measure.map (adaptiveSwap (T n)) (L i).toMeasure).real B| ≤ δ n i)
    (hvanish : ∀ S : Finset E, Tendsto (fun n ↦
      (τ.bind L).toMeasure.real (supportEnclosure S (T n))ᶜ) atTop (𝓝 0))
    (hδ : Tendsto (fun n ↦ ∑' i, (τ i).toReal * δ n i) atTop (𝓝 0)) :
    (τ.bind L).map Prod.fst = (τ.bind L).map (fun z ↦ z.2.1) := by
  apply pmf_map_first_eq_map_second_of_tendsto_nonenclosed_and_defect
    (τ.bind L) T (fun n ↦ ∑' i, (τ i).toReal * δ n i) _ hvanish hδ
  intro n B hB
  exact abs_measureReal_bind_sub_map_le_weighted_error
    τ L (adaptiveSwap (T n)) (measurable_of_finite _) (δ n) (hδsum n)
      (hdefect n) hB

/-- **Pointwise fibre defects suffice.**  A common bound in `[0,1]` and
pointwise convergence in each latent fibre replace the stronger assumption of
a latent-uniform defect rate.  The actual shared-latent mixed marginals are
therefore equal once every finite-support residual vanishes. -/
theorem pmf_map_first_eq_map_second_bind_of_tendsto_nonenclosed_of_pointwise_defect
    {ι : Type v} (τ : PMF ι) (L : ι → PMF (Triple E))
    (T : ℕ → Configuration E → Finset E) (δ : ℕ → ι → ℝ)
    (hδ₀ : ∀ n i, 0 ≤ δ n i) (hδ₁ : ∀ n i, δ n i ≤ 1)
    (hdefect : ∀ n i (B : Set (Triple E)), MeasurableSet B →
      |(L i).toMeasure.real B -
        (Measure.map (adaptiveSwap (T n)) (L i).toMeasure).real B| ≤ δ n i)
    (hvanish : ∀ S : Finset E, Tendsto (fun n ↦
      (τ.bind L).toMeasure.real (supportEnclosure S (T n))ᶜ) atTop (𝓝 0))
    (hδ : ∀ i, Tendsto (fun n ↦ δ n i) atTop (𝓝 0)) :
    (τ.bind L).map Prod.fst = (τ.bind L).map (fun z ↦ z.2.1) := by
  apply pmf_map_first_eq_map_second_bind_of_tendsto_nonenclosed_and_weightedDefect
    τ L T δ (fun n ↦ summable_weighted_error τ (δ n) (hδ₀ n) (hδ₁ n))
      hdefect hvanish
  exact tendsto_weighted_error_of_pointwise τ δ hδ₀ hδ₁ hδ

end FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.Finite

namespace FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.SharpExample

open FK FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.StoppedFKAssembly
open FKLimit.JointStoppedKernel.QuantitativeStopped
open FKLimit.JointStoppedKernel.QuantitativeStopped.Sharpness
open FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture
open FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.Finite

/-- One exactly invariant fibre: both candidates are the all-open bit. -/
def goodTriple : Triple Unit :=
  ((fun _ ↦ true), (fun _ ↦ true), (fun _ ↦ true))

/-- The whole one-bit support is interchanged. -/
def fullSelection : Configuration Unit → Finset Unit := fun _ ↦ Finset.univ

/-- A fair latent index; the defective fibre has weight exactly one half. -/
noncomputable def fairBool : PMF Bool :=
  PMF.ofFintype (fun _ ↦ 1 / 2) (by
    simpa only [Fintype.sum_bool, one_div, two_mul] using ENNReal.inv_two_add_inv_two)

/-- The good fibre has zero defect and the old open/closed test fibre is
allowed the trivial total-variation bound one. -/
def fibreLaw : Bool → PMF (Triple Unit)
  | false => PMF.pure goodTriple
  | true => PMF.pure testTriple

/-- Component error bounds for `fibreLaw`. -/
def fibreError : Bool → ℝ
  | false => 0
  | true => 1

/-- The actual shared-latent dependent joint law. -/
noncomputable def approximateLaw : PMF (Triple Unit) := fairBool.bind fibreLaw

@[simp] lemma fairBool_apply (b : Bool) :
    fairBool b = ((1 / 2 : NNReal) : ℝ≥0∞) := by
  have h : fairBool b = (1 / 2 : ℝ≥0∞) := rfl
  rw [h]
  norm_cast
  norm_num

lemma adaptiveSwap_fullSelection (z : Triple Unit) :
    adaptiveSwap fullSelection z = (z.2.1, z.1, z.2.2) := by
  apply swapInside_eq_candidateSwap_of_sealed
  intro e he
  simp [fullSelection] at he

lemma adaptiveSwap_goodTriple : adaptiveSwap fullSelection goodTriple = goodTriple := by
  rw [adaptiveSwap_fullSelection]
  rfl

lemma fibreLaw_defect (i : Bool) (B : Set (Triple Unit)) (_hB : MeasurableSet B) :
    |(fibreLaw i).toMeasure.real B -
      (Measure.map (adaptiveSwap fullSelection) (fibreLaw i).toMeasure).real B| ≤
        fibreError i := by
  cases i with
  | false =>
      change |(PMF.pure goodTriple).toMeasure.real B -
        (Measure.map (adaptiveSwap fullSelection) (PMF.pure goodTriple).toMeasure).real B| ≤ 0
      rw [PMF.toMeasure_map _ _ (measurable_of_finite _)]
      simp only [PMF.map, PMF.pure_bind, Function.comp_apply, adaptiveSwap_goodTriple,
        sub_self, abs_zero]
      norm_num
  | true =>
      exact abs_measureReal_sub_map_le_one _ _ (measurable_of_finite _) B

lemma goodLaw_firstOpen :
    (PMF.pure goodTriple).toMeasure.real (firstEvent openAtUnit) = 1 := by
  simp [Measure.real, PMF.toMeasure_pure, firstEvent, openAtUnit, goodTriple]

lemma goodLaw_secondOpen :
    (PMF.pure goodTriple).toMeasure.real (secondEvent openAtUnit) = 1 := by
  simp [Measure.real, PMF.toMeasure_pure, secondEvent, openAtUnit, goodTriple]

lemma badLaw_firstOpen :
    (PMF.pure testTriple).toMeasure.real (firstEvent openAtUnit) = 1 := by
  change (testLaw : Measure (Triple Unit)).real (firstEvent openAtUnit) = 1
  exact testLaw_firstOpen

lemma badLaw_secondOpen :
    (PMF.pure testTriple).toMeasure.real (secondEvent openAtUnit) = 0 := by
  change (testLaw : Measure (Triple Unit)).real (secondEvent openAtUnit) = 0
  exact testLaw_secondOpen

lemma approximateLaw_firstOpen :
    approximateLaw.toMeasure.real (firstEvent openAtUnit) = 1 := by
  rw [approximateLaw, measureReal_bind_apply _ _ MeasurableSet.of_discrete, tsum_bool]
  simp only [fibreLaw, fairBool_apply, goodLaw_firstOpen, badLaw_firstOpen]
  norm_num

lemma approximateLaw_secondOpen :
    approximateLaw.toMeasure.real (secondEvent openAtUnit) = 1 / 2 := by
  rw [approximateLaw, measureReal_bind_apply _ _ MeasurableSet.of_discrete, tsum_bool]
  simp only [fibreLaw, fairBool_apply, goodLaw_secondOpen, badLaw_secondOpen]
  norm_num

lemma approximateLaw_nonenclosed :
    approximateLaw.toMeasure.real (supportEnclosure {()} fullSelection)ᶜ = 0 := by
  simp [supportEnclosure, fullSelection]

/-- The weighted defect is strictly smaller than the worst-fibre defect. -/
lemma approximateLaw_weightedError :
    (∑' i, (fairBool i).toReal * fibreError i) = 1 / 2 := by
  rw [tsum_bool]
  simp only [fairBool_apply, fibreError]
  norm_num

/-- The general residual-plus-weighted-defect theorem applies with a genuinely
non-invariant second fibre. -/
theorem approximateLaw_residual_add_weightedDefect_bound :
    |approximateLaw.toMeasure.real (firstEvent openAtUnit) -
        approximateLaw.toMeasure.real (secondEvent openAtUnit)| ≤
      approximateLaw.toMeasure.real (supportEnclosure {()} fullSelection)ᶜ +
        ∑' i, (fairBool i).toReal * fibreError i := by
  apply measureReal_abs_first_sub_second_le_nonenclosed_add_weightedDefect
    fairBool fibreLaw fullSelection fibreError
      (summable_weighted_error fairBool fibreError
        (by intro i; cases i <;> norm_num [fibreError])
        (by intro i; cases i <;> norm_num [fibreError]))
  · intro i B hB
    exact fibreLaw_defect i B hB
  · exact depends_openAtUnit

/-- **Sharpness with zero enclosure residual.**  Half of the mass is exactly
interchangeable and half can move the tested bit, so the candidate discrepancy,
weighted defect, and total error bound are all exactly `1/2`. -/
theorem approximateLaw_residual_add_weightedDefect_sharp :
    |approximateLaw.toMeasure.real (firstEvent openAtUnit) -
        approximateLaw.toMeasure.real (secondEvent openAtUnit)| =
      approximateLaw.toMeasure.real (supportEnclosure {()} fullSelection)ᶜ +
        ∑' i, (fairBool i).toReal * fibreError i := by
  rw [approximateLaw_firstOpen, approximateLaw_secondOpen,
    approximateLaw_nonenclosed, approximateLaw_weightedError]
  norm_num

end FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.SharpExample

#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.abs_measureReal_bind_sub_bind_le_weighted_error
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.abs_measureReal_bind_sub_map_le_weighted_error
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.tendsto_weighted_error_of_pointwise
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.Finite.measureReal_abs_first_sub_second_le_nonenclosed_add_weightedDefect
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.Finite.pmf_map_first_eq_map_second_bind_of_tendsto_nonenclosed_and_weightedDefect
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.Finite.pmf_map_first_eq_map_second_bind_of_tendsto_nonenclosed_of_pointwise_defect
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.SharpExample.approximateLaw_residual_add_weightedDefect_bound
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.ApproximateMixture.SharpExample.approximateLaw_residual_add_weightedDefect_sharp
