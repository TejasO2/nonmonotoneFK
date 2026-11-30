import FK.BlockResampling
import Mathlib.Probability.ConditionalProbability

/-!
# Positive exterior-event posteriors for finite-block FK resampling

For a fixed finite box and finite patch, this module writes the conditional
probability of a prescribed patch pattern after conditioning a DLR law on an
arbitrary exterior event as an explicit ratio of actual FK fibre masses.
The two candidate laws in the final comparison theorem have separate exterior
laws and separate normalizers; no joint coupling or common exterior marginal
is assumed.
-/

open scoped BigOperators ENNReal NNReal Classical ProbabilityTheory

namespace FK.Finite.BlockResampling.DLR.Posterior

open FK.Finite FK.Finite.LabelledMultigraph FK.FinitePlane
open FK.InfiniteVolume MeasureTheory ProbabilityTheory

local instance boundaryPartitionMeasurableSpace (V : Type*) :
    MeasurableSpace (Setoid V) := ⊤

noncomputable section

universe u v

/-- The exact FK likelihood of a block pattern on one finite-box exterior,
summed over all local outside assignments compatible with the event. -/
noncomputable def localLikelihood {E : Type u} (B : FiniteBox.{u, v} E)
    (F : Finset B.edges) {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p)
    (hp₁ : p < 1) (α : B.Exterior → B.BoundaryPartition) (η : B.Exterior)
    (A : Set (InfiniteVolume.Configuration E)) (ξ : Inside F → Bool) : ℝ≥0∞ :=
  ∑' ζ : Outside F → Bool,
    (localOutsideEvent B F A η).indicator
      (fun ζ => fiberMass B.graph F hq hp₁.le (α η) ζ *
        blockPMF B.graph F hq hp₀ hp₁ (α η) ζ ξ) ζ

/-- The normalizer multiplying the block likelihood on one finite-box
exterior: the actual FK mass of the event-compatible local outside
assignments, with no restriction on the block. -/
noncomputable def localNormalizer {E : Type u} (B : FiniteBox.{u, v} E)
    (F : Finset B.edges) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (α : B.Exterior → B.BoundaryPartition) (η : B.Exterior)
    (A : Set (InfiniteVolume.Configuration E)) : ℝ≥0∞ :=
  exteriorMass B.graph F hq hp (α η) (localOutsideEvent B F A η)

/-- The averaged likelihood for one candidate DLR law.  Its own exterior
marginal performs the average. -/
noncomputable def patternLikelihood {E : Type u} (B : FiniteBox.{u, v} E)
    (F : Finset B.edges) {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p)
    (hp₁ : p < 1) (α : B.Exterior → B.BoundaryPartition)
    (μ : ProbabilityMeasure (InfiniteVolume.Configuration E))
    (A : Set (InfiniteVolume.Configuration E)) (ξ : Inside F → Bool) : ℝ≥0∞ :=
  ∫⁻ η, localLikelihood B F hq hp₀ hp₁ α η A ξ ∂(B.exteriorMeasure μ : Measure B.Exterior)

/-- The averaged exterior normalizer for one candidate DLR law. -/
noncomputable def patternNormalizer {E : Type u} (B : FiniteBox.{u, v} E)
    (F : Finset B.edges) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (α : B.Exterior → B.BoundaryPartition)
    (μ : ProbabilityMeasure (InfiniteVolume.Configuration E))
    (A : Set (InfiniteVolume.Configuration E)) : ℝ≥0∞ :=
  ∫⁻ η, localNormalizer B F hq hp α η A ∂(B.exteriorMeasure μ : Measure B.Exterior)

/-- On a fixed finite-box exterior, the joint mass is the explicit FK
likelihood, not merely a lower bound from the uniform insertion floor. -/
lemma conditionalLaw_inter_forcedBlock {E : Type u} (B : FiniteBox.{u, v} E)
    (F : Finset B.edges) {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p)
    (hp₁ : p < 1) (α : B.Exterior → B.BoundaryPartition) (η : B.Exterior)
    {A : Set (InfiniteVolume.Configuration E)} (hA : MeasurableSet A)
    (hAdep : DependsOn (· ∈ A) ((embeddedPatch B F : Finset E) : Set E)ᶜ)
    (ξ : Inside F → Bool) :
    (B.conditionalLaw hq hp₁.le α η : Measure (InfiniteVolume.Configuration E))
        (A ∩ forcedBlock B F ξ) = localLikelihood B F hq hp₀ hp₁ α η A ξ := by
  change (Measure.map (fun ζ : B.Interior => B.glue (η, ζ))
    (B.graph.fkMeasure hq hp₁.le (α η))) (A ∩ forcedBlock B F ξ) = _
  rw [Measure.map_apply (B.measurable_glue_const_left η)
    (hA.inter (measurableSet_forcedBlock B F ξ)),
    preimage_localJointEvent B F hAdep η ξ]
  simpa only [LabelledMultigraph.fkMeasure, PMF.toMeasure_apply_fintype,
    tsum_fintype, localLikelihood] using
    (fkPMF_mass_jointEvent B.graph F hq hp₀ hp₁ (α η)
      (localOutsideEvent B F A η) ξ)

/-- On the same fixed exterior, the event mass is precisely the normalizer. -/
lemma conditionalLaw_apply_eq_localNormalizer {E : Type u}
    (B : FiniteBox.{u, v} E) (F : Finset B.edges) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : B.Exterior → B.BoundaryPartition) (η : B.Exterior)
    {A : Set (InfiniteVolume.Configuration E)} (hA : MeasurableSet A)
    (hAdep : DependsOn (· ∈ A) ((embeddedPatch B F : Finset E) : Set E)ᶜ) :
    (B.conditionalLaw hq hp₁.le α η : Measure (InfiniteVolume.Configuration E)) A =
      localNormalizer B F hq hp₁.le α η A := by
  change (Measure.map (fun ζ : B.Interior => B.glue (η, ζ))
    (B.graph.fkMeasure hq hp₁.le (α η))) A = _
  rw [Measure.map_apply (B.measurable_glue_const_left η) hA,
    preimage_localOutsideEvent B F hAdep η]
  simpa only [LabelledMultigraph.fkMeasure, PMF.toMeasure_apply_fintype,
    tsum_fintype, localNormalizer] using
    (fkPMF_mass_outsideEvent B.graph F hq hp₀ hp₁ (α η)
      (localOutsideEvent B F A η))

/-- Averaging the exact likelihood over a candidate's own exterior law gives
its joint mass on every exterior event. -/
theorem measure_inter_forcedBlock_eq_patternLikelihood {E : Type u}
    (B : FiniteBox.{u, v} E) (F : Finset B.edges) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : B.Exterior → B.BoundaryPartition) (hα : Measurable α)
    (μ : ProbabilityMeasure (InfiniteVolume.Configuration E))
    (hμ : B.IsDLR hq hp₁.le α hα μ)
    {A : Set (InfiniteVolume.Configuration E)} (hA : MeasurableSet A)
    (hAdep : DependsOn (· ∈ A) ((embeddedPatch B F : Finset E) : Set E)ᶜ)
    (ξ : Inside F → Bool) :
    (μ : Measure (InfiniteVolume.Configuration E)) (A ∩ forcedBlock B F ξ) =
      patternLikelihood B F hq hp₀ hp₁ α μ A ξ := by
  rw [B.apply_of_isDLR hq hp₁.le α hα μ hμ
    (hA.inter (measurableSet_forcedBlock B F ξ))]
  apply lintegral_congr
  intro η
  exact conditionalLaw_inter_forcedBlock B F hq hp₀ hp₁ α η hA hAdep ξ

/-- Averaging the exact normalizer over a candidate's own exterior law gives
the mass of the conditioning event. -/
theorem measure_eq_patternNormalizer {E : Type u} (B : FiniteBox.{u, v} E)
    (F : Finset B.edges) {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p)
    (hp₁ : p < 1) (α : B.Exterior → B.BoundaryPartition) (hα : Measurable α)
    (μ : ProbabilityMeasure (InfiniteVolume.Configuration E))
    (hμ : B.IsDLR hq hp₁.le α hα μ)
    {A : Set (InfiniteVolume.Configuration E)} (hA : MeasurableSet A)
    (hAdep : DependsOn (· ∈ A) ((embeddedPatch B F : Finset E) : Set E)ᶜ) :
    (μ : Measure (InfiniteVolume.Configuration E)) A =
      patternNormalizer B F hq hp₁.le α μ A := by
  rw [B.apply_of_isDLR hq hp₁.le α hα μ hμ hA]
  apply lintegral_congr
  intro η
  exact conditionalLaw_apply_eq_localNormalizer B F hq hp₀ hp₁ α η hA hAdep

/-- Fixing the global box interior and varying its exterior is measurable. -/
lemma measurable_glue_const_right {E : Type u} (B : FiniteBox.{u, v} E)
    (ζ : B.Interior) : Measurable (fun η : B.Exterior => B.glue (η, ζ)) :=
  B.splitEquiv.symm.measurable.comp (measurable_id.prodMk measurable_const)

/-- Measurability of a likelihood in the (possibly infinite) box exterior
follows from measurability of the original global event. -/
lemma measurable_localLikelihood {E : Type u} (B : FiniteBox.{u, v} E)
    (F : Finset B.edges) {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p)
    (hp₁ : p < 1) (α : B.Exterior → B.BoundaryPartition) (hα : Measurable α)
    {A : Set (InfiniteVolume.Configuration E)} (hA : MeasurableSet A)
    (ξ : Inside F → Bool) :
    Measurable (fun η => localLikelihood B F hq hp₀ hp₁ α η A ξ) := by
  simp only [localLikelihood, Set.indicator_apply, localOutsideEvent,
    Set.mem_ofPred_eq]
  apply Measurable.tsum
  intro ζ
  have hmass : Measurable (fun β : B.BoundaryPartition =>
      fiberMass B.graph F hq hp₁.le β ζ *
        blockPMF B.graph F hq hp₀ hp₁ β ζ ξ) :=
    Measurable.mul measurable_from_top measurable_from_top
  exact Measurable.ite
    (hA.preimage (measurable_glue_const_right B _))
    (hmass.comp hα) measurable_const

/-- The exterior normalizer is measurable for the same reason. -/
lemma measurable_localNormalizer {E : Type u} (B : FiniteBox.{u, v} E)
    (F : Finset B.edges) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (α : B.Exterior → B.BoundaryPartition) (hα : Measurable α)
    {A : Set (InfiniteVolume.Configuration E)} (hA : MeasurableSet A) :
    Measurable (fun η => localNormalizer B F hq hp α η A) := by
  simp only [localNormalizer, exteriorMass, Set.indicator_apply,
    localOutsideEvent, Set.mem_ofPred_eq]
  apply Measurable.tsum
  intro ζ
  have hmass : Measurable (fun β : B.BoundaryPartition =>
      fiberMass B.graph F hq hp β ζ) := measurable_from_top
  exact Measurable.ite
    (hA.preimage (measurable_glue_const_right B _))
    (hmass.comp hα) measurable_const

/-- The likelihood weights are normalized over all block patterns on every
fixed exterior.  Thus the event normalizer is not an extra independent
constant: it is exactly the sum of all pattern likelihoods. -/
lemma tsum_localLikelihood {E : Type u} (B : FiniteBox.{u, v} E)
    (F : Finset B.edges) {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p)
    (hp₁ : p < 1) (α : B.Exterior → B.BoundaryPartition) (η : B.Exterior)
    (A : Set (InfiniteVolume.Configuration E)) :
    ∑' ξ : Inside F → Bool, localLikelihood B F hq hp₀ hp₁ α η A ξ =
      localNormalizer B F hq hp₁.le α η A := by
  classical
  simp only [localLikelihood]
  rw [ENNReal.tsum_comm]
  simp only [localNormalizer, exteriorMass]
  apply tsum_congr
  intro ζ
  by_cases hζ : ζ ∈ localOutsideEvent B F A η
  · simp only [Set.indicator_of_mem hζ]
    rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  · simp [Set.indicator_of_notMem hζ]

/-- The same normalization holds after averaging with any candidate's own
exterior law.  No DLR hypothesis is needed for this algebraic identity. -/
theorem tsum_patternLikelihood {E : Type u} (B : FiniteBox.{u, v} E)
    (F : Finset B.edges) {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p)
    (hp₁ : p < 1) (α : B.Exterior → B.BoundaryPartition) (hα : Measurable α)
    (μ : ProbabilityMeasure (InfiniteVolume.Configuration E))
    {A : Set (InfiniteVolume.Configuration E)} (hA : MeasurableSet A) :
    ∑' ξ : Inside F → Bool, patternLikelihood B F hq hp₀ hp₁ α μ A ξ =
      patternNormalizer B F hq hp₁.le α μ A := by
  classical
  simp only [patternLikelihood]
  rw [← lintegral_tsum
    (fun ξ => (measurable_localLikelihood B F hq hp₀ hp₁ α hα hA ξ).aemeasurable)]
  simp only [patternNormalizer]
  apply lintegral_congr
  intro η
  exact tsum_localLikelihood B F hq hp₀ hp₁ α η A

/-- When the exterior normalizer is finite and nonzero, the normalized
likelihoods form a unit-mass family over all block patterns. -/
theorem tsum_patternLikelihood_div_normalizer {E : Type u}
    (B : FiniteBox.{u, v} E) (F : Finset B.edges) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : B.Exterior → B.BoundaryPartition) (hα : Measurable α)
    (μ : ProbabilityMeasure (InfiniteVolume.Configuration E))
    {A : Set (InfiniteVolume.Configuration E)} (hA : MeasurableSet A)
    (hN₀ : patternNormalizer B F hq hp₁.le α μ A ≠ 0)
    (hNtop : patternNormalizer B F hq hp₁.le α μ A ≠ ∞) :
    ∑' ξ : Inside F → Bool,
      patternLikelihood B F hq hp₀ hp₁ α μ A ξ /
        patternNormalizer B F hq hp₁.le α μ A = 1 := by
  simp only [ENNReal.div_eq_inv_mul]
  rw [ENNReal.tsum_mul_left, tsum_patternLikelihood B F hq hp₀ hp₁ α hα μ hA,
    ← ENNReal.div_eq_inv_mul, ENNReal.div_self hN₀ hNtop]

/-- Positive-mass conditioning of a candidate law on an exterior event,
packaged as an actual probability measure. -/
noncomputable def positiveEventLaw {E : Type u}
    (μ : ProbabilityMeasure (InfiniteVolume.Configuration E))
    {A : Set (InfiniteVolume.Configuration E)}
    (hA : (μ : Measure (InfiniteVolume.Configuration E)) A ≠ 0) :
    ProbabilityMeasure (InfiniteVolume.Configuration E) :=
  ⟨(μ : Measure (InfiniteVolume.Configuration E))[|A],
    ProbabilityTheory.cond_isProbabilityMeasure hA⟩

@[simp] lemma coe_positiveEventLaw {E : Type u}
    (μ : ProbabilityMeasure (InfiniteVolume.Configuration E))
    {A : Set (InfiniteVolume.Configuration E)}
    (hA : (μ : Measure (InfiniteVolume.Configuration E)) A ≠ 0) :
    (positiveEventLaw μ hA : Measure (InfiniteVolume.Configuration E)) =
      (μ : Measure (InfiniteVolume.Configuration E))[|A] := rfl

/-- Conditioning on a full-measure event returns the original probability
measure.  This isolates the full-mass tail input used at the end of a
tail-triviality argument. -/
theorem positiveEventLaw_eq_self_of_measure_eq_one {E : Type u}
    (μ : ProbabilityMeasure (InfiniteVolume.Configuration E))
    {A : Set (InfiniteVolume.Configuration E)} (hA : MeasurableSet A)
    (hA₁ : (μ : Measure (InfiniteVolume.Configuration E)) A = 1) :
    positiveEventLaw μ (A := A) (by simp [hA₁]) = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  ext T hT
  rw [coe_positiveEventLaw]
  have hAe : ∀ᵐ ω ∂(μ : Measure (InfiniteVolume.Configuration E)), ω ∈ A :=
    (ae_mem_iff_measure_eq hA.nullMeasurableSet).2 (by simpa using hA₁)
  rw [ProbabilityTheory.cond_apply hA, hA₁, inv_one, one_mul,
    Measure.measure_inter_eq_of_ae hAe]

/-- **Exact positive-event posterior.**  The conditional probability of a
finite block pattern is its averaged FK likelihood divided by the averaged
exterior normalizer. -/
theorem positiveEventLaw_forcedBlock {E : Type u} (B : FiniteBox.{u, v} E)
    (F : Finset B.edges) {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p)
    (hp₁ : p < 1) (α : B.Exterior → B.BoundaryPartition) (hα : Measurable α)
    (μ : ProbabilityMeasure (InfiniteVolume.Configuration E))
    (hμ : B.IsDLR hq hp₁.le α hα μ)
    {A : Set (InfiniteVolume.Configuration E)} (hA : MeasurableSet A)
    (hAdep : DependsOn (· ∈ A) ((embeddedPatch B F : Finset E) : Set E)ᶜ)
    (hA₀ : (μ : Measure (InfiniteVolume.Configuration E)) A ≠ 0)
    (ξ : Inside F → Bool) :
    (positiveEventLaw μ hA₀ : Measure (InfiniteVolume.Configuration E))
        (forcedBlock B F ξ) =
      patternLikelihood B F hq hp₀ hp₁ α μ A ξ /
        patternNormalizer B F hq hp₁.le α μ A := by
  change (μ : Measure (InfiniteVolume.Configuration E))[forcedBlock B F ξ | A] = _
  rw [ProbabilityTheory.cond_apply hA,
    measure_inter_forcedBlock_eq_patternLikelihood B F hq hp₀ hp₁ α hα μ hμ hA hAdep ξ,
    measure_eq_patternNormalizer B F hq hp₀ hp₁ α hα μ hμ hA hAdep,
    ← ENNReal.div_eq_inv_mul]

/-- **Residual full-measure version.**  If an exterior event (in particular,
a residual-tail event independent of the finite patch) has full mass, then
its normalized FK likelihood ratio is exactly the original unconditional
pattern mass.  The full-mass/tail-triviality premise remains explicit. -/
theorem pattern_ratio_eq_measure_of_measure_eq_one {E : Type u}
    (B : FiniteBox.{u, v} E) (F : Finset B.edges) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : B.Exterior → B.BoundaryPartition) (hα : Measurable α)
    (μ : ProbabilityMeasure (InfiniteVolume.Configuration E))
    (hμ : B.IsDLR hq hp₁.le α hα μ)
    {A : Set (InfiniteVolume.Configuration E)} (hA : MeasurableSet A)
    (hAdep : DependsOn (· ∈ A) ((embeddedPatch B F : Finset E) : Set E)ᶜ)
    (hA₁ : (μ : Measure (InfiniteVolume.Configuration E)) A = 1)
    (ξ : Inside F → Bool) :
    patternLikelihood B F hq hp₀ hp₁ α μ A ξ /
        patternNormalizer B F hq hp₁.le α μ A =
      (μ : Measure (InfiniteVolume.Configuration E)) (forcedBlock B F ξ) := by
  let hA₀ : (μ : Measure (InfiniteVolume.Configuration E)) A ≠ 0 := by simp [hA₁]
  rw [← positiveEventLaw_forcedBlock B F hq hp₀ hp₁ α hα μ hμ hA hAdep hA₀ ξ]
  exact congrArg
    (fun ρ : ProbabilityMeasure (InfiniteVolume.Configuration E) =>
      (ρ : Measure (InfiniteVolume.Configuration E)) (forcedBlock B F ξ))
    (positiveEventLaw_eq_self_of_measure_eq_one μ hA hA₁)

/-- **Two-law likelihood balance.**  For two genuinely independent candidate
DLR laws, equality of their selected positive-event posteriors is equivalent
to cross-multiplication of their separately averaged likelihoods and
normalizers.  Neither marginals nor exterior weights are identified in the
assumptions. -/
theorem positiveEventLaw_forcedBlock_eq_iff {E : Type u}
    (B : FiniteBox.{u, v} E) (F : Finset B.edges) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : B.Exterior → B.BoundaryPartition) (hα : Measurable α)
    (μ ν : ProbabilityMeasure (InfiniteVolume.Configuration E))
    (hμ : B.IsDLR hq hp₁.le α hα μ) (hν : B.IsDLR hq hp₁.le α hα ν)
    {A : Set (InfiniteVolume.Configuration E)} (hA : MeasurableSet A)
    (hAdep : DependsOn (· ∈ A) ((embeddedPatch B F : Finset E) : Set E)ᶜ)
    (hAμ : (μ : Measure (InfiniteVolume.Configuration E)) A ≠ 0)
    (hAν : (ν : Measure (InfiniteVolume.Configuration E)) A ≠ 0)
    (ξ : Inside F → Bool) :
    (positiveEventLaw μ hAμ : Measure (InfiniteVolume.Configuration E))
        (forcedBlock B F ξ) =
      (positiveEventLaw ν hAν : Measure (InfiniteVolume.Configuration E))
        (forcedBlock B F ξ) ↔
    patternNormalizer B F hq hp₁.le α ν A *
        patternLikelihood B F hq hp₀ hp₁ α μ A ξ =
      patternNormalizer B F hq hp₁.le α μ A *
        patternLikelihood B F hq hp₀ hp₁ α ν A ξ := by
  have hNμ : patternNormalizer B F hq hp₁.le α μ A =
      (μ : Measure (InfiniteVolume.Configuration E)) A :=
    (measure_eq_patternNormalizer B F hq hp₀ hp₁ α hα μ hμ hA hAdep).symm
  have hNν : patternNormalizer B F hq hp₁.le α ν A =
      (ν : Measure (InfiniteVolume.Configuration E)) A :=
    (measure_eq_patternNormalizer B F hq hp₀ hp₁ α hα ν hν hA hAdep).symm
  have hNμ₀ : patternNormalizer B F hq hp₁.le α μ A ≠ 0 := hNμ.trans_ne hAμ
  have hNν₀ : patternNormalizer B F hq hp₁.le α ν A ≠ 0 := hNν.trans_ne hAν
  have hNμtop : patternNormalizer B F hq hp₁.le α μ A ≠ ∞ := by
    rw [hNμ]
    exact measure_ne_top _ _
  have hNνtop : patternNormalizer B F hq hp₁.le α ν A ≠ ∞ := by
    rw [hNν]
    exact measure_ne_top _ _
  rw [positiveEventLaw_forcedBlock B F hq hp₀ hp₁ α hα μ hμ hA hAdep hAμ ξ,
    positiveEventLaw_forcedBlock B F hq hp₀ hp₁ α hα ν hν hA hAdep hAν ξ]
  exact ENNReal.div_eq_div_iff hNν₀ hNνtop hNμ₀ hNμtop

end

end FK.Finite.BlockResampling.DLR.Posterior

/-! Numbered checks and axiom reports for the complete exported interface. -/

-- 1. Local exact FK likelihood weights.
#check FK.Finite.BlockResampling.DLR.Posterior.localLikelihood
#print axioms FK.Finite.BlockResampling.DLR.Posterior.localLikelihood
-- 2. Local exterior normalizer.
#check FK.Finite.BlockResampling.DLR.Posterior.localNormalizer
#print axioms FK.Finite.BlockResampling.DLR.Posterior.localNormalizer
-- 3. Candidate-law averaged likelihood.
#check FK.Finite.BlockResampling.DLR.Posterior.patternLikelihood
#print axioms FK.Finite.BlockResampling.DLR.Posterior.patternLikelihood
-- 4. Candidate-law averaged normalizer.
#check FK.Finite.BlockResampling.DLR.Posterior.patternNormalizer
#print axioms FK.Finite.BlockResampling.DLR.Posterior.patternNormalizer
-- 5. Exact joint mass on one finite-box exterior.
#check FK.Finite.BlockResampling.DLR.Posterior.conditionalLaw_inter_forcedBlock
#print axioms FK.Finite.BlockResampling.DLR.Posterior.conditionalLaw_inter_forcedBlock
-- 6. Exact exterior-event normalizer on one finite-box exterior.
#check FK.Finite.BlockResampling.DLR.Posterior.conditionalLaw_apply_eq_localNormalizer
#print axioms FK.Finite.BlockResampling.DLR.Posterior.conditionalLaw_apply_eq_localNormalizer
-- 7. DLR-averaged joint mass identity.
#check FK.Finite.BlockResampling.DLR.Posterior.measure_inter_forcedBlock_eq_patternLikelihood
#print axioms FK.Finite.BlockResampling.DLR.Posterior.measure_inter_forcedBlock_eq_patternLikelihood
-- 8. DLR-averaged exterior normalizer identity.
#check FK.Finite.BlockResampling.DLR.Posterior.measure_eq_patternNormalizer
#print axioms FK.Finite.BlockResampling.DLR.Posterior.measure_eq_patternNormalizer
-- 9. Exterior-to-global gluing measurability.
#check FK.Finite.BlockResampling.DLR.Posterior.measurable_glue_const_right
#print axioms FK.Finite.BlockResampling.DLR.Posterior.measurable_glue_const_right
-- 10. Likelihood measurability over infinite exteriors.
#check FK.Finite.BlockResampling.DLR.Posterior.measurable_localLikelihood
#print axioms FK.Finite.BlockResampling.DLR.Posterior.measurable_localLikelihood
-- 11. Normalizer measurability over infinite exteriors.
#check FK.Finite.BlockResampling.DLR.Posterior.measurable_localNormalizer
#print axioms FK.Finite.BlockResampling.DLR.Posterior.measurable_localNormalizer
-- 12. Local pattern-sum normalization.
#check FK.Finite.BlockResampling.DLR.Posterior.tsum_localLikelihood
#print axioms FK.Finite.BlockResampling.DLR.Posterior.tsum_localLikelihood
-- 13. Candidate-averaged pattern-sum normalization.
#check FK.Finite.BlockResampling.DLR.Posterior.tsum_patternLikelihood
#print axioms FK.Finite.BlockResampling.DLR.Posterior.tsum_patternLikelihood
-- 14. Unit total of normalized likelihood weights.
#check FK.Finite.BlockResampling.DLR.Posterior.tsum_patternLikelihood_div_normalizer
#print axioms FK.Finite.BlockResampling.DLR.Posterior.tsum_patternLikelihood_div_normalizer
-- 15. Positive-event conditioning as a probability measure.
#check FK.Finite.BlockResampling.DLR.Posterior.positiveEventLaw
#print axioms FK.Finite.BlockResampling.DLR.Posterior.positiveEventLaw
-- 16. Coercion of the positive-event probability measure.
#check FK.Finite.BlockResampling.DLR.Posterior.coe_positiveEventLaw
#print axioms FK.Finite.BlockResampling.DLR.Posterior.coe_positiveEventLaw
-- 17. Full-measure conditioning returns the original law.
#check FK.Finite.BlockResampling.DLR.Posterior.positiveEventLaw_eq_self_of_measure_eq_one
#print axioms FK.Finite.BlockResampling.DLR.Posterior.positiveEventLaw_eq_self_of_measure_eq_one
-- 18. Exact positive-event FK posterior ratio.
#check FK.Finite.BlockResampling.DLR.Posterior.positiveEventLaw_forcedBlock
#print axioms FK.Finite.BlockResampling.DLR.Posterior.positiveEventLaw_forcedBlock
-- 19. Full-measure residual version of the likelihood ratio.
#check FK.Finite.BlockResampling.DLR.Posterior.pattern_ratio_eq_measure_of_measure_eq_one
#print axioms FK.Finite.BlockResampling.DLR.Posterior.pattern_ratio_eq_measure_of_measure_eq_one
-- 20. Two separately weighted DLR posteriors: exact cross-multiplied identity.
#check FK.Finite.BlockResampling.DLR.Posterior.positiveEventLaw_forcedBlock_eq_iff
#print axioms FK.Finite.BlockResampling.DLR.Posterior.positiveEventLaw_forcedBlock_eq_iff
