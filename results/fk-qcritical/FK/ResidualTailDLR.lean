import FK.CoFinalFreeUniqueness
import FK.NonexchangeableInfiniteResidual
import FK.SourceFamily

/-!
# Tail restrictions determine DLR laws

For two laws satisfying the same FK-DLR specification, equality of their
restrictions to the exterior tail sigma-field implies equality of the laws.
The common exterior conditional probabilities are bounded.  Their liminf is
tail measurable, and the reverse-martingale theorem identifies its integral
under either law with the mass of the original finitely supported event.

This gives a precise replacement step for residual arguments which establish
source equality only on tail events.  It does not construct such a residual
for arbitrary FK-DLR sources, and it does not assert uniqueness of a DLR class.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FK.InfiniteVolume

open FK

universe u v

variable {E : Type u} [Countable E]

/-- The common FK-specification value of an event at one exterior stage. -/
noncomputable def exteriorConditionalReal
    (exh : BoxExhaustion.{u, v} E) (Φ : BoundaryAssignment exh.box)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (A : Set (Configuration E)) (n : ℕ) (ω : Configuration E) : ℝ :=
  ((exh.box n).conditionalLaw hq hp (Φ.partition n)
    (FKLimit.exteriorRestriction (exh.box n).edges ω) :
      Measure (Configuration E)).real A

/-- The specification-defined liminf of the exterior stage values. -/
noncomputable def exteriorConditionalLiminf
    (exh : BoxExhaustion.{u, v} E) (Φ : BoundaryAssignment exh.box)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (A : Set (Configuration E)) (ω : Configuration E) : ℝ :=
  liminf (fun n => exteriorConditionalReal exh Φ hq hp A n ω) atTop

lemma measurable_exteriorConditionalReal
    (exh : BoxExhaustion.{u, v} E) (Φ : BoundaryAssignment exh.box)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {A : Set (Configuration E)} (hA : MeasurableSet A) (n : ℕ) :
    Measurable (exteriorConditionalReal exh Φ hq hp A n) := by
  exact ((measurable_conditionalLaw_apply (exh.box n) hq hp
    (Φ.partition n) (Φ.measurable_partition n) hA).comp
      (FKLimit.measurable_exteriorRestriction (exh.box n).edges)).ennreal_toReal

/-- Each stage value is measurable for the exterior of its own box. -/
lemma measurable_exteriorConditionalReal_outside
    (exh : BoxExhaustion.{u, v} E) (Φ : BoundaryAssignment exh.box)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {A : Set (Configuration E)} (hA : MeasurableSet A) (n : ℕ) :
    Measurable[FKLimit.outsideSigma (exh.box n).edges]
      (exteriorConditionalReal exh Φ hq hp A n) := by
  unfold exteriorConditionalReal FKLimit.outsideSigma
  exact ((measurable_conditionalLaw_apply (exh.box n) hq hp
    (Φ.partition n) (Φ.measurable_partition n) hA).comp
      (comap_measurable (FKLimit.exteriorRestriction (exh.box n).edges))).ennreal_toReal

/-- The liminf of exterior stage values is measurable for every exterior
sigma-field, hence for the exterior tail. -/
theorem measurable_exteriorConditionalLiminf_tail
    (exh : BoxExhaustion.{u, v} E) (Φ : BoundaryAssignment exh.box)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {A : Set (Configuration E)} (hA : MeasurableSet A) :
    Measurable[FKLimit.tailSigma] (exteriorConditionalLiminf exh Φ hq hp A) := by
  intro s hs
  rw [MeasurableSpace.measurableSet_iInf]
  intro T
  obtain ⟨N, hN⟩ : ∃ N, T ⊆ (exh.box N).edges := (exh.eventually_subset T).exists
  have hmeas (k : ℕ) :
      Measurable[FKLimit.outsideSigma T]
        (fun ω => exteriorConditionalReal exh Φ hq hp A (k + N) ω) := by
    exact Measurable.mono
      (measurable_exteriorConditionalReal_outside exh Φ hq hp hA (k + N))
      (FKLimit.outsideSigma_anti
        (fun e he => exh.monotone (Nat.le_add_left N k) (hN he)))
      (le_refl _)
  have hshift :
      (fun ω => liminf
        (fun k => exteriorConditionalReal exh Φ hq hp A (k + N) ω) atTop) =
      exteriorConditionalLiminf exh Φ hq hp A := by
    funext ω
    exact liminf_nat_add (fun n => exteriorConditionalReal exh Φ hq hp A n ω) N
  rw [← hshift]
  exact (Measurable.liminf hmeas) hs

/-- Integrating the common specification liminf under a DLR law recovers the
mass of every event supported on finitely many coordinates. -/
theorem integral_exteriorConditionalLiminf_real
    (exh : BoxExhaustion.{u, v} E) (Φ : BoundaryAssignment exh.box)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ : ProbabilityMeasure (Configuration E))
    (hμ : μ ∈ DLRMeasures exh Φ hq hp)
    {A : Set (Configuration E)} {T : Finset E}
    (hAT : FKLimit.DependsOnCoordinates A T) :
    (∫ ω, exteriorConditionalLiminf exh Φ hq hp A ω ∂(μ : Measure (Configuration E))) =
      (μ : Measure (Configuration E)).real A := by
  have hA : MeasurableSet A := hAT.measurableSet
  have hlim := tendsto_ae_exteriorConditionalLaw_of_dlr
    exh Φ hq hp μ hμ hAT
  have hFm (n : ℕ) :
      AEStronglyMeasurable (exteriorConditionalReal exh Φ hq hp A n)
        (μ : Measure (Configuration E)) :=
    (measurable_exteriorConditionalReal exh Φ hq hp hA n).stronglyMeasurable.aestronglyMeasurable
  have hFb (n : ℕ) : ∀ᵐ ω ∂(μ : Measure (Configuration E)),
      ‖exteriorConditionalReal exh Φ hq hp A n ω‖ ≤ (1 : ℝ) := by
    filter_upwards [] with ω
    unfold exteriorConditionalReal
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hInt : (fun n => ∫ ω, exteriorConditionalReal exh Φ hq hp A n ω
      ∂(μ : Measure (Configuration E))) =ᶠ[atTop]
      fun _ => (μ : Measure (Configuration E)).real A := by
    filter_upwards [exh.eventually_subset T] with n hn
    exact (apply_eq_integral_conditionalLaw_real (exh.box n) hq hp
      (Φ.partition n) (Φ.measurable_partition n) μ (hμ n) (hAT.mono hn)).symm
  have hIntLim : Tendsto (fun n => ∫ ω, exteriorConditionalReal exh Φ hq hp A n ω
      ∂(μ : Measure (Configuration E))) atTop
      (𝓝 ((μ : Measure (Configuration E)).real A)) :=
    tendsto_const_nhds.congr' hInt.symm
  have hdom : Tendsto (fun n => ∫ ω, exteriorConditionalReal exh Φ hq hp A n ω
      ∂(μ : Measure (Configuration E))) atTop
      (𝓝 (∫ ω, exteriorConditionalLiminf exh Φ hq hp A ω
        ∂(μ : Measure (Configuration E)))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hFm
      (integrable_const 1) hFb
    filter_upwards [hlim] with ω hω
    rw [show exteriorConditionalLiminf exh Φ hq hp A ω =
      MeasureTheory.condExp FKLimit.tailSigma (μ : Measure (Configuration E))
        (A.indicator (fun _ => (1 : ℝ))) ω from hω.liminf_eq]
    exact hω
  exact tendsto_nhds_unique hdom hIntLim

/-- A common DLR specification upgrades equality of tail restrictions to
cylinder masses. -/
theorem measureReal_eq_of_dlr_of_tail_trim
    (exh : BoxExhaustion.{u, v} E) (Φ : BoundaryAssignment exh.box)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ ν : ProbabilityMeasure (Configuration E))
    (hμ : μ ∈ DLRMeasures exh Φ hq hp)
    (hν : ν ∈ DLRMeasures exh Φ hq hp)
    (htrim : (μ : Measure (Configuration E)).trim FKLimit.tailSigma_le =
      (ν : Measure (Configuration E)).trim FKLimit.tailSigma_le)
    {A : Set (Configuration E)} {T : Finset E}
    (hAT : FKLimit.DependsOnCoordinates A T) :
    (μ : Measure (Configuration E)).real A = (ν : Measure (Configuration E)).real A := by
  have hA : MeasurableSet A := hAT.measurableSet
  rw [← integral_exteriorConditionalLiminf_real exh Φ hq hp μ hμ hAT,
    ← integral_exteriorConditionalLiminf_real exh Φ hq hp ν hν hAT]
  calc
    (∫ ω, exteriorConditionalLiminf exh Φ hq hp A ω ∂(μ : Measure (Configuration E))) =
        ∫ ω, exteriorConditionalLiminf exh Φ hq hp A ω
          ∂((μ : Measure (Configuration E)).trim FKLimit.tailSigma_le) :=
      integral_trim FKLimit.tailSigma_le
        (measurable_exteriorConditionalLiminf_tail exh Φ hq hp hA).stronglyMeasurable
    _ = ∫ ω, exteriorConditionalLiminf exh Φ hq hp A ω
          ∂((ν : Measure (Configuration E)).trim FKLimit.tailSigma_le) := by rw [htrim]
    _ = ∫ ω, exteriorConditionalLiminf exh Φ hq hp A ω
          ∂(ν : Measure (Configuration E)) :=
      (integral_trim FKLimit.tailSigma_le
        (measurable_exteriorConditionalLiminf_tail exh Φ hq hp hA).stronglyMeasurable).symm

/-- Two FK-DLR laws for one specification coincide when their restrictions to
the exterior tail sigma-field coincide. -/
theorem eq_of_dlr_of_tail_trim
    (exh : BoxExhaustion.{u, v} E) (Φ : BoundaryAssignment exh.box)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ ν : ProbabilityMeasure (Configuration E))
    (hμ : μ ∈ DLRMeasures exh Φ hq hp)
    (hν : ν ∈ DLRMeasures exh Φ hq hp)
    (htrim : (μ : Measure (Configuration E)).trim FKLimit.tailSigma_le =
      (ν : Measure (Configuration E)).trim FKLimit.tailSigma_le) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_eq_of_forall_dependsOn
  intro T A hAT
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  exact measureReal_eq_of_dlr_of_tail_trim exh Φ hq hp μ ν hμ hν htrim hAT

/-- For a common DLR specification, tail-trim equality is exactly the missing
input: it is equivalent to equality of the original laws. -/
theorem eq_iff_tail_trim_of_dlr
    (exh : BoxExhaustion.{u, v} E) (Φ : BoundaryAssignment exh.box)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ ν : ProbabilityMeasure (Configuration E))
    (hμ : μ ∈ DLRMeasures exh Φ hq hp)
    (hν : ν ∈ DLRMeasures exh Φ hq hp) :
    μ = ν ↔ (μ : Measure (Configuration E)).trim FKLimit.tailSigma_le =
      (ν : Measure (Configuration E)).trim FKLimit.tailSigma_le := by
  constructor
  · rintro rfl
    rfl
  · exact eq_of_dlr_of_tail_trim exh Φ hq hp μ ν hμ hν

/-- Eventwise form of tail-restriction determination. -/
theorem eq_of_dlr_of_tail_measure_eq
    (exh : BoxExhaustion.{u, v} E) (Φ : BoundaryAssignment exh.box)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ ν : ProbabilityMeasure (Configuration E))
    (hμ : μ ∈ DLRMeasures exh Φ hq hp)
    (hν : ν ∈ DLRMeasures exh Φ hq hp)
    (htail : ∀ (A : Set (Configuration E)), MeasurableSet[FKLimit.tailSigma] A →
      (μ : Measure (Configuration E)) A = (ν : Measure (Configuration E)) A) :
    μ = ν := by
  apply eq_of_dlr_of_tail_trim exh Φ hq hp μ ν hμ hν
  refine @Measure.ext (Configuration E) FKLimit.tailSigma _ _ ?_
  intro A hA
  rw [trim_measurableSet_eq FKLimit.tailSigma_le hA,
    trim_measurableSet_eq FKLimit.tailSigma_le hA]
  exact htail A hA

/-- Real-valued residual interface: equality on every tail event is enough for
two sources which are already known to obey the same DLR specification. -/
theorem eq_of_dlr_of_tail_measureReal_eq
    (exh : BoxExhaustion.{u, v} E) (Φ : BoundaryAssignment exh.box)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ ν : ProbabilityMeasure (Configuration E))
    (hμ : μ ∈ DLRMeasures exh Φ hq hp)
    (hν : ν ∈ DLRMeasures exh Φ hq hp)
    (htail : ∀ (A : Set (Configuration E)), MeasurableSet[FKLimit.tailSigma] A →
      (μ : Measure (Configuration E)).real A = (ν : Measure (Configuration E)).real A) :
    μ = ν := by
  apply eq_of_dlr_of_tail_measure_eq exh Φ hq hp μ ν hμ hν
  intro A hA
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  exact htail A hA

end FK.InfiniteVolume

namespace FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual

open FK FK.InfiniteVolume

/-- Composition with the exact nonexchangeable residual theorem.  The only new
inputs are the two actual DLR memberships for one common FK specification;
the residual supplies equality on all exterior-tail events. -/
theorem sourceLaw_eq_of_residual_tail_of_dlr
    (exh : BoxExhaustion.{0, 0} ℕ) (Φ : BoundaryAssignment exh.box)
    {q pFK : NNReal} (hq : 0 < q) (hpFK : pFK ≤ 1)
    (F : Finset ℕ) (r s : ℕ → unitInterval)
    (hrs : ∀ k, k ∉ F → r k = s k)
    (pLower : unitInterval) (hp : 0 < pLower) (hpr : ∀ k, pLower ≤ r k)
    (hrDLR : sourceLaw r ∈ DLRMeasures exh Φ hq hpFK)
    (hsDLR : sourceLaw s ∈ DLRMeasures exh Φ hq hpFK) :
    sourceLaw r = sourceLaw s := by
  apply FK.InfiniteVolume.eq_of_dlr_of_tail_measureReal_eq
    exh Φ hq hpFK (sourceLaw r) (sourceLaw s) hrDLR hsDLR
  intro A hA
  exact tail_source_measureReal_eq_of_residual F r s hrs pLower hp hpr hA

end FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual

namespace FK.SourceUniqueness

open FK FK.InfiniteVolume FK.SourceRegions

universe w

/-- All-finite-region source form of tail-restriction determination.  This
uses no source geometry, domination, exchangeability, or extremality premise. -/
theorem eq_sourceDLR_of_tail_measureReal_eq
    {V : Type w} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (E : VertexExhaustion V) (Φ : SourceConvention G hq hp)
    (μ ν : ProbabilityMeasure (Configuration G.edgeSet))
    (hμ : μ ∈ SourceDLRMeasures Φ) (hν : ν ∈ SourceDLRMeasures Φ)
    (htail : ∀ (A : Set (Configuration G.edgeSet)),
      MeasurableSet[FKLimit.tailSigma] A →
      (μ : Measure (Configuration G.edgeSet)).real A =
        (ν : Measure (Configuration G.edgeSet)).real A) :
    μ = ν := by
  exact FK.InfiniteVolume.eq_of_dlr_of_tail_measureReal_eq
    (E.exhaustion (G := G)) (assignment E Φ) hq hp μ ν
    ((mem_sourceDLR_iff_mem_dlr_restrict E Φ μ).1 hμ)
    ((mem_sourceDLR_iff_mem_dlr_restrict E Φ ν).1 hν) htail

end FK.SourceUniqueness

#print axioms FK.InfiniteVolume.measurable_exteriorConditionalLiminf_tail
#print axioms FK.InfiniteVolume.integral_exteriorConditionalLiminf_real
#print axioms FK.InfiniteVolume.eq_of_dlr_of_tail_trim
#print axioms FK.InfiniteVolume.eq_iff_tail_trim_of_dlr
#print axioms FK.InfiniteVolume.eq_of_dlr_of_tail_measureReal_eq
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.sourceLaw_eq_of_residual_tail_of_dlr
#print axioms FK.SourceUniqueness.eq_sourceDLR_of_tail_measureReal_eq
