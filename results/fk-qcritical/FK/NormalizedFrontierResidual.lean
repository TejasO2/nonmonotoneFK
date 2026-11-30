import FK.AdaptiveFrontierDefect
import FK.OrderedKernelNonpercolation

/-!
# Normalized residual transport for defective common upper laws

For a common upper law whose frontier-stratum total has positive defect, the
lower-minus-upper full-stratum gaps are normalized by that defect.  Their sum
is exactly one.  Event gaps normalized by the same factor therefore describe
the event's contribution on the residual.  The common upper event series
cancels exactly when two lower laws are compared.

This gives a replacement criterion strictly different from vanishing defect:
residual-posterior deviations may tend to zero while the defects remain
positive.  No DLR property or unit-total identity is imposed on an upper law.
The residual-posterior convergence needed by the main theorems is an explicit
hypothesis, not a consequence asserted to follow from nonpercolation.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators

noncomputable section

namespace FK.NormalizedFrontierResidual

open FK.InfiniteVolume FK.RandomClosedBoundary FK.SourceRegions
open FK.ComparableNonpercolating FK.ArbitraryFrontierDefect
open CurvatureVariance.Infra.Percolation

universe u

attribute [local instance] Classical.propDecidable

/-- Divide a real-valued gap series by a common normalizer. -/
noncomputable def normalizedGap {ι : Type*} (d : ℝ) (x z : ι → ℝ) : ι → ℝ :=
  fun i => (x i - z i) / d

lemma summable_normalizedGap {ι : Type*} {d : ℝ} {x z : ι → ℝ}
    (hx : Summable x) (hz : Summable z) : Summable (normalizedGap d x z) :=
  (hx.sub hz).div_const d

lemma tsum_normalizedGap {ι : Type*} {d : ℝ} {x z : ι → ℝ}
    (hx : Summable x) (hz : Summable z) :
    (∑' i, normalizedGap d x z i) = ((∑' i, x i) - ∑' i, z i) / d := by
  unfold normalizedGap
  simp_rw [div_eq_mul_inv]
  rw [tsum_mul_right, hx.tsum_sub hz]

variable {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]

/-- Full-stratum residual weights: lower DLR full term minus upper full term,
normalized by the upper law's positive total defect. -/
noncomputable def normalizedFullGap {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (T : Set V) : Finset V → ℝ :=
  normalizedGap (totalDefect (G := G) hq hp ρ T)
    (fun s => (stratumTerm (G := G) hq hp μ T s).toReal)
    (fun s => (stratumTerm (G := G) hq hp ρ T s).toReal)

/-- Event-valued residual masses, using precisely the same normalizer as
`normalizedFullGap`. -/
noncomputable def normalizedEventGap {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (T : Set V) (A : Set (FKLimit.Configuration G.edgeSet)) : Finset V → ℝ :=
  normalizedGap (totalDefect (G := G) hq hp ρ T)
    (fun s => (eventTerm (G := G) hq hp μ T A s).toReal)
    (fun s => (eventTerm (G := G) hq hp ρ T A s).toReal)

/-- Total normalized residual posterior assigned to an event. -/
noncomputable def residualPosterior {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (T : Set V) (A : Set (FKLimit.Configuration G.edgeSet)) : ℝ :=
  ∑' s, normalizedEventGap (G := G) hq hp μ ρ T A s

lemma normalizedFullGap_nonneg {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet)}
    (hdom : FKLimit.StochasticallyDominates ρ μ) (T : Set V) (s : Finset V)
    (hd : 0 < totalDefect (G := G) hq hp ρ T) :
    0 ≤ normalizedFullGap (G := G) hq hp μ ρ T s := by
  apply div_nonneg _ hd.le
  exact sub_nonneg.mpr (ENNReal.toReal_mono
    (fullTerm_ne_top (G := G) hq hp μ T s)
    (fullTerm_le_fullTerm_of_stochasticallyDominates (G := G) hq hp hdom T s))

lemma normalizedEventGap_nonneg {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet)}
    (hdom : FKLimit.StochasticallyDominates ρ μ) (T : Set V)
    (A : Set (FKLimit.Configuration G.edgeSet)) (s : Finset V)
    (hd : 0 < totalDefect (G := G) hq hp ρ T) :
    0 ≤ normalizedEventGap (G := G) hq hp μ ρ T A s := by
  apply div_nonneg _ hd.le
  exact sub_nonneg.mpr (ENNReal.toReal_mono
    (eventTerm_ne_top (G := G) hq hp μ T A s)
    (eventTerm_le_eventTerm_of_stochasticallyDominates (G := G) hq hp hdom T A s))

lemma normalizedEventGap_le_normalizedFullGap {q p : NNReal}
    (hq : 0 < q) (hp : p ≤ 1)
    {μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet)}
    (hdom : FKLimit.StochasticallyDominates ρ μ) (T : Set V)
    (A : Set (FKLimit.Configuration G.edgeSet)) (s : Finset V)
    (hd : 0 < totalDefect (G := G) hq hp ρ T) :
    normalizedEventGap (G := G) hq hp μ ρ T A s ≤
      normalizedFullGap (G := G) hq hp μ ρ T s := by
  exact div_le_div_of_nonneg_right
    (eventTerm_toReal_gap_le_fullTerm_toReal_gap (G := G) hq hp hdom T A s) hd.le

lemma summable_normalizedFullGap {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {T : Set V} (hT : T.Finite)
    (μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hdom : FKLimit.StochasticallyDominates ρ μ) :
    Summable (normalizedFullGap (G := G) hq hp μ ρ T) := by
  apply summable_normalizedGap
  · apply summable_fullTerm_toReal (G := G) hq hp μ T
    rw [tsum_stratumTerm_eq_one (G := G) hq hp μ hμ hμfin hT]
    exact ENNReal.one_ne_top
  · exact summable_fullTerm_toReal (G := G) hq hp ρ T
      (tsum_fullTerm_ne_top_of_stochasticallyDominates (G := G) hq hp hT μ ρ
        hμ hμfin hdom)

lemma summable_normalizedEventGap {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {T : Set V} (hT : T.Finite)
    (μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hdom : FKLimit.StochasticallyDominates ρ μ)
    (A : Set (FKLimit.Configuration G.edgeSet)) :
    Summable (normalizedEventGap (G := G) hq hp μ ρ T A) := by
  apply summable_normalizedGap
  · apply summable_eventTerm_toReal (G := G) hq hp μ T A
    rw [tsum_stratumTerm_eq_one (G := G) hq hp μ hμ hμfin hT]
    exact ENNReal.one_ne_top
  · exact summable_eventTerm_toReal (G := G) hq hp ρ T A
      (tsum_fullTerm_ne_top_of_stochasticallyDominates (G := G) hq hp hT μ ρ
        hμ hμfin hdom)

/-- Positive-defect normalization is exact: the full residual weights form a
real probability-mass series on the countable type of finite vertex sets. -/
theorem tsum_normalizedFullGap_eq_one {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {T : Set V} (hT : T.Finite)
    (μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hdom : FKLimit.StochasticallyDominates ρ μ)
    (hd : 0 < totalDefect (G := G) hq hp ρ T) :
    (∑' s, normalizedFullGap (G := G) hq hp μ ρ T s) = 1 := by
  have hμtop : (∑' s : Finset V, stratumTerm (G := G) hq hp μ T s) ≠ ∞ := by
    rw [tsum_stratumTerm_eq_one (G := G) hq hp μ hμ hμfin hT]
    exact ENNReal.one_ne_top
  have hρtop := tsum_fullTerm_ne_top_of_stochasticallyDominates
    (G := G) hq hp hT μ ρ hμ hμfin hdom
  rw [normalizedFullGap, tsum_normalizedGap
    (summable_fullTerm_toReal (G := G) hq hp μ T hμtop)
    (summable_fullTerm_toReal (G := G) hq hp ρ T hρtop),
    tsum_fullTerm_toReal_eq_one (G := G) hq hp hT μ hμ hμfin]
  have hZ : (∑' s, (stratumTerm (G := G) hq hp ρ T s).toReal) =
      1 - totalDefect (G := G) hq hp ρ T := by
    rw [totalDefect, ENNReal.tsum_toReal_eq
      (fun s => fullTerm_ne_top (G := G) hq hp ρ T s)]
    ring
  rw [hZ, sub_sub_cancel]
  exact div_self hd.ne'

lemma tsum_ofReal_normalizedFullGap_eq_one {q p : NNReal}
    (hq : 0 < q) (hp : p ≤ 1) {T : Set V} (hT : T.Finite)
    (μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hdom : FKLimit.StochasticallyDominates ρ μ)
    (hd : 0 < totalDefect (G := G) hq hp ρ T) :
    (∑' s, ENNReal.ofReal (normalizedFullGap (G := G) hq hp μ ρ T s)) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun s => normalizedFullGap_nonneg (G := G) hq hp hdom T s hd)
    (summable_normalizedFullGap (G := G) hq hp hT μ ρ hμ hμfin hdom),
    tsum_normalizedFullGap_eq_one (G := G) hq hp hT μ ρ hμ hμfin hdom hd,
    ENNReal.ofReal_one]

/-- The normalized full residual strata as an actual probability mass
function on finite vertex regions. -/
noncomputable def residualRegionPMF {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {T : Set V} (hT : T.Finite)
    (μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hdom : FKLimit.StochasticallyDominates ρ μ)
    (hd : 0 < totalDefect (G := G) hq hp ρ T) : PMF (Finset V) :=
  PMF.normalize (fun s => ENNReal.ofReal (normalizedFullGap (G := G) hq hp μ ρ T s))
    (by rw [tsum_ofReal_normalizedFullGap_eq_one (G := G) hq hp hT μ ρ hμ hμfin hdom hd]
        exact one_ne_zero)
    (by rw [tsum_ofReal_normalizedFullGap_eq_one (G := G) hq hp hT μ ρ hμ hμfin hdom hd]
        exact ENNReal.one_ne_top)

@[simp] theorem residualRegionPMF_apply {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {T : Set V} (hT : T.Finite)
    (μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hdom : FKLimit.StochasticallyDominates ρ μ)
    (hd : 0 < totalDefect (G := G) hq hp ρ T) (s : Finset V) :
    residualRegionPMF (G := G) hq hp hT μ ρ hμ hμfin hdom hd s =
      ENNReal.ofReal (normalizedFullGap (G := G) hq hp μ ρ T s) := by
  rw [residualRegionPMF, PMF.normalize_apply,
    tsum_ofReal_normalizedFullGap_eq_one (G := G) hq hp hT μ ρ hμ hμfin hdom hd,
    inv_one, mul_one]

lemma residualRegionPMF_toReal_apply {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {T : Set V} (hT : T.Finite)
    (μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hdom : FKLimit.StochasticallyDominates ρ μ)
    (hd : 0 < totalDefect (G := G) hq hp ρ T) (s : Finset V) :
    (residualRegionPMF (G := G) hq hp hT μ ρ hμ hμfin hdom hd s).toReal =
      normalizedFullGap (G := G) hq hp μ ρ T s := by
  rw [residualRegionPMF_apply, ENNReal.toReal_ofReal
    (normalizedFullGap_nonneg (G := G) hq hp hdom T s hd)]

/-- Event probability conditional on one normalized residual region.  On a
zero-mass residual region it is zero by convention; no null fibre is assigned
a fabricated positive mass. -/
noncomputable def residualConditional {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (T : Set V) (A : Set (FKLimit.Configuration G.edgeSet)) (s : Finset V) : ℝ :=
  if normalizedFullGap (G := G) hq hp μ ρ T s = 0 then 0 else
    normalizedEventGap (G := G) hq hp μ ρ T A s /
      normalizedFullGap (G := G) hq hp μ ρ T s

lemma residualConditional_mem_Icc {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet)}
    (hdom : FKLimit.StochasticallyDominates ρ μ) (T : Set V)
    (A : Set (FKLimit.Configuration G.edgeSet)) (s : Finset V)
    (hd : 0 < totalDefect (G := G) hq hp ρ T) :
    residualConditional (G := G) hq hp μ ρ T A s ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hs : normalizedFullGap (G := G) hq hp μ ρ T s = 0
  · simp [residualConditional, hs]
  · have hspos : 0 < normalizedFullGap (G := G) hq hp μ ρ T s :=
      lt_of_le_of_ne (normalizedFullGap_nonneg (G := G) hq hp hdom T s hd)
        (Ne.symm hs)
    rw [residualConditional, ite_eq_right hs]
    exact ⟨div_nonneg (normalizedEventGap_nonneg (G := G) hq hp hdom T A s hd) hspos.le,
      (div_le_one hspos).2
        (normalizedEventGap_le_normalizedFullGap (G := G) hq hp hdom T A s hd)⟩

lemma fullGap_mul_residualConditional {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet)}
    (hdom : FKLimit.StochasticallyDominates ρ μ) (T : Set V)
    (A : Set (FKLimit.Configuration G.edgeSet)) (s : Finset V)
    (hd : 0 < totalDefect (G := G) hq hp ρ T) :
    normalizedFullGap (G := G) hq hp μ ρ T s *
        residualConditional (G := G) hq hp μ ρ T A s =
      normalizedEventGap (G := G) hq hp μ ρ T A s := by
  by_cases hs : normalizedFullGap (G := G) hq hp μ ρ T s = 0
  · have he : normalizedEventGap (G := G) hq hp μ ρ T A s = 0 := by
      exact le_antisymm
        ((normalizedEventGap_le_normalizedFullGap (G := G) hq hp hdom T A s hd).trans_eq hs)
        (normalizedEventGap_nonneg (G := G) hq hp hdom T A s hd)
    simp [hs, residualConditional, he]
  · rw [residualConditional, ite_eq_right hs]
    exact mul_div_cancel₀ _ hs

/-- Exact expectation form of the residual posterior under the constructed
region PMF and its normalized conditional event probabilities. -/
theorem residualPosterior_eq_pmf_weighted_sum {q p : NNReal}
    (hq : 0 < q) (hp : p ≤ 1) {T : Set V} (hT : T.Finite)
    (μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hdom : FKLimit.StochasticallyDominates ρ μ)
    (hd : 0 < totalDefect (G := G) hq hp ρ T)
    (A : Set (FKLimit.Configuration G.edgeSet)) :
    residualPosterior (G := G) hq hp μ ρ T A =
      ∑' s, (residualRegionPMF (G := G) hq hp hT μ ρ hμ hμfin hdom hd s).toReal *
        residualConditional (G := G) hq hp μ ρ T A s := by
  unfold residualPosterior
  apply tsum_congr
  intro s
  rw [residualRegionPMF_toReal_apply, fullGap_mul_residualConditional
    (G := G) hq hp hdom T A s hd]

/-- The normalized event residual is between zero and the normalized full
residual mass.  It is not an unnormalized list of likelihood ratios. -/
theorem residualPosterior_mem_Icc {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {T : Set V} (hT : T.Finite)
    (μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hdom : FKLimit.StochasticallyDominates ρ μ)
    (A : Set (FKLimit.Configuration G.edgeSet))
    (hd : 0 < totalDefect (G := G) hq hp ρ T) :
    residualPosterior (G := G) hq hp μ ρ T A ∈ Set.Icc (0 : ℝ) 1 := by
  have hEvent := summable_normalizedEventGap (G := G) hq hp hT μ ρ hμ hμfin hdom A
  have hFull := summable_normalizedFullGap (G := G) hq hp hT μ ρ hμ hμfin hdom
  constructor
  · exact tsum_nonneg (fun s =>
      normalizedEventGap_nonneg (G := G) hq hp hdom T A s hd)
  · rw [← tsum_normalizedFullGap_eq_one (G := G) hq hp hT μ ρ hμ hμfin hdom hd]
    exact hEvent.tsum_le_tsum (fun s =>
      normalizedEventGap_le_normalizedFullGap (G := G) hq hp hdom T A s hd) hFull

/-- Exact residual recovery.  The final sum is the upper law's event-valued
reference series, not an assertion that this series equals the upper law's
actual event probability. -/
theorem measureReal_eq_reference_add_defect_mul_residualPosterior
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {T : Set V} (hT : T.Finite)
    (μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hdom : FKLimit.StochasticallyDominates ρ μ)
    (hd : 0 < totalDefect (G := G) hq hp ρ T)
    {F : Finset G.edgeSet} {A : Set (FKLimit.Configuration G.edgeSet)}
    (hA : FKLimit.DependsOnCoordinates A F)
    (hsupport : ∀ s : Finset V, T ⊆ (s : Set V) →
      F ⊆ (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges) :
    (μ : Measure (FKLimit.Configuration G.edgeSet)).real A =
      (∑' s, (eventTerm (G := G) hq hp ρ T A s).toReal) +
        totalDefect (G := G) hq hp ρ T *
          residualPosterior (G := G) hq hp μ ρ T A := by
  have hρtop := tsum_fullTerm_ne_top_of_stochasticallyDominates
    (G := G) hq hp hT μ ρ hμ hμfin hdom
  have hμtop : (∑' s : Finset V, stratumTerm (G := G) hq hp μ T s) ≠ ∞ := by
    rw [tsum_stratumTerm_eq_one (G := G) hq hp μ hμ hμfin hT]
    exact ENNReal.one_ne_top
  have hx := summable_eventTerm_toReal (G := G) hq hp μ T A hμtop
  have hz := summable_eventTerm_toReal (G := G) hq hp ρ T A hρtop
  rw [residualPosterior, normalizedEventGap, tsum_normalizedGap hx hz,
    ← measureReal_eq_tsum_eventTerm_toReal (G := G) hq hp hT μ hμ hμfin hA hsupport,
    mul_div_cancel₀ _ hd.ne']
  ring

/-- Exact two-law normalized residual transport.  Multiplying the residual
posterior difference by the common defect is exactly the cylinder
 discrepancy, with no inequality or unit-total hypothesis on the upper law. -/
theorem measureReal_sub_eq_defect_mul_residualPosterior_sub
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {T : Set V} (hT : T.Finite)
    (μ ν ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hν : CanonicalRegionDLR (G := G) hq hp ν)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hνfin : FiniteRegionOnFiniteBases (G := G) ν)
    (hρμ : FKLimit.StochasticallyDominates ρ μ)
    (hρν : FKLimit.StochasticallyDominates ρ ν)
    (hd : 0 < totalDefect (G := G) hq hp ρ T)
    {F : Finset G.edgeSet} {A : Set (FKLimit.Configuration G.edgeSet)}
    (hA : FKLimit.DependsOnCoordinates A F)
    (hsupport : ∀ s : Finset V, T ⊆ (s : Set V) →
      F ⊆ (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges) :
    (μ : Measure (FKLimit.Configuration G.edgeSet)).real A -
        (ν : Measure (FKLimit.Configuration G.edgeSet)).real A =
      totalDefect (G := G) hq hp ρ T *
        (residualPosterior (G := G) hq hp μ ρ T A -
          residualPosterior (G := G) hq hp ν ρ T A) := by
  rw [measureReal_eq_reference_add_defect_mul_residualPosterior
      (G := G) hq hp hT μ ρ hμ hμfin hρμ hd hA hsupport,
    measureReal_eq_reference_add_defect_mul_residualPosterior
      (G := G) hq hp hT ν ρ hν hνfin hρν hd hA hsupport]
  ring

/-- Exact absolute residual-deviation formula.  In particular the residual
posterior difference controls the disagreement even when the defect itself is
fixed at a positive value. -/
theorem abs_measureReal_sub_eq_defect_mul_abs_residualPosterior_sub
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {T : Set V} (hT : T.Finite)
    (μ ν ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hν : CanonicalRegionDLR (G := G) hq hp ν)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hνfin : FiniteRegionOnFiniteBases (G := G) ν)
    (hρμ : FKLimit.StochasticallyDominates ρ μ)
    (hρν : FKLimit.StochasticallyDominates ρ ν)
    (hd : 0 < totalDefect (G := G) hq hp ρ T)
    {F : Finset G.edgeSet} {A : Set (FKLimit.Configuration G.edgeSet)}
    (hA : FKLimit.DependsOnCoordinates A F)
    (hsupport : ∀ s : Finset V, T ⊆ (s : Set V) →
      F ⊆ (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges) :
    |(μ : Measure (FKLimit.Configuration G.edgeSet)).real A -
        (ν : Measure (FKLimit.Configuration G.edgeSet)).real A| =
      totalDefect (G := G) hq hp ρ T *
        |residualPosterior (G := G) hq hp μ ρ T A -
          residualPosterior (G := G) hq hp ν ρ T A| := by
  rw [measureReal_sub_eq_defect_mul_residualPosterior_sub
    (G := G) hq hp hT μ ν ρ hμ hν hμfin hνfin hρμ hρν hd hA hsupport,
    abs_mul, abs_of_pos hd]

/-- At one defective common upper law, exact agreement of the normalized
residual posteriors identifies the two lower masses. -/
theorem measureReal_eq_of_residualPosterior_eq
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {T : Set V} (hT : T.Finite)
    (μ ν ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hν : CanonicalRegionDLR (G := G) hq hp ν)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hνfin : FiniteRegionOnFiniteBases (G := G) ν)
    (hρμ : FKLimit.StochasticallyDominates ρ μ)
    (hρν : FKLimit.StochasticallyDominates ρ ν)
    (hd : 0 < totalDefect (G := G) hq hp ρ T)
    {F : Finset G.edgeSet} {A : Set (FKLimit.Configuration G.edgeSet)}
    (hA : FKLimit.DependsOnCoordinates A F)
    (hsupport : ∀ s : Finset V, T ⊆ (s : Set V) →
      F ⊆ (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges)
    (hpost : residualPosterior (G := G) hq hp μ ρ T A =
      residualPosterior (G := G) hq hp ν ρ T A) :
    (μ : Measure (FKLimit.Configuration G.edgeSet)).real A =
      (ν : Measure (FKLimit.Configuration G.edgeSet)).real A := by
  have h := measureReal_sub_eq_defect_mul_residualPosterior_sub
    (G := G) hq hp hT μ ν ρ hμ hν hμfin hνfin hρμ hρν hd hA hsupport
  rw [hpost, sub_self, mul_zero] at h
  exact sub_eq_zero.mp h

omit [Countable V] in
lemma totalDefect_le_one {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet)) (T : Set V) :
    totalDefect (G := G) hq hp ρ T ≤ 1 := by
  unfold totalDefect
  have h : 0 ≤ (∑' s : Finset V, stratumTerm (G := G) hq hp ρ T s).toReal :=
    ENNReal.toReal_nonneg
  linarith

/-- Approximate normalized-residue replacement at one base.  Positivity of
all defects places this theorem precisely outside the old zero-defect/unit-
total shortcut.  The defects need not converge to zero; only the normalized
residual posterior difference must converge to zero. -/
theorem measureReal_eq_of_tendsto_residualPosterior_sub
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ ν : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (ρ : ℕ → ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hν : CanonicalRegionDLR (G := G) hq hp ν)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hνfin : FiniteRegionOnFiniteBases (G := G) ν)
    (hρμ : ∀ n, FKLimit.StochasticallyDominates (ρ n) μ)
    (hρν : ∀ n, FKLimit.StochasticallyDominates (ρ n) ν)
    {T : Set V} (hT : T.Finite)
    (hd : ∀ n, 0 < totalDefect (G := G) hq hp (ρ n) T)
    {F : Finset G.edgeSet} {A : Set (FKLimit.Configuration G.edgeSet)}
    (hA : FKLimit.DependsOnCoordinates A F)
    (hsupport : ∀ s : Finset V, T ⊆ (s : Set V) →
      F ⊆ (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges)
    (hlim : Tendsto (fun n =>
      residualPosterior (G := G) hq hp μ (ρ n) T A -
        residualPosterior (G := G) hq hp ν (ρ n) T A) atTop (𝓝 0)) :
    (μ : Measure (FKLimit.Configuration G.edgeSet)).real A =
      (ν : Measure (FKLimit.Configuration G.edgeSet)).real A := by
  let d : ℕ → ℝ := fun n => totalDefect (G := G) hq hp (ρ n) T
  let r : ℕ → ℝ := fun n =>
    residualPosterior (G := G) hq hp μ (ρ n) T A -
      residualPosterior (G := G) hq hp ν (ρ n) T A
  have hid : ∀ n, (μ : Measure (FKLimit.Configuration G.edgeSet)).real A -
      (ν : Measure (FKLimit.Configuration G.edgeSet)).real A = d n * r n := by
    intro n
    exact measureReal_sub_eq_defect_mul_residualPosterior_sub
      (G := G) hq hp hT μ ν (ρ n) hμ hν hμfin hνfin (hρμ n) (hρν n)
      (hd n) hA hsupport
  have habs : Tendsto (fun n => |d n * r n|) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => abs_nonneg _) (g := fun n => |r n|)
    · intro n
      calc
        |d n * r n| = |d n| * |r n| := abs_mul _ _
        _ = d n * |r n| := by rw [abs_of_pos (hd n)]
        _ ≤ 1 * |r n| := mul_le_mul_of_nonneg_right
          (totalDefect_le_one (G := G) hq hp (ρ n) T) (abs_nonneg _)
        _ = |r n| := one_mul _
    · simpa using hlim.abs
  have hprod : Tendsto (fun n => d n * r n) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  have hconst : Tendsto (fun _ : ℕ =>
      (μ : Measure (FKLimit.Configuration G.edgeSet)).real A -
        (ν : Measure (FKLimit.Configuration G.edgeSet)).real A) atTop (𝓝 0) := by
    have heq : (fun _ : ℕ =>
        (μ : Measure (FKLimit.Configuration G.edgeSet)).real A -
          (ν : Measure (FKLimit.Configuration G.edgeSet)).real A) =
        (fun n => d n * r n) := funext hid
    rw [heq]
    exact hprod
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst)

/-- Equality of arbitrary finite-region canonical DLR laws below a sequence of
common dominant laws, from vanishing normalized residual-posterior deviation at
every finite base. -/
theorem eq_of_tendsto_residualPosterior_sub
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ ν : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (ρ : ℕ → ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hν : CanonicalRegionDLR (G := G) hq hp ν)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hνfin : FiniteRegionOnFiniteBases (G := G) ν)
    (hρμ : ∀ n, FKLimit.StochasticallyDominates (ρ n) μ)
    (hρν : ∀ n, FKLimit.StochasticallyDominates (ρ n) ν)
    (hd : ∀ n (T : Set V), T.Finite →
      0 < totalDefect (G := G) hq hp (ρ n) T)
    (hres : ∀ (T : Set V), T.Finite → ∀ (F : Finset G.edgeSet)
      (A : Set (FKLimit.Configuration G.edgeSet)),
      FKLimit.DependsOnCoordinates A F →
      Tendsto (fun n =>
        residualPosterior (G := G) hq hp μ (ρ n) T A -
          residualPosterior (G := G) hq hp ν (ρ n) T A) atTop (𝓝 0)) :
    μ = ν := by
  refine ProbabilityMeasure.toMeasure_injective
    (FK.InfiniteVolume.measure_eq_of_forall_real_dependsOn (fun F A hA => ?_))
  set T : Set V := {x : V | ∃ e ∈ F, x ∈ (e.1 : Sym2 V)} with hTdef
  have hTfin : T.Finite := by
    refine Set.Finite.subset
      (F.finite_toSet.biUnion fun e _ => FK.M3.finite_mem_sym2 (V := V) e.1) ?_
    rintro x ⟨e, he, hx⟩
    exact Set.mem_biUnion he hx
  have hFsub : ∀ e ∈ F, e ∈ interiorEdgeSet G T := by
    intro e he
    rw [mem_interiorEdgeSet_iff]
    exact fun x hx => ⟨e, he, hx⟩
  have hsupport : ∀ s : Finset V, T ⊆ (s : Set V) →
      F ⊆ (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges := by
    intro s hTs e he
    rw [mem_regionBox_edges_iff, mem_interiorEdgeSet_iff]
    exact fun x hx => hTs (hFsub e he x hx)
  exact measureReal_eq_of_tendsto_residualPosterior_sub
    (G := G) hq hp μ ν ρ hμ hν hμfin hνfin hρμ hρν hTfin
    (fun n => hd n T hTfin) hA hsupport (hres T hTfin F A hA)

/-- All-region geometric source-DLR form of the approximate normalized-
residue replacement.  Every upper law is genuinely nonpercolating and is not
assumed DLR.  The residual convergence premise remains visible. -/
theorem eq_of_sourceDLR_of_tendsto_residualPosterior_sub
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (Φ : SourceConvention G hq hp) (hΦ : IsSourceGeometry Φ)
    (μ ν : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (ρ : ℕ → ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : μ ∈ SourceDLRMeasures Φ) (hν : ν ∈ SourceDLRMeasures Φ)
    (hρnp : ∀ n, ∀ᵐ ω ∂(ρ n : Measure (FKLimit.Configuration G.edgeSet)),
      ω ∈ FK.NonPercolating G)
    (hρμ : ∀ n, FKLimit.StochasticallyDominates (ρ n) μ)
    (hρν : ∀ n, FKLimit.StochasticallyDominates (ρ n) ν)
    (hd : ∀ n (T : Set V), T.Finite →
      0 < totalDefect (G := G) hq hp (ρ n) T)
    (hres : ∀ (T : Set V), T.Finite → ∀ (F : Finset G.edgeSet)
      (A : Set (FKLimit.Configuration G.edgeSet)),
      FKLimit.DependsOnCoordinates A F →
      Tendsto (fun n =>
        residualPosterior (G := G) hq hp μ (ρ n) T A -
          residualPosterior (G := G) hq hp ν (ρ n) T A) atTop (𝓝 0)) :
    μ = ν := by
  have hμnp : ∀ᵐ ω ∂(μ : Measure (FKLimit.Configuration G.edgeSet)),
      ω ∈ FK.NonPercolating G :=
    FKLimit.ae_nonPercolating_of_stochasticallyDominates G (hρμ 0) (hρnp 0)
  have hνnp : ∀ᵐ ω ∂(ν : Measure (FKLimit.Configuration G.edgeSet)),
      ω ∈ FK.NonPercolating G :=
    FKLimit.ae_nonPercolating_of_stochasticallyDominates G (hρν 0) (hρnp 0)
  exact eq_of_tendsto_residualPosterior_sub (G := G) hq hp μ ν ρ
    (canonicalRegionDLR_of_sourceDLR_of_ae_nonPercolating hq hp Φ hΦ μ hμ hμnp)
    (canonicalRegionDLR_of_sourceDLR_of_ae_nonPercolating hq hp Φ hΦ ν hν hνnp)
    (finiteRegionOnFiniteBases_of_ae_nonPercolating μ hμnp)
    (finiteRegionOnFiniteBases_of_ae_nonPercolating ν hνnp)
    hρμ hρν hd hres

/-- Fixed arbitrary nonpercolating dominant form.  Exact equality of the
normalized residual posteriors at every finite base and cylinder replaces
both DLR membership of the dominant and the false unit-total shortcut. -/
theorem eq_of_sourceDLR_of_residualPosterior_eq
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (Φ : SourceConvention G hq hp) (hΦ : IsSourceGeometry Φ)
    (μ ν ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : μ ∈ SourceDLRMeasures Φ) (hν : ν ∈ SourceDLRMeasures Φ)
    (hρnp : ∀ᵐ ω ∂(ρ : Measure (FKLimit.Configuration G.edgeSet)),
      ω ∈ FK.NonPercolating G)
    (hρμ : FKLimit.StochasticallyDominates ρ μ)
    (hρν : FKLimit.StochasticallyDominates ρ ν)
    (hd : ∀ (T : Set V), T.Finite → 0 < totalDefect (G := G) hq hp ρ T)
    (hpost : ∀ (T : Set V), T.Finite → ∀ (F : Finset G.edgeSet)
      (A : Set (FKLimit.Configuration G.edgeSet)),
      FKLimit.DependsOnCoordinates A F →
      residualPosterior (G := G) hq hp μ ρ T A =
        residualPosterior (G := G) hq hp ν ρ T A) :
    μ = ν := by
  apply eq_of_sourceDLR_of_tendsto_residualPosterior_sub
    (G := G) hq hp Φ hΦ μ ν (fun _ => ρ) hμ hν (fun _ => hρnp)
    (fun _ => hρμ) (fun _ => hρν) (fun _ => hd)
  intro T hT F A hA
  have hz : (fun _ : ℕ =>
      residualPosterior (G := G) hq hp μ ρ T A -
        residualPosterior (G := G) hq hp ν ρ T A) = (fun _ => (0 : ℝ)) := by
    funext n
    rw [hpost T hT F A hA, sub_self]
  rw [hz]
  exact tendsto_const_nhds

end FK.NormalizedFrontierResidual

#print axioms FK.NormalizedFrontierResidual.tsum_normalizedGap
#print axioms FK.NormalizedFrontierResidual.tsum_normalizedFullGap_eq_one
#print axioms FK.NormalizedFrontierResidual.residualPosterior_mem_Icc
#print axioms FK.NormalizedFrontierResidual.measureReal_eq_reference_add_defect_mul_residualPosterior
#print axioms FK.NormalizedFrontierResidual.measureReal_sub_eq_defect_mul_residualPosterior_sub
#print axioms FK.NormalizedFrontierResidual.abs_measureReal_sub_eq_defect_mul_abs_residualPosterior_sub
#print axioms FK.NormalizedFrontierResidual.measureReal_eq_of_residualPosterior_eq
#print axioms FK.NormalizedFrontierResidual.measureReal_eq_of_tendsto_residualPosterior_sub
#print axioms FK.NormalizedFrontierResidual.eq_of_tendsto_residualPosterior_sub
#print axioms FK.NormalizedFrontierResidual.eq_of_sourceDLR_of_tendsto_residualPosterior_sub
#print axioms FK.NormalizedFrontierResidual.eq_of_sourceDLR_of_residualPosterior_eq
#print axioms FK.NormalizedFrontierResidual.residualRegionPMF
#print axioms FK.NormalizedFrontierResidual.residualRegionPMF_apply
#print axioms FK.NormalizedFrontierResidual.residualConditional_mem_Icc
#print axioms FK.NormalizedFrontierResidual.residualPosterior_eq_pmf_weighted_sum
