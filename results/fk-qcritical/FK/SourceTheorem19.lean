import FK.ClassicalSubcriticalAllParameters
import FK.GlobalOuterAssembly
import FK.DominatedSourceCompactness

/-!
# Source-scope Proposition 1.8(2) and Theorem 1.9

The weak-limit branch uses arbitrary source outer-boundary classes, not only
boundaries induced by an exterior configuration.  The source singleton theorem
is then upgraded with actual all-finite-region DLR membership in every coherent
geometric source convention.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology

namespace FK.SourceUniqueness

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.ConventionGeometry
open FK.SourceRegions
open FK.Prop42Source
open FK.InfiniteVolume.NestedFiniteAssembly
open FK.Adaptive.NestedSumGeometry
open FK.Exploration.FKCoupling
open CurvatureVariance.Infra.Percolation

noncomputable section

universe u

/-- Nonpercolation is a pointwise strengthening of global at-most-one-cluster. -/
theorem globalAtMostOne_of_nonPercolating
    {V : Type u} {G : SimpleGraph V} {ω : Configuration G.edgeSet}
    (hω : ω ∈ FK.NonPercolating G) : GlobalAtMostOne G ω := by
  intro x _y hx _hy
  exact (hx (hω x)).elim

/-- A source outer-boundary class is supported at exterior-incident edges.
Indeed, if either endpoint of a nonreflexive identified pair had its whole star
inside the box, its singleton-class condition would make the pair reflexive. -/
theorem externallySupportedOn_sourceBoundaryClasses
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (E : VertexExhaustion V) (α : ∀ n, (E.box (G := G) n).BoundaryPartition)
    (hα : Prop42Source.SourceBoundaryClasses (E.data (G := G)) α) (n : ℕ) :
    NestedFinDLR.ExternallySupportedOn
      (NestedFinDLR.constantBoxData (E.data (G := G)) n) (α n) := by
  intro u v hne huv
  have hu : ¬ (E.data (G := G)).StarContained n u := by
    intro hu
    have hvu : v = u := hα n u hu v huv
    exact hne hvu.symm
  have hv : ¬ (E.data (G := G)).StarContained n v := by
    intro hv
    have huv' : u = v := hα n v hv u ((α n).iseqv.symm huv)
    exact hne huv'
  simp only [ConventionTransport.SimpleGraphBoxData.StarContained] at hu hv
  push Not at hu hv
  obtain ⟨eu, hue, heu⟩ := hu
  obtain ⟨ev, hve, hev⟩ := hv
  exact ⟨⟨eu, heu, by simpa only [NestedFinDLR.constantBoxData_vertex] using hue⟩,
    ⟨ev, hev, by simpa only [NestedFinDLR.constantBoxData_vertex] using hve⟩⟩

/-- **Proposition 1.8(2) for the actual public source family.**  A source FK
measure with almost surely at most one infinite open cluster satisfies the
all-region DLR equations for every coherent geometric source convention. -/
theorem mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_globalAtMostOne
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (o : V) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (Φ : SourceConvention G hq hp) (hΦ : IsSourceGeometry Φ)
    {μ : ProbabilityMeasure (Configuration G.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := G) hq hp)
    (hglobal : ∀ᵐ ω ∂(μ : Measure (Configuration G.edgeSet)),
      GlobalAtMostOne G ω) :
    μ ∈ SourceDLRMeasures Φ := by
  let _ : Nonempty V := ⟨o⟩
  rcases hμ with hμ | ⟨E, α, hα, hlim⟩
  · obtain ⟨Θ, hΘ, hμΘ⟩ := Set.mem_iUnion.mp hμ
    let E : VertexExhaustion V :=
      Classical.choice (VertexExhaustion.exists_vertexExhaustion (V := V))
    apply (mem_sourceDLR_iff_mem_dlr_restrict E Φ μ).2
    exact ConventionTransport.mem_dlrMeasures_of_globalAtMostOne_of_le_one
      (E.exhaustion (G := G)) (E.data (G := G)) hq hp
      (assignment E Θ) (assignment E Φ)
      (isGeometric_assignment E Θ hΘ) (isGeometric_assignment E Φ hΦ)
      μ (mem_dlr_restrict hμΘ) hglobal
  · apply (mem_sourceDLR_iff_mem_dlr_restrict E Φ μ).2
    by_cases hp0 : p = 0
    · subst p
      exact EndpointGlobalFiniteEnergy.mem_dlrMeasures_zero_of_tendsto_conditionalLaw
        (E.exhaustion (G := G)) hq (fun n _ => α n)
        (fun n => ((E.exhaustion (G := G)).box n).closedExterior)
        (assignment E Φ) (by
          simpa only [IsFKLimit, FiniteBox.finiteVolumeLaw, FiniteBox.conditionalLaw] using hlim)
    · by_cases hp1 : p = 1
      · subst p
        exact EndpointGlobalFiniteEnergy.mem_dlrMeasures_one_of_tendsto_conditionalLaw
          (E.exhaustion (G := G)) hq (fun n _ => α n)
          (fun n => ((E.exhaustion (G := G)).box n).closedExterior)
          (assignment E Φ) (by
            simpa only [IsFKLimit, FiniteBox.finiteVolumeLaw, FiniteBox.conditionalLaw] using hlim)
      · have hp0' : 0 < p := pos_iff_ne_zero.mpr hp0
        have hp1' : p < 1 := lt_of_le_of_ne hp hp1
        exact NestedFinDLR.GlobalClosure.mem_dlrMeasures_of_globalAtMostOne_growingFamily_outerStage
          hG o (E.growingFamily (G := G)) (E.data (G := G))
          (E.data_vertex_injective (G := G)) hq hp0' hp1' α hlim
          (fun {_ _} _ _ => rfl)
          (externallySupportedOn_sourceBoundaryClasses E α hα)
          (assignment E Φ) (isGeometric_assignment E Φ hΦ) hglobal

/-- Nonpercolating specialization of source Proposition 1.8(2). -/
theorem mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_nonpercolating
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (o : V) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (Φ : SourceConvention G hq hp) (hΦ : IsSourceGeometry Φ)
    {μ : ProbabilityMeasure (Configuration G.edgeSet)}
    (hμ : μ ∈ SourceFKMeasures (G := G) hq hp)
    (hnp : ∀ᵐ ω ∂(μ : Measure (Configuration G.edgeSet)),
      ω ∈ FK.NonPercolating G) :
    μ ∈ SourceDLRMeasures Φ :=
  mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_globalAtMostOne
    hG o hq hp Φ hΦ hμ
    (hnp.mono fun _ hω => globalAtMostOne_of_nonPercolating hω)

/-- If strong source uniqueness and nonpercolation are already known, the
unique law belongs to every compatible source DLR class, and each such class
is therefore the same singleton. -/
theorem sourceDLRMeasures_eq_singleton_of_sourceFKMeasures_singleton
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (o : V) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {μ : ProbabilityMeasure (Configuration G.edgeSet)}
    (hset : SourceFKMeasures (G := G) hq hp = {μ})
    (hnp : ∀ᵐ ω ∂(μ : Measure (Configuration G.edgeSet)),
      ω ∈ FK.NonPercolating G)
    (Φ : SourceConvention G hq hp) (hΦ : IsSourceGeometry Φ) :
    SourceDLRMeasures Φ = {μ} := by
  have hμ : μ ∈ SourceFKMeasures (G := G) hq hp := by rw [hset]; exact Set.mem_singleton μ
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_nonpercolating
    hG o hq hp Φ hΦ hμ hnp, ?_⟩
  intro ν hν
  have hνsource : ν ∈ SourceFKMeasures (G := G) hq hp :=
    mem_sourceFKMeasures_of_dlr hq hp hΦ hν
  rw [hset] at hνsource
  exact Set.mem_singleton_iff.mp hνsource

/-- **Classical source Theorem 1.9 with cross-convention DLR coherence.**  The
only probabilistic premise is nonpercolation of the literal ordinary upper
product.  No convention, weak limit, DLR membership, or phase input is assumed. -/
theorem sourceFKMeasures_singleton_and_freeCoherent_of_nonpercolating_upper_all
    {V : Type u} [Countable V] [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (hρ : ∀ᵐ ω ∂(globalBernoulli G.edgeSet (upperRateNN_le_one hq hp) :
      Measure (Configuration G.edgeSet)), ω ∈ FK.NonPercolating G) :
    ∃ μ : ProbabilityMeasure (Configuration G.edgeSet),
      SourceFKMeasures (G := G) hq hp = {μ} ∧
      (∀ᵐ ω ∂(μ : Measure (Configuration G.edgeSet)), ω ∈ FK.NonPercolating G) ∧
      ∀ Φ : SourceConvention G hq hp, IsSourceGeometry Φ →
        SourceDLRMeasures Φ = {μ} := by
  obtain ⟨μ, hset, hnp⟩ :=
    ClassicalSubcritical.sourceFKMeasures_singleton_of_nonpercolating_upper_all
      hG hq hp hρ
  let o : V := Classical.choice inferInstance
  exact ⟨μ, hset, hnp, fun Φ hΦ =>
    sourceDLRMeasures_eq_singleton_of_sourceFKMeasures_singleton
      hG o hq hp hset hnp Φ hΦ⟩

/-- One-root zero upper percolation probability gives the same source theorem,
including equality with the ordinary critical probability when `θ = 0`. -/
theorem sourceFKMeasures_singleton_and_freeCoherent_of_zero_percolationProb_upper_all
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (o : V) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (hs : percolationProb G o
      (unitOfNN (upperRateNN q p) (upperRateNN_le_one hq hp)) = 0) :
    ∃ μ : ProbabilityMeasure (Configuration G.edgeSet),
      SourceFKMeasures (G := G) hq hp = {μ} ∧
      (∀ᵐ ω ∂(μ : Measure (Configuration G.edgeSet)), ω ∈ FK.NonPercolating G) ∧
      ∀ Φ : SourceConvention G hq hp, IsSourceGeometry Φ →
        SourceDLRMeasures Φ = {μ} := by
  let _ : Nonempty V := ⟨o⟩
  obtain ⟨μ, hset, hnp⟩ :=
    ClassicalSubcritical.sourceFKMeasures_singleton_of_zero_percolationProb_upper_all
      hG o hq hp hs
  exact ⟨μ, hset, hnp, fun Φ hΦ =>
    sourceDLRMeasures_eq_singleton_of_sourceFKMeasures_singleton
      hG o hq hp hset hnp Φ hΦ⟩

/-- Strict ordinary-upper subcritical form of source Theorem 1.9. -/
theorem sourceFKMeasures_singleton_and_freeCoherent_of_lt_criticalProb
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} (hG : G.Connected) {q p : NNReal}
    (hq : 0 < q) (hp1 : p < 1)
    (hs : (upperRateNN q p : ℝ) < criticalProb G o) :
    ∃ μ : ProbabilityMeasure (Configuration G.edgeSet),
      SourceFKMeasures (G := G) hq hp1.le = {μ} ∧
      (∀ᵐ ω ∂(μ : Measure (Configuration G.edgeSet)), ω ∈ FK.NonPercolating G) ∧
      ∀ Φ : SourceConvention G hq hp1.le, IsSourceGeometry Φ →
        SourceDLRMeasures Φ = {μ} := by
  let _ : Nonempty V := ⟨o⟩
  obtain ⟨μ, hset, hnp⟩ :=
    ClassicalSubcritical.sourceFKMeasures_singleton_and_nonpercolating_of_lt_criticalProb
      hG hq hp1 hs
  exact ⟨μ, hset, hnp, fun Φ hΦ =>
    sourceDLRMeasures_eq_singleton_of_sourceFKMeasures_singleton
      hG o hq hp1.le hset hnp Φ hΦ⟩

end
end FK.SourceUniqueness

/-! ## Numbered statement-type and axiom reports -/

-- 1. Pointwise nonpercolation implies global cluster uniqueness.
#check @FK.SourceUniqueness.globalAtMostOne_of_nonPercolating
#print axioms FK.SourceUniqueness.globalAtMostOne_of_nonPercolating

-- 2. Source outer-boundary classes have exterior support.
#check @FK.SourceUniqueness.externallySupportedOn_sourceBoundaryClasses
#print axioms FK.SourceUniqueness.externallySupportedOn_sourceBoundaryClasses

-- 3. Proposition 1.8(2) for the public source FK collection.
#check @FK.SourceUniqueness.mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_globalAtMostOne
#print axioms FK.SourceUniqueness.mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_globalAtMostOne

-- 4. Nonpercolating form of source Proposition 1.8(2).
#check @FK.SourceUniqueness.mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_nonpercolating
#print axioms FK.SourceUniqueness.mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_nonpercolating

-- 5. Cross-convention DLR singleton from source strong uniqueness.
#check @FK.SourceUniqueness.sourceDLRMeasures_eq_singleton_of_sourceFKMeasures_singleton
#print axioms FK.SourceUniqueness.sourceDLRMeasures_eq_singleton_of_sourceFKMeasures_singleton

-- 6. Theorem 1.9 from ordinary-upper almost-sure nonpercolation.
#check @FK.SourceUniqueness.sourceFKMeasures_singleton_and_freeCoherent_of_nonpercolating_upper_all
#print axioms FK.SourceUniqueness.sourceFKMeasures_singleton_and_freeCoherent_of_nonpercolating_upper_all

-- 7. Theorem 1.9 from zero one-root upper percolation probability.
#check @FK.SourceUniqueness.sourceFKMeasures_singleton_and_freeCoherent_of_zero_percolationProb_upper_all
#print axioms FK.SourceUniqueness.sourceFKMeasures_singleton_and_freeCoherent_of_zero_percolationProb_upper_all

-- 8. Strict ordinary-upper subcritical Theorem 1.9.
#check @FK.SourceUniqueness.sourceFKMeasures_singleton_and_freeCoherent_of_lt_criticalProb
#print axioms FK.SourceUniqueness.sourceFKMeasures_singleton_and_freeCoherent_of_lt_criticalProb
