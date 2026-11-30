import FK.DeterministicDominator
import FK.SourceTheorem19

/-!
# Uniqueness below a countably carried nonpercolating dominant

The fixed-exhaustion closed-boundary theorem and the Dirac-dominant theorem have
a common countable generalization. If a dominant has a countable carrier, the
adaptive closed-frontier exhaustions attached to its carried configurations
form a countable family. All reverse-martingale good sets for this family can
therefore be intersected before selecting the exhaustion at a coupled point.
No product coupling, random tower identity, tail triviality, or Choquet
argument is needed.

The intermediate conclusion is pairwise uniqueness for the actual geometric
all-region `SourceDLRMeasures` class whenever a common stochastic dominant has
a countable carrier of nonpercolating configurations. The strong wrapper uses
compactness and the public Proposition 1.8(2) to obtain a singleton for the
literal `SourceFKMeasures`, nonpercolation of its member, and singletons for
all geometric source-DLR conventions. An arbitrary (possibly non-atomic)
nonpercolating dominant remains outside the scope of this module.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators

noncomputable section

namespace FK.InfiniteVolume

universe u v

/-- Countably selected closed-boundary exhaustions suffice for the coupled DLR
uniqueness argument. The selection is made pointwise after intersecting the
countably many marginal almost-everywhere convergence statements; it is not a
conditional expectation with respect to a random filtration. -/
theorem eq_of_orderedTriple_exists_frequently_boundaryClosed
    {E : Type u} [Countable E] {ι : Type*} [Countable ι]
    (exh : ι → BoxExhaustion.{u, v} E)
    (Φ : ∀ k, BoundaryAssignment (exh k).box)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (bdry : ∀ _k, ℕ → Set E)
    (hfree : ∀ k, IsFreeAtClosedBoundary (exh k) (Φ k) (bdry k))
    {μ1 μ2 ρ : ProbabilityMeasure (Configuration E)}
    (hμ1 : ∀ k, μ1 ∈ DLRMeasures (exh k) (Φ k) hq hp)
    (hμ2 : ∀ k, μ2 ∈ DLRMeasures (exh k) (Φ k) hq hp)
    (hγ : FKLimit.HasOrderedTriple μ1 μ2 ρ)
    (hρ : ∀ᵐ η ∂(ρ : Measure (Configuration E)),
      ∃ k, FrequentlyBoundaryClosed (bdry k) η) :
    μ1 = μ2 := by
  classical
  obtain ⟨γ, hm1, hm2, hm3, ho1, ho2⟩ := hγ
  refine ProbabilityMeasure.toMeasure_injective ?_
  refine FKModel.measure_ext_of_eq_on_boolCylinders (μ1 : Measure (Configuration E))
    (μ2 : Measure (Configuration E)) ?_
  intro I S
  let A : Set (Configuration E) := cylinder I S
  have hAT : FKLimit.DependsOnCoordinates A I :=
    FK.InfiniteVolume.dependsOnCoordinates_cylinder I S
  have hAmeas : MeasurableSet A := hAT.measurableSet
  let val : ι → ℕ → Configuration E → ℝ := fun k n ω =>
    (((exh k).box n).conditionalLaw hq hp ((Φ k).partition n)
      (FKLimit.exteriorRestriction ((exh k).box n).edges ω) :
      Measure (Configuration E)).real A
  let X : Configuration E → ℝ := fun ω =>
    MeasureTheory.condExp (FKLimit.tailSigma (E := E)) (μ1 : Measure (Configuration E))
      (A.indicator (fun _ => 1)) ω
  let Y : Configuration E → ℝ := fun ω =>
    MeasureTheory.condExp (FKLimit.tailSigma (E := E)) (μ2 : Measure (Configuration E))
      (A.indicator (fun _ => 1)) ω
  have hlim1 : ∀ᵐ ω ∂(μ1 : Measure (Configuration E)), ∀ k,
      Tendsto (fun n => val k n ω) atTop (𝓝 (X ω)) := by
    rw [MeasureTheory.ae_all_iff]
    intro k
    exact tendsto_ae_exteriorConditionalLaw_of_dlr
      (exh k) (Φ k) hq hp μ1 (hμ1 k) hAT
  have hlim2 : ∀ᵐ ω ∂(μ2 : Measure (Configuration E)), ∀ k,
      Tendsto (fun n => val k n ω) atTop (𝓝 (Y ω)) := by
    rw [MeasureTheory.ae_all_iff]
    intro k
    exact tendsto_ae_exteriorConditionalLaw_of_dlr
      (exh k) (Φ k) hq hp μ2 (hμ2 k) hAT
  have hm1' : (γ : Measure (Configuration E × Configuration E × Configuration E)).map
      (fun z => z.1) = (μ1 : Measure (Configuration E)) := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg Subtype.val hm1
  have hm2' : (γ : Measure (Configuration E × Configuration E × Configuration E)).map
      (fun z => z.2.1) = (μ2 : Measure (Configuration E)) := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg Subtype.val hm2
  have hm3' : (γ : Measure (Configuration E × Configuration E × Configuration E)).map
      (fun z => z.2.2) = (ρ : Measure (Configuration E)) := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg Subtype.val hm3
  have hqmp1 : QuasiMeasurePreserving
      (fun z : Configuration E × Configuration E × Configuration E => z.1)
      (γ : Measure (Configuration E × Configuration E × Configuration E))
      (μ1 : Measure (Configuration E)) :=
    ⟨by fun_prop, Measure.absolutelyContinuous_of_le (le_of_eq hm1')⟩
  have hqmp2 : QuasiMeasurePreserving
      (fun z : Configuration E × Configuration E × Configuration E => z.2.1)
      (γ : Measure (Configuration E × Configuration E × Configuration E))
      (μ2 : Measure (Configuration E)) :=
    ⟨by fun_prop, Measure.absolutelyContinuous_of_le (le_of_eq hm2')⟩
  have hqmp3 : QuasiMeasurePreserving
      (fun z : Configuration E × Configuration E × Configuration E => z.2.2)
      (γ : Measure (Configuration E × Configuration E × Configuration E))
      (ρ : Measure (Configuration E)) :=
    ⟨by fun_prop, Measure.absolutelyContinuous_of_le (le_of_eq hm3')⟩
  have hpush1 : ∀ᵐ z ∂(γ : Measure (Configuration E × Configuration E × Configuration E)),
      ∀ k, Tendsto (fun n => val k n z.1) atTop (𝓝 (X z.1)) :=
    hqmp1.tendsto_ae.eventually hlim1
  have hpush2 : ∀ᵐ z ∂(γ : Measure (Configuration E × Configuration E × Configuration E)),
      ∀ k, Tendsto (fun n => val k n z.2.1) atTop (𝓝 (Y z.2.1)) :=
    hqmp2.tendsto_ae.eventually hlim2
  have hpush3 : ∀ᵐ z ∂(γ : Measure (Configuration E × Configuration E × Configuration E)),
      ∃ k, FrequentlyBoundaryClosed (bdry k) z.2.2 :=
    hqmp3.tendsto_ae.eventually hρ
  have hkey : ∀ᵐ z ∂(γ : Measure (Configuration E × Configuration E × Configuration E)),
      X z.1 = Y z.2.1 := by
    filter_upwards [hpush1, hpush2, hpush3, ho1, ho2] with z hz1 hz2 hz3 hord1 hord2
    obtain ⟨k, hk⟩ := hz3
    obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, I ⊆ ((exh k).box n).edges := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((exh k).eventually_subset I)
      exact ⟨N, hN⟩
    obtain ⟨j, hjmono, hjge, hjP⟩ := exists_strictMono_of_frequently hk N
    have hEqAt : ∀ m, val k (j m) z.1 = val k (j m) z.2.1 := by
      intro m
      have hjm : I ⊆ ((exh k).box (j m)).edges := fun e he => hN (j m) (hjge m) he
      have hA'm : FKLimit.DependsOnCoordinates A ((exh k).box (j m)).edges :=
        hAT.mono hjm
      exact (conditionalLaw_real_eq_of_boundaryClosed (exh k) (Φ k) (bdry k)
          hq hp (hfree k) (j m) (BoundaryClosed.mono hord1 (hjP m)) hA'm).trans
        (conditionalLaw_real_eq_of_boundaryClosed (exh k) (Φ k) (bdry k)
          hq hp (hfree k) (j m) (BoundaryClosed.mono hord2 (hjP m)) hA'm).symm
    have hl1 : Tendsto (fun m => val k (j m) z.1) atTop (𝓝 (X z.1)) :=
      (hz1 k).comp hjmono.tendsto_atTop
    have hl2 : Tendsto (fun m => val k (j m) z.2.1) atTop (𝓝 (Y z.2.1)) :=
      (hz2 k).comp hjmono.tendsto_atTop
    have hl2' : Tendsto (fun m => val k (j m) z.1) atTop (𝓝 (Y z.2.1)) :=
      hl2.congr' (Filter.Eventually.of_forall fun m => (hEqAt m).symm)
    exact tendsto_nhds_unique hl1 hl2'
  have hXint : MeasureTheory.Integrable X (μ1 : Measure (Configuration E)) :=
    MeasureTheory.integrable_condExp
  have hYint : MeasureTheory.Integrable Y (μ2 : Measure (Configuration E)) :=
    MeasureTheory.integrable_condExp
  have hIntEq : ∫ z, X z.1 ∂(γ : Measure (Configuration E × Configuration E × Configuration E)) =
      ∫ z, Y z.2.1 ∂(γ : Measure (Configuration E × Configuration E × Configuration E)) :=
    MeasureTheory.integral_congr_ae hkey
  have hXval : ∫ ω, X ω ∂(μ1 : Measure (Configuration E)) =
      (μ1 : Measure (Configuration E)).real A := by
    have h := MeasureTheory.integral_condExp (μ := (μ1 : Measure (Configuration E)))
      (m := FKLimit.tailSigma (E := E))
      (m₀ := (inferInstance : MeasurableSpace (Configuration E)))
      (f := A.indicator (fun _ => (1 : ℝ))) FKLimit.tailSigma_le
    rw [h, MeasureTheory.integral_indicator_const (1 : ℝ) hAmeas]
    simp
  have hYval : ∫ ω, Y ω ∂(μ2 : Measure (Configuration E)) =
      (μ2 : Measure (Configuration E)).real A := by
    have h := MeasureTheory.integral_condExp (μ := (μ2 : Measure (Configuration E)))
      (m := FKLimit.tailSigma (E := E))
      (m₀ := (inferInstance : MeasurableSpace (Configuration E)))
      (f := A.indicator (fun _ => (1 : ℝ))) FKLimit.tailSigma_le
    rw [h, MeasureTheory.integral_indicator_const (1 : ℝ) hAmeas]
    simp
  have hInt1 : ∫ z, X z.1 ∂(γ : Measure (Configuration E × Configuration E × Configuration E)) =
      (μ1 : Measure (Configuration E)).real A := by
    rw [← hXval, ← hm1']
    exact (MeasureTheory.integral_map (μ := (γ : Measure _))
      (φ := fun z : Configuration E × Configuration E × Configuration E => z.1)
      (f := X) (by fun_prop) (by rw [hm1']; exact hXint.aestronglyMeasurable)).symm
  have hInt2 : ∫ z, Y z.2.1 ∂(γ : Measure (Configuration E × Configuration E × Configuration E)) =
      (μ2 : Measure (Configuration E)).real A := by
    rw [← hYval, ← hm2']
    exact (MeasureTheory.integral_map (μ := (γ : Measure _))
      (φ := fun z : Configuration E × Configuration E × Configuration E => z.2.1)
      (f := Y) (by fun_prop) (by rw [hm2']; exact hYint.aestronglyMeasurable)).symm
  have hreal : (μ1 : Measure (Configuration E)).real A =
      (μ2 : Measure (Configuration E)).real A := by
    rw [← hInt1, ← hInt2, hIntEq]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (μ1 : Measure (Configuration E)) A)
    (measure_ne_top (μ2 : Measure (Configuration E)) A)).mp (by
      simpa only [Measure.real_def] using hreal)

end FK.InfiniteVolume

namespace FK.SourceUniqueness.CountableDominator

open FK FK.InfiniteVolume FK.RandomClosedBoundary FK.SourceRegions
open FK.SourceUniqueness.DeterministicDominator

universe w

/-- Every stage of the adaptive exhaustion attached to a configuration has a
closed source boundary in that same configuration. -/
theorem frequentlyBoundaryClosed_adaptive
    {V : Type w} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    {η : G.edgeSet → Bool} (E : ClosedBoundaryExhaustion G (openSubgraph G η)) :
    FrequentlyBoundaryClosed
      (SourceBoundary (adaptiveVertexExhaustion E).box
        (adaptiveVertexExhaustion E).data) η := by
  exact Filter.Frequently.of_forall fun n =>
    boundaryClosed_sourceBoundary_of_closedBoundary (adaptiveVertexExhaustion E) n
      (by simpa only [coe_adaptiveVertexExhaustion_region] using E.closed n)

/-- **Countable-carrier nonpercolating-dominant uniqueness.** Let `C` be a
countable carrier of `ρ`, all of whose configurations are nonpercolating. If
`ρ` stochastically dominates every member of one actual geometric all-region
source convention, that source DLR class is pairwise equal.

Each configuration of `C` supplies its own adaptive closed-frontier exhaustion.
The theorem thus covers non-Dirac countably supported dominants, while making
no assertion about an arbitrary nonpercolating dominant. -/
theorem pairwise_eq_sourceDLR_of_countable_nonPercolating_carrier
    {V : Type w} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    [Nonempty V] (hG : G.Preconnected)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (Φ : SourceConvention G hq hp) (hΦ : IsSourceGeometry Φ)
    (ρ : ProbabilityMeasure (Configuration G.edgeSet))
    (C : Set (Configuration G.edgeSet)) (hCcount : C.Countable)
    (hρC : ∀ᵐ η ∂(ρ : Measure (Configuration G.edgeSet)), η ∈ C)
    (hCnp : ∀ η ∈ C, η ∈ FK.NonPercolating G)
    (hdom : ∀ μ ∈ SourceDLRMeasures Φ, FKLimit.StochasticallyDominates ρ μ) :
    ∀ μ ∈ SourceDLRMeasures Φ, ∀ ν ∈ SourceDLRMeasures Φ, μ = ν := by
  classical
  let _ : Countable C := hCcount.to_subtype
  let closed : ∀ k : C, ClosedBoundaryExhaustion G (openSubgraph G (k : Configuration G.edgeSet)) :=
    fun k => Classical.choice (FK.nonempty_closedBoundaryExhaustion_of_nonPercolating
      G hG (k : Configuration G.edgeSet) (hCnp k k.2))
  let VEx : C → VertexExhaustion V := fun k => adaptiveVertexExhaustion (closed k)
  intro μ hμ ν hν
  apply FK.InfiniteVolume.eq_of_orderedTriple_exists_frequently_boundaryClosed
    (ι := C)
    (exh := fun k => (VEx k).exhaustion)
    (Φ := fun k => assignment (VEx k) Φ)
    (bdry := fun k => SourceBoundary (VEx k).box (VEx k).data)
    (hfree := fun k => isFreeAtClosedBoundary_assignment (VEx k) Φ hΦ)
    (hμ1 := fun k => (mem_sourceDLR_iff_mem_dlr_restrict (VEx k) Φ μ).1 hμ)
    (hμ2 := fun k => (mem_sourceDLR_iff_mem_dlr_restrict (VEx k) Φ ν).1 hν)
    (hγ := FKLimit.hasOrderedTriple_iff.mpr ⟨hdom μ hμ, hdom ν hν⟩)
    (hq := hq) (hp := hp)
  filter_upwards [hρC] with η hη
  let k : C := ⟨η, hη⟩
  refine ⟨k, ?_⟩
  exact frequentlyBoundaryClosed_adaptive (closed k)

/-- Subsingleton form of countable-carrier dominant uniqueness. -/
theorem subsingleton_sourceDLR_of_countable_nonPercolating_carrier
    {V : Type w} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    [Nonempty V] (hG : G.Preconnected)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (Φ : SourceConvention G hq hp) (hΦ : IsSourceGeometry Φ)
    (ρ : ProbabilityMeasure (Configuration G.edgeSet))
    (C : Set (Configuration G.edgeSet)) (hCcount : C.Countable)
    (hρC : ∀ᵐ η ∂(ρ : Measure (Configuration G.edgeSet)), η ∈ C)
    (hCnp : ∀ η ∈ C, η ∈ FK.NonPercolating G)
    (hdom : ∀ μ ∈ SourceDLRMeasures Φ, FKLimit.StochasticallyDominates ρ μ) :
    Subsingleton (SourceDLRMeasures Φ) :=
  ⟨fun μ ν => Subtype.ext
    (pairwise_eq_sourceDLR_of_countable_nonPercolating_carrier hG hq hp Φ hΦ
      ρ C hCcount hρC hCnp hdom μ μ.2 ν ν.2)⟩

/-- Nonempty singleton form. The nonemptiness witness is kept explicit; the
construction does not manufacture a source weak limit or a DLR member. -/
theorem sourceDlr_eq_singleton_of_countable_nonPercolating_carrier
    {V : Type w} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    [Nonempty V] (hG : G.Preconnected)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (Φ : SourceConvention G hq hp) (hΦ : IsSourceGeometry Φ)
    (ρ : ProbabilityMeasure (Configuration G.edgeSet))
    (C : Set (Configuration G.edgeSet)) (hCcount : C.Countable)
    (hρC : ∀ᵐ η ∂(ρ : Measure (Configuration G.edgeSet)), η ∈ C)
    (hCnp : ∀ η ∈ C, η ∈ FK.NonPercolating G)
    (hdom : ∀ μ ∈ SourceDLRMeasures Φ, FKLimit.StochasticallyDominates ρ μ)
    (μ₀ : ProbabilityMeasure (Configuration G.edgeSet))
    (hμ₀ : μ₀ ∈ SourceDLRMeasures Φ) :
    SourceDLRMeasures Φ = {μ₀} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨hμ₀, fun μ hμ => ?_⟩
  exact pairwise_eq_sourceDLR_of_countable_nonPercolating_carrier hG hq hp Φ hΦ
    ρ C hCcount hρC hCnp hdom μ hμ μ₀ hμ₀

/-- **Strong source-family uniqueness from a countable nonpercolating
carrier.** The dominant controls every member of the literal
`SourceFKMeasures` family. Compactness supplies a genuine source weak limit;
domination gives it nonpercolation. The proved Proposition 1.8(2) then puts
all candidates into any chosen geometric all-region source convention, where
`pairwise_eq_sourceDLR_of_countable_nonPercolating_carrier` applies.

The conclusion includes nonpercolation of the unique law and the singleton
statement for every geometric source-DLR convention. The countable-carrier
restriction is explicit and is not shared by the general Theorem 5.1 input. -/
theorem sourceFKMeasures_singleton_of_countable_nonPercolating_carrier
    {V : Type w} [Countable V] [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (Φ : SourceConvention G hq hp) (hΦ : IsSourceGeometry Φ)
    (ρ : ProbabilityMeasure (Configuration G.edgeSet))
    (C : Set (Configuration G.edgeSet)) (hCcount : C.Countable)
    (hρC : ∀ᵐ η ∂(ρ : Measure (Configuration G.edgeSet)), η ∈ C)
    (hCnp : ∀ η ∈ C, η ∈ FK.NonPercolating G)
    (hdom : ∀ μ ∈ SourceFKMeasures (G := G) hq hp,
      FKLimit.StochasticallyDominates ρ μ) :
    ∃ μ₀ : ProbabilityMeasure (Configuration G.edgeSet),
      SourceFKMeasures (G := G) hq hp = {μ₀} ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration G.edgeSet)),
        ω ∈ FK.NonPercolating G) ∧
      ∀ Ψ : SourceConvention G hq hp, IsSourceGeometry Ψ →
        SourceDLRMeasures Ψ = {μ₀} := by
  classical
  let o : V := Classical.choice inferInstance
  have hρnp : ∀ᵐ η ∂(ρ : Measure (Configuration G.edgeSet)),
      η ∈ FK.NonPercolating G := hρC.mono fun η hη => hCnp η hη
  obtain ⟨μ₀, hμ₀weak⟩ := SourceUniqueness.sourceWeakLimits_nonempty (G := G) hq hp
  have hμ₀source : μ₀ ∈ SourceFKMeasures (G := G) hq hp := Or.inr hμ₀weak
  have hμ₀np : ∀ᵐ ω ∂(μ₀ : Measure (Configuration G.edgeSet)),
      ω ∈ FK.NonPercolating G :=
    FKLimit.ae_nonPercolating_of_stochasticallyDominates G
      (hdom μ₀ hμ₀source) hρnp
  have hμ₀dlr : μ₀ ∈ SourceDLRMeasures Φ :=
    SourceUniqueness.mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_nonpercolating
      hG o hq hp Φ hΦ hμ₀source hμ₀np
  have hdomDlr : ∀ ν ∈ SourceDLRMeasures Φ,
      FKLimit.StochasticallyDominates ρ ν := by
    intro ν hν
    exact hdom ν (SourceUniqueness.mem_sourceFKMeasures_of_dlr hq hp hΦ hν)
  have hset : SourceFKMeasures (G := G) hq hp = {μ₀} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨hμ₀source, fun ν hν => ?_⟩
    have hνnp : ∀ᵐ ω ∂(ν : Measure (Configuration G.edgeSet)),
        ω ∈ FK.NonPercolating G :=
      FKLimit.ae_nonPercolating_of_stochasticallyDominates G (hdom ν hν) hρnp
    have hνdlr : ν ∈ SourceDLRMeasures Φ :=
      SourceUniqueness.mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_nonpercolating
        hG o hq hp Φ hΦ hν hνnp
    exact pairwise_eq_sourceDLR_of_countable_nonPercolating_carrier
      hG.preconnected hq hp Φ hΦ ρ C hCcount hρC hCnp hdomDlr
        ν hνdlr μ₀ hμ₀dlr
  refine ⟨μ₀, hset, hμ₀np, fun Ψ hΨ => ?_⟩
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨SourceUniqueness.mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_nonpercolating
    hG o hq hp Ψ hΨ hμ₀source hμ₀np, fun ν hν => ?_⟩
  have hνsource : ν ∈ SourceFKMeasures (G := G) hq hp :=
    SourceUniqueness.mem_sourceFKMeasures_of_dlr hq hp hΨ hν
  rw [hset] at hνsource
  exact Set.mem_singleton_iff.mp hνsource

/-- The public Dirac theorem is the one-point case of the countable-carrier
statement. This corollary is a consistency check on the geometry and carrier
interfaces, not the main deliverable. -/
theorem pairwise_eq_sourceDLR_of_dirac_nonPercolating_carrier
    {V : Type w} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    [Nonempty V] (hG : G.Preconnected)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (Φ : SourceConvention G hq hp) (hΦ : IsSourceGeometry Φ)
    (η : Configuration G.edgeSet) (hη : η ∈ FK.NonPercolating G)
    (hdom : ∀ μ ∈ SourceDLRMeasures Φ,
      FKLimit.StochasticallyDominates (MeasureTheory.diracProba η) μ) :
    ∀ μ ∈ SourceDLRMeasures Φ, ∀ ν ∈ SourceDLRMeasures Φ, μ = ν := by
  apply pairwise_eq_sourceDLR_of_countable_nonPercolating_carrier hG hq hp Φ hΦ
    (MeasureTheory.diracProba η) {η} (Set.countable_singleton η)
    ((MeasureTheory.ae_dirac_iff (measurableSet_singleton η)).2 rfl)
    (by simpa using hη) hdom

end FK.SourceUniqueness.CountableDominator

#print axioms FK.InfiniteVolume.eq_of_orderedTriple_exists_frequently_boundaryClosed
#print axioms FK.SourceUniqueness.CountableDominator.frequentlyBoundaryClosed_adaptive
#print axioms FK.SourceUniqueness.CountableDominator.pairwise_eq_sourceDLR_of_countable_nonPercolating_carrier
#print axioms FK.SourceUniqueness.CountableDominator.subsingleton_sourceDLR_of_countable_nonPercolating_carrier
#print axioms FK.SourceUniqueness.CountableDominator.sourceDlr_eq_singleton_of_countable_nonPercolating_carrier
#print axioms FK.SourceUniqueness.CountableDominator.sourceFKMeasures_singleton_of_countable_nonPercolating_carrier
#print axioms FK.SourceUniqueness.CountableDominator.pairwise_eq_sourceDLR_of_dirac_nonPercolating_carrier
