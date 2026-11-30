import FK.CactusCriticalSourceUniqueness
import FK.ArbitraryFrontierTotal
import FK.ConventionEndpoints

/-!
# Cactus enhanced uniqueness from exact unit stratum totals

The enhanced upper Bernoulli law already dominates the whole cactus source
family and is nonpercolating in a positive-width window. This module adds the
single likelihood identity needed by the arbitrary-frontier uniqueness theorem:
`HasUnitStratumTotals` for that same upper law. No positive-parameter proof of
that identity is asserted here; the zero-rate nonvacuity example is proved
separately at the end.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2 BigOperators

namespace FK.EnhancedUnitTotal

open FK.InfiniteVolume
open FK.SourceRegions
open FK.SourceUniqueness
open FK.ComparableNonpercolating
open FK.ArbitraryFrontierTotal
open FK.RandomClosedBoundary
open CurvatureVariance.Infra.Percolation

noncomputable section

universe u

/-- The stratum-total predicate already used for DLR laws can be packaged
without mentioning DLR in its conclusion. -/
theorem hasUnitStratumTotals_of_canonicalRegionDLR
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (ρ : ProbabilityMeasure (Configuration G.edgeSet))
    (hρ : CanonicalRegionDLR (G := G) hq hp ρ)
    (hρfin : FiniteRegionOnFiniteBases (G := G) ρ) :
    HasUnitStratumTotals (G := G) hq hp ρ := by
  intro T hT
  exact tsum_stratumTerm_eq_one hq hp ρ hρ hρfin hT

/-- **Reusable unit-total singleton mechanism.** A nonpercolating law with
exact unit stratum totals which dominates the source family, together with
membership of the source family in every geometric source-DLR class, gives
strong source uniqueness and every cross-convention singleton. The fixed
`Φ` is used only to compare an arbitrary pair; membership in every other
convention is supplied by `hmem`. -/
theorem sourceFKMeasures_singleton_and_all_dlr_of_unitStratumTotals
    {V : Type u} [Countable V] [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (Φ : SourceConvention G hq hp) (hΦ : IsSourceGeometry Φ)
    (ρ : ProbabilityMeasure (Configuration G.edgeSet))
    (hρnp : ∀ᵐ ω ∂(ρ : Measure (Configuration G.edgeSet)),
      ω ∈ FK.NonPercolating G)
    (hρsum : HasUnitStratumTotals (G := G) hq hp ρ)
    (hdom : ∀ μ : ProbabilityMeasure (Configuration G.edgeSet),
      μ ∈ SourceFKMeasures (G := G) hq hp → FKLimit.StochasticallyDominates ρ μ)
    (hmem : ∀ μ : ProbabilityMeasure (Configuration G.edgeSet),
      μ ∈ SourceFKMeasures (G := G) hq hp →
        ∀ (Ψ : SourceConvention G hq hp), IsSourceGeometry Ψ →
          μ ∈ SourceDLRMeasures Ψ) :
    ∃ μ : ProbabilityMeasure (Configuration G.edgeSet),
      SourceFKMeasures (G := G) hq hp = {μ} ∧
      (∀ᵐ ω ∂(μ : Measure (Configuration G.edgeSet)),
        ω ∈ FK.NonPercolating G) ∧
      ∀ (Ψ : SourceConvention G hq hp), IsSourceGeometry Ψ →
        SourceDLRMeasures Ψ = {μ} := by
  obtain ⟨μ₀, hμ₀W⟩ := sourceWeakLimits_nonempty (G := G) hq hp
  have hμ₀src : μ₀ ∈ SourceFKMeasures (G := G) hq hp :=
    mem_sourceFKMeasures_of_weak hq hp hμ₀W
  have heq : ∀ μ : ProbabilityMeasure (Configuration G.edgeSet),
      μ ∈ SourceFKMeasures (G := G) hq hp →
      ∀ ν : ProbabilityMeasure (Configuration G.edgeSet),
        ν ∈ SourceFKMeasures (G := G) hq hp → μ = ν := by
    intro μ hμ ν hν
    exact eq_of_sourceDLR_of_nonPercolating_unitStratumTotals_dominant
      hq hp Φ hΦ hG μ ν ρ (hmem μ hμ Φ hΦ) (hmem ν hν Φ hΦ)
      hρnp (hdom μ hμ) (hdom ν hν) hρsum
  have hμ₀np : ∀ᵐ ω ∂(μ₀ : Measure (Configuration G.edgeSet)),
      ω ∈ FK.NonPercolating G :=
    FK.ArbitraryFrontierTotal.ae_nonPercolating_of_stochasticallyDominates
      hG (hdom μ₀ hμ₀src) hρnp
  refine ⟨μ₀, Set.eq_singleton_iff_unique_mem.mpr ⟨hμ₀src, ?_⟩, hμ₀np, ?_⟩
  · intro ν hν
    exact heq ν hν μ₀ hμ₀src
  · intro Ψ hΨ
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨hmem μ₀ hμ₀src Ψ hΨ, ?_⟩
    intro ν hν
    have hνsrc : ν ∈ SourceFKMeasures (G := G) hq hp :=
      mem_sourceFKMeasures_of_dlr hq hp hΨ hν
    exact heq ν hνsrc μ₀ hμ₀src

end

end FK.EnhancedUnitTotal

#check @FK.EnhancedUnitTotal.hasUnitStratumTotals_of_canonicalRegionDLR
#print axioms FK.EnhancedUnitTotal.hasUnitStratumTotals_of_canonicalRegionDLR
#check @FK.EnhancedUnitTotal.sourceFKMeasures_singleton_and_all_dlr_of_unitStratumTotals
#print axioms FK.EnhancedUnitTotal.sourceFKMeasures_singleton_and_all_dlr_of_unitStratumTotals

namespace FK.CactusSource

open CurvatureVariance.Infra.Percolation
open Ultra V
open Ultra.TriangleCactus
open FK.SourceWindow FK.AGShift
open FK.SourceUniqueness FK.SourceRegions
open FK.InfiniteVolume
open FK.EnhancedUnitTotal
open FK.ArbitraryFrontierTotal

noncomputable section

/-- **Strict-window cactus singleton theorem modulo exactly one likelihood
identity.** The radius and the nonpercolation of the upper law are proved.
The only additional hypothesis is `HasUnitStratumTotals` for the literal
upper law at the same `(q,p)`. In particular, this is not an unconditional
strict-window singleton assertion. -/
theorem cactus_sourceFKMeasures_singleton_and_all_dlr_of_unitStratumTotals
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1) :
    ∃ δ' : ℝ, 0 < δ' ∧
      (max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) < (pc0 : ℝ) + δ' →
        HasUnitStratumTotals (G := graph) hq hp1.le
          (upperLaw cactusSourceDevices.Sstar cactusSourceDevices.Scycle
            cactusSourceDevices.Delta cactusSourceDevices.L hq hp1.le) →
        ∀ (Φ : SourceConvention graph hq hp1.le) (_hΦ : IsSourceGeometry Φ),
          ∃ μ : ProbabilityMeasure (Configuration graph.edgeSet),
            SourceFKMeasures (G := graph) hq hp1.le = {μ} ∧
            (∀ᵐ ω ∂(μ : Measure (graph.edgeSet → Bool)),
              ω ∈ FK.NonPercolating graph) ∧
            ∀ (Ψ : SourceConvention graph hq hp1.le), IsSourceGeometry Ψ →
              SourceDLRMeasures Ψ = {μ}) := by
  let _ : Nonempty Vertex := ⟨Sum.inl V.root⟩
  obtain ⟨δdom, hδdom, hcommon⟩ :=
    cactus_sourceFKMeasures_common_dominant hq hp0 hp1 hq1
  obtain ⟨δzero, hδzero, hzero⟩ := upperLaw_percolating_eq_zero
    cactusSourceDevices.Sstar cactusSourceDevices.Delta cactusSourceDevices.L
    (Sum.inl V.root) hq hp1 hq1
  rw [← cactusSourceDevices_Scycle] at hzero
  let δ := min δdom δzero
  have hd : δ ≤ δdom := min_le_left _ _
  have hz : δ ≤ δzero := min_le_right _ _
  refine ⟨δ, lt_min hδdom hδzero, fun hpwindow hsum Φ hΦ => ?_⟩
  have hpdom : max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) <
      (pc0 : ℝ) + δdom := hpwindow.trans_le (add_le_add (le_refl _) hd)
  have hpzero : max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) <
      (pc0 : ℝ) + δzero := hpwindow.trans_le (add_le_add (le_refl _) hz)
  let ρ := upperLaw cactusSourceDevices.Sstar cactusSourceDevices.Scycle
    cactusSourceDevices.Delta cactusSourceDevices.L hq hp1.le
  have hρzero : (ρ : Measure (graph.edgeSet → Bool))
      (FK.EssentialWindow.Percolating graph) = 0 := hzero hpzero
  have hρnp : ∀ᵐ ω ∂(ρ : Measure (graph.edgeSet → Bool)),
      ω ∈ FK.NonPercolating graph :=
    (FK.EssentialWindow.ae_nonPercolating_iff_measure_percolating_eq_zero graph
      (ρ : Measure (graph.edgeSet → Bool))).2 hρzero
  change HasUnitStratumTotals (G := graph) hq hp1.le ρ at hsum
  exact sourceFKMeasures_singleton_and_all_dlr_of_unitStratumTotals
    graph_connected hq hp1.le Φ hΦ ρ hρnp hsum
    (fun μ hμ => (hcommon hpdom μ hμ).1)
    (fun μ hμ Ψ hΨ => (hcommon hpdom μ hμ).2.2 Ψ hΨ)

end

end FK.CactusSource

#check @FK.CactusSource.cactus_sourceFKMeasures_singleton_and_all_dlr_of_unitStratumTotals
#print axioms FK.CactusSource.cactus_sourceFKMeasures_singleton_and_all_dlr_of_unitStratumTotals

namespace FK.EnhancedUnitTotal

open FK.InfiniteVolume
open FK.SourceRegions
open FK.ComparableNonpercolating
open FK.ArbitraryFrontierTotal
open FK.RandomClosedBoundary
open FK.RandomRegionKernel

noncomputable section

universe u

/-- The enhanced upper weights all vanish at zero rate. -/
theorem upperLaw_zero
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (Sstar Scycle : Set G.edgeSet) (Delta L : ℕ) {q : NNReal} (hq : 0 < q) :
    FK.SourceWindow.upperLaw Sstar Scycle Delta L hq (p := 0) bot_le =
      FK.MainIntegration.Endpoint.closedLaw G.edgeSet := by
  unfold FK.SourceWindow.upperLaw
  have hw : FK.Phases.upperWeights Sstar Scycle (Delta - 1) (L - 1)
      (show 0 ≤ ((0 : NNReal) : ℝ) by positivity)
      (show ((0 : NNReal) : ℝ) ≤ 1 by norm_num)
      (show 0 < (q : ℝ) by exact_mod_cast hq) = (fun _ => (0 : unitInterval)) := by
    funext e
    apply Subtype.ext
    simp [FK.Phases.upperWeights, FK.Phases.upperWeightsReal,
      FK.Enhancement.fkPrime, FK.Enhancement.pathEnhancement]
  rw [hw]
  exact FK.MainIntegration.Endpoint.bernoulliProduct_zero_eq_closedLaw

/-- Nonvacuity: at zero rate the all-closed law is canonical region-DLR and
has exact unit stratum totals. -/
theorem hasUnitStratumTotals_closedLaw_zero
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {q : NNReal} (hq : 0 < q) :
    HasUnitStratumTotals (G := G) hq (p := 0) bot_le
      (FK.MainIntegration.Endpoint.closedLaw G.edgeSet) := by
  apply hasUnitStratumTotals_of_canonicalRegionDLR
  · intro s
    exact FK.InfiniteVolume.ConventionTransport.isDLR_closedLaw_zero
      (boxOf (G := G) s) hq
      (exteriorPartition (G := G) (s : Set V) s.finite_toSet)
      (measurable_exteriorPartition (G := G) (s : Set V) s.finite_toSet)
  · apply finiteRegionOnFiniteBases_of_ae_nonPercolating
    exact FK.SourceWindow.ae_nonPercolating_closedLaw hG

/-- The unit-total hypothesis applies to the literal upper law at the zero
endpoint. This endpoint is only a nonvacuity check; it is not used by the
positive-parameter cactus theorem above. -/
theorem hasUnitStratumTotals_upperLaw_zero
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (Sstar Scycle : Set G.edgeSet) (Delta L : ℕ)
    {q : NNReal} (hq : 0 < q) :
    HasUnitStratumTotals (G := G) hq (p := 0) bot_le
      (FK.SourceWindow.upperLaw Sstar Scycle Delta L hq bot_le) := by
  rw [upperLaw_zero Sstar Scycle Delta L hq]
  exact hasUnitStratumTotals_closedLaw_zero hG hq

end

end FK.EnhancedUnitTotal

#check @FK.EnhancedUnitTotal.upperLaw_zero
#print axioms FK.EnhancedUnitTotal.upperLaw_zero
#check @FK.EnhancedUnitTotal.hasUnitStratumTotals_closedLaw_zero
#print axioms FK.EnhancedUnitTotal.hasUnitStratumTotals_closedLaw_zero
#check @FK.EnhancedUnitTotal.hasUnitStratumTotals_upperLaw_zero
#print axioms FK.EnhancedUnitTotal.hasUnitStratumTotals_upperLaw_zero


namespace FK.EnhancedUnitTotal

open FK.InfiniteVolume
open FK.SourceRegions
open FK.ComparableNonpercolating
open FK.ArbitraryFrontierTotal
open FK.RandomClosedBoundary
open FK.RandomRegionKernel

local instance sourceBoundaryMeasurableSpace (X : Type*) : MeasurableSpace (Setoid X) := ⊤

local instance sourceFiniteSetoid (X : Type*) [Finite X] : Finite (Setoid X) := by
  classical
  apply Finite.of_injective (fun α : Setoid X => α.r)
  intro α β h
  exact Setoid.eq_iff_rel_eq.mpr h

noncomputable section

universe u

/-- At `q = 1`, the enhanced upper product is the ordinary constant-rate
Bernoulli product, also at positive rate. -/
theorem upperLaw_q_one
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (Sstar Scycle : Set G.edgeSet) (Delta L : ℕ) {p : NNReal} (hp : p ≤ 1) :
    FK.SourceWindow.upperLaw Sstar Scycle Delta L (q := 1) zero_lt_one hp =
      FK.InfiniteVolume.QOne.bernoulliConst p hp := by
  unfold FK.SourceWindow.upperLaw
  congr 1
  funext e
  apply Subtype.ext
  change FK.Phases.upperWeightsReal Sstar Scycle (Delta - 1) (L - 1)
    (p : ℝ) 1 e = (p : ℝ)
  rw [FK.Phases.upperWeightsReal_of_le]
  · simp [FK.Enhancement.pathEnhancement, FK.Enhancement.fkPrime_one]
  · rw [FK.Enhancement.fkPrime_one]

/-- The all-finite-region canonical DLR specification at `q = 1` has the
constant-rate Bernoulli product as a law.  This is the region form of the
standard finite-box product factorization. -/
theorem canonicalRegionDLR_bernoulliConst_q_one
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    {p : NNReal} (hp : p ≤ 1) :
    CanonicalRegionDLR (G := G) (q := 1) zero_lt_one hp
      (FK.InfiniteVolume.QOne.bernoulliConst p hp) := by
  intro s
  set B := boxOf (G := G) s with hB
  let α := exteriorPartition (G := G) (s : Set V) s.finite_toSet
  have hα : Measurable α :=
    measurable_exteriorPartition (G := G) (s : Set V) s.finite_toSet
  have hker : B.fkKernel (q := 1) zero_lt_one hp α hα =
      ProbabilityTheory.Kernel.const B.Exterior
        (Measure.pi (fun _e : B.edges => bernoulliMeasure true false
          (FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN p hp))) := by
    apply ProbabilityTheory.Kernel.ext
    intro η
    rw [FiniteBox.fkKernel_apply]
    rw [FK.Finite.LabelledMultigraph.fkMeasure_q_one B.graph hp (α η)]
    rw [FK.InfiniteVolume.NestedFiniteAssembly.bernoulliProductPMF_toMeasure]
    rfl
  change B.IsDLR (q := 1) zero_lt_one hp α hα
    (FK.InfiniteVolume.QOne.bernoulliConst p hp)
  rw [FiniteBox.IsDLR, hker, Measure.compProd_const,
    B.map_splitEquiv_bernoulliProduct (fun _ : G.edgeSet =>
      FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN p hp),
    FK.InfiniteVolume.QOne.exteriorMeasure_bernoulliConst B hp]

end

end FK.EnhancedUnitTotal

#check @FK.EnhancedUnitTotal.upperLaw_q_one
#print axioms FK.EnhancedUnitTotal.upperLaw_q_one
#check @FK.EnhancedUnitTotal.canonicalRegionDLR_bernoulliConst_q_one
#print axioms FK.EnhancedUnitTotal.canonicalRegionDLR_bernoulliConst_q_one

namespace FK.CactusSource

open CurvatureVariance.Infra.Percolation
open Ultra V
open Ultra.TriangleCactus
open FK.SourceWindow
open FK.SourceUniqueness FK.SourceRegions
open FK.InfiniteVolume
open FK.EnhancedUnitTotal
open FK.ArbitraryFrontierTotal
open FK.ComparableNonpercolating

noncomputable section

/-- Positive-rate nonvacuity: at `q = 1` and the cactus critical parameter,
the literal upper law satisfies the stratum-total identity.  This example is
outside the `q < 1` theorem and is not used to discharge its hypothesis. -/
theorem hasUnitStratumTotals_upperLaw_q_one_pc0 :
    HasUnitStratumTotals (G := graph) (q := 1) zero_lt_one pc0NN_le_one
      (upperLaw cactusSourceDevices.Sstar cactusSourceDevices.Scycle
        cactusSourceDevices.Delta cactusSourceDevices.L zero_lt_one pc0NN_le_one) := by
  let _ : Nonempty Vertex := ⟨Sum.inl V.root⟩
  obtain ⟨μ, hset, hnp, _hDlrs⟩ := sourceFKMeasures_singleton_and_all_dlr_q_one_pc0
  have hsource : μ ∈ SourceFKMeasures (G := graph) (q := 1)
      (p := pc0NN) zero_lt_one pc0NN_le_one := by
    rw [hset]
    exact Set.mem_singleton μ
  have hμ : μ = FK.InfiniteVolume.QOne.bernoulliConst pc0NN pc0NN_le_one := by
    rw [FK.ClassicalSubcritical.sourceFKMeasures_q_one_eq_bernoulliConst] at hsource
    exact Set.mem_singleton_iff.mp hsource
  subst μ
  rw [upperLaw_q_one]
  apply hasUnitStratumTotals_of_canonicalRegionDLR
  · exact canonicalRegionDLR_bernoulliConst_q_one pc0NN_le_one
  · exact finiteRegionOnFiniteBases_of_ae_nonPercolating _ hnp

end

end FK.CactusSource

#check @FK.CactusSource.hasUnitStratumTotals_upperLaw_q_one_pc0
#print axioms FK.CactusSource.hasUnitStratumTotals_upperLaw_q_one_pc0
