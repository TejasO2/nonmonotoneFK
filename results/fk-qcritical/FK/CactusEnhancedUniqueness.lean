import FK.CactusSourceWindow
import FK.SourceTheorem19

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2

namespace FK.SourceUniqueness

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.SourceRegions
open CurvatureVariance.Infra.Percolation

noncomputable section

universe u

/-- Domination of source weak limits extends to every geometric source-DLR
law.  Extremal tail fibres are source weak limits; stochastic inequalities on
increasing events then integrate against the actual tail Choquet barycenter. -/
theorem stochasticallyDominates_sourceDLR_of_sourceWeakLimits
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (E : VertexExhaustion V) (Φ : SourceConvention G hq hp)
    (hΦ : IsSourceGeometry Φ) (ρ : ProbabilityMeasure (Configuration G.edgeSet))
    (hdom : ∀ μ : ProbabilityMeasure (Configuration G.edgeSet),
      μ ∈ SourceWeakLimits (G := G) hq hp → FKLimit.StochasticallyDominates ρ μ)
    {ν : ProbabilityMeasure (Configuration G.edgeSet)}
    (hν : ν ∈ SourceDLRMeasures Φ) :
    FKLimit.StochasticallyDominates ρ ν := by
  apply FKLimit.stochasticallyDominates_of_cylinderDominates
  intro A S hAS hA
  have hνr : ν ∈ DLRMeasures (E.exhaustion (G := G)) (assignment E Φ) hq hp :=
    (mem_sourceDLR_iff_mem_dlr_restrict E Φ ν).1 hν
  have hdecomp := dlr_tailChoquet_decomposition
    (E.exhaustion (G := G)) (assignment E Φ) hq hp ν hνr
  have hfibre : ∀ᵐ ω ∂(ν : Measure (Configuration G.edgeSet)),
      (tailConditionalLaw ν ω : Measure (Configuration G.edgeSet)) A ≤
        (ρ : Measure (Configuration G.edgeSet)) A := by
    filter_upwards [ae_mem_dlrMeasures_tailConditionalLaw
      (E.exhaustion (G := G)) (assignment E Φ) hq hp ν hνr,
      ae_isExtremalIn_dlr_tailConditionalLaw
        (E.exhaustion (G := G)) (assignment E Φ) hq hp ν hνr] with ω hω hext
    have hωsource : tailConditionalLaw ν ω ∈ SourceDLRMeasures Φ :=
      (mem_sourceDLR_iff_mem_dlr_restrict E Φ (tailConditionalLaw ν ω)).2 hω
    have hset : DLRMeasures (E.exhaustion (G := G)) (assignment E Φ) hq hp =
        SourceDLRMeasures Φ := by
      ext ξ
      exact (mem_sourceDLR_iff_mem_dlr_restrict E Φ ξ).symm
    have hextsource : FK.IsExtremalIn
        ((fun ξ : ProbabilityMeasure (Configuration G.edgeSet) =>
          (ξ : Measure (Configuration G.edgeSet))) '' SourceDLRMeasures Φ)
        (tailConditionalLaw ν ω : Measure (Configuration G.edgeSet)) := by
      rwa [← hset]
    have hlim : IsSourceFKLimit hq hp E (tailConditionalLaw ν ω) :=
      isSourceFKLimit_of_extremal_dlr hq hp E Φ hΦ
        (tailConditionalLaw ν ω) hωsource hextsource
    have hleNN := hdom (tailConditionalLaw ν ω)
      (mem_sourceWeakLimits hq hp hlim) A hAS.measurableSet hA
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact ENNReal.coe_le_coe.mpr hleNN
  have hmeasLaw : Measurable[FKLimit.tailSigma]
      (fun ω : Configuration G.edgeSet =>
        (tailConditionalLaw ν ω : Measure (Configuration G.edgeSet))) :=
    measurable_subtype_coe.comp (measurable_tailConditionalLaw ν)
  have hmeas : Measurable[FKLimit.tailSigma]
      (fun ω : Configuration G.edgeSet =>
        (tailConditionalLaw ν ω : Measure (Configuration G.edgeSet)) A) :=
    (Measure.measurable_coe hAS.measurableSet).comp hmeasLaw
  have hbad : MeasurableSet[FKLimit.tailSigma]
      {ω : Configuration G.edgeSet | ¬
        (tailConditionalLaw ν ω : Measure (Configuration G.edgeSet)) A ≤
          (ρ : Measure (Configuration G.edgeSet)) A} :=
    (measurableSet_le hmeas measurable_const).compl
  have hfibreTrim : ∀ᵐ ω ∂(tailIndexMeasure ν :
      @Measure (Configuration G.edgeSet) FKLimit.tailSigma),
      (tailConditionalLaw ν ω : Measure (Configuration G.edgeSet)) A ≤
        (ρ : Measure (Configuration G.edgeSet)) A := by
    rw [MeasureTheory.ae_iff] at hfibre ⊢
    change ((ν : Measure (Configuration G.edgeSet)).trim FKLimit.tailSigma_le)
      {ω : Configuration G.edgeSet | ¬
        (tailConditionalLaw ν ω : Measure (Configuration G.edgeSet)) A ≤
          (ρ : Measure (Configuration G.edgeSet)) A} = 0
    rw [trim_measurableSet_eq FKLimit.tailSigma_le hbad]
    exact hfibre
  change ((ν : Measure (Configuration G.edgeSet)) A).toNNReal ≤
    ((ρ : Measure (Configuration G.edgeSet)) A).toNNReal
  apply (ENNReal.toNNReal_le_toNNReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
  rw [← hdecomp.2 A hAS.measurableSet]
  change (∫⁻ ξ, (ξ : Measure (Configuration G.edgeSet)) A
    ∂@Measure.map (Configuration G.edgeSet) (ProbabilityMeasure (Configuration G.edgeSet))
      FKLimit.tailSigma _ (tailConditionalLaw ν) (tailIndexMeasure ν)) ≤ _
  have hEval : Measurable (fun ξ : ProbabilityMeasure (Configuration G.edgeSet) =>
      (ξ : Measure (Configuration G.edgeSet)) A) :=
    (Measure.measurable_coe hAS.measurableSet).comp measurable_subtype_coe
  rw [@lintegral_map (Configuration G.edgeSet) (ProbabilityMeasure (Configuration G.edgeSet))
    FKLimit.tailSigma _ (tailIndexMeasure ν)
    (fun ξ : ProbabilityMeasure (Configuration G.edgeSet) =>
      (ξ : Measure (Configuration G.edgeSet)) A)
    (tailConditionalLaw ν) hEval (measurable_tailConditionalLaw ν)]
  calc
    (∫⁻ ω, (tailConditionalLaw ν ω : Measure (Configuration G.edgeSet)) A
      ∂(tailIndexMeasure ν : @Measure (Configuration G.edgeSet) FKLimit.tailSigma)) ≤
        ∫⁻ _ω, (ρ : Measure (Configuration G.edgeSet)) A
          ∂(tailIndexMeasure ν : @Measure (Configuration G.edgeSet) FKLimit.tailSigma) :=
      lintegral_mono_ae (hfibreTrim.mono fun _ h => h)
    _ = (ρ : Measure (Configuration G.edgeSet)) A := by simp

end

end FK.SourceUniqueness

#check @FK.SourceUniqueness.stochasticallyDominates_sourceDLR_of_sourceWeakLimits
#print axioms FK.SourceUniqueness.stochasticallyDominates_sourceDLR_of_sourceWeakLimits

namespace FK.CactusSource

open CurvatureVariance.Infra.Percolation
open Ultra V
open Ultra.TriangleCactus
open FK.SourceWindow FK.AGShift
open FK.SourceUniqueness FK.SourceRegions
open FK.InfiniteVolume FK.InfiniteVolume.ConventionTransport

noncomputable section

/-- In the proved cactus window, one explicitly constructed nonpercolating
upper product dominates the **whole** source FK family.  Every source FK law
is nonpercolating and belongs to every coherent geometric source-DLR class.
The first assertion extends Proposition 4.2 from weak limits through the tail
Choquet decomposition; the last is the source Proposition 1.8(2) bridge. -/
theorem cactus_sourceFKMeasures_common_dominant
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1) :
    ∃ δ' : ℝ, 0 < δ' ∧
      (max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) < (pc0 : ℝ) + δ' →
        let ρ := upperLaw cactusSourceDevices.Sstar cactusSourceDevices.Scycle
          cactusSourceDevices.Delta cactusSourceDevices.L hq hp1.le
        (∀ μ : ProbabilityMeasure (Configuration graph.edgeSet),
          μ ∈ SourceFKMeasures (G := graph) hq hp1.le →
            FKLimit.StochasticallyDominates ρ μ ∧
            (∀ᵐ ω ∂(μ : Measure (graph.edgeSet → Bool)),
              ω ∈ FK.NonPercolating graph) ∧
            ∀ Φ : SourceConvention graph hq hp1.le, IsSourceGeometry Φ →
              μ ∈ SourceDLRMeasures Φ)) := by
  obtain ⟨δ₀, hδ₀, hzeroρ⟩ := upperLaw_percolating_eq_zero
    cactusSourceDevices.Sstar cactusSourceDevices.Delta cactusSourceDevices.L
    (Sum.inl V.root) hq hp1 hq1
  rw [← cactusSourceDevices_Scycle] at hzeroρ
  obtain ⟨δ₁, hδ₁, hweakzero⟩ :=
    cactus_sourceWeakLimits_global_eq_zero hq hp0 hp1 hq1
  let δ := min δ₀ δ₁
  have hδleft : δ ≤ δ₀ := min_le_left _ _
  have hδright : δ ≤ δ₁ := min_le_right _ _
  refine ⟨δ, lt_min hδ₀ hδ₁, fun hpwindow => ?_⟩
  intro ρ
  have hpwindow₀ : max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) <
      (pc0 : ℝ) + δ₀ := hpwindow.trans_le (add_le_add (le_refl _) hδleft)
  have hpwindow₁ : max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) <
      (pc0 : ℝ) + δ₁ := hpwindow.trans_le (add_le_add (le_refl _) hδright)
  have hρzero : (ρ : Measure (graph.edgeSet → Bool))
      (FK.EssentialWindow.Percolating graph) = 0 := hzeroρ hpwindow₀
  have hρ : ∀ᵐ ω ∂(ρ : Measure (graph.edgeSet → Bool)),
      ω ∈ FK.NonPercolating graph :=
    (FK.EssentialWindow.ae_nonPercolating_iff_measure_percolating_eq_zero graph
      (ρ : Measure (graph.edgeSet → Bool))).2 hρzero
  have hdomW : ∀ μ : ProbabilityMeasure (Configuration graph.edgeSet),
      μ ∈ SourceWeakLimits (G := graph) hq hp1.le →
        FKLimit.StochasticallyDominates ρ μ := by
    intro μ hμ
    exact upperLaw_dominates_q_lt_one hq hp0 hp1 hq1 cactusSourceDevices
      (baseEdge rootTreeEdge) hμ
  intro μ hμ
  have hμ0 := hμ
  have hdom : FKLimit.StochasticallyDominates ρ μ := by
    rcases hμ with hdlr | hweak
    · obtain ⟨Φ, hΦ, hμΦ⟩ := Set.mem_iUnion.mp hdlr
      let E : VertexExhaustion Vertex :=
        Classical.choice (VertexExhaustion.exists_vertexExhaustion (V := Vertex))
      exact stochasticallyDominates_sourceDLR_of_sourceWeakLimits
        hq hp1.le E Φ hΦ ρ hdomW hμΦ
    · exact hdomW μ hweak
  have hnp : ∀ᵐ ω ∂(μ : Measure (graph.edgeSet → Bool)),
      ω ∈ FK.NonPercolating graph :=
    FKLimit.ae_nonPercolating_of_stochasticallyDominates graph hdom hρ
  refine ⟨hdom, hnp, ?_⟩
  intro Φ hΦ
  exact mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_nonpercolating
    graph_connected (Sum.inl V.root) hq hp1.le Φ hΦ hμ0 hnp

end

end FK.CactusSource

#check @FK.CactusSource.cactus_sourceFKMeasures_common_dominant
#print axioms FK.CactusSource.cactus_sourceFKMeasures_common_dominant

namespace FK.SourceUniqueness

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.SourceRegions
open CurvatureVariance.Infra.Percolation

noncomputable section

universe u

/-- Once every source FK law is nonpercolating, singletonness of any one
geometric source-DLR class is exactly the remaining input to strong source
uniqueness.  Weak limits enter that class by Proposition 1.8(2), and all other
conventions are handled by the source Choquet theorem. -/
theorem sourceFKMeasures_eq_singleton_iff_sourceDLRMeasures_eq_singleton
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (o : V) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (Φ : SourceConvention G hq hp) (hΦ : IsSourceGeometry Φ)
    (hnp : ∀ μ : ProbabilityMeasure (Configuration G.edgeSet),
      μ ∈ SourceFKMeasures (G := G) hq hp →
        ∀ᵐ ω ∂(μ : Measure (G.edgeSet → Bool)), ω ∈ FK.NonPercolating G)
    {μ₀ : ProbabilityMeasure (Configuration G.edgeSet)} :
    SourceFKMeasures (G := G) hq hp = {μ₀} ↔ SourceDLRMeasures Φ = {μ₀} := by
  let _ : Nonempty V := ⟨o⟩
  constructor
  · intro hset
    have hμ₀src : μ₀ ∈ SourceFKMeasures (G := G) hq hp := by
      rw [hset]
      exact Set.mem_singleton μ₀
    have hμ₀Φ := mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_nonpercolating
      hG o hq hp Φ hΦ hμ₀src (hnp μ₀ hμ₀src)
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨hμ₀Φ, ?_⟩
    intro ν hν
    have hνsrc : ν ∈ SourceFKMeasures (G := G) hq hp :=
      mem_sourceFKMeasures_of_dlr hq hp hΦ hν
    rw [hset] at hνsrc
    exact Set.mem_singleton_iff.mp hνsrc
  · intro hset
    have hμ₀Φ : μ₀ ∈ SourceDLRMeasures Φ := by
      rw [hset]
      exact Set.mem_singleton μ₀
    have hμ₀src : μ₀ ∈ SourceFKMeasures (G := G) hq hp :=
      mem_sourceFKMeasures_of_dlr hq hp hΦ hμ₀Φ
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨hμ₀src, ?_⟩
    have hW : ∀ μ : ProbabilityMeasure (Configuration G.edgeSet),
        μ ∈ SourceWeakLimits (G := G) hq hp → μ = μ₀ := by
      intro μ hμ
      have hμsrc := mem_sourceFKMeasures_of_weak hq hp hμ
      have hμΦ := mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_nonpercolating
        hG o hq hp Φ hΦ hμsrc (hnp μ hμsrc)
      rw [hset] at hμΦ
      exact Set.mem_singleton_iff.mp hμΦ
    intro ν hν
    rcases hν with hdlr | hweak
    · obtain ⟨Ψ, hΨ, hνΨ⟩ := Set.mem_iUnion.mp hdlr
      let E : VertexExhaustion V :=
        Classical.choice (VertexExhaustion.exists_vertexExhaustion (V := V))
      exact eq_sourceDLR_of_unique_sourceWeakLimits hq hp E Ψ hΨ μ₀ hW ν hνΨ
    · exact hW ν hweak

end

end FK.SourceUniqueness

namespace FK.CactusSource

open CurvatureVariance.Infra.Percolation
open Ultra V
open Ultra.TriangleCactus
open FK.SourceWindow FK.AGShift
open FK.SourceUniqueness FK.SourceRegions
open FK.InfiniteVolume FK.InfiniteVolume.ConventionTransport

noncomputable section

/-- Cactus-window reduction of full strong source uniqueness to any chosen
coherent source-DLR class.  This is an equivalence, not a conditional claim
that the remaining singleton class has already been constructed. -/
theorem cactus_sourceFKMeasures_singleton_iff_dlr_singleton
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1) :
    ∃ δ' : ℝ, 0 < δ' ∧
      (max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) < (pc0 : ℝ) + δ' →
        ∀ (Φ : SourceConvention graph hq hp1.le) (_hΦ : IsSourceGeometry Φ)
          (μ₀ : ProbabilityMeasure (Configuration graph.edgeSet)),
          SourceFKMeasures (G := graph) hq hp1.le = {μ₀} ↔
            SourceDLRMeasures Φ = {μ₀}) := by
  obtain ⟨δ', hδ', hcommon⟩ := cactus_sourceFKMeasures_common_dominant hq hp0 hp1 hq1
  refine ⟨δ', hδ', fun hpwindow Φ _hΦ μ₀ => ?_⟩
  have hnp : ∀ μ : ProbabilityMeasure (Configuration graph.edgeSet),
      μ ∈ SourceFKMeasures (G := graph) hq hp1.le →
        ∀ᵐ ω ∂(μ : Measure (graph.edgeSet → Bool)),
          ω ∈ FK.NonPercolating graph := by
    intro μ hμ
    exact (hcommon hpwindow μ hμ).2.1
  exact sourceFKMeasures_eq_singleton_iff_sourceDLRMeasures_eq_singleton
    graph_connected (Sum.inl V.root) hq hp1.le Φ _hΦ hnp

end

end FK.CactusSource

#check @FK.SourceUniqueness.sourceFKMeasures_eq_singleton_iff_sourceDLRMeasures_eq_singleton
#print axioms FK.SourceUniqueness.sourceFKMeasures_eq_singleton_iff_sourceDLRMeasures_eq_singleton
#check @FK.CactusSource.cactus_sourceFKMeasures_singleton_iff_dlr_singleton
#print axioms FK.CactusSource.cactus_sourceFKMeasures_singleton_iff_dlr_singleton
