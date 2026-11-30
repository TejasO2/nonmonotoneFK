import FK.PicketFenceSource

/-!
# Detour-free canonical source limits on wide rectangles

The constant-free wide convergence theorem identifies every cofinal canonical
source subsequence whose selected exteriors are detour-free. No condition is
imposed on the omitted exteriors. It follows that a convergent full canonical
source sequence is identified when detour-freeness occurs infinitely often;
with eventual detour-freeness, convergence itself is proved.

The resulting limit class is nonempty by the infinitely-open picket-fence
schedule. In the supercritical high-parameter phase its unique member belongs
to the genuine all-finite-region source-DLR and source-FK families. Membership
is through equality to `highPrimalStageLaw`: a wide edge-box witness is not
claimed to be an induced-vertex-exhaustion `SourceWeakLimits` witness.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology Sym2

namespace FK.PlaneTopology.DetourFreeSourceLimits

open FK.InfiniteVolume FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.SourceDetourBridge
open FK.InfiniteVolume.SourceDetourBridge.Rectangles
open FK.SourceUniqueness FK.SourceRegions
open FK.Finite FK.FinitePlane FK.Configuration
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridRectangleDualLimit
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.WideRectangleDualLimit
open FK.PlaneTopology.PicketFenceSource
open CurvatureVariance.Infra.Percolation

noncomputable section

/-- Every detour-free cofinal canonical source sequence on the actual wide
rectangles converges to the selected high-primal law. The exterior schedule is
completely arbitrary away from the selected stages. -/
theorem tendsto_wide_source_subsequence_of_detourFree {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (η : ∀ k, (wideBox k).Exterior)
    (hη : ∀ m, DetourFree
      (NestedFinDLR.constantBoxData widePrimalSourceData (φ m)) (η (φ m))) :
    Tendsto (fun m => (wideBox (φ m)).conditionalLaw hq hp₁.le
      (widePrimalSourceData.free.partition (φ m)) (η (φ m))) atTop
      (𝓝 (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual)) := by
  have hfree :=
    (tendsto_wide_free_primal_conditionalLaw_of_complement_first_moment
      hq hq1 hp₀ hp₁ hdual η).comp hφ.tendsto_atTop
  apply hfree.congr'
  filter_upwards with m
  exact (wide_conditionalLaw_eq_free_of_detourFree
    (φ m) hq hp₁.le (hη m)).symm

/-- If a full canonical source sequence converges and is detour-free infinitely
often, its limit is the selected high-primal law. No convergence or geometric
condition is asserted at the other stages. -/
theorem eq_highPrimalStageLaw_of_tendsto_of_frequently_detourFree
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    {μ : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (η : ∀ k, (wideBox k).Exterior)
    (hμ : Tendsto (fun k => (wideBox k).conditionalLaw hq hp₁.le
      (widePrimalSourceData.free.partition k) (η k)) atTop (𝓝 μ))
    (hη : ∃ᶠ k in atTop, DetourFree
      (NestedFinDLR.constantBoxData widePrimalSourceData k) (η k)) :
    μ = highPrimalStageLaw hq hq1 hp₀ hp₁ hdual := by
  obtain ⟨φ, hφ, -, hφη⟩ := FK.InfiniteVolume.exists_strictMono_of_frequently hη 0
  exact tendsto_nhds_unique (hμ.comp hφ.tendsto_atTop)
    (tendsto_wide_source_subsequence_of_detourFree
      hq hq1 hp₀ hp₁ hdual φ hφ η hφη)

/-- Eventual detour-freeness identifies the full canonical source sequence and
also proves its convergence, without assuming a limit in advance. -/
theorem tendsto_wide_source_of_eventually_detourFree {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (η : ∀ k, (wideBox k).Exterior)
    (hη : ∀ᶠ k in atTop, DetourFree
      (NestedFinDLR.constantBoxData widePrimalSourceData k) (η k)) :
    Tendsto (fun k => (wideBox k).conditionalLaw hq hp₁.le
      (widePrimalSourceData.free.partition k) (η k)) atTop
      (𝓝 (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual)) := by
  apply (tendsto_wide_free_primal_conditionalLaw_of_complement_first_moment
    hq hq1 hp₀ hp₁ hdual η).congr'
  filter_upwards [hη] with k hk
  exact (wide_conditionalLaw_eq_free_of_detourFree k hq hp₁.le hk).symm

/-- Actual full canonical source limits on the wide rectangles whose exterior
schedule is detour-free infinitely often. This is deliberately a separate
rectangular class, not a redefinition of `SourceWeakLimits`. -/
def WideFrequentDetourFreeLimitMeasures {q p : NNReal}
    (hq : 0 < q) (hp : p ≤ 1) :
    Set (ProbabilityMeasure (Configuration gridGraph.edgeSet)) :=
  {μ | ∃ η : ∀ k, (wideBox k).Exterior,
    (∃ᶠ k in atTop, DetourFree
      (NestedFinDLR.constantBoxData widePrimalSourceData k) (η k)) ∧
    Tendsto (fun k => (wideBox k).conditionalLaw hq hp
      (widePrimalSourceData.free.partition k) (η k)) atTop (𝓝 μ)}

/-- The nonempty class of wide canonical source limits with frequent
 detour-freeness is exactly the selected high-primal singleton. -/
theorem wideFrequentDetourFreeLimitMeasures_eq_singleton {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) :
    WideFrequentDetourFreeLimitMeasures hq hp₁.le =
      {highPrimalStageLaw hq hq1 hp₀ hp₁ hdual} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  constructor
  · refine ⟨picketExterior, ?_, tendsto_picket_source_conditionalLaw
      hq hq1 hp₀ hp₁ hdual⟩
    exact Filter.Frequently.of_forall picketExterior_detourFree
  · intro μ hμ
    obtain ⟨η, hη, hμlim⟩ := hμ
    exact eq_highPrimalStageLaw_of_tendsto_of_frequently_detourFree
      hq hq1 hp₀ hp₁ hdual η hμlim hη

/-- The unique member of the frequent-detour-free wide limit class belongs to
every compatible genuine all-finite-region source-DLR class. -/
theorem wideFrequentDetourFreeLimitMeasures_subset_sourceDLRMeasures
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ) :
    WideFrequentDetourFreeLimitMeasures hq hp₁.le ⊆ SourceDLRMeasures Φ := by
  intro μ hμ
  rw [wideFrequentDetourFreeLimitMeasures_eq_singleton
    hq hq1 hp₀ hp₁ hdual] at hμ
  rw [Set.mem_singleton_iff] at hμ
  subst μ
  exact FK.HighParameterSourceDLR.mem_sourceDLR_highPrimalStageLaw
    hq hq1 hp₀ hp₁ hpc hdual Φ hΦ

/-- Source-FK specialization of the preceding exact identification. -/
theorem wideFrequentDetourFreeLimitMeasures_subset_sourceFKMeasures
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (Φ : SourceConvention gridGraph hq hp₁.le) (hΦ : IsSourceGeometry Φ) :
    WideFrequentDetourFreeLimitMeasures hq hp₁.le ⊆
      SourceFKMeasures (G := gridGraph) hq hp₁.le := by
  intro μ hμ
  exact FK.SourceUniqueness.mem_sourceFKMeasures_of_dlr hq hp₁.le hΦ
    (wideFrequentDetourFreeLimitMeasures_subset_sourceDLRMeasures
      hq hq1 hp₀ hp₁ hpc hdual Φ hΦ hμ)

end
end FK.PlaneTopology.DetourFreeSourceLimits

#check @FK.PlaneTopology.DetourFreeSourceLimits.tendsto_wide_source_subsequence_of_detourFree
#print axioms FK.PlaneTopology.DetourFreeSourceLimits.tendsto_wide_source_subsequence_of_detourFree
#check @FK.PlaneTopology.DetourFreeSourceLimits.eq_highPrimalStageLaw_of_tendsto_of_frequently_detourFree
#print axioms FK.PlaneTopology.DetourFreeSourceLimits.eq_highPrimalStageLaw_of_tendsto_of_frequently_detourFree
#check @FK.PlaneTopology.DetourFreeSourceLimits.tendsto_wide_source_of_eventually_detourFree
#print axioms FK.PlaneTopology.DetourFreeSourceLimits.tendsto_wide_source_of_eventually_detourFree
#check @FK.PlaneTopology.DetourFreeSourceLimits.WideFrequentDetourFreeLimitMeasures
#print axioms FK.PlaneTopology.DetourFreeSourceLimits.WideFrequentDetourFreeLimitMeasures
#check @FK.PlaneTopology.DetourFreeSourceLimits.wideFrequentDetourFreeLimitMeasures_eq_singleton
#print axioms FK.PlaneTopology.DetourFreeSourceLimits.wideFrequentDetourFreeLimitMeasures_eq_singleton
#check @FK.PlaneTopology.DetourFreeSourceLimits.wideFrequentDetourFreeLimitMeasures_subset_sourceDLRMeasures
#print axioms FK.PlaneTopology.DetourFreeSourceLimits.wideFrequentDetourFreeLimitMeasures_subset_sourceDLRMeasures
#check @FK.PlaneTopology.DetourFreeSourceLimits.wideFrequentDetourFreeLimitMeasures_subset_sourceFKMeasures
#print axioms FK.PlaneTopology.DetourFreeSourceLimits.wideFrequentDetourFreeLimitMeasures_subset_sourceFKMeasures
