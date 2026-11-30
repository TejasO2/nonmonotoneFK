import FK.ArbitraryGridTranslation
import FK.TranslatedHighParameter
import FK.InfiniteClusterErgodicity
import FK.ExtremalTail
import FK.TailSigmaBridge

/-!
# Ergodicity from tail triviality and a wandering coordinate shift

For Boolean coordinate configurations, a measure-preserving wandering shift is
ergodic whenever the law is trivial on the finite-modification tail.  The
argument does not use independence.  Better and better finite-cylinder
approximants of an invariant event are translated so that their supports leave
every finite coordinate set.  Their limsup is tail-measurable, and summability
of the approximation errors identifies it almost everywhere with the original
invariant event.
-/

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal unitInterval Classical Topology symmDiff

namespace FK.TailShift

open FK.InfiniteVolume
open FK.InfiniteVolume.EdgeRelabel

universe u v

/-- Cylinder approximation for an arbitrary probability law on a coordinate
product.  This is the measure-theoretic part of the usual product-shift proof,
with the product measure replaced by an arbitrary one. -/
lemma exists_measurableCylinder_symmDiff_lt
    {ι : Type u} {X : Type v} [MeasurableSpace X]
    (μ : Measure (ι → X)) [IsProbabilityMeasure μ]
    {A : Set (ι → X)} (hA : MeasurableSet A)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B ∈ measurableCylinders (fun _ : ι => X), μ (B ∆ A) < ε := by
  apply exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders _ generateFrom_measurableCylinders.symm hA hε
  refine ⟨{Set.univ}, Set.countable_singleton _, ?_, ?_⟩
  · exact Set.singleton_subset_iff.mpr (univ_mem_measurableCylinders _)
  · simp

/-- A finite-coordinate cylinder supported off `T` is measurable for the exact
exterior sigma-algebra of `T`. -/
lemma measurableSet_outsideSigma_cylinder_of_disjoint
    {E : Type u} (T s : Finset E) (S : Set (s → Bool))
    (hS : MeasurableSet S) (hTs : Disjoint T s) :
    MeasurableSet[FKLimit.outsideSigma T] (cylinder s S) := by
  apply FK.ClusterTail.measurableSet_outsideSigma_of_dependsOn T hS.cylinder
  intro ω η hωη
  change (s.restrict ω ∈ S) = (s.restrict η ∈ S)
  have hr : s.restrict ω = s.restrict η := by
    funext e
    apply hωη
    exact fun heT => (Finset.disjoint_left.mp hTs heT) e.2
  rw [hr]

/-- Pointwise formula for the project's global configuration relabelling. -/
lemma config_apply {E : Type u} {F : Type v} (e : E ≃ F)
    (ω : Configuration E) (f : F) : config e ω f = ω (e.symm f) := by
  have h := Equiv.piCongrLeft_apply_apply (fun _ : F => Bool) e ω (e.symm f)
  rw [e.apply_symm_apply] at h
  exact h

/-- Tail measurability is preserved by pullback along a global coordinate
relabelling. -/
lemma measurableSet_tailSigma_preimage_config
    {E : Type u} {F : Type v} (e : E ≃ F)
    {A : Set (Configuration F)} (hA : MeasurableSet[FKLimit.tailSigma] A) :
    MeasurableSet[FKLimit.tailSigma] (config e ⁻¹' A) := by
  apply FK.ClusterTail.measurableSet_tailSigma_of_dependsOn
    ((config e).measurable (FKLimit.tailSigma_le A hA))
  intro S
  have hdep := FK.ClusterTail.dependsOn_of_measurableSet_outsideSigma
    (FKLimit.tailSigma_le_outsideSigma (S.map e.toEmbedding) A hA)
  intro ω η hωη
  apply hdep
  intro f hf
  rw [config_apply, config_apply]
  apply hωη
  intro heS
  apply hf
  exact Finset.mem_map.mpr ⟨e.symm f, heS, e.apply_symm_apply f⟩

/-- Tail triviality pushes forward through a global coordinate relabelling. -/
lemma zeroOneOn_tailSigma_map_config
    {E : Type u} {F : Type v} (e : E ≃ F)
    (μ : Measure (Configuration E))
    (hμ : FK.ZeroOneOn FKLimit.tailSigma μ) :
    FK.ZeroOneOn FKLimit.tailSigma (Measure.map (config e) μ) := by
  intro A hA
  rw [Measure.map_apply (config e).measurable (FKLimit.tailSigma_le A hA)]
  exact hμ _ (measurableSet_tailSigma_preimage_config e hA)

/-- Tail measurability is preserved by pullback along pointwise Boolean
complementation. -/
lemma measurableSet_tailSigma_preimage_cfgDual
    {E : Type u} {A : Set (Configuration E)}
    (hA : MeasurableSet[FKLimit.tailSigma] A) :
    MeasurableSet[FKLimit.tailSigma] (cfgDual E ⁻¹' A) := by
  apply FK.ClusterTail.measurableSet_tailSigma_of_dependsOn
    ((cfgDual E).measurable (FKLimit.tailSigma_le A hA))
  intro S
  have hdep := FK.ClusterTail.dependsOn_of_measurableSet_outsideSigma
    (FKLimit.tailSigma_le_outsideSigma S A hA)
  intro ω η hωη
  apply hdep
  intro e he
  rw [cfgDual_apply, cfgDual_apply]
  exact congrArg Bool.not (hωη e he)

/-- Tail triviality pushes forward through pointwise Boolean complementation. -/
lemma zeroOneOn_tailSigma_map_cfgDual
    {E : Type u} (μ : Measure (Configuration E))
    (hμ : FK.ZeroOneOn FKLimit.tailSigma μ) :
    FK.ZeroOneOn FKLimit.tailSigma (Measure.map (cfgDual E) μ) := by
  intro A hA
  rw [Measure.map_apply (cfgDual E).measurable (FKLimit.tailSigma_le A hA)]
  exact hμ _ (measurableSet_tailSigma_preimage_cfgDual hA)

/-- A singleton DLR class has trivial finite-modification tail.  Extremality
is proved from singleton membership, not assumed for a larger source class. -/
theorem zeroOneOn_tailSigma_of_dlr_eq_singleton
    {E : Type u} (exh : BoxExhaustion.{u, v} E)
    (Φ : BoundaryAssignment exh.box) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ : ProbabilityMeasure (Configuration E))
    (hclass : DLRMeasures exh Φ hq hp = {μ}) :
    FK.ZeroOneOn FKLimit.tailSigma (μ : Measure (Configuration E)) := by
  have hmem : μ ∈ DLRMeasures exh Φ hq hp := by
    rw [hclass]
    exact Set.mem_singleton μ
  apply zeroOneOn_tailSigma_of_extremal_dlr exh Φ hq hp μ hmem
  constructor
  · exact ⟨μ, hmem, rfl⟩
  · rintro ξ ⟨ξ', hξ', rfl⟩ ρ hρ c d hc hd hsum hdecomp
    rw [hclass] at hξ'
    have heq : ξ' = μ := Set.mem_singleton_iff.mp hξ'
    exact congrArg
      (fun κ : ProbabilityMeasure (Configuration E) => (κ : Measure (Configuration E))) heq

/-- A probability-measure invariance identity packages as a measure-preserving
coordinate shift. -/
lemma measurePreserving_coordShift_of_map_eq
    {E : Type u} (e : E ≃ E) (μ : ProbabilityMeasure (Configuration E))
    (hmap : ProbabilityMeasure.map μ (config e) = μ) :
    MeasurePreserving (FK.BernoulliShift.coordShift (X := Bool) e)
      (μ : Measure (Configuration E)) (μ : Measure (Configuration E)) := by
  refine ⟨FK.BernoulliShift.measurable_coordShift e, ?_⟩
  have hmap' := congrArg
    (fun ν : ProbabilityMeasure (Configuration E) => (ν : Measure (Configuration E))) hmap
  have hfun : (config e : Configuration E → Configuration E) =
      FK.BernoulliShift.coordShift e := by
    funext ω f
    exact config_apply e ω f
  rw [← hfun]
  simpa only [ProbabilityMeasure.toMeasure_map] using hmap'

/-- **Tail-trivial wandering shifts are ergodic on invariant events.**
No product independence is assumed. -/
theorem measure_eq_zero_or_one_of_invariant_of_zeroOneOn_tail
    {E : Type u} (exh : BoxExhaustion.{u, v} E)
    (μ : Measure (Configuration E)) [IsProbabilityMeasure μ]
    (e : Equiv.Perm E)
    (hmp : MeasurePreserving (FK.BernoulliShift.coordShift (X := Bool) e) μ μ)
    (hwander : ∀ s : Finset E,
      ∃ n : ℕ, Disjoint s (s.image (e.symm ^ n)))
    (htail : FK.ZeroOneOn FKLimit.tailSigma μ)
    {A : Set (Configuration E)} (hA : MeasurableSet A)
    (hinv : FK.BernoulliShift.coordShift (X := Bool) e ⁻¹' A = A) :
    μ A = 0 ∨ μ A = 1 := by
  let T : Configuration E → Configuration E := FK.BernoulliShift.coordShift e
  let δ : ℕ → ℝ≥0∞ := fun k => (2⁻¹ : ℝ≥0∞) ^ k
  have hδ (k : ℕ) : 0 < δ k := by
    dsimp [δ]
    exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) k
  have hex (k : ℕ) : ∃ B ∈ measurableCylinders (fun _ : E => Bool),
      μ (B ∆ A) < δ k :=
    exists_measurableCylinder_symmDiff_lt μ hA (hδ k)
  choose B hBc hBerr using hex
  have hrepr (k : ℕ) := (mem_measurableCylinders (B k)).mp (hBc k)
  choose s S hS hBs using hrepr
  have hremote (k : ℕ) : ∃ n : ℕ,
      Disjoint (exh.box k).edges ((s k).image (e.symm ^ n)) := by
    obtain ⟨n, hn⟩ := hwander (s k ∪ (exh.box k).edges)
    refine ⟨n, ?_⟩
    rw [Finset.disjoint_left]
    intro x hxT hxim
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxim
    exact (Finset.disjoint_left.mp hn) (Finset.mem_union_right _ hxT)
      (Finset.mem_image.mpr ⟨y, Finset.mem_union_left _ hy, hyx⟩)
  choose n hn using hremote
  let C : ℕ → Set (Configuration E) := fun k =>
    T^[n k] ⁻¹' cylinder (s k) (S k)
  have hCrepr (k : ℕ) : C k =
      cylinder ((s k).image (e.symm ^ (n k)))
        (FK.BernoulliShift.reindexBase (e.symm ^ (n k)) (s k) (S k)) := by
    exact FK.BernoulliShift.preimage_cylinder_coordShift_iterate e (n k) (s k) (S k)
  have hCmeas (k : ℕ) : MeasurableSet (C k) := by
    rw [hCrepr]
    exact (FK.BernoulliShift.measurableSet_reindexBase _ _ (hS k)).cylinder
  have hCerr (k : ℕ) : μ (C k ∆ A) < δ k := by
    have hAn : T^[n k] ⁻¹' A = A := Function.IsFixedPt.preimage_iterate hinv (n k)
    have hTn : MeasurePreserving (T^[n k]) μ μ := hmp.iterate (n k)
    have hdiff : C k ∆ A = T^[n k] ⁻¹' (cylinder (s k) (S k) ∆ A) := by
      rw [preimage_symmDiff]
      change C k ∆ A = C k ∆ (T^[n k] ⁻¹' A)
      rw [hAn]
    calc
      μ (C k ∆ A) = μ (T^[n k] ⁻¹' (cylinder (s k) (S k) ∆ A)) :=
        congrArg μ hdiff
      _ = μ (cylinder (s k) (S k) ∆ A) :=
        hTn.measure_preimage ((hS k).cylinder.nullMeasurableSet.symmDiff hA.nullMeasurableSet)
      _ = μ (B k ∆ A) := by rw [hBs k]
      _ < δ k := hBerr k
  have hsum : (∑' k, μ (C k ∆ A)) ≠ ∞ := by
    have hle : (∑' k, μ (C k ∆ A)) ≤ ∑' k, δ k :=
      ENNReal.tsum_le_tsum fun k => (hCerr k).le
    have hδsum : (∑' k, δ k) ≠ ∞ := by
      dsimp [δ]
      rw [ENNReal.tsum_geometric_two]
      exact ENNReal.ofNat_ne_top
    exact ne_top_of_le_ne_top hδsum hle
  let Cinf : Set (Configuration E) := limsup C atTop
  have hCinfTail : MeasurableSet[FKLimit.tailSigma] Cinf := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro F
    let _ : MeasurableSpace (Configuration E) := FKLimit.outsideSigma F
    obtain ⟨N, hN⟩ := (exh.eventually_subset F).exists
    dsimp [Cinf]
    rw [← limsup_nat_add C N]
    apply MeasurableSet.measurableSet_limsup
    intro k
    rw [hCrepr]
    apply measurableSet_outsideSigma_cylinder_of_disjoint
      F _ _ (FK.BernoulliShift.measurableSet_reindexBase _ _ (hS (k + N)))
    have hFN : F ⊆ (exh.box (k + N)).edges :=
      hN.trans (exh.monotone (Nat.le_add_left N k))
    exact (hn (k + N)).mono_left hFN
  have hCinfA : Cinf =ᵐ[μ] A := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    have hev : ∀ᶠ k in atTop, (ω ∈ C k ↔ ω ∈ A) := by
      filter_upwards [hω] with k hk
      by_cases hCk : ω ∈ C k <;> by_cases hAk : ω ∈ A <;>
        simp_all [Set.mem_symmDiff]
    constructor
    · intro hlim
      by_contra hnotA
      have hnotC : ∀ᶠ k in atTop, ω ∉ C k := hev.mono fun _ hk => mt hk.mp hnotA
      obtain ⟨k, hkC, hknot⟩ := ((mem_limsup_iff_frequently_mem.mp hlim).and_eventually
        hnotC).exists
      exact hknot hkC
    · intro hωA
      apply mem_limsup_iff_frequently_mem.mpr
      exact (hev.mono fun _ hk => hk.mpr hωA).frequently
  rcases htail Cinf hCinfTail with hzero | hone
  · left
    rw [← measure_congr hCinfA]
    exact hzero
  · right
    rw [← measure_congr hCinfA]
    exact hone

/-- The bundled ergodicity statement for a tail-trivial wandering shift. -/
theorem ergodic_coordShift_of_zeroOneOn_tail
    {E : Type u} (exh : BoxExhaustion.{u, v} E)
    (μ : Measure (Configuration E)) [IsProbabilityMeasure μ]
    (e : Equiv.Perm E)
    (hmp : MeasurePreserving (FK.BernoulliShift.coordShift (X := Bool) e) μ μ)
    (hwander : ∀ s : Finset E,
      ∃ n : ℕ, Disjoint s (s.image (e.symm ^ n)))
    (htail : FK.ZeroOneOn FKLimit.tailSigma μ) :
    Ergodic (FK.BernoulliShift.coordShift (X := Bool) e) μ := by
  apply Ergodic.of_preimage_eq hmp
  intro A hA hinv
  rw [eventuallyEmptyOrUniv_iff']
  rcases measure_eq_zero_or_one_of_invariant_of_zeroOneOn_tail
    exh μ e hmp hwander htail hA hinv with hzero | hone
  · left
    exact ae_eq_empty.mpr hzero
  · right
    have hc : μ Aᶜ = 0 := (prob_compl_eq_zero_iff hA).mpr hone
    exact ae_eq_univ.mpr hc

end FK.TailShift

#check @FK.TailShift.exists_measurableCylinder_symmDiff_lt
#print axioms FK.TailShift.exists_measurableCylinder_symmDiff_lt
#check @FK.TailShift.measurableSet_outsideSigma_cylinder_of_disjoint
#print axioms FK.TailShift.measurableSet_outsideSigma_cylinder_of_disjoint
#check @FK.TailShift.config_apply
#print axioms FK.TailShift.config_apply
#check @FK.TailShift.measurableSet_tailSigma_preimage_config
#print axioms FK.TailShift.measurableSet_tailSigma_preimage_config
#check @FK.TailShift.zeroOneOn_tailSigma_map_config
#print axioms FK.TailShift.zeroOneOn_tailSigma_map_config
#check @FK.TailShift.measurableSet_tailSigma_preimage_cfgDual
#print axioms FK.TailShift.measurableSet_tailSigma_preimage_cfgDual
#check @FK.TailShift.zeroOneOn_tailSigma_map_cfgDual
#print axioms FK.TailShift.zeroOneOn_tailSigma_map_cfgDual
#check @FK.TailShift.zeroOneOn_tailSigma_of_dlr_eq_singleton
#print axioms FK.TailShift.zeroOneOn_tailSigma_of_dlr_eq_singleton
#check @FK.TailShift.measurePreserving_coordShift_of_map_eq
#print axioms FK.TailShift.measurePreserving_coordShift_of_map_eq
#check @FK.TailShift.measure_eq_zero_or_one_of_invariant_of_zeroOneOn_tail
#print axioms FK.TailShift.measure_eq_zero_or_one_of_invariant_of_zeroOneOn_tail
#check @FK.TailShift.ergodic_coordShift_of_zeroOneOn_tail
#print axioms FK.TailShift.ergodic_coordShift_of_zeroOneOn_tail

namespace FK.PlaneTopology.HighParameterErgodicity

open FK.InfiniteVolume FK.InfiniteVolume.EdgeRelabel
open FK.FinitePlane
open FK.PlaneTopology.GridFrontier FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleDualLimit
open FK.PlaneTopology.HighParameterTranslation
open FK.BernoulliShift.SquareGrid
open CurvatureVariance.Infra.Percolation

/-- The unique crossed free-DLR law has trivial finite-modification tail. -/
theorem zeroOneOn_tailSigma_stageDualCrossLaw
    {q r : NNReal} (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hs : ∀ x : GridV,
      ((NestedFinDLR.primeUnitInterval hq hr₁ : unitInterval) : ℝ) <
        criticalProb gridDual x) :
    FK.ZeroOneOn FKLimit.tailSigma
      (stageDualCrossLaw hq hq1 hr₀ hr₁ hs : Measure (Configuration gridDual.edgeSet)) := by
  exact FK.TailShift.zeroOneOn_tailSigma_of_dlr_eq_singleton
    stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le
    (stageDualCrossLaw hq hq1 hr₀ hr₁ hs)
    (stageDualCrossLaw_spec hq hq1 hr₀ hr₁ hs)

/-- Tail triviality of the selected high-primal law, transported from its
unique crossed dual through relabelling and complementation. -/
theorem zeroOneOn_tailSigma_highPrimalStageLaw
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) :
    FK.ZeroOneOn FKLimit.tailSigma
      (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
        Measure (Configuration gridGraph.edgeSet)) := by
  let hs : ∀ x : GridV,
      ((NestedFinDLR.primeUnitInterval hq
        (dualParameter_lt_one hq hp₀ hp₁.le) : unitInterval) : ℝ) <
        criticalProb gridDual x := fun x =>
    lt_criticalProb_of_first_moment (by
      rw [coe_primeUnitInterval_dualParameter hq hp₀ hp₁]
      exact hdual) x
  let νd := stageDualCrossLaw hq hq1 (dualParameter_pos hq hp₀ hp₁)
    (dualParameter_lt_one hq hp₀ hp₁.le) hs
  have hd : FK.ZeroOneOn FKLimit.tailSigma (νd : Measure (Configuration gridDual.edgeSet)) :=
    zeroOneOn_tailSigma_stageDualCrossLaw hq hq1 (dualParameter_pos hq hp₀ hp₁)
      (dualParameter_lt_one hq hp₀ hp₁.le) hs
  have hc := FK.TailShift.zeroOneOn_tailSigma_map_config (gridCrossEquiv.symm)
    (νd : Measure (Configuration gridDual.edgeSet)) hd
  have hp := FK.TailShift.zeroOneOn_tailSigma_map_cfgDual
    (Measure.map (config gridCrossEquiv.symm) (νd : Measure (Configuration gridDual.edgeSet))) hc
  unfold highPrimalStageLaw
  rw [FK.PlaneTopology.TranslationDuality.config_symm_eq]
  simpa only [ProbabilityMeasure.toMeasure_map] using hp

/-- The selected high-primal law is measure preserving for every lattice
translation, packaged at the underlying measure. -/
theorem measurePreserving_highPrimalStageLaw_translation
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) (a : GridV) :
    MeasurePreserving (FK.BernoulliShift.coordShift (X := Bool) (edgeTranslation a))
      (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
        Measure (Configuration gridGraph.edgeSet))
      (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
        Measure (Configuration gridGraph.edgeSet)) := by
  exact FK.TailShift.measurePreserving_coordShift_of_map_eq (edgeTranslation a)
    (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual)
    (map_highPrimalStageLaw_translation hq hq1 hp₀ hp₁ hdual a)

/-- **Every nonzero square-lattice translation is ergodic for the selected
high-primal FK law.**  This uses its extremal crossed-dual tail, not merely
translation invariance and not a product-independence assumption. -/
theorem ergodic_highPrimalStageLaw_translation
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) {a : GridV} (ha : a ≠ 0) :
    Ergodic (FK.BurtonKeane.Automorphism.permConfig (gridTranslationIso a))
      (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
        Measure (Configuration gridGraph.edgeSet)) := by
  rw [← coordShift_edgeTranslation_eq_permConfig]
  apply FK.TailShift.ergodic_coordShift_of_zeroOneOn_tail stageExhaustion
    (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual : Measure (Configuration gridGraph.edgeSet))
    (edgeTranslation a)
    (measurePreserving_highPrimalStageLaw_translation hq hq1 hp₀ hp₁ hdual a)
  · intro s
    obtain ⟨n, hn⟩ := wandering_edgeTranslation_of_ne_zero ha s
    exact ⟨n, by simpa only [Finset.disjoint_left, Finset.mem_image] using hn⟩
  · exact zeroOneOn_tailSigma_highPrimalStageLaw hq hq1 hp₀ hp₁ hdual

/-- Zero-one law for every event strictly invariant under a prescribed nonzero
lattice translation of the selected high-primal law. -/
theorem measure_eq_zero_or_one_highPrimalStageLaw_of_translationInvariant
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) {a : GridV} (ha : a ≠ 0)
    (A : Set (gridGraph.edgeSet → Bool)) (hA : MeasurableSet A)
    (hinv : FK.BurtonKeane.Automorphism.permConfig (gridTranslationIso a) ⁻¹' A = A) :
    (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual : Measure (Configuration gridGraph.edgeSet)) A = 0 ∨
      (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual : Measure (Configuration gridGraph.edgeSet)) A = 1 := by
  apply (ergodic_highPrimalStageLaw_translation hq hq1 hp₀ hp₁ hdual
    ha).toPreErgodic.prob_eq_zero_or_one hA.nullMeasurableSet
  exact Eq.eventuallyEq hinv

/-- Ergodicity makes the full finite-or-infinite open-cluster count almost
surely constant.  Unlike the existing count-one theorem, this statement does
not add a primal-supercriticality premise and therefore does not identify the
constant. -/
theorem ae_infiniteClusterCount_const_highPrimalStageLaw
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) {a : GridV} (ha : a ≠ 0) :
    ∃ κ : ℕ∞, ∀ᵐ ω ∂(highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
      Measure (Configuration gridGraph.edgeSet)),
      FK.InfiniteClusterErgodicity.infiniteClusterCount gridGraph ω = κ := by
  exact FK.InfiniteClusterErgodicity.ae_infiniteClusterCount_const_of_ergodic
    gridGraph (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
      Measure (Configuration gridGraph.edgeSet)) (gridTranslationIso a)
    (ergodic_highPrimalStageLaw_translation hq hq1 hp₀ hp₁ hdual ha)

end FK.PlaneTopology.HighParameterErgodicity

#check @FK.PlaneTopology.HighParameterErgodicity.zeroOneOn_tailSigma_stageDualCrossLaw
#print axioms FK.PlaneTopology.HighParameterErgodicity.zeroOneOn_tailSigma_stageDualCrossLaw
#check @FK.PlaneTopology.HighParameterErgodicity.zeroOneOn_tailSigma_highPrimalStageLaw
#print axioms FK.PlaneTopology.HighParameterErgodicity.zeroOneOn_tailSigma_highPrimalStageLaw
#check @FK.PlaneTopology.HighParameterErgodicity.measurePreserving_highPrimalStageLaw_translation
#print axioms FK.PlaneTopology.HighParameterErgodicity.measurePreserving_highPrimalStageLaw_translation
#check @FK.PlaneTopology.HighParameterErgodicity.ergodic_highPrimalStageLaw_translation
#print axioms FK.PlaneTopology.HighParameterErgodicity.ergodic_highPrimalStageLaw_translation
#check @FK.PlaneTopology.HighParameterErgodicity.measure_eq_zero_or_one_highPrimalStageLaw_of_translationInvariant
#print axioms FK.PlaneTopology.HighParameterErgodicity.measure_eq_zero_or_one_highPrimalStageLaw_of_translationInvariant
#check @FK.PlaneTopology.HighParameterErgodicity.ae_infiniteClusterCount_const_highPrimalStageLaw
#print axioms FK.PlaneTopology.HighParameterErgodicity.ae_infiniteClusterCount_const_highPrimalStageLaw
