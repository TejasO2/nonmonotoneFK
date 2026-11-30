import FK.QuantitativeStoppedMixture

/-!
# An open-component stopped FK selection

Finite test instance for quantitative stopped interchange.  A whole left
summand is selected exactly when a distinguished dominant edge is open;
otherwise the selected region is empty.  The construction is sealed and free
on the left summand, but is not the deterministic `leftSelection`.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample

open FK FK.Finite FK.Finite.LabelledMultigraph
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.StoppedFKAssembly
open FK.Disagreement.StoppedFKAssembly
open FK.Disagreement.FiniteFibre
open FK.Finite.MarkovFactorization FK.RegionSeal

/-- Select the whole left summand when `e₀` is open, and nothing otherwise. -/
def openComponentSelection (G H : LabelledMultigraph) (e₀ : G.Edge) :
    (disjointSum G H).Configuration → Set (disjointSum G H).Vertex :=
  fun η => if η (Sum.inl e₀) = true then Set.range (Sum.inl : G.Vertex → G.Vertex ⊕ H.Vertex)
    else ∅

lemma openComponentSelection_eq_left {G H : LabelledMultigraph} {e₀ : G.Edge}
    {η : (disjointSum G H).Configuration} (h : η (Sum.inl e₀) = true) :
    openComponentSelection G H e₀ η = leftSelection G H η := by
  simp [openComponentSelection, leftSelection, h]

lemma openComponentSelection_eq_empty {G H : LabelledMultigraph} {e₀ : G.Edge}
    {η : (disjointSum G H).Configuration} (h : η (Sum.inl e₀) ≠ true) :
    openComponentSelection G H e₀ η = ∅ := by
  simp [openComponentSelection, h]

/-- The configuration-dependent left/empty selection has a closed frontier. -/
theorem sealedSelection_openComponentSelection (G H : LabelledMultigraph) (e₀ : G.Edge) :
    SealedSelection (openComponentSelection G H e₀) := by
  rintro η ⟨e, he⟩ ho
  by_cases h : η (Sum.inl e₀) = true
  · cases e with
    | inl e =>
        exfalso
        apply he
        rw [openComponentSelection_eq_left h]
        exact ⟨⟨G.source e, rfl⟩, ⟨G.target e, rfl⟩⟩
    | inr e =>
        change Sum.inr (H.source e) ∉ openComponentSelection G H e₀ η ∧
          Sum.inr (H.target e) ∉ openComponentSelection G H e₀ η
        clear he ho
        rw [openComponentSelection_eq_left h]
        constructor <;> rintro ⟨u, hu⟩ <;> simp [disjointSum] at hu
  · simp only [openComponentSelection_eq_empty h, Set.notMem_empty,
      not_false_eq_true, and_self]

/-- If the left boundary is free, the open/empty selection is free for every
boundary on the right summand. -/
theorem freeSelection_openComponentSelection {G H : LabelledMultigraph}
    (ξ : G.BoundaryPartition) (ζ : H.BoundaryPartition)
    (hξ : ∀ u w : G.Vertex, ξ.r u w → u = w) (e₀ : G.Edge) :
    FreeSelection (sumBoundary ξ ζ) (openComponentSelection G H e₀) := by
  intro η v hv w hw
  by_cases h : η (Sum.inl e₀) = true
  · apply freeSelection_sumBoundary_left ξ ζ hξ η v _ w hw
    rwa [openComponentSelection_eq_left h] at hv
  · rw [openComponentSelection_eq_empty h] at hv
    exact hv.elim

/-- A distinguished left label is enclosed exactly when its dominant bit is
open. -/
theorem mem_openComponentRegionLabels_iff {G H : LabelledMultigraph}
    (e₀ : G.Edge) (η : (disjointSum G H).Configuration) :
    Sum.inl e₀ ∈ regionLabels (G := disjointSum G H)
        (openComponentSelection G H e₀ η) ↔ η (Sum.inl e₀) = true := by
  let e : (disjointSum G H).Edge := Sum.inl e₀
  change e ∈ regionLabels (G := disjointSum G H)
    (openComponentSelection G H e₀ η) ↔ η e = true
  rw [FK.Disagreement.FiniteFibre.mem_regionLabels
    (G := disjointSum G H) (openComponentSelection G H e₀ η) e]
  by_cases h : η e = true
  · simp [e, openComponentSelection, IsInternal, h]
    exact ⟨⟨G.source e₀, rfl⟩, ⟨G.target e₀, rfl⟩⟩
  · simp [e, openComponentSelection, IsInternal, h]

/-- Restriction to the left summand, as an ordinary function. -/
def leftRestriction (G H : LabelledMultigraph)
    (ω : (disjointSum G H).Configuration) : G.Configuration :=
  fun e => ω (Sum.inl e)

/-- The left marginal of an actual disjoint-sum FK law is its left FK factor. -/
theorem map_leftRestriction_fkPMF_disjointSum (G H : LabelledMultigraph)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (ξ : G.BoundaryPartition) (ζ : H.BoundaryPartition) :
    ((disjointSum G H).fkPMF hq hp (sumBoundary ξ ζ)).map
        (leftRestriction G H) = G.fkPMF hq hp ξ := by
  have hfun : leftRestriction G H = Prod.fst ∘ splitConfig G H := rfl
  rw [hfun, ← PMF.map_comp, map_splitConfig_fkPMF_disjointSum,
    FKLimit.JointStoppedKernel.NonexchangeableFinite.independentProd_map_fst]

/-- The event that one distinguished left edge is closed. -/
def leftClosedEvent (G H : LabelledMultigraph) (e₀ : G.Edge) :
    Set (disjointSum G H).Configuration :=
  {ω | ω (Sum.inl e₀) = false}

/-- Closed-edge mass on a disjoint sum is computed by the left FK factor. -/
theorem leftClosed_mass_of_disjointSum (G H : LabelledMultigraph)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (ξ : G.BoundaryPartition) (ζ : H.BoundaryPartition) (e₀ : G.Edge) :
    ((disjointSum G H).fkPMF hq hp (sumBoundary ξ ζ)).toMeasure
        (leftClosedEvent G H e₀) =
      (G.fkPMF hq hp ξ).toMeasure {ω | ω e₀ = false} := by
  change ((disjointSum G H).fkPMF hq hp (sumBoundary ξ ζ)).toMeasure
    (leftRestriction G H ⁻¹' {ω | ω e₀ = false}) = _
  rw [← Measure.map_apply (measurable_of_finite (leftRestriction G H))
    MeasurableSet.of_discrete,
    PMF.toMeasure_map _ _ (measurable_of_finite _),
    map_leftRestriction_fkPMF_disjointSum]

/-- Finite independent-product PMFs have product masses on rectangles. -/
theorem independentProd_toMeasure_prod {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : PMF α) (ν : PMF β) (A : Set α) (B : Set β) :
    (independentProd μ ν).toMeasure (A ×ˢ B) =
      μ.toMeasure A * ν.toMeasure B := by
  classical
  rw [PMF.toMeasure_apply_eq_tsum, PMF.toMeasure_apply_eq_tsum,
    PMF.toMeasure_apply_eq_tsum]
  simp only [tsum_fintype]
  calc
    (∑ z : α × β, (A ×ˢ B).indicator (independentProd μ ν) z) =
        ∑ x : α, ∑ y : β, A.indicator μ x * B.indicator ν y := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _hx
      apply Finset.sum_congr rfl
      intro y _hy
      by_cases hxA : x ∈ A <;> by_cases hyB : y ∈ B <;>
        simp [hxA, hyB, independentProd_apply]
    _ = ∑ x : α, A.indicator μ x * (∑ y : β, B.indicator ν y) := by
      apply Finset.sum_congr rfl
      intro x _hx
      rw [Finset.mul_sum]
    _ = (∑ x : α, A.indicator μ x) * (∑ y : β, B.indicator ν y) := by
      rw [Finset.sum_mul]

/-- The distinguished left label, with the bundled graph edge type explicit. -/
def leftLabel (G H : LabelledMultigraph) (e₀ : G.Edge) :
    (disjointSum G H).Edge := Sum.inl e₀

/-- The finite support consisting of just the distinguished left label. -/
def leftSupport (G H : LabelledMultigraph) (e₀ : G.Edge) :
    Finset (disjointSum G H).Edge := {leftLabel G H e₀}

/-- Edge labels selected by the open/empty left vertex component. -/
def openComponentRegion (G H : LabelledMultigraph) (e₀ : G.Edge)
    (η : (disjointSum G H).Configuration) : Finset (disjointSum G H).Edge :=
  regionLabels (G := disjointSum G H) (openComponentSelection G H e₀ η)

lemma leftLabel_mem_openComponentRegion_iff {G H : LabelledMultigraph}
    (e₀ : G.Edge) (η : (disjointSum G H).Configuration) :
    leftLabel G H e₀ ∈ openComponentRegion G H e₀ η ↔
      η (leftLabel G H e₀) = true := by
  exact mem_openComponentRegionLabels_iff e₀ η

/-- Failure of singleton-support enclosure pulls back to two closed left
coordinates under the product--join coupling. -/
theorem fromPair_preimage_nonenclosed {G H : LabelledMultigraph} (e₀ : G.Edge) :
    fromPair ⁻¹' (QuantitativeStopped.supportEnclosure
        (leftSupport G H e₀) (openComponentRegion G H e₀))ᶜ =
      leftClosedEvent G H e₀ ×ˢ leftClosedEvent G H e₀ := by
  ext z
  change (¬ leftSupport G H e₀ ⊆ openComponentRegion G H e₀ (dominant z.1 z.2)) ↔
    (z.1 (leftLabel G H e₀) = false ∧ z.2 (leftLabel G H e₀) = false)
  change (¬ ({leftLabel G H e₀} : Finset (disjointSum G H).Edge) ⊆
    openComponentRegion G H e₀ (dominant z.1 z.2)) ↔ _
  rw [Finset.singleton_subset_iff, leftLabel_mem_openComponentRegion_iff]
  change (dominant z.1 z.2 (leftLabel G H e₀) ≠ true) ↔ _
  cases h₁ : z.1 (Sum.inl e₀) <;> cases h₂ : z.2 (Sum.inl e₀) <;>
    simp [dominant, leftLabel, h₁, h₂]

/-- Exact nonenclosure mass for any independent product--join pair. -/
theorem law_nonenclosed_mass {G H : LabelledMultigraph} (e₀ : G.Edge)
    (μ ν : PMF (disjointSum G H).Configuration) :
    (law μ ν).toMeasure (QuantitativeStopped.supportEnclosure
        (leftSupport G H e₀) (openComponentRegion G H e₀))ᶜ =
      μ.toMeasure (leftClosedEvent G H e₀) * ν.toMeasure (leftClosedEvent G H e₀) := by
  unfold law
  rw [← PMF.toMeasure_map _ _ (measurable_of_finite _),
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    fromPair_preimage_nonenclosed, independentProd_toMeasure_prod]

/-! ## The actual dependent finite FK mixture -/

open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.DependentMixture
open FK.Disagreement.StoppedFKAssembly.DependentMixture

/-- The left one-edge graph of the dependent three-component model. -/
abbrev leftG := interiorG

/-- The two right one-edge components of that model. -/
abbrev rightG := latentRightG

/-- Its distinguished left edge. -/
abbrev selectedEdge : leftG.Edge := default

/-- On a one-edge configuration, being closed at the distinguished label is
exactly being the all-closed configuration. -/
lemma leftClosed_eq_allClosed (ω : leftG.Configuration) :
    ω selectedEdge = false ↔ ω = leftG.allClosed := by
  constructor
  · intro h
    rcases Numeric.interiorConfig_eq_allOpen_or_allClosed ω with ho | hc
    · have hd := congrFun ho selectedEdge
      rw [h] at hd
      cases hd
    · exact hc
  · rintro rfl
    rfl

/-- Each latent component of the first candidate has the same free closed-edge
mass, independently of its two exterior boundary conventions. -/
theorem firstLaw_leftClosed_mass (b : Bool) :
    (firstLaw b).toMeasure (leftClosedEvent leftG rightG selectedEdge) =
        ((1 / 3 : NNReal) : ℝ≥0∞) := by
  unfold firstLaw
  rw [leftClosed_mass_of_disjointSum]
  have hset : {ω : leftG.Configuration | ω selectedEdge = false} =
      {leftG.allClosed} := by
    ext ω
    exact leftClosed_eq_allClosed ω
  rw [hset, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Numeric.oneEdge_free_allClosed_mass_half]

/-- The same calculation for the second candidate. -/
theorem secondLaw_leftClosed_mass (b : Bool) :
    (secondLaw b).toMeasure (leftClosedEvent leftG rightG selectedEdge) =
        ((1 / 3 : NNReal) : ℝ≥0∞) := by
  unfold secondLaw
  rw [leftClosed_mass_of_disjointSum]
  have hset : {ω : leftG.Configuration | ω selectedEdge = false} =
      {leftG.allClosed} := by
    ext ω
    exact leftClosed_eq_allClosed ω
  rw [hset, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Numeric.oneEdge_free_allClosed_mass_half]

/-- Conditional on the latent boundary, the genuinely configuration-dependent
open/empty regional interchange preserves the normalized FK product--join law. -/
theorem componentLaw_map_openComponentSwap (b : Bool) :
    (componentLaw b).map (adaptiveSwap (openComponentRegion leftG rightG selectedEdge)) =
      componentLaw b := by
  change (componentLaw b).map
    (stoppedSwap (openComponentSelection leftG rightG selectedEdge)) = componentLaw b
  unfold componentLaw firstLaw secondLaw
  exact map_stoppedSwap_law (openComponentSelection leftG rightG selectedEdge)
    (sumBoundary interiorG.freeBoundary (firstRightBoundary b))
    (sumBoundary interiorG.freeBoundary (secondRightBoundary b))
    (by norm_num) (by norm_num) (by norm_num)
    (sealedSelection_openComponentSelection interiorG latentRightG selectedEdge)
    (freeSelection_openComponentSelection interiorG.freeBoundary (firstRightBoundary b)
      (fun _ _ h => h) selectedEdge)
    (freeSelection_openComponentSelection interiorG.freeBoundary (secondRightBoundary b)
      (fun _ _ h => h) selectedEdge)

/-- Exact interchange for the actual shared-latent dependent FK mixture. -/
theorem measurePreserving_mixedLaw_openComponent :
    MeasurePreserving (adaptiveSwap (openComponentRegion leftG rightG selectedEdge))
      mixedLaw.toMeasure mixedLaw.toMeasure := by
  exact measurePreserving_stoppedSwap_bind latentLaw componentLaw
    (openComponentRegion leftG rightG selectedEdge) componentLaw_map_openComponentSwap

/-- The exact component residual is `1/9`: both independent free left samples
must be closed for the distinguished support not to be enclosed. -/
theorem componentLaw_nonenclosed_mass (b : Bool) :
    (componentLaw b).toMeasure (QuantitativeStopped.supportEnclosure
        (leftSupport leftG rightG selectedEdge)
        (openComponentRegion leftG rightG selectedEdge))ᶜ =
      ((1 / 9 : NNReal) : ℝ≥0∞) := by
  unfold componentLaw
  rw [law_nonenclosed_mass, firstLaw_leftClosed_mass, secondLaw_leftClosed_mass]
  exact_mod_cast (show (1 / 3 : NNReal) * (1 / 3) = 1 / 9 by norm_num)

/-- Averaging the two latent boundary regimes leaves the exact nonenclosure
mass equal to `1/9`. -/
theorem mixedLaw_nonenclosed_mass :
    mixedLaw.toMeasure (QuantitativeStopped.supportEnclosure
        (leftSupport leftG rightG selectedEdge)
        (openComponentRegion leftG rightG selectedEdge))ᶜ =
      ((1 / 9 : NNReal) : ℝ≥0∞) := by
  unfold mixedLaw
  rw [PMF.toMeasure_bind_apply _ _ _ MeasurableSet.of_discrete, tsum_bool]
  simp only [latentLaw_apply, componentLaw_nonenclosed_mass]
  norm_cast
  norm_num

/-- Real-valued form of the exact residual. -/
theorem mixedLaw_nonenclosed_real :
    mixedLaw.toMeasure.real (QuantitativeStopped.supportEnclosure
        (leftSupport leftG rightG selectedEdge)
        (openComponentRegion leftG rightG selectedEdge))ᶜ = 1 / 9 := by
  change (mixedLaw.toMeasure (QuantitativeStopped.supportEnclosure
    (leftSupport leftG rightG selectedEdge)
    (openComponentRegion leftG rightG selectedEdge))ᶜ).toReal = 1 / 9
  rw [mixedLaw_nonenclosed_mass]
  norm_num

/-- The interior-open cylinder whose finite support is the selected label. -/
def leftOpenEvent : Set (disjointSum leftG rightG).Configuration :=
  {ω | ω (leftLabel leftG rightG selectedEdge) = true}

lemma depends_leftOpenEvent : FKLimit.DependsOnCoordinates leftOpenEvent
    (leftSupport leftG rightG selectedEdge) := by
  intro ω ξ hωξ
  change (ω (leftLabel leftG rightG selectedEdge) = true ↔
    ξ (leftLabel leftG rightG selectedEdge) = true)
  rw [hωξ (leftLabel leftG rightG selectedEdge) (by simp [leftSupport])]

/-- **Quantitative random-region FK instance.**  Exact regional interchange
and the computed `1/9` residual give the coefficient-one estimate on the
actual dependent three-component normalized FK model. -/
theorem mixedLaw_abs_leftOpen_sub_le_one_ninth :
    |mixedLaw.toMeasure.real (firstEvent leftOpenEvent) -
        mixedLaw.toMeasure.real (secondEvent leftOpenEvent)| ≤ 1 / 9 := by
  have h := QuantitativeStopped.measureReal_abs_first_sub_second_le_nonenclosed
    (γ := (⟨mixedLaw.toMeasure, inferInstance⟩ :
      ProbabilityMeasure (Triple (disjointSum leftG rightG).Edge)))
    (openComponentRegion leftG rightG selectedEdge) (measurable_of_finite _)
    measurePreserving_mixedLaw_openComponent depends_leftOpenEvent
  change |mixedLaw.toMeasure.real (firstEvent leftOpenEvent) -
    mixedLaw.toMeasure.real (secondEvent leftOpenEvent)| ≤
      mixedLaw.toMeasure.real (QuantitativeStopped.supportEnclosure
        (leftSupport leftG rightG selectedEdge)
        (openComponentRegion leftG rightG selectedEdge))ᶜ at h
  rw [mixedLaw_nonenclosed_real] at h
  exact h

/-- The global interchange pushforward is exactly the original mixed law. -/
theorem map_mixedLaw_openComponent :
    Measure.map (adaptiveSwap (openComponentRegion leftG rightG selectedEdge))
      mixedLaw.toMeasure = mixedLaw.toMeasure :=
  measurePreserving_mixedLaw_openComponent.map_eq

/-- Hence the interchange defect is exactly zero on every test event, not
just on enclosed cylinders. -/
theorem mixedLaw_interchange_defect_zero (B : Set (Triple (disjointSum leftG rightG).Edge)) :
    mixedLaw.toMeasure.real B -
      (Measure.map (adaptiveSwap (openComponentRegion leftG rightG selectedEdge))
        mixedLaw.toMeasure).real B = 0 := by
  rw [map_mixedLaw_openComponent, sub_self]

/-- The residual is genuinely nonzero.  The constant selection sequence
used here therefore does not satisfy the vanishing-residual uniqueness
criterion, and no candidate-measure equality is inferred. -/
theorem mixedLaw_nonenclosed_real_ne_zero :
    mixedLaw.toMeasure.real (QuantitativeStopped.supportEnclosure
        (leftSupport leftG rightG selectedEdge)
        (openComponentRegion leftG rightG selectedEdge))ᶜ ≠ 0 := by
  rw [mixedLaw_nonenclosed_real]
  norm_num

end FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample

#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample.sealedSelection_openComponentSelection
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample.freeSelection_openComponentSelection
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample.map_leftRestriction_fkPMF_disjointSum
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample.independentProd_toMeasure_prod
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample.fromPair_preimage_nonenclosed
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample.law_nonenclosed_mass
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample.componentLaw_map_openComponentSwap
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample.measurePreserving_mixedLaw_openComponent
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample.componentLaw_nonenclosed_mass
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample.mixedLaw_nonenclosed_mass
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample.mixedLaw_nonenclosed_real
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample.mixedLaw_abs_leftOpen_sub_le_one_ninth
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample.mixedLaw_interchange_defect_zero
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample.mixedLaw_nonenclosed_real_ne_zero
