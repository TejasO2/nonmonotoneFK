import FK.OpenRegion

/-!
# Repeated open/empty sealed FK regions

A whole left summand is selected when at least one of its edges is open in the
 dominant configuration, and the empty region is selected otherwise.  With `n`
independent free one-edge left components, failure to enclose a fixed left
label requires all `n` edges to be closed in both candidate samples.  The exact
residual in the shared-latent finite FK model is consequently `(1/9)^n`.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent

open FK FK.Finite FK.Finite.LabelledMultigraph
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.StoppedFKAssembly
open FK.Disagreement.StoppedFKAssembly
open FK.Disagreement.FiniteFibre
open FK.Finite.MarkovFactorization FK.RegionSeal
open FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample

/-- Select the whole left summand if some left edge is open, and nothing
otherwise. -/
def anyOpenSelection (G H : LabelledMultigraph) :
    (disjointSum G H).Configuration → Set (disjointSum G H).Vertex :=
  fun η => if ∃ e : G.Edge, η (Sum.inl e) = true then
    Set.range (Sum.inl : G.Vertex → G.Vertex ⊕ H.Vertex) else ∅

lemma anyOpenSelection_eq_left {G H : LabelledMultigraph}
    {η : (disjointSum G H).Configuration}
    (h : ∃ e : G.Edge, η (Sum.inl e) = true) :
    anyOpenSelection G H η = leftSelection G H η := by
  simp [anyOpenSelection, leftSelection, h]

lemma anyOpenSelection_eq_empty {G H : LabelledMultigraph}
    {η : (disjointSum G H).Configuration}
    (h : ¬ ∃ e : G.Edge, η (Sum.inl e) = true) :
    anyOpenSelection G H η = ∅ := by
  simp [anyOpenSelection, h]

/-- The any-open/empty selection is sealed. -/
theorem sealedSelection_anyOpenSelection (G H : LabelledMultigraph) :
    SealedSelection (anyOpenSelection G H) := by
  rintro η ⟨e, he⟩ ho
  by_cases h : ∃ a : G.Edge, η (Sum.inl a) = true
  · cases e with
    | inl e =>
        exfalso
        apply he
        rw [anyOpenSelection_eq_left h]
        exact ⟨⟨G.source e, rfl⟩, ⟨G.target e, rfl⟩⟩
    | inr e =>
        change Sum.inr (H.source e) ∉ anyOpenSelection G H η ∧
          Sum.inr (H.target e) ∉ anyOpenSelection G H η
        clear he ho
        rw [anyOpenSelection_eq_left h]
        constructor <;> rintro ⟨u, hu⟩ <;> simp [disjointSum] at hu
  · simp only [anyOpenSelection_eq_empty h, Set.notMem_empty,
      not_false_eq_true, and_self]

/-- The any-open/empty selection is free whenever the left boundary is
free, with no condition on the right boundary. -/
theorem freeSelection_anyOpenSelection {G H : LabelledMultigraph}
    (ξ : G.BoundaryPartition) (ζ : H.BoundaryPartition)
    (hξ : ∀ u w : G.Vertex, ξ.r u w → u = w) :
    FreeSelection (sumBoundary ξ ζ) (anyOpenSelection G H) := by
  intro η v hv w hw
  by_cases h : ∃ e : G.Edge, η (Sum.inl e) = true
  · apply freeSelection_sumBoundary_left ξ ζ hξ η v _ w hw
    rwa [anyOpenSelection_eq_left h] at hv
  · rw [anyOpenSelection_eq_empty h] at hv
    exact hv.elim

/-- Edge labels in the any-open/empty region. -/
def anyOpenRegion (G H : LabelledMultigraph)
    (η : (disjointSum G H).Configuration) : Finset (disjointSum G H).Edge :=
  regionLabels (G := disjointSum G H) (anyOpenSelection G H η)

/-- Enclosure of one left label is equivalent to existence of an open left
label.  In particular, the selected left label itself need not be open when
another left label triggers selection. -/
theorem mem_anyOpenRegion_iff {G H : LabelledMultigraph}
    (e₀ : G.Edge) (η : (disjointSum G H).Configuration) :
    leftLabel G H e₀ ∈ anyOpenRegion G H η ↔ ∃ e : G.Edge, η (Sum.inl e) = true := by
  let e : (disjointSum G H).Edge := Sum.inl e₀
  change e ∈ regionLabels (G := disjointSum G H)
    (anyOpenSelection G H η) ↔ _
  rw [FK.Disagreement.FiniteFibre.mem_regionLabels
    (G := disjointSum G H) (anyOpenSelection G H η) e]
  by_cases h : ∃ e : G.Edge, η (Sum.inl e) = true
  · rw [anyOpenSelection_eq_left h]
    exact iff_of_true ⟨⟨G.source e₀, rfl⟩, ⟨G.target e₀, rfl⟩⟩ h
  · simp [e, anyOpenSelection, h, FK.RegionSeal.IsInternal]

/-- The event that every left coordinate is closed. -/
def allLeftClosedEvent (G H : LabelledMultigraph) :
    Set (disjointSum G H).Configuration :=
  leftRestriction G H ⁻¹' {G.allClosed}

/-- Off the support-enclosure event, both independent samples have every left
coordinate closed. -/
theorem fromPair_preimage_nonenclosed_anyOpen {G H : LabelledMultigraph}
    (e₀ : G.Edge) :
    fromPair ⁻¹' (QuantitativeStopped.supportEnclosure
        {leftLabel G H e₀} (anyOpenRegion G H))ᶜ =
      allLeftClosedEvent G H ×ˢ allLeftClosedEvent G H := by
  ext z
  change (¬ ({leftLabel G H e₀} : Finset (disjointSum G H).Edge) ⊆
    anyOpenRegion G H (dominant z.1 z.2)) ↔ _
  rw [Finset.singleton_subset_iff, mem_anyOpenRegion_iff]
  constructor
  · intro h
    have hz : ∀ e : G.Edge, z.1 (Sum.inl e) = false ∧ z.2 (Sum.inl e) = false := by
      intro e
      have he : ¬ (z.1 (Sum.inl e) || z.2 (Sum.inl e)) = true := by
        intro hopen
        exact h ⟨e, hopen⟩
      cases h₁ : z.1 (Sum.inl e) <;> cases h₂ : z.2 (Sum.inl e) <;>
        simp [h₁, h₂] at he ⊢
    constructor <;> funext e
    · exact (hz e).1
    · exact (hz e).2
  · rintro ⟨h₁, h₂⟩ ⟨e, he⟩
    have h₁e : z.1 (Sum.inl e) = false := congrFun h₁ e
    have h₂e : z.2 (Sum.inl e) = false := congrFun h₂ e
    simp [dominant, h₁e, h₂e] at he

/-- Exact nonenclosure mass for any independent product--join pair. -/
theorem law_nonenclosed_anyOpen_mass {G H : LabelledMultigraph}
    (e₀ : G.Edge) (μ ν : PMF (disjointSum G H).Configuration) :
    (law μ ν).toMeasure (QuantitativeStopped.supportEnclosure
        {leftLabel G H e₀} (anyOpenRegion G H))ᶜ =
      μ.toMeasure (allLeftClosedEvent G H) * ν.toMeasure (allLeftClosedEvent G H) := by
  unfold law
  rw [← PMF.toMeasure_map _ _ (measurable_of_finite _),
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    fromPair_preimage_nonenclosed_anyOpen, independentProd_toMeasure_prod]


/-! ## Nonempty finite supports -/

/-- Image of a finite set of left labels in the ambient disjoint sum. -/
def leftLabels (G H : LabelledMultigraph) (S : Finset G.Edge) :
    Finset (disjointSum G H).Edge :=
  S.image (leftLabel G H)

@[simp] lemma mem_leftLabels {G H : LabelledMultigraph}
    {S : Finset G.Edge} {e : G.Edge} :
    leftLabel G H e ∈ leftLabels G H S ↔ e ∈ S := by
  constructor
  · intro h
    obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h
    change Sum.inl a = Sum.inl e at hae
    simpa [Sum.inl.inj hae] using ha
  · intro he
    exact Finset.mem_image.mpr ⟨e, he, rfl⟩

/-- Full enclosure of a nonempty finite left support has exactly the same
any-open characterization as singleton enclosure. -/
theorem leftLabels_subset_anyOpenRegion_iff {G H : LabelledMultigraph}
    {S : Finset G.Edge} (hS : S.Nonempty)
    (η : (disjointSum G H).Configuration) :
    leftLabels G H S ⊆ anyOpenRegion G H η ↔
      ∃ e : G.Edge, η (Sum.inl e) = true := by
  constructor
  · intro hsub
    obtain ⟨e, he⟩ := hS
    exact (mem_anyOpenRegion_iff e η).mp (hsub (mem_leftLabels.mpr he))
  · intro hopen x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact (mem_anyOpenRegion_iff e η).mpr hopen

/-- Consequently every nonempty finite-support enclosure event equals any one
of its singleton enclosure events. -/
theorem supportEnclosure_leftLabels_eq_singleton {G H : LabelledMultigraph}
    {S : Finset G.Edge} (hS : S.Nonempty) (e₀ : G.Edge) :
    QuantitativeStopped.supportEnclosure (leftLabels G H S) (anyOpenRegion G H) =
      QuantitativeStopped.supportEnclosure {leftLabel G H e₀} (anyOpenRegion G H) := by
  ext z
  change leftLabels G H S ⊆ anyOpenRegion G H z.2.2 ↔
    ({leftLabel G H e₀} : Finset (disjointSum G H).Edge) ⊆ anyOpenRegion G H z.2.2
  rw [leftLabels_subset_anyOpenRegion_iff hS, Finset.singleton_subset_iff,
    mem_anyOpenRegion_iff]

/-- Exact joint failure of full-support enclosure for an arbitrary nonempty
finite left support. -/
theorem law_nonenclosed_leftLabels_mass {G H : LabelledMultigraph}
    {S : Finset G.Edge} (hS : S.Nonempty)
    (μ ν : PMF (disjointSum G H).Configuration) :
    (law μ ν).toMeasure (QuantitativeStopped.supportEnclosure
      (leftLabels G H S) (anyOpenRegion G H))ᶜ =
        μ.toMeasure (allLeftClosedEvent G H) * ν.toMeasure (allLeftClosedEvent G H) := by
  let e₀ : G.Edge := hS.choose
  rw [supportEnclosure_leftLabels_eq_singleton hS e₀]
  exact law_nonenclosed_anyOpen_mass e₀ μ ν

/-! ## Independent triggers in the dependent finite FK mixture -/

open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.DependentMixture
open FK.Disagreement.StoppedFKAssembly.DependentMixture

/-- At stage `n`, the left side consists of `n` independent one-edge FK
components. -/
abbrev repeatedLeftG (n : ℕ) : LabelledMultigraph :=
  sigmaDisjointSum (fun _ : Fin n => interiorG)

/-- The same two right components and latent boundary conventions as in the
original three-component dependent model are retained at every stage. -/
abbrev repeatedAmbientG (n : ℕ) : LabelledMultigraph :=
  disjointSum (repeatedLeftG n) latentRightG

/-- First normalized FK candidate at `q=p=1/2`, with free left boundary. -/
noncomputable def repeatedFirstLaw (n : ℕ) (b : Bool) :
    PMF (repeatedAmbientG n).Configuration :=
  (repeatedAmbientG n).fkPMF (q := 1 / 2) (p := 1 / 2)
    (by norm_num) (by norm_num)
    (sumBoundary (repeatedLeftG n).freeBoundary (firstRightBoundary b))

/-- Second normalized FK candidate, differing only in its exterior boundary. -/
noncomputable def repeatedSecondLaw (n : ℕ) (b : Bool) :
    PMF (repeatedAmbientG n).Configuration :=
  (repeatedAmbientG n).fkPMF (q := 1 / 2) (p := 1 / 2)
    (by norm_num) (by norm_num)
    (sumBoundary (repeatedLeftG n).freeBoundary (secondRightBoundary b))

/-- Conditional independent product--join law. -/
noncomputable def repeatedComponentLaw (n : ℕ) (b : Bool) :
    PMF (Triple (repeatedAmbientG n).Edge) :=
  law (repeatedFirstLaw n b) (repeatedSecondLaw n b)

/-- The two independent candidate samples remain dependently coupled through
the same latent bit. -/
noncomputable def repeatedMixedLaw (n : ℕ) :
    PMF (Triple (repeatedAmbientG n).Edge) :=
  latentLaw.bind (repeatedComponentLaw n)

/-- Any left label, viewed in the full graph. -/
abbrev repeatedLeftLabel {n : ℕ} (e : (repeatedLeftG n).Edge) :
    (repeatedAmbientG n).Edge :=
  leftLabel (repeatedLeftG n) latentRightG e

/-- The all-closed mass of `n` independent free one-edge laws is exactly
`(1/3)^n`. -/
theorem repeatedLeftG_allClosed_mass (n : ℕ) :
    ((repeatedLeftG n).fkPMF (q := 1 / 2) (p := 1 / 2)
      (by norm_num) (by norm_num) (repeatedLeftG n).freeBoundary).toMeasure
        {(repeatedLeftG n).allClosed} = ((1 / 3 : NNReal) : ℝ≥0∞) ^ n := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hjoin : (repeatedLeftG n).allClosed =
      joinPiConfig (fun _ : Fin n => interiorG.allClosed) := rfl
  rw [hjoin, fkPMF_sigmaDisjointSum_joinPiConfig]
  simp only [independentPi_apply,
    NonexchangeableFinite.TwoEdgeFK.Numeric.oneEdge_free_allClosed_mass_half,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The exterior summand and latent bit do not change the all-left-closed
mass of the first candidate. -/
theorem repeatedFirstLaw_allLeftClosed_mass (n : ℕ) (b : Bool) :
    (repeatedFirstLaw n b).toMeasure
      (allLeftClosedEvent (repeatedLeftG n) latentRightG) =
        ((1 / 3 : NNReal) : ℝ≥0∞) ^ n := by
  unfold repeatedFirstLaw allLeftClosedEvent
  rw [← Measure.map_apply (measurable_of_finite (leftRestriction _ _))
    (measurableSet_singleton _), PMF.toMeasure_map _ _ (measurable_of_finite _),
    map_leftRestriction_fkPMF_disjointSum, repeatedLeftG_allClosed_mass]

/-- The same exact calculation for the second candidate. -/
theorem repeatedSecondLaw_allLeftClosed_mass (n : ℕ) (b : Bool) :
    (repeatedSecondLaw n b).toMeasure
      (allLeftClosedEvent (repeatedLeftG n) latentRightG) =
        ((1 / 3 : NNReal) : ℝ≥0∞) ^ n := by
  unfold repeatedSecondLaw allLeftClosedEvent
  rw [← Measure.map_apply (measurable_of_finite (leftRestriction _ _))
    (measurableSet_singleton _), PMF.toMeasure_map _ _ (measurable_of_finite _),
    map_leftRestriction_fkPMF_disjointSum, repeatedLeftG_allClosed_mass]

/-- At every finite stage and in either latent regime, the any-open regional
interchange exactly preserves the normalized product--join law. -/
theorem repeatedComponentLaw_map_anyOpenSwap (n : ℕ) (b : Bool) :
    (repeatedComponentLaw n b).map
      (adaptiveSwap (anyOpenRegion (repeatedLeftG n) latentRightG)) =
        repeatedComponentLaw n b := by
  change (repeatedComponentLaw n b).map
    (stoppedSwap (anyOpenSelection (repeatedLeftG n) latentRightG)) = _
  unfold repeatedComponentLaw repeatedFirstLaw repeatedSecondLaw
  exact map_stoppedSwap_law (anyOpenSelection (repeatedLeftG n) latentRightG)
    (sumBoundary (repeatedLeftG n).freeBoundary (firstRightBoundary b))
    (sumBoundary (repeatedLeftG n).freeBoundary (secondRightBoundary b))
    (by norm_num) (by norm_num) (by norm_num)
    (sealedSelection_anyOpenSelection _ _)
    (freeSelection_anyOpenSelection _ (firstRightBoundary b) (fun _ _ h => h))
    (freeSelection_anyOpenSelection _ (secondRightBoundary b) (fun _ _ h => h))

/-- Exact interchange survives the shared latent mixture at every stage. -/
theorem measurePreserving_repeatedMixedLaw_anyOpen (n : ℕ) :
    MeasurePreserving (adaptiveSwap (anyOpenRegion (repeatedLeftG n) latentRightG))
      (repeatedMixedLaw n).toMeasure (repeatedMixedLaw n).toMeasure := by
  exact measurePreserving_stoppedSwap_bind latentLaw (repeatedComponentLaw n)
    (anyOpenRegion (repeatedLeftG n) latentRightG)
    (repeatedComponentLaw_map_anyOpenSwap n)

/-- The exact conditional residual is `(1/9)^n`: every one of the `n` left
edges must be closed in both independent candidate samples. -/
theorem repeatedComponentLaw_nonenclosed_mass (n : ℕ) (b : Bool) (e : (repeatedLeftG n).Edge) :
    (repeatedComponentLaw n b).toMeasure (QuantitativeStopped.supportEnclosure
      {repeatedLeftLabel e} (anyOpenRegion (repeatedLeftG n) latentRightG))ᶜ =
        ((1 / 9 : NNReal) : ℝ≥0∞) ^ n := by
  unfold repeatedComponentLaw
  rw [law_nonenclosed_anyOpen_mass, repeatedFirstLaw_allLeftClosed_mass,
    repeatedSecondLaw_allLeftClosed_mass, ← mul_pow]
  congr 1
  exact_mod_cast (show (1 / 3 : NNReal) * (1 / 3) = 1 / 9 by norm_num)

/-- Averaging the latent bit leaves the exact residual `(1/9)^n`. -/
theorem repeatedMixedLaw_nonenclosed_mass (n : ℕ) (e : (repeatedLeftG n).Edge) :
    (repeatedMixedLaw n).toMeasure (QuantitativeStopped.supportEnclosure
      {repeatedLeftLabel e} (anyOpenRegion (repeatedLeftG n) latentRightG))ᶜ =
        ((1 / 9 : NNReal) : ℝ≥0∞) ^ n := by
  unfold repeatedMixedLaw
  rw [PMF.toMeasure_bind_apply _ _ _ MeasurableSet.of_discrete, tsum_bool]
  simp only [latentLaw_apply, repeatedComponentLaw_nonenclosed_mass]
  norm_cast
  ring

/-- The global interchange defect is zero at every stage. -/
theorem map_repeatedMixedLaw_anyOpen (n : ℕ) :
    Measure.map (adaptiveSwap (anyOpenRegion (repeatedLeftG n) latentRightG))
      (repeatedMixedLaw n).toMeasure = (repeatedMixedLaw n).toMeasure :=
  (measurePreserving_repeatedMixedLaw_anyOpen n).map_eq

theorem repeatedMixedLaw_interchange_defect_zero (n : ℕ)
    (B : Set (Triple (repeatedAmbientG n).Edge)) :
    (repeatedMixedLaw n).toMeasure.real B -
      (Measure.map (adaptiveSwap (anyOpenRegion (repeatedLeftG n) latentRightG))
        (repeatedMixedLaw n).toMeasure).real B = 0 := by
  rw [map_repeatedMixedLaw_anyOpen, sub_self]

/-- Real-valued exact residual. -/
theorem repeatedMixedLaw_nonenclosed_real (n : ℕ) (e : (repeatedLeftG n).Edge) :
    (repeatedMixedLaw n).toMeasure.real (QuantitativeStopped.supportEnclosure
      {repeatedLeftLabel e} (anyOpenRegion (repeatedLeftG n) latentRightG))ᶜ =
        (1 / 9 : ℝ) ^ n := by
  change ((repeatedMixedLaw n).toMeasure (QuantitativeStopped.supportEnclosure
    {repeatedLeftLabel e} (anyOpenRegion (repeatedLeftG n) latentRightG))ᶜ).toReal = _
  rw [repeatedMixedLaw_nonenclosed_mass]
  norm_num

/-- The cylinder that opens the selected left label. -/
def repeatedLeftOpenEvent {n : ℕ} (e : (repeatedLeftG n).Edge) :
    Set (repeatedAmbientG n).Configuration :=
  {ω | ω (repeatedLeftLabel e) = true}

lemma depends_repeatedLeftOpenEvent {n : ℕ} (e : (repeatedLeftG n).Edge) :
    FKLimit.DependsOnCoordinates (repeatedLeftOpenEvent e) {repeatedLeftLabel e} := by
  intro ω ξ hωξ
  change (ω (repeatedLeftLabel e) = true ↔ ξ (repeatedLeftLabel e) = true)
  rw [hωξ (repeatedLeftLabel e) (by simp)]

/-- Coefficient-one stopped-interchange estimate with the exact geometric
residual, on the actual dependent normalized FK model. -/
theorem repeatedMixedLaw_abs_leftOpen_sub_le (n : ℕ) (e : (repeatedLeftG n).Edge) :
    |(repeatedMixedLaw n).toMeasure.real (firstEvent (repeatedLeftOpenEvent e)) -
      (repeatedMixedLaw n).toMeasure.real (secondEvent (repeatedLeftOpenEvent e))| ≤
        (1 / 9 : ℝ) ^ n := by
  have h := QuantitativeStopped.measureReal_abs_first_sub_second_le_nonenclosed
    (γ := (⟨(repeatedMixedLaw n).toMeasure, inferInstance⟩ :
      ProbabilityMeasure (Triple (repeatedAmbientG n).Edge)))
    (anyOpenRegion (repeatedLeftG n) latentRightG) (measurable_of_finite _)
    (measurePreserving_repeatedMixedLaw_anyOpen n)
    (depends_repeatedLeftOpenEvent e)
  change |(repeatedMixedLaw n).toMeasure.real (firstEvent (repeatedLeftOpenEvent e)) -
    (repeatedMixedLaw n).toMeasure.real (secondEvent (repeatedLeftOpenEvent e))| ≤
      (repeatedMixedLaw n).toMeasure.real (QuantitativeStopped.supportEnclosure
        {repeatedLeftLabel e} (anyOpenRegion (repeatedLeftG n) latentRightG))ᶜ at h
  rwa [repeatedMixedLaw_nonenclosed_real] at h

/-- For any choice of target component at each stage, the exact residuals tend
to zero.  The stages are finite models with growing edge types; this is not an
infinite-volume limit assertion. -/
theorem tendsto_repeatedMixedLaw_nonenclosed_real
    (e : ∀ n : ℕ, (repeatedLeftG (n + 1)).Edge) :
    Tendsto (fun n => (repeatedMixedLaw (n + 1)).toMeasure.real
      (QuantitativeStopped.supportEnclosure {repeatedLeftLabel (e n)}
        (anyOpenRegion (repeatedLeftG (n + 1)) latentRightG))ᶜ)
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => (1 / 9 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hshift := hpow.comp (tendsto_add_atTop_nat 1)
  apply hshift.congr'
  filter_upwards [] with n
  exact (repeatedMixedLaw_nonenclosed_real (n + 1) (e n)).symm

/-- The actual candidate-cylinder discrepancies also tend to zero along the
growing finite models.  No equality of measures on one fixed space is claimed. -/
theorem tendsto_repeatedMixedLaw_abs_leftOpen_sub
    (e : ∀ n : ℕ, (repeatedLeftG (n + 1)).Edge) :
    Tendsto (fun n =>
      |(repeatedMixedLaw (n + 1)).toMeasure.real
          (firstEvent (repeatedLeftOpenEvent (e n))) -
        (repeatedMixedLaw (n + 1)).toMeasure.real
          (secondEvent (repeatedLeftOpenEvent (e n)))|)
      atTop (𝓝 0) := by
  apply squeeze_zero (fun n => abs_nonneg _)
    (fun n => repeatedMixedLaw_abs_leftOpen_sub_le (n + 1) (e n))
  have hpow : Tendsto (fun n : ℕ => (1 / 9 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact hpow.comp (tendsto_add_atTop_nat 1)


/-- Any finite family of left labels in the stage-`n` graph. -/
abbrev repeatedLeftLabels {n : ℕ} (S : Finset (repeatedLeftG n).Edge) :
    Finset (repeatedAmbientG n).Edge :=
  leftLabels (repeatedLeftG n) latentRightG S

/-- Exact mixed residual for full enclosure of every nonempty finite left
support, not merely a singleton. -/
theorem repeatedMixedLaw_nonenclosed_leftLabels_mass {n : ℕ}
    (S : Finset (repeatedLeftG n).Edge) (hS : S.Nonempty) :
    (repeatedMixedLaw n).toMeasure (QuantitativeStopped.supportEnclosure
      (repeatedLeftLabels S) (anyOpenRegion (repeatedLeftG n) latentRightG))ᶜ =
        ((1 / 9 : NNReal) : ℝ≥0∞) ^ n := by
  let e : (repeatedLeftG n).Edge := hS.choose
  rw [supportEnclosure_leftLabels_eq_singleton hS e]
  exact repeatedMixedLaw_nonenclosed_mass n e

/-- Real-valued full-support residual. -/
theorem repeatedMixedLaw_nonenclosed_leftLabels_real {n : ℕ}
    (S : Finset (repeatedLeftG n).Edge) (hS : S.Nonempty) :
    (repeatedMixedLaw n).toMeasure.real (QuantitativeStopped.supportEnclosure
      (repeatedLeftLabels S) (anyOpenRegion (repeatedLeftG n) latentRightG))ᶜ =
        (1 / 9 : ℝ) ^ n := by
  let e : (repeatedLeftG n).Edge := hS.choose
  rw [supportEnclosure_leftLabels_eq_singleton hS e]
  exact repeatedMixedLaw_nonenclosed_real n e

/-- Exact first/second cylinder masses on the full-support enclosure event. -/
theorem repeatedMixedLaw_first_inter_leftLabels_eq_second {n : ℕ}
    (S : Finset (repeatedLeftG n).Edge) {A : Set (repeatedAmbientG n).Configuration}
    (hAS : FKLimit.DependsOnCoordinates A (repeatedLeftLabels S)) :
    (repeatedMixedLaw n).toMeasure (firstEvent A ∩ QuantitativeStopped.supportEnclosure
      (repeatedLeftLabels S) (anyOpenRegion (repeatedLeftG n) latentRightG)) =
    (repeatedMixedLaw n).toMeasure (secondEvent A ∩ QuantitativeStopped.supportEnclosure
      (repeatedLeftLabels S) (anyOpenRegion (repeatedLeftG n) latentRightG)) := by
  exact QuantitativeStopped.measure_first_inter_supportEnclosure_eq_second
    (γ := (⟨(repeatedMixedLaw n).toMeasure, inferInstance⟩ :
      ProbabilityMeasure (Triple (repeatedAmbientG n).Edge)))
    (anyOpenRegion (repeatedLeftG n) latentRightG) (measurable_of_finite _)
    (measurePreserving_repeatedMixedLaw_anyOpen n) hAS

/-- Coefficient-one estimate for any cylinder supported on a nonempty finite
left family. -/
theorem repeatedMixedLaw_abs_leftLabels_sub_le {n : ℕ}
    (S : Finset (repeatedLeftG n).Edge) (hS : S.Nonempty)
    {A : Set (repeatedAmbientG n).Configuration}
    (hAS : FKLimit.DependsOnCoordinates A (repeatedLeftLabels S)) :
    |(repeatedMixedLaw n).toMeasure.real (firstEvent A) -
      (repeatedMixedLaw n).toMeasure.real (secondEvent A)| ≤ (1 / 9 : ℝ) ^ n := by
  have h := QuantitativeStopped.measureReal_abs_first_sub_second_le_nonenclosed
    (γ := (⟨(repeatedMixedLaw n).toMeasure, inferInstance⟩ :
      ProbabilityMeasure (Triple (repeatedAmbientG n).Edge)))
    (anyOpenRegion (repeatedLeftG n) latentRightG) (measurable_of_finite _)
    (measurePreserving_repeatedMixedLaw_anyOpen n) hAS
  change |(repeatedMixedLaw n).toMeasure.real (firstEvent A) -
    (repeatedMixedLaw n).toMeasure.real (secondEvent A)| ≤
      (repeatedMixedLaw n).toMeasure.real (QuantitativeStopped.supportEnclosure
        (repeatedLeftLabels S) (anyOpenRegion (repeatedLeftG n) latentRightG))ᶜ at h
  rwa [repeatedMixedLaw_nonenclosed_leftLabels_real S hS] at h

/-- Residual vanishing for any sequence of nonempty finite supports in the
growing finite models. -/
theorem tendsto_repeatedMixedLaw_nonenclosed_leftLabels_real
    (S : ∀ n : ℕ, Finset (repeatedLeftG (n + 1)).Edge)
    (hS : ∀ n, (S n).Nonempty) :
    Tendsto (fun n => (repeatedMixedLaw (n + 1)).toMeasure.real
      (QuantitativeStopped.supportEnclosure (repeatedLeftLabels (S n))
        (anyOpenRegion (repeatedLeftG (n + 1)) latentRightG))ᶜ)
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => (1 / 9 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hshift := hpow.comp (tendsto_add_atTop_nat 1)
  apply hshift.congr'
  filter_upwards [] with n
  exact (repeatedMixedLaw_nonenclosed_leftLabels_real (S n) (hS n)).symm

/-- Discrepancies of arbitrary left-supported cylinders tend to zero along the
growing finite models.  This does not compare measures on one fixed graph. -/
theorem tendsto_repeatedMixedLaw_abs_leftLabels_sub
    (S : ∀ n : ℕ, Finset (repeatedLeftG (n + 1)).Edge)
    (hS : ∀ n, (S n).Nonempty)
    (A : ∀ n : ℕ, Set (repeatedAmbientG (n + 1)).Configuration)
    (hAS : ∀ n, FKLimit.DependsOnCoordinates (A n) (repeatedLeftLabels (S n))) :
    Tendsto (fun n => |(repeatedMixedLaw (n + 1)).toMeasure.real
          (firstEvent (A n)) -
        (repeatedMixedLaw (n + 1)).toMeasure.real (secondEvent (A n))|)
      atTop (𝓝 0) := by
  apply squeeze_zero (fun n => abs_nonneg _)
    (fun n => repeatedMixedLaw_abs_leftLabels_sub_le (S n) (hS n) (hAS n))
  have hpow : Tendsto (fun n : ℕ => (1 / 9 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact hpow.comp (tendsto_add_atTop_nat 1)

end FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent

#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.sealedSelection_anyOpenSelection
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.freeSelection_anyOpenSelection
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.mem_anyOpenRegion_iff
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.fromPair_preimage_nonenclosed_anyOpen
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.law_nonenclosed_anyOpen_mass
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.leftLabels_subset_anyOpenRegion_iff
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.law_nonenclosed_leftLabels_mass
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.repeatedLeftG_allClosed_mass
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.repeatedFirstLaw_allLeftClosed_mass
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.repeatedSecondLaw_allLeftClosed_mass
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.repeatedComponentLaw_map_anyOpenSwap
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.measurePreserving_repeatedMixedLaw_anyOpen
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.repeatedComponentLaw_nonenclosed_mass
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.repeatedMixedLaw_nonenclosed_mass
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.repeatedMixedLaw_interchange_defect_zero
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.repeatedMixedLaw_nonenclosed_real
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.repeatedMixedLaw_abs_leftOpen_sub_le
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.tendsto_repeatedMixedLaw_nonenclosed_real
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.tendsto_repeatedMixedLaw_abs_leftOpen_sub
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.repeatedMixedLaw_nonenclosed_leftLabels_mass
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.repeatedMixedLaw_nonenclosed_leftLabels_real
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.repeatedMixedLaw_first_inter_leftLabels_eq_second
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.repeatedMixedLaw_abs_leftLabels_sub_le
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.tendsto_repeatedMixedLaw_nonenclosed_leftLabels_real
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent.tendsto_repeatedMixedLaw_abs_leftLabels_sub
