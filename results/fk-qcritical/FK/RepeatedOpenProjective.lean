import FK.RepeatedOpenRegion
import Mathlib.Probability.ProductMeasure

/-!
# A fixed common-space realization of repeated open FK regions

The finite repeated-region models are realized by independent pairs of
normalized one-edge FK coordinates, together with one finite latent/exterior
block.  `Measure.infinitePi` gives the countable product measure.  The global
left interchange is proved measure preserving, rather than only defined as a
coordinate swap.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective

open FK FK.Finite FK.Finite.LabelledMultigraph
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.DependentMixture
open FKLimit.JointStoppedKernel.QuantitativeStopped.OpenComponentExample
open FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenComponent
open FK.Finite.MarkovFactorization

/-- The finite independent-product PMF induces the ordinary product measure. -/
lemma independentProd_toMeasure_eq {α β : Type*} [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [Fintype α] [Fintype β] (μ : PMF α) (ν : PMF β) :
    (independentProd μ ν).toMeasure = μ.toMeasure.prod ν.toMeasure := by
  apply Measure.ext_of_singleton
  rintro ⟨a, b⟩
  calc
    (independentProd μ ν).toMeasure {(a, b)} =
        (independentProd μ ν).toMeasure ({a} ×ˢ {b}) := by
      rw [Set.singleton_prod_singleton]
    _ = μ.toMeasure {a} * ν.toMeasure {b} :=
      independentProd_toMeasure_prod μ ν {a} {b}
    _ = μ a * ν b := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    _ = μ.toMeasure.prod ν.toMeasure {(a, b)} := by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- An invariant measurable event can gate a measure-preserving transform. -/
theorem measurePreserving_ite_of_invariant {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (T : α → α) (E : Set α)
    (hT : MeasurePreserving T μ μ) (hE : MeasurableSet E)
    (hET : ∀ x, x ∈ E ↔ T x ∈ E) :
    MeasurePreserving (fun x => if x ∈ E then T x else x) μ μ := by
  have hf : Measurable (fun x => if x ∈ E then T x else x) :=
    Measurable.ite hE hT.measurable measurable_id
  refine ⟨hf, ?_⟩
  ext s hs
  rw [Measure.map_apply hf hs]
  have hpre : (fun x => if x ∈ E then T x else x) ⁻¹' s =
      ((T ⁻¹' s) ∩ E) ∪ (s ∩ Eᶜ) := by
    ext x
    by_cases hx : x ∈ E <;> simp [hx]
  have hd : Disjoint ((T ⁻¹' s) ∩ E) (s ∩ Eᶜ) := by
    exact Set.disjoint_left.mpr fun _ hx hx' => hx'.2 hx.2
  rw [hpre, measure_union hd (hs.inter hE.compl)]
  have hmapped : μ (T ⁻¹' (s ∩ E)) = μ (s ∩ E) := by
    rw [← Measure.map_apply hT.measurable (hs.inter hE), hT.map_eq]
  have hinvpre : T ⁻¹' (s ∩ E) = (T ⁻¹' s) ∩ E := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff]
    rw [and_congr_right_iff]
    intro _
    exact (hET x).symm
  rw [hinvpre] at hmapped
  have hd₂ : Disjoint (s ∩ E) (s ∩ Eᶜ) := by
    exact Set.disjoint_left.mpr fun _ hx hx' => hx'.2 hx.2
  calc
    μ ((T ⁻¹' s) ∩ E) + μ (s ∩ Eᶜ) = μ (s ∩ E) + μ (s ∩ Eᶜ) := by rw [hmapped]
    _ = μ ((s ∩ E) ∪ (s ∩ Eᶜ)) := (measure_union hd₂ (hs.inter hE.compl)).symm
    _ = μ s := by rw [Set.inter_union_compl]



/-- Mapping both factors commutes with the finite independent-product PMF. -/
lemma independentProd_map_map {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] [MeasurableSingletonClass δ]
    (μ : PMF α) (ν : PMF β) (f : α → γ) (g : β → δ) :
    (independentProd μ ν).map (Prod.map f g) =
      independentProd (μ.map f) (ν.map g) := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map (Prod.map f g) (independentProd μ ν) (measurable_of_finite _),
    independentProd_toMeasure_eq, independentProd_toMeasure_eq]
  rw [← PMF.toMeasure_map _ _ (measurable_of_finite _),
    ← PMF.toMeasure_map _ _ (measurable_of_finite _)]
  exact (Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _)).symm

/-- Mapping after a product-map transformation. -/
lemma independentProd_map_prodMap {α β γ δ ε : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [Fintype ε]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [MeasurableSpace ε] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] [MeasurableSingletonClass δ] [MeasurableSingletonClass ε]
    (μ : PMF α) (ν : PMF β) (f : α → γ) (g : β → δ)
    (h : γ × δ → ε) :
    (independentProd (μ.map f) (ν.map g)).map h =
      (independentProd μ ν).map (h ∘ Prod.map f g) := by
  rw [← independentProd_map_map, PMF.map_comp]

/-- Independent products preserve mixtures in their left factor. -/
lemma independentProd_bind_left {ι α β : Type*} [Fintype α] [Fintype β]
    (τ : PMF ι) (μ : ι → PMF α) (ν : PMF β) :
    independentProd (τ.bind μ) ν = τ.bind (fun i => independentProd (μ i) ν) := by
  apply PMF.ext
  rintro ⟨a, b⟩
  simp only [independentProd_apply, PMF.bind_apply]
  rw [← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro i
  exact mul_assoc _ _ _


/-- Split a finite independent product of pairs into a pair of independent products. -/
lemma independentPi_split {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : ι → PMF α) (ν : ι → PMF β) :
    (independentPi (fun i => independentProd (μ i) (ν i))).map
      (MeasurableEquiv.arrowProdEquivProdArrow α β ι) =
      independentProd (independentPi μ) (independentPi ν) := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map (MeasurableEquiv.arrowProdEquivProdArrow α β ι)
      (independentPi (fun i => independentProd (μ i) (ν i)))
      (MeasurableEquiv.measurable _), independentPi_toMeasure,
    independentProd_toMeasure_eq, independentPi_toMeasure, independentPi_toMeasure]
  simp_rw [independentProd_toMeasure_eq]
  exact (measurePreserving_arrowProdEquivProdArrow α β ι
    (fun i => (μ i).toMeasure) (fun i => (ν i).toMeasure)).map_eq

/-- Cross the two halves of a product of four spaces. -/
def crossRearrange {α β γ δ : Type*} (z : (α × β) × (γ × δ)) :
    (γ × α) × (δ × β) := ((z.2.1, z.1.1), (z.2.2, z.1.2))

/-- The corresponding reassociation/interchange map for independent product measures. -/
lemma map_crossRearrange {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ) (σ : Measure δ)
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite σ] :
    Measure.map crossRearrange ((μ.prod ν).prod (ρ.prod σ)) =
      (ρ.prod μ).prod (σ.prod ν) := by
  have h₁ := measurePreserving_prodAssoc μ ν (ρ.prod σ)
  have h₂ := (MeasurePreserving.id μ).prod
    ((measurePreserving_prodAssoc ν ρ σ).symm MeasurableEquiv.prodAssoc)
  have h₃ := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := ρ)).prod (MeasurePreserving.id σ))
  have h₄ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ρ ν σ)
  have h₅ := (measurePreserving_prodAssoc μ ρ (ν.prod σ)).symm
    MeasurableEquiv.prodAssoc
  have h₆ := (Measure.measurePreserving_swap (μ := μ) (ν := ρ)).prod
    (Measure.measurePreserving_swap (μ := ν) (ν := σ))
  have hc := h₆.comp (h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁))))
  have heq :
      (Prod.map Prod.swap Prod.swap ∘ MeasurableEquiv.prodAssoc.symm ∘
        Prod.map id MeasurableEquiv.prodAssoc ∘
          Prod.map id (Prod.map Prod.swap id) ∘
            Prod.map id MeasurableEquiv.prodAssoc.symm ∘ MeasurableEquiv.prodAssoc) =
        (crossRearrange : (α × β) × (γ × δ) → (γ × α) × (δ × β)) := by
    funext z
    rcases z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rfl
  rw [heq] at hc
  exact hc.map_eq

/-- PMF form of the four-factor cross-reassociation. -/
lemma independentProd_crossRearrange {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] [MeasurableSingletonClass δ]
    (μ : PMF α) (ν : PMF β) (ρ : PMF γ) (σ : PMF δ) :
    (independentProd (independentProd μ ν) (independentProd ρ σ)).map crossRearrange =
      independentProd (independentProd ρ μ) (independentProd σ ν) := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map crossRearrange
      (independentProd (independentProd μ ν) (independentProd ρ σ)) (by fun_prop),
    independentProd_toMeasure_eq, independentProd_toMeasure_eq,
    independentProd_toMeasure_eq, independentProd_toMeasure_eq,
    independentProd_toMeasure_eq, independentProd_toMeasure_eq]
  exact map_crossRearrange μ.toMeasure ν.toMeasure ρ.toMeasure σ.toMeasure


/-- Specialization in which only the first factor is mapped. -/
lemma independentProd_map_prodMap_left_id {α β γ ε : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype ε]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace ε]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] [MeasurableSingletonClass ε]
    (μ : PMF α) (ν : PMF β) (f : α → γ) (h : γ × β → ε) :
    (independentProd (μ.map f) ν).map h =
      (independentProd μ ν).map (h ∘ Prod.map f id) := by
  have hmap := independentProd_map_prodMap μ ν f id h
  rw [PMF.map_id] at hmap
  exact hmap

/-- The normalized free one-edge law used in every left coordinate. -/
noncomputable def oneEdgeLaw : PMF interiorG.Configuration :=
  interiorG.fkPMF (q := 1 / 2) (p := 1 / 2)
    (by norm_num) (by norm_num) interiorG.freeBoundary

/-- Two independent samples of the same normalized one-edge law. -/
abbrev LeftPair := interiorG.Configuration × interiorG.Configuration

noncomputable def leftPairLaw : PMF LeftPair :=
  independentProd oneEdgeLaw oneEdgeLaw

/-- The countable common left-coordinate space. -/
abbrev LeftInfinite := ℕ → LeftPair

/-- Two exterior samples and their shared latent bit. -/
abbrev RightPair := latentRightG.Configuration × latentRightG.Configuration
abbrev Base := Bool × RightPair

noncomputable def boundaryRightLaw (ζ : latentRightG.BoundaryPartition) :
    PMF latentRightG.Configuration :=
  latentRightG.fkPMF (q := 1 / 2) (p := 1 / 2)
    (by norm_num) (by norm_num) ζ

noncomputable def rightFirstLaw (b : Bool) : PMF latentRightG.Configuration :=
  boundaryRightLaw (firstRightBoundary b)

noncomputable def rightSecondLaw (b : Bool) : PMF latentRightG.Configuration :=
  boundaryRightLaw (secondRightBoundary b)

/-- The finite latent/exterior block, with the exact original conditional laws. -/
noncomputable def baseLaw : PMF Base :=
  latentLaw.bind (fun b => (independentProd (rightFirstLaw b) (rightSecondLaw b)).map
    (Prod.mk b))

/-- One fixed probability space carrying every finite number of left components. -/
noncomputable def commonMeasure : Measure (Base × LeftInfinite) :=
  baseLaw.toMeasure.prod (Measure.infinitePi (fun _ : ℕ => leftPairLaw.toMeasure))

instance : IsProbabilityMeasure commonMeasure := by
  unfold commonMeasure
  infer_instance

/-- Swap the two samples in every left coordinate, retaining the exterior. -/
def leftSwap : (Base × LeftInfinite) → (Base × LeftInfinite) :=
  Prod.map id (fun x n => Prod.swap (x n))

lemma map_leftPairLaw_swap :
    Measure.map Prod.swap leftPairLaw.toMeasure = leftPairLaw.toMeasure := by
  unfold leftPairLaw
  rw [independentProd_toMeasure_eq]
  exact (Measure.measurePreserving_swap (μ := oneEdgeLaw.toMeasure)
    (ν := oneEdgeLaw.toMeasure)).map_eq

lemma map_infinite_left_swap :
    Measure.map (fun x : LeftInfinite => fun n => Prod.swap (x n))
      (Measure.infinitePi (fun _ : ℕ => leftPairLaw.toMeasure)) =
      Measure.infinitePi (fun _ : ℕ => leftPairLaw.toMeasure) := by
  rw [Measure.infinitePi_map_pi]
  · simp only [map_leftPairLaw_swap]
  · exact fun _ => measurable_swap

/-- The full infinite left swap preserves the common product/mixed law. -/
theorem measurePreserving_leftSwap :
    MeasurePreserving leftSwap commonMeasure commonMeasure := by
  refine ⟨?_, ?_⟩
  · exact measurable_id.prodMap (measurable_pi_lambda fun n =>
      measurable_swap.comp (measurable_pi_apply n))
  · unfold commonMeasure leftSwap
    rw [← Measure.map_prod_map]
    · rw [Measure.map_id, map_infinite_left_swap]
    · exact measurable_id
    · exact measurable_pi_lambda fun n =>
        measurable_swap.comp (measurable_pi_apply n)


/-- Both samples are closed on every edge of a one-edge left component. -/
def closedPairEvent : Set LeftPair :=
  {u | ∀ e, u.1 e = false ∧ u.2 e = false}

lemma closedPairEvent_eq :
    closedPairEvent = {interiorG.allClosed} ×ˢ {interiorG.allClosed} := by
  ext u
  simp only [closedPairEvent, Set.mem_setOf_eq, Set.mem_prod, Set.mem_singleton_iff]
  constructor
  · intro hu
    constructor
    · funext e
      exact (hu e).1
    · funext e
      exact (hu e).2
  · rintro ⟨hu, hv⟩ e
    exact ⟨congrFun hu e, congrFun hv e⟩

lemma measurableSet_closedPairEvent : MeasurableSet closedPairEvent := by
  rw [closedPairEvent_eq]
  exact (measurableSet_singleton _).prod (measurableSet_singleton _)

/-- Exact all-closed mass of a left coordinate for both independent samples. -/
theorem leftPairLaw_closed_mass :
    leftPairLaw.toMeasure closedPairEvent = ((1 / 9 : NNReal) : ℝ≥0∞) := by
  unfold leftPairLaw
  rw [closedPairEvent_eq, independentProd_toMeasure_eq, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change (oneEdgeLaw interiorG.allClosed) * (oneEdgeLaw interiorG.allClosed) = _
  unfold oneEdgeLaw
  rw [NonexchangeableFinite.TwoEdgeFK.Numeric.oneEdge_free_allClosed_mass_half]
  congr 1
  exact_mod_cast (show (1 / 3 : NNReal) * (1 / 3) = 1 / 9 by norm_num)

/-- Some dominant left bit is open in one component. -/
def PairOpen (u : LeftPair) : Prop :=
  ∃ e, dominant u.1 u.2 e = true

lemma pairOpen_iff_not_closed (u : LeftPair) : PairOpen u ↔ u ∉ closedPairEvent := by
  constructor
  · rintro ⟨e, he⟩ hu
    have h := hu e
    simp [dominant, h.1, h.2] at he
  · intro hu
    simp only [closedPairEvent, Set.mem_setOf_eq, not_forall, not_and] at hu
    obtain ⟨e, he⟩ := hu
    cases h₁ : u.1 e <;> cases h₂ : u.2 e
    · simp [h₁, h₂] at he
    · exact ⟨e, by simp [dominant, h₁, h₂]⟩
    · exact ⟨e, by simp [dominant, h₁, h₂]⟩
    · exact ⟨e, by simp [dominant, h₁, h₂]⟩

lemma pairOpen_swap (u : LeftPair) : PairOpen (Prod.swap u) ↔ PairOpen u := by
  unfold PairOpen dominant
  simp only [Prod.swap_prod_mk]
  constructor <;> rintro ⟨e, he⟩ <;> exact ⟨e, by simpa [Bool.or_comm] using he⟩

/-- Failure of enclosure using only the first `n` left components. -/
def finiteNonenclosed (n : ℕ) : Set (Base × LeftInfinite) :=
  {z | ∀ k, k < n → z.2 k ∈ closedPairEvent}

lemma finiteNonenclosed_eq (n : ℕ) :
    finiteNonenclosed n = Set.univ ×ˢ
      ((Finset.range n : Set ℕ).pi (fun _ => closedPairEvent)) := by
  ext z
  simp [finiteNonenclosed, Finset.mem_range]

lemma measurableSet_finiteNonenclosed (n : ℕ) : MeasurableSet (finiteNonenclosed n) := by
  rw [finiteNonenclosed_eq]
  exact MeasurableSet.univ.prod (MeasurableSet.pi (Finset.countable_toSet _)
    (fun _ _ => measurableSet_closedPairEvent))

/-- Every finite-prefix residual has exactly the old geometric mass. -/
theorem commonMeasure_finiteNonenclosed (n : ℕ) :
    commonMeasure (finiteNonenclosed n) = ((1 / 9 : NNReal) : ℝ≥0∞) ^ n := by
  rw [finiteNonenclosed_eq, commonMeasure, Measure.prod_prod, measure_univ, one_mul,
    Measure.infinitePi_pi]
  · rw [Finset.prod_const, Finset.card_range, leftPairLaw_closed_mass]
  · exact fun _ _ => measurableSet_closedPairEvent

lemma antitone_finiteNonenclosed : Antitone finiteNonenclosed := by
  intro m n hmn z hz k hk
  exact hz k (lt_of_lt_of_le hk hmn)

/-- The event that some finite left component has an open dominant bit. -/
def AnyOpen (z : Base × LeftInfinite) : Prop := ∃ n, PairOpen (z.2 n)

def anyOpenEvent : Set (Base × LeftInfinite) := {z | AnyOpen z}

lemma anyOpenEvent_eq_iUnion : anyOpenEvent = ⋃ n, {z | PairOpen (z.2 n)} := by
  ext z
  simp [anyOpenEvent, AnyOpen]

lemma measurableSet_pairOpen_eval (n : ℕ) : MeasurableSet {z : Base × LeftInfinite | PairOpen (z.2 n)} := by
  have hm : Measurable (fun z : Base × LeftInfinite => z.2 n) :=
    (measurable_pi_apply n).comp measurable_snd
  have heq : {z : Base × LeftInfinite | PairOpen (z.2 n)} =
      (fun z : Base × LeftInfinite => z.2 n) ⁻¹' closedPairEventᶜ := by
    ext z
    simp [pairOpen_iff_not_closed]
  rw [heq]
  exact measurableSet_closedPairEvent.compl.preimage hm

lemma measurableSet_anyOpenEvent : MeasurableSet anyOpenEvent := by
  rw [anyOpenEvent_eq_iUnion]
  exact MeasurableSet.iUnion measurableSet_pairOpen_eval

lemma anyOpen_leftSwap (z : Base × LeftInfinite) : AnyOpen z ↔ AnyOpen (leftSwap z) := by
  unfold AnyOpen leftSwap Prod.map
  simp only [id_eq]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, (pairOpen_swap (z.2 n)).mpr hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (pairOpen_swap (z.2 n)).mp hn⟩

/-- Apply the infinite left interchange exactly on the any-open event. -/
def anyOpenSwap : (Base × LeftInfinite) → (Base × LeftInfinite) :=
  fun z => if z ∈ anyOpenEvent then leftSwap z else z

/-- The genuine infinite interchange preserves the actual common product/mixed law. -/
theorem measurePreserving_anyOpenSwap :
    MeasurePreserving anyOpenSwap commonMeasure commonMeasure := by
  apply measurePreserving_ite_of_invariant commonMeasure leftSwap anyOpenEvent
    measurePreserving_leftSwap measurableSet_anyOpenEvent
  intro z
  exact anyOpen_leftSwap z

/-- All finite residuals have null intersection on the fixed coordinate space. -/
theorem commonMeasure_iInter_finiteNonenclosed :
    commonMeasure (⋂ n, finiteNonenclosed n) = 0 := by
  have hlim := tendsto_measure_iInter_atTop (μ := commonMeasure)
    (s := finiteNonenclosed) (fun n => (measurableSet_finiteNonenclosed n).nullMeasurableSet)
    antitone_finiteNonenclosed ⟨0, measure_ne_top _ _⟩
  have hpow : Tendsto (fun n : ℕ => ((1 / 9 : NNReal) : ℝ≥0∞) ^ n) atTop (𝓝 0) := by
    exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (show ((1 / 9 : NNReal) : ℝ≥0∞) < 1 by norm_num)
  have hlim' : Tendsto (fun n : ℕ => ((1 / 9 : NNReal) : ℝ≥0∞) ^ n) atTop
      (𝓝 (commonMeasure (⋂ n, finiteNonenclosed n))) := by
    apply hlim.congr'
    filter_upwards [] with n
    exact commonMeasure_finiteNonenclosed n
  exact tendsto_nhds_unique hlim' hpow



/-- Index the first `n` natural-number coordinates by `Fin n`. -/
def finRangeEquiv (n : ℕ) : Fin n ≃ (Finset.range n : Set ℕ) where
  toFun i := ⟨i.1, Finset.mem_range.mpr i.2⟩
  invFun i := ⟨i.1, Finset.mem_range.mp i.2⟩
  left_inv i := by apply Fin.ext; rfl
  right_inv i := by apply Subtype.ext; rfl

/-- Finite left-prefix restriction to the public `Fin n` component indexing. -/
def leftPrefix (n : ℕ) : LeftInfinite → (Fin n → LeftPair) :=
  fun x i => x i.1

/-- The finite marginal restriction through the `range n` coordinate set. -/
def leftPrefixFactor (n : ℕ) : LeftInfinite → (Fin n → LeftPair) :=
  (MeasurableEquiv.piCongrLeft (fun _ : (Finset.range n : Set ℕ) => LeftPair)
    (finRangeEquiv n)).symm ∘
    (Finset.range n).restrict

lemma leftPrefixFactor_apply (n : ℕ) (x : LeftInfinite) : leftPrefixFactor n x = leftPrefix n x := by
  funext i
  change (Equiv.piCongrLeft (fun _ : (Finset.range n : Set ℕ) => LeftPair)
    (finRangeEquiv n)).symm
    ((Finset.range n).restrict x) i = x i.1
  rw [Equiv.piCongrLeft_symm_apply]
  rfl

lemma leftPrefixFactor_eq (n : ℕ) : leftPrefixFactor n = leftPrefix n := by
  funext x
  exact leftPrefixFactor_apply n x

lemma measurable_leftPrefix (n : ℕ) : Measurable (leftPrefix n) := by
  exact Measurable.of_eval fun i => (measurable_pi_apply i.1)

lemma map_infinitePi_leftPrefix (n : ℕ) :
    Measure.map (leftPrefix n) (Measure.infinitePi (fun _ : ℕ => leftPairLaw.toMeasure)) =
      Measure.pi (fun _ : Fin n => leftPairLaw.toMeasure) := by
  rw [← leftPrefixFactor_eq]
  let e := MeasurableEquiv.piCongrLeft
    (fun _ : (Finset.range n : Set ℕ) => LeftPair) (finRangeEquiv n)
  have hcomp :
      Measure.map (leftPrefixFactor n)
        (Measure.infinitePi (fun _ : ℕ => leftPairLaw.toMeasure)) =
      Measure.map e.symm (Measure.map (Finset.range n).restrict
        (Measure.infinitePi (fun _ : ℕ => leftPairLaw.toMeasure))) := by
    unfold leftPrefixFactor
    exact (Measure.map_map e.symm.measurable (Finset.measurable_restrict _)).symm
  rw [hcomp, Measure.infinitePi_map_restrict]
  exact (measurePreserving_piCongrLeft
    (fun _ : (Finset.range n : Set ℕ) => leftPairLaw.toMeasure) (finRangeEquiv n)).symm.map_eq

/-- The raw latent, right-pair, and finite-left-pair marginal. -/
def finiteDecomposition (n : ℕ) : (Base × LeftInfinite) →
    (Base × (Fin n → LeftPair)) := Prod.map id (leftPrefix n)

/-- Its exact finite product law. -/
theorem map_commonMeasure_finiteDecomposition (n : ℕ) :
    Measure.map (finiteDecomposition n) commonMeasure =
      baseLaw.toMeasure.prod (Measure.pi (fun _ : Fin n => leftPairLaw.toMeasure)) := by
  unfold finiteDecomposition commonMeasure
  rw [← Measure.map_prod_map baseLaw.toMeasure
    (Measure.infinitePi (fun _ : ℕ => leftPairLaw.toMeasure)) measurable_id
    (measurable_leftPrefix n), Measure.map_id, map_infinitePi_leftPrefix]



/-- One independent free left configuration for each candidate index. -/
abbrev LeftConfigurationFamily (n : ℕ) := Fin n → interiorG.Configuration

noncomputable def leftCandidateLaw (n : ℕ) : PMF (LeftConfigurationFamily n) :=
  independentPi (fun _ : Fin n => oneEdgeLaw)

/-- Glue one free left family to one right configuration. -/
def candidateGlue {n : ℕ} (z : LeftConfigurationFamily n × latentRightG.Configuration) :
    (repeatedAmbientG n).Configuration :=
  joinConfig (joinPiConfig z.1) z.2

/-- Split the two samples in every left component, then cross-associate right
and left coordinates in candidate order. -/
def splitAndCross (n : ℕ) :
    (RightPair × (Fin n → LeftPair)) →
      ((LeftConfigurationFamily n × latentRightG.Configuration) ×
        (LeftConfigurationFamily n × latentRightG.Configuration)) :=
  crossRearrange ∘ Prod.map id (MeasurableEquiv.arrowProdEquivProdArrow
    interiorG.Configuration interiorG.Configuration (Fin n))

lemma map_splitAndCross (n : ℕ) (b : Bool) :
    (independentProd (independentProd (rightFirstLaw b) (rightSecondLaw b))
      (independentPi (fun _ : Fin n => leftPairLaw))).map (splitAndCross n) =
    independentProd
      (independentProd (leftCandidateLaw n) (rightFirstLaw b))
      (independentProd (leftCandidateLaw n) (rightSecondLaw b)) := by
  unfold splitAndCross
  rw [← PMF.map_comp, independentProd_map_map, PMF.map_id]
  change (independentProd (independentProd (rightFirstLaw b) (rightSecondLaw b))
    ((independentPi (fun _ : Fin n => leftPairLaw)).map
      (MeasurableEquiv.arrowProdEquivProdArrow _ _ _))).map crossRearrange = _
  unfold leftPairLaw
  rw [independentPi_split]
  unfold leftCandidateLaw
  exact independentProd_crossRearrange (rightFirstLaw b) (rightSecondLaw b)
    (independentPi (fun _ : Fin n => oneEdgeLaw))
    (independentPi (fun _ : Fin n => oneEdgeLaw))

/-- Gluing independent right/left configurations gives the normalized FK candidate. -/
lemma map_candidateGlue (n : ℕ) (ζ : latentRightG.BoundaryPartition) :
    (independentProd (leftCandidateLaw n) (boundaryRightLaw ζ)).map candidateGlue =
      (repeatedAmbientG n).fkPMF (q := 1 / 2) (p := 1 / 2)
        (by norm_num) (by norm_num) (sumBoundary (repeatedLeftG n).freeBoundary ζ) := by
  unfold candidateGlue leftCandidateLaw boundaryRightLaw
  change (independentProd (independentPi (fun _ : Fin n => oneEdgeLaw))
    (latentRightG.fkPMF (q := 1 / 2) (p := 1 / 2) (by norm_num) (by norm_num) ζ)).map
    ((fun z => joinConfig z.1 z.2) ∘ Prod.map joinPiConfig id) = _
  rw [← PMF.map_comp, independentProd_map_map]
  change (independentProd
    ((independentPi (fun _ : Fin n => oneEdgeLaw)).map joinPiConfig) ((latentRightG.fkPMF (q := 1 / 2) (p := 1 / 2)
      (by norm_num) (by norm_num) ζ).map id)).map
      (fun z => joinConfig z.1 z.2) = _
  rw [PMF.map_id]
  change (independentProd
    ((independentPi (fun _ : Fin n => interiorG.fkPMF (q := 1 / 2) (p := 1 / 2)
      (by norm_num) (by norm_num) interiorG.freeBoundary)).map joinPiConfig)
    (latentRightG.fkPMF (q := 1 / 2) (p := 1 / 2) (by norm_num) (by norm_num) ζ)).map
        (fun z => joinConfig z.1 z.2) = _
  have hleft :
      (independentPi (fun _ : Fin n => interiorG.fkPMF (q := 1 / 2) (p := 1 / 2)
        (by norm_num) (by norm_num) interiorG.freeBoundary)).map joinPiConfig =
      (sigmaDisjointSum (fun _ : Fin n => interiorG)).fkPMF (q := 1 / 2) (p := 1 / 2)
        (by norm_num) (by norm_num) (sigmaDisjointSum (fun _ : Fin n => interiorG)).freeBoundary :=
    by
      convert map_joinPiConfig_independentPi (q := 1 / 2) (p := 1 / 2)
        (fun _ : Fin n => interiorG) (by norm_num) (by norm_num) using 1
      congr 2
  rw [hleft]
  convert map_join_independentProd_eq_fkPMF_disjointSum
    (sigmaDisjointSum (fun _ : Fin n => interiorG)) latentRightG
    (q := 1 / 2) (p := 1 / 2) (by norm_num) (by norm_num)
    (sigmaDisjointSum (fun _ : Fin n => interiorG)).freeBoundary ζ using 1

/-- The second normalized FK factorization, with its wired exterior convention. -/
lemma map_candidateGlue_first (n : ℕ) (b : Bool) :
    (independentProd (leftCandidateLaw n) (rightFirstLaw b)).map candidateGlue =
      repeatedFirstLaw n b := by
  unfold repeatedFirstLaw rightFirstLaw
  exact map_candidateGlue n (firstRightBoundary b)

lemma map_candidateGlue_second (n : ℕ) (b : Bool) :
    (independentProd (leftCandidateLaw n) (rightSecondLaw b)).map candidateGlue =
      repeatedSecondLaw n b := by
  unfold repeatedSecondLaw rightSecondLaw
  exact map_candidateGlue n (secondRightBoundary b)

/-- Build the public ordered candidate/dominant triple conditionally on the latent bit. -/
def conditionalTriple (n : ℕ) (b : Bool) :
    (RightPair × (Fin n → LeftPair)) → Triple (repeatedAmbientG n).Edge :=
  fromPair ∘ Prod.map (candidateGlue (n := n)) (candidateGlue (n := n)) ∘
    splitAndCross n

lemma map_conditionalTriple (n : ℕ) (b : Bool) :
    (independentProd (independentProd (rightFirstLaw b) (rightSecondLaw b))
      (independentPi (fun _ : Fin n => leftPairLaw))).map (conditionalTriple n b) =
      repeatedComponentLaw n b := by
  unfold conditionalTriple
  rw [← PMF.map_comp, ← PMF.map_comp, map_splitAndCross, independentProd_map_map,
    map_candidateGlue_first, map_candidateGlue_second]
  rfl



/-- The full finite decomposition, including the latent bit and right pair. -/
noncomputable def finiteDecompositionLaw (n : ℕ) :
    PMF (Base × (Fin n → LeftPair)) :=
  independentProd baseLaw (independentPi (fun _ : Fin n => leftPairLaw))

/-- Actual candidate/dominant triple assembled from the normalized finite coordinates. -/
def finiteStageTriple (n : ℕ) :
    (Base × (Fin n → LeftPair)) → Triple (repeatedAmbientG n).Edge :=
  fun z => conditionalTriple n z.1.1 (z.1.2, z.2)

lemma map_finiteStageTriple_finiteDecompositionLaw (n : ℕ) :
    (finiteDecompositionLaw n).map (finiteStageTriple n) = repeatedMixedLaw n := by
  unfold finiteDecompositionLaw baseLaw repeatedMixedLaw
  rw [independentProd_bind_left, PMF.map_bind]
  congr 1
  funext b
  rw [independentProd_map_prodMap_left_id]
  exact map_conditionalTriple n b

lemma finiteDecompositionLaw_toMeasure (n : ℕ) :
    (finiteDecompositionLaw n).toMeasure =
      baseLaw.toMeasure.prod (Measure.pi (fun _ : Fin n => leftPairLaw.toMeasure)) := by
  rw [finiteDecompositionLaw, independentProd_toMeasure_eq, independentPi_toMeasure]

/-- Common-space transport to the published finite repeated graph. -/
def stageTransport (n : ℕ) : (Base × LeftInfinite) → Triple (repeatedAmbientG n).Edge :=
  finiteStageTriple n ∘ finiteDecomposition n

lemma measurable_finiteDecomposition (n : ℕ) : Measurable (finiteDecomposition n) :=
  measurable_id.prodMap (measurable_leftPrefix n)

lemma measurable_stageTransport (n : ℕ) : Measurable (stageTransport n) :=
  (measurable_of_finite _).comp (measurable_finiteDecomposition n)

/-- Every published normalized mixed FK stage is an exact marginal of one fixed measure. -/
theorem map_commonMeasure_stageTransport (n : ℕ) :
    Measure.map (stageTransport n) commonMeasure = (repeatedMixedLaw n).toMeasure := by
  unfold stageTransport
  rw [← Measure.map_map (measurable_of_finite _) (measurable_finiteDecomposition n),
    map_commonMeasure_finiteDecomposition, ← finiteDecompositionLaw_toMeasure,
    PMF.toMeasure_map _ _ (measurable_of_finite _),
    map_finiteStageTriple_finiteDecompositionLaw]



/-- Infinite configurations of one candidate (rather than a pair of candidates). -/
abbrev CandidateInfinite := ℕ → interiorG.Configuration

/-- The infinite first and second candidate configurations. -/
def firstCandidate (z : Base × LeftInfinite) : CandidateInfinite := fun n => (z.2 n).1
def secondCandidate (z : Base × LeftInfinite) : CandidateInfinite := fun n => (z.2 n).2

lemma measurable_firstCandidate : Measurable firstCandidate := by
  refine Measurable.of_eval fun n => ?_
  change Measurable (fun z : Base × LeftInfinite => (z.2 n).1)
  exact measurable_fst.comp ((measurable_pi_apply n).comp measurable_snd)

lemma measurable_secondCandidate : Measurable secondCandidate := by
  refine Measurable.of_eval fun n => ?_
  change Measurable (fun z : Base × LeftInfinite => (z.2 n).2)
  exact measurable_snd.comp ((measurable_pi_apply n).comp measurable_snd)

lemma candidates_eq_of_not_anyOpen (z : Base × LeftInfinite) (hz : z ∉ anyOpenEvent) :
    firstCandidate z = secondCandidate z := by
  unfold firstCandidate secondCandidate
  funext n e
  have hn : ¬ PairOpen (z.2 n) := by
    intro h
    exact hz ⟨n, h⟩
  have hc : z.2 n ∈ closedPairEvent := by
    by_contra hnc
    exact hn ((pairOpen_iff_not_closed (z.2 n)).mpr hnc)
  exact (hc e).1.trans (hc e).2.symm

lemma iInter_finiteNonenclosed_eq :
    (⋂ n, finiteNonenclosed n) = anyOpenEventᶜ := by
  ext z
  constructor
  · intro hz hopen
    obtain ⟨n, hn⟩ := hopen
    have hc := Set.mem_iInter.mp hz (n + 1)
    exact (pairOpen_iff_not_closed (z.2 n)).mp hn (hc n (Nat.lt_succ_self n))
  · intro hz
    apply Set.mem_iInter.mpr
    intro n k hk
    by_contra hnc
    exact hz ⟨k, (pairOpen_iff_not_closed (z.2 k)).mpr hnc⟩

/-- The global any-open event has full common-space mass. -/
theorem commonMeasure_anyOpenEvent : commonMeasure anyOpenEvent = 1 := by
  have h := prob_compl_eq_one_sub (μ := commonMeasure) measurableSet_anyOpenEvent.compl
  rw [compl_compl, ← iInter_finiteNonenclosed_eq,
    commonMeasure_iInter_finiteNonenclosed, tsub_zero] at h
  exact h

/-- Geometric residual convergence now takes place on one fixed configuration space. -/
theorem tendsto_commonMeasure_finiteNonenclosed :
    Tendsto (fun n => commonMeasure (finiteNonenclosed n)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => ((1 / 9 : NNReal) : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (show ((1 / 9 : NNReal) : ℝ≥0∞) < 1 by norm_num)
  apply hpow.congr'
  filter_upwards [] with n
  exact (commonMeasure_finiteNonenclosed n).symm

lemma anyOpenSwap_preimage_secondCandidate (A : Set CandidateInfinite) :
    anyOpenSwap ⁻¹' (secondCandidate ⁻¹' A) = firstCandidate ⁻¹' A := by
  ext z
  by_cases hz : z ∈ anyOpenEvent
  · rw [Set.mem_preimage, anyOpenSwap, if_pos hz]
    have h : secondCandidate (leftSwap z) = firstCandidate z := by
      funext n
      rfl
    change secondCandidate (leftSwap z) ∈ A ↔ firstCandidate z ∈ A
    rw [h]
  · rw [Set.mem_preimage, anyOpenSwap, if_neg hz]
    change secondCandidate z ∈ A ↔ firstCandidate z ∈ A
    rw [candidates_eq_of_not_anyOpen z hz]

/-- The gated infinite interchange identifies every candidate-left cylinder exactly. -/
theorem commonMeasure_firstCandidate_preimage_eq_second (A : Set CandidateInfinite)
    (hA : MeasurableSet A) :
    commonMeasure (firstCandidate ⁻¹' A) = commonMeasure (secondCandidate ⁻¹' A) := by
  rw [← anyOpenSwap_preimage_secondCandidate (A := A),
    ← Measure.map_apply measurePreserving_anyOpenSwap.measurable
      (hA.preimage measurable_secondCandidate), measurePreserving_anyOpenSwap.map_eq]

/-- The actual two infinite candidate-left laws agree on the fixed common space. -/
theorem map_commonMeasure_firstCandidate_eq_second :
    Measure.map firstCandidate commonMeasure = Measure.map secondCandidate commonMeasure := by
  ext A hA
  rw [Measure.map_apply measurable_firstCandidate hA,
    Measure.map_apply measurable_secondCandidate hA,
    commonMeasure_firstCandidate_preimage_eq_second A hA]


end FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective

#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.measurePreserving_anyOpenSwap
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.commonMeasure_finiteNonenclosed
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.commonMeasure_iInter_finiteNonenclosed
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.map_commonMeasure_stageTransport
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.tendsto_commonMeasure_finiteNonenclosed
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.commonMeasure_anyOpenEvent
#print axioms FKLimit.JointStoppedKernel.QuantitativeStopped.RepeatedOpenProjective.map_commonMeasure_firstCandidate_eq_second
