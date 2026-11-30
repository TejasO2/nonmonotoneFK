import FK.StrongUniqueness
import FK.ConditionallyIndependentOrderedCoupling
import FK.JointStoppedKernel

/-!
# Disagreement clusters below a common nonpercolating dominant

If `ω₁,ω₂ ≤ η`, every edge on which `ω₁` and `ω₂` disagree is open in `η`.
Consequently a disagreement walk is an open walk in `η`. In particular, when
`η` is nonpercolating, all disagreement clusters are finite. This module proves
that fact configurationwise and almost surely for ordered-triple couplings.

The second component exchanges the lower configurations on a finite edge region.
It preserves the dominant and upper order. On a sealed pair (agreement outside
the region), it is the ordinary exchange of the candidates and transports first-
candidate events to second-candidate events. Measure preservation of this
interchange is kept as an explicit hypothesis; finite disagreement clusters do
not imply it or DLR uniqueness.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators

noncomputable section

namespace FK.Disagreement

open FK CurvatureVariance.Infra.Percolation

universe u v

variable {V : Type u} {G : SimpleGraph V}

/-- The Boolean configuration which is open exactly where two configurations
 differ. -/
def config (ω ξ : G.edgeSet → Bool) : G.edgeSet → Bool :=
  fun e ↦ decide (ω e ≠ ξ e)

@[simp] lemma config_apply (ω ξ : G.edgeSet → Bool) (e : G.edgeSet) :
    config ω ξ e = decide (ω e ≠ ξ e) := rfl

lemma config_eq_true_iff (ω ξ : G.edgeSet → Bool) (e : G.edgeSet) :
    config ω ξ e = true ↔ ω e ≠ ξ e := by
  simp [config]

lemma config_eq_false_iff (ω ξ : G.edgeSet → Bool) (e : G.edgeSet) :
    config ω ξ e = false ↔ ω e = ξ e := by
  simp [config]

lemma config_comm (ω ξ : G.edgeSet → Bool) : config ω ξ = config ξ ω := by
  funext e
  simp only [config]
  exact decide_eq_decide.mpr ne_comm

lemma config_le_of_le_of_le {ω ξ η : G.edgeSet → Bool}
    (hωη : ω ≤ η) (hξη : ξ ≤ η) : config ω ξ ≤ η := by
  intro e
  have hω := hωη e
  have hξ := hξη e
  cases a : ω e <;> cases b : ξ e <;> cases c : η e <;>
    simp_all [config]

/-- Vertices joined by a walk all of whose edges are disagreements. -/
abbrev Connected (G : SimpleGraph V) (ω ξ : G.edgeSet → Bool) (u : V) :
    V → Prop := OpenConnected G (config ω ξ) Set.univ u

lemma connected_mono_config {ω ξ η : G.edgeSet → Bool}
    (hωη : ω ≤ η) (hξη : ξ ≤ η) {u v : V}
    (h : Connected G ω ξ u v) : OpenConnected G η Set.univ u v :=
  h.mono_config (config_le_of_le_of_le hωη hξη)

/-- Every disagreement open walk is a genuine open walk in any common upper
 configuration. -/
theorem isOpenIn_upper_of_disagreement {ω ξ η : G.edgeSet → Bool}
    (hωη : ω ≤ η) (hξη : ξ ≤ η) {u v : V} (p : G.Walk u v)
    (hp : IsOpenIn (config ω ξ) Set.univ p) : IsOpenIn η Set.univ p :=
  hp.mono_config (config_le_of_le_of_le hωη hξη)

/-- **Configurationwise disagreement percolation.** A nonpercolating common
 upper configuration has finite upper open clusters, hence finite disagreement
 clusters for every ordered pair below it. -/
theorem finite_cluster_of_nonPercolating {ω ξ η : G.edgeSet → Bool}
    (hη : η ∈ FK.NonPercolating G) (hωη : ω ≤ η) (hξη : ξ ≤ η) (o : V) :
    {x | Connected G ω ξ o x}.Finite := by
  apply (hη o).subset
  intro x hx
  exact connected_mono_config hωη hξη hx

/-- Existence of an ordered triple whose disagreement clusters are almost
 surely all finite. Exact marginals and upper-order support are retained. -/
theorem exists_orderedTriple_ae_finite_clusters
    [Countable V] [Countable G.edgeSet]
    {μ₁ μ₂ ρ : ProbabilityMeasure (G.edgeSet → Bool)}
    (hγ : FKLimit.HasOrderedTriple μ₁ μ₂ ρ)
    (hρ : ∀ᵐ η ∂(ρ : Measure (G.edgeSet → Bool)), η ∈ FK.NonPercolating G) :
    ∃ γ : ProbabilityMeasure ((G.edgeSet → Bool) × (G.edgeSet → Bool) ×
      (G.edgeSet → Bool)),
      γ.map (fun z ↦ z.1) = μ₁ ∧ γ.map (fun z ↦ z.2.1) = μ₂ ∧
      γ.map (fun z ↦ z.2.2) = ρ ∧
      (∀ᵐ z ∂(γ : Measure ((G.edgeSet → Bool) × (G.edgeSet → Bool) ×
        (G.edgeSet → Bool))), z.1 ≤ z.2.2) ∧
      (∀ᵐ z ∂(γ : Measure ((G.edgeSet → Bool) × (G.edgeSet → Bool) ×
        (G.edgeSet → Bool))), z.2.1 ≤ z.2.2) ∧
      ∀ᵐ z ∂(γ : Measure ((G.edgeSet → Bool) × (G.edgeSet → Bool) ×
        (G.edgeSet → Bool))), ∀ o, {x | Connected G z.1 z.2.1 o x}.Finite := by
  classical
  obtain ⟨γ, hm₁, hm₂, hm₃, ho₁, ho₂⟩ := hγ
  refine ⟨γ, hm₁, hm₂, hm₃, ho₁, ho₂, ?_⟩
  have hm₃' : (γ : Measure ((G.edgeSet → Bool) × (G.edgeSet → Bool) ×
      (G.edgeSet → Bool))).map (fun z ↦ z.2.2) =
      (ρ : Measure (G.edgeSet → Bool)) := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg Subtype.val hm₃
  have hqmp : QuasiMeasurePreserving
      (fun z : (G.edgeSet → Bool) × (G.edgeSet → Bool) × (G.edgeSet → Bool) ↦ z.2.2)
      (γ : Measure ((G.edgeSet → Bool) × (G.edgeSet → Bool) × (G.edgeSet → Bool)))
      (ρ : Measure (G.edgeSet → Bool)) :=
    ⟨by fun_prop, Measure.absolutelyContinuous_of_le (le_of_eq hm₃')⟩
  have hpush : ∀ᵐ z ∂(γ : Measure ((G.edgeSet → Bool) × (G.edgeSet → Bool) ×
      (G.edgeSet → Bool))), z.2.2 ∈ FK.NonPercolating G :=
    hqmp.tendsto_ae.eventually hρ
  filter_upwards [hpush, ho₁, ho₂] with z hz h₁ h₂
  exact fun o ↦ finite_cluster_of_nonPercolating hz h₁ h₂ o

end FK.Disagreement

namespace FKLimit.JointStoppedKernel

open FK FK.Disagreement

universe w

/-- Exchange the two candidate values on `R`, retaining both configurations on
 its complement and retaining the dominant verbatim. -/
def exchangeInside (R : Finset w) (ω ξ : Configuration w) : Configuration w := by
  classical
  exact fun e ↦ if e ∈ R then ξ e else ω e

/-- The regional interchange on an ordered triple. -/
def swapInside (R : Finset w) : Triple w → Triple w :=
  fun z ↦ (exchangeInside R z.1 z.2.1, exchangeInside R z.2.1 z.1, z.2.2)

@[simp] lemma exchangeInside_apply_of_mem {R : Finset w} {ω ξ : Configuration w}
    {e : w} (he : e ∈ R) : exchangeInside R ω ξ e = ξ e := by
  simp [exchangeInside, he]

@[simp] lemma exchangeInside_apply_of_not_mem {R : Finset w} {ω ξ : Configuration w}
    {e : w} (he : e ∉ R) : exchangeInside R ω ξ e = ω e := by
  simp [exchangeInside, he]

/-- Two candidates are sealed outside `R` when they agree on every
 complementary edge. -/
def SealedOutside (R : Finset w) (z : Triple w) : Prop :=
  ∀ e, e ∉ R → z.1 e = z.2.1 e

lemma sealedOutside_swapInside (R : Finset w) (z : Triple w) :
    SealedOutside R (swapInside R z) ↔ SealedOutside R z := by
  constructor <;> intro h e he
  · have := h e he
    simpa [swapInside, exchangeInside, he] using this
  · have := h e he
    simpa [swapInside, exchangeInside, he] using this

/-- The regional interchange is an involution. -/
lemma swapInside_swapInside (R : Finset w) (z : Triple w) :
    swapInside R (swapInside R z) = z := by
  apply Prod.ext
  · funext e
    by_cases he : e ∈ R <;> simp [swapInside, exchangeInside, he]
  · apply Prod.ext
    · funext e
      by_cases he : e ∈ R <;> simp [swapInside, exchangeInside, he]
    · rfl

/-- The regional interchange as an explicit equivalence. -/
def swapInsideEquiv (R : Finset w) : Triple w ≃ Triple w where
  toFun := swapInside R
  invFun := swapInside R
  left_inv := swapInside_swapInside R
  right_inv := swapInside_swapInside R

lemma exchangeInside_le {R : Finset w} {ω ξ η : Configuration w}
    (hω : ω ≤ η) (hξ : ξ ≤ η) : exchangeInside R ω ξ ≤ η := by
  intro e
  by_cases he : e ∈ R
  · simpa [exchangeInside, he] using hξ e
  · simpa [exchangeInside, he] using hω e

/-- The interchange preserves both upper-order inequalities. -/
lemma swapInside_order (R : Finset w) {z : Triple w}
    (h₁ : z.1 ≤ z.2.2) (h₂ : z.2.1 ≤ z.2.2) :
    (swapInside R z).1 ≤ (swapInside R z).2.2 ∧
      (swapInside R z).2.1 ≤ (swapInside R z).2.2 :=
  ⟨exchangeInside_le h₁ h₂, exchangeInside_le h₂ h₁⟩

/-- On a sealed pair, regional interchange is literally the full exchange of
 the two candidates. -/
lemma swapInside_eq_candidateSwap_of_sealed {R : Finset w} {z : Triple w}
    (hz : SealedOutside R z) :
    swapInside R z = (z.2.1, z.1, z.2.2) := by
  apply Prod.ext
  · funext e
    by_cases he : e ∈ R
    · simp [swapInside, exchangeInside, he]
    · simp [swapInside, exchangeInside, he, hz e he]
  · apply Prod.ext
    · funext e
      by_cases he : e ∈ R
      · simp [swapInside, exchangeInside, he]
      · simp [swapInside, exchangeInside, he, hz e he]
    · rfl

lemma measurable_exchangeInside (R : Finset w) :
    Measurable (fun z : Configuration w × Configuration w ↦ exchangeInside R z.1 z.2) := by
  classical
  apply Measurable.of_eval
  intro e
  by_cases he : e ∈ R
  · simp only [exchangeInside, he, ite_true]
    fun_prop
  · simp only [exchangeInside, he, ite_false]
    fun_prop

lemma measurable_swapInside (R : Finset w) : Measurable (swapInside R) := by
  exact ((measurable_exchangeInside R).comp
      (measurable_fst.prodMk measurable_snd.fst)).prodMk
    (((measurable_exchangeInside R).comp
      (measurable_snd.fst.prodMk measurable_fst)).prodMk measurable_snd.snd)

/-- The disagreement configuration is unchanged by regional interchange. -/
lemma config_swapInside {V : Type*} {G : SimpleGraph V}
    (R : Finset G.edgeSet) (z : Triple G.edgeSet) :
    FK.Disagreement.config (G := G) (swapInside R z).1 (swapInside R z).2.1 =
      FK.Disagreement.config (G := G) z.1 z.2.1 := by
  funext e
  by_cases he : e ∈ R <;>
    simp [FK.Disagreement.config, swapInside, exchangeInside, he, ne_comm]

/-- Exact event transport on a sealed pair. -/
theorem mem_secondEvent_swapInside_iff {R : Finset w} {z : Triple w}
    (hz : SealedOutside R z) (A : Set (Configuration w)) :
    (swapInside R z).2.1 ∈ A ↔ z.1 ∈ A := by
  rw [swapInside_eq_candidateSwap_of_sealed hz]

/-- Same transport with first and second exchanged. -/
theorem mem_firstEvent_swapInside_iff {R : Finset w} {z : Triple w}
    (hz : SealedOutside R z) (A : Set (Configuration w)) :
    (swapInside R z).1 ∈ A ↔ z.2.1 ∈ A := by
  rw [swapInside_eq_candidateSwap_of_sealed hz]

/-- Event transport needs only event support in `R`; the candidates may
 disagree arbitrarily elsewhere. -/
theorem mem_secondEvent_swapInside_of_dependsOn {R : Finset w} (z : Triple w)
    {A : Set (Configuration w)} (hAR : FKLimit.DependsOnCoordinates A R) :
    (swapInside R z).2.1 ∈ A ↔ z.1 ∈ A := by
  apply hAR
  intro e he
  simp [swapInside, exchangeInside, he]

/-- The corresponding first-event transport on the same support hypothesis. -/
theorem mem_firstEvent_swapInside_of_dependsOn {R : Finset w} (z : Triple w)
    {A : Set (Configuration w)} (hAR : FKLimit.DependsOnCoordinates A R) :
    (swapInside R z).1 ∈ A ↔ z.2.1 ∈ A := by
  apply hAR
  intro e he
  simp [swapInside, exchangeInside, he]

/-- **Regional-interchange mass identity.** Measure preservation is an
 explicit hypothesis; sealedness and finite disagreement clusters do not imply it. -/
theorem measureReal_second_eq_first_of_measurePreserving_swapInside
    {R : Finset w} (γ : ProbabilityMeasure (Triple w))
    (hswap : MeasurePreserving (swapInside R) (γ : Measure (Triple w))
      (γ : Measure (Triple w)))
    {A : Set (Configuration w)} (hAR : FKLimit.DependsOnCoordinates A R)
    (hA : MeasurableSet A) :
    (γ : Measure (Triple w)).real (secondEvent A) =
      (γ : Measure (Triple w)).real (firstEvent A) := by
  have hsecond : MeasurableSet (secondEvent A) := hA.preimage measurable_snd.fst
  have hfirst : MeasurableSet (firstEvent A) := hA.preimage measurable_fst
  have hpre : (swapInside R ⁻¹' secondEvent A) =ᵐ[(γ : Measure (Triple w))]
      firstEvent A := by
    exact Filter.Eventually.of_forall fun z ↦
      propext (mem_secondEvent_swapInside_of_dependsOn z hAR)
  have hmeasure : (γ : Measure (Triple w)) (swapInside R ⁻¹' secondEvent A) =
      (γ : Measure (Triple w)) (firstEvent A) := measure_congr hpre
  have hmap : (γ : Measure (Triple w)).map (swapInside R) =
      (γ : Measure (Triple w)) := hswap.map_eq
  have hmapped : (γ : Measure (Triple w)) (secondEvent A) =
      (γ : Measure (Triple w)) (firstEvent A) := by
    calc
      (γ : Measure (Triple w)) (secondEvent A) =
          ((γ : Measure (Triple w)).map (swapInside R)) (secondEvent A) := by rw [hmap]
      _ = (γ : Measure (Triple w)) (swapInside R ⁻¹' secondEvent A) :=
        Measure.map_apply (measurable_swapInside R) hsecond
      _ = (γ : Measure (Triple w)) (firstEvent A) := hmeasure
  exact congrArg ENNReal.toReal hmapped

/-- Marginal form of the regional-interchange identity. -/
theorem measureReal_eq_of_marginals_of_measurePreserving_swapInside
    {R : Finset w} (γ : ProbabilityMeasure (Triple w))
    {μ₁ μ₂ : ProbabilityMeasure (Configuration w)}
    (hm₁ : γ.map (fun z ↦ z.1) = μ₁) (hm₂ : γ.map (fun z ↦ z.2.1) = μ₂)
    (hswap : MeasurePreserving (swapInside R) (γ : Measure (Triple w))
      (γ : Measure (Triple w)))
    {A : Set (Configuration w)} (hAR : FKLimit.DependsOnCoordinates A R)
    (hA : MeasurableSet A) :
    (μ₂ : Measure (Configuration w)).real A = (μ₁ : Measure (Configuration w)).real A := by
  have hm₁' : (γ : Measure (Triple w)).map (fun z ↦ z.1) =
      (μ₁ : Measure (Configuration w)) := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg Subtype.val hm₁
  have hm₂' : (γ : Measure (Triple w)).map (fun z ↦ z.2.1) =
      (μ₂ : Measure (Configuration w)) := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg Subtype.val hm₂
  calc
    (μ₂ : Measure (Configuration w)).real A =
        ((γ : Measure (Triple w)).map (fun z ↦ z.2.1)).real A := by rw [hm₂']
    _ = (γ : Measure (Triple w)).real (secondEvent A) := by
      exact congrArg ENNReal.toReal (Measure.map_apply measurable_snd.fst hA)
    _ = (γ : Measure (Triple w)).real (firstEvent A) :=
      measureReal_second_eq_first_of_measurePreserving_swapInside γ hswap hAR hA
    _ = ((γ : Measure (Triple w)).map (fun z ↦ z.1)).real A := by
      exact (congrArg ENNReal.toReal (Measure.map_apply measurable_fst hA)).symm
    _ = (μ₁ : Measure (Configuration w)).real A := by rw [hm₁']

/-- **Regional exchangeability implies equality of the two marginals.** This
 is the general target for disagreement-cluster coupling constructions. -/
theorem eq_of_regionallyExchangeable
    (γ : ProbabilityMeasure (Triple w))
    {μ₁ μ₂ : ProbabilityMeasure (Configuration w)}
    (hm₁ : γ.map (fun z ↦ z.1) = μ₁) (hm₂ : γ.map (fun z ↦ z.2.1) = μ₂)
    (hswap : ∀ R : Finset w,
      MeasurePreserving (swapInside R) (γ : Measure (Triple w)) (γ : Measure (Triple w))) :
    μ₁ = μ₂ := by
  apply ProbabilityMeasure.toMeasure_injective
  apply FK.InfiniteVolume.measure_eq_of_forall_dependsOn
  intro R A hAR
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  exact (measureReal_eq_of_marginals_of_measurePreserving_swapInside
    γ hm₁ hm₂ (hswap R) hAR hAR.measurableSet).symm

end FKLimit.JointStoppedKernel

namespace FKLimit.JointStoppedKernel.IndependentJoin

open FK

universe w

/-- The independent rate seen at either copy of an edge. -/
def pairRate (r : w → unitInterval) (i : w × Bool) : unitInterval := r i.1

/-- Independent Bernoulli coordinates on two labelled copies of `w`. -/
noncomputable def pairLaw (r : w → unitInterval) :
    ProbabilityMeasure ((w × Bool) → Bool) :=
  bernoulliProduct (pairRate r)

/-- Read the two lower configurations and their pointwise Boolean join from a
 paired configuration. -/
def joinOfPair (z : (w × Bool) → Bool) : Triple w :=
  ((fun e ↦ z (e, false)), (fun e ↦ z (e, true)),
    fun e ↦ z (e, false) || z (e, true))

/-- The independent-product/common-join ordered triple. -/
noncomputable def joinLaw (r : w → unitInterval) : ProbabilityMeasure (Triple w) :=
  (pairLaw r).map joinOfPair

lemma measurable_joinOfPair : Measurable (joinOfPair (w := w)) := by
  have h₁ : Measurable (fun z : (w × Bool) → Bool ↦ fun e ↦ z (e, false)) := by fun_prop
  have h₂ : Measurable (fun z : (w × Bool) → Bool ↦ fun e ↦ z (e, true)) := by fun_prop
  have h₃ : Measurable (fun z : (w × Bool) → Bool ↦
      fun e ↦ z (e, false) || z (e, true)) := by fun_prop
  exact h₁.prodMk (h₂.prodMk h₃)

/-- Exchange the two independent copies at the edges of `R`, doing nothing
 elsewhere. -/
def sideSwap (R : Finset w) (i : w × Bool) : w × Bool := by
  classical
  exact if i.1 ∈ R then (i.1, !i.2) else i

/-- The corresponding index involution. -/
def indexEquiv (R : Finset w) : (w × Bool) ≃ (w × Bool) where
  toFun := sideSwap R
  invFun := sideSwap R
  left_inv := by
    rintro ⟨e, b⟩
    by_cases he : e ∈ R <;> cases b <;> simp [sideSwap, he]
  right_inv := by
    rintro ⟨e, b⟩
    by_cases he : e ∈ R <;> cases b <;> simp [sideSwap, he]

/-- Reindex a paired configuration by a regional side swap. -/
def reindex (R : Finset w) (z : (w × Bool) → Bool) : (w × Bool) → Bool :=
  fun i ↦ z (sideSwap R i)

lemma reindex_eq_piCongrLeft (R : Finset w) :
    reindex R = ⇑(MeasurableEquiv.piCongrLeft (fun _ : w × Bool ↦ Bool) (indexEquiv R)) := by
  funext z i
  simp [reindex, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
    indexEquiv]

lemma measurable_reindex (R : Finset w) : Measurable (reindex (w := w) R) := by
  apply Measurable.of_eval
  intro i
  simpa only [reindex] using measurable_pi_apply (sideSwap R i)

@[simp] lemma pairRate_indexEquiv (r : w → unitInterval) (R : Finset w)
    (i : w × Bool) : pairRate r (indexEquiv R i) = pairRate r i := by
  rcases i with ⟨e, b⟩
  by_cases he : e ∈ R <;> simp [pairRate, indexEquiv, sideSwap, he]

/-- Reindexing by a regional side swap preserves the doubled Bernoulli law. -/
theorem map_indexEquiv_pairLaw (r : w → unitInterval) (R : Finset w) :
    (pairLaw r : Measure ((w × Bool) → Bool)).map (reindex R) =
      (pairLaw r : Measure ((w × Bool) → Bool)) := by
  rw [reindex_eq_piCongrLeft]
  change Measure.map
      (⇑(MeasurableEquiv.piCongrLeft (fun _ : w × Bool ↦ Bool) (indexEquiv R)))
      (Measure.infinitePi fun i ↦ bernoulliMeasure true false (pairRate r i)) =
    Measure.infinitePi fun i ↦ bernoulliMeasure true false (pairRate r i)
  have h := Measure.infinitePi_map_piCongrLeft
    (fun i : w × Bool ↦ bernoulliMeasure true false (pairRate r i)) (indexEquiv R)
  simpa only [pairRate_indexEquiv] using h

/-- Regional side swapping commutes with reading the triple. -/
lemma joinOfPair_indexEquiv (R : Finset w) (z : (w × Bool) → Bool) :
    joinOfPair (reindex R z) = swapInside R (joinOfPair z) := by
  apply Prod.ext
  · funext e
    by_cases he : e ∈ R <;> simp [joinOfPair, reindex, swapInside, exchangeInside,
      sideSwap, he]
  · apply Prod.ext
    · funext e
      by_cases he : e ∈ R <;> simp [joinOfPair, reindex, swapInside, exchangeInside,
        sideSwap, he]
    · funext e
      by_cases he : e ∈ R <;> cases z (e, false) <;> cases z (e, true) <;>
        simp [joinOfPair, reindex, swapInside, sideSwap, he, Bool.or_comm]

/-- All finite regional interchanges preserve the actual independent-join law. -/
theorem measurePreserving_swapInside_joinLaw (r : w → unitInterval) (R : Finset w) :
    MeasurePreserving (swapInside R) (joinLaw r : Measure (Triple w))
      (joinLaw r : Measure (Triple w)) := by
  refine ⟨measurable_swapInside R, ?_⟩
  calc
    ((joinLaw r : Measure (Triple w)).map (swapInside R)) =
        ((pairLaw r : Measure ((w × Bool) → Bool)).map joinOfPair).map (swapInside R) := rfl
    _ = (pairLaw r : Measure ((w × Bool) → Bool)).map
        (swapInside R ∘ joinOfPair) :=
      Measure.map_map (measurable_swapInside R) measurable_joinOfPair
    _ = (pairLaw r : Measure ((w × Bool) → Bool)).map
        (joinOfPair ∘ reindex R) := by
      congr 1
      funext z
      exact (joinOfPair_indexEquiv R z).symm
    _ = ((pairLaw r : Measure ((w × Bool) → Bool)).map (reindex R)).map joinOfPair :=
      (Measure.map_map measurable_joinOfPair (measurable_reindex R)).symm
    _ = (pairLaw r : Measure ((w × Bool) → Bool)).map joinOfPair := by
      rw [map_indexEquiv_pairLaw]
    _ = (joinLaw r : Measure (Triple w)) := rfl

lemma pairLaw_map_first (r : w → unitInterval) :
    (pairLaw r : Measure ((w × Bool) → Bool)).map
      (fun z e ↦ z (e, false)) = (bernoulliProduct r : Measure (Configuration w)) := by
  have hall : iIndepFun (fun i (z : (w × Bool) → Bool) ↦ z i)
      (pairLaw r : Measure ((w × Bool) → Bool)) := by
    exact iIndepFun_infinitePi
      (P := fun i ↦ bernoulliMeasure true false (pairRate r i))
      (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  have hinj : Function.Injective (fun e : w ↦ (e, false)) := by
    intro a b hab
    exact congrArg Prod.fst hab
  have hi := hall.precomp hinj
  have hmap := hi.map_fun_eq_infinitePi_map (fun e ↦ measurable_pi_apply (e, false))
  change Measure.map (fun z : (w × Bool) → Bool ↦ fun e ↦ z (e, false))
    (Measure.infinitePi (fun i ↦ bernoulliMeasure true false (pairRate r i))) =
    Measure.infinitePi (fun e ↦ bernoulliMeasure true false (r e))
  calc
    _ = Measure.infinitePi (fun e ↦ Measure.map (fun z : (w × Bool) → Bool ↦ z (e, false))
        (Measure.infinitePi (fun i ↦ bernoulliMeasure true false (pairRate r i)))) := hmap
    _ = _ := by
      congr 1
      funext e
      rw [Measure.infinitePi_map_eval]
      rfl

lemma pairLaw_map_second (r : w → unitInterval) :
    (pairLaw r : Measure ((w × Bool) → Bool)).map
      (fun z e ↦ z (e, true)) = (bernoulliProduct r : Measure (Configuration w)) := by
  have hall : iIndepFun (fun i (z : (w × Bool) → Bool) ↦ z i)
      (pairLaw r : Measure ((w × Bool) → Bool)) := by
    exact iIndepFun_infinitePi
      (P := fun i ↦ bernoulliMeasure true false (pairRate r i))
      (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  have hinj : Function.Injective (fun e : w ↦ (e, true)) := by
    intro a b hab
    exact congrArg Prod.fst hab
  have hi := hall.precomp hinj
  have hmap := hi.map_fun_eq_infinitePi_map (fun e ↦ measurable_pi_apply (e, true))
  change Measure.map (fun z : (w × Bool) → Bool ↦ fun e ↦ z (e, true))
    (Measure.infinitePi (fun i ↦ bernoulliMeasure true false (pairRate r i))) =
    Measure.infinitePi (fun e ↦ bernoulliMeasure true false (r e))
  calc
    _ = Measure.infinitePi (fun e ↦ Measure.map (fun z : (w × Bool) → Bool ↦ z (e, true))
        (Measure.infinitePi (fun i ↦ bernoulliMeasure true false (pairRate r i)))) := hmap
    _ = _ := by
      congr 1
      funext e
      rw [Measure.infinitePi_map_eval]
      rfl

/-- Both candidate marginals of the join law are the original Bernoulli law. -/
theorem joinLaw_map_first (r : w → unitInterval) :
    (joinLaw r).map (fun z ↦ z.1) = bernoulliProduct r := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, joinLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_fst measurable_joinOfPair]
  exact pairLaw_map_first r

/-- The second candidate marginal is the same original Bernoulli law. -/
theorem joinLaw_map_second (r : w → unitInterval) :
    (joinLaw r).map (fun z ↦ z.2.1) = bernoulliProduct r := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, joinLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_snd.fst measurable_joinOfPair]
  exact pairLaw_map_second r

/-- The dominant almost surely has both lower configurations below it. -/
theorem joinLaw_order [Countable w] (r : w → unitInterval) :
    (∀ᵐ z ∂(joinLaw r : Measure (Triple w)), z.1 ≤ z.2.2) ∧
      (∀ᵐ z ∂(joinLaw r : Measure (Triple w)), z.2.1 ≤ z.2.2) := by
  have hpair : MeasurableSet {z : Configuration w × Configuration w | z.1 ≤ z.2} :=
    FK.measurableSet_pointwiseLE_configuration
  have hset : MeasurableSet {z : Triple w | z.1 ≤ z.2.2} :=
    hpair.preimage (measurable_fst.prodMk measurable_snd.snd)
  have hset' : MeasurableSet {z : Triple w | z.2.1 ≤ z.2.2} :=
    hpair.preimage (measurable_snd.fst.prodMk measurable_snd.snd)
  constructor
  · rw [joinLaw, ProbabilityMeasure.toMeasure_map,
      ae_map_iff measurable_joinOfPair.aemeasurable hset]
    filter_upwards [] with z
    intro e
    cases z (e, false) <;> cases z (e, true) <;> simp_all [joinOfPair, Bool.le_iff_imp]
  · rw [joinLaw, ProbabilityMeasure.toMeasure_map,
      ae_map_iff measurable_joinOfPair.aemeasurable hset']
    filter_upwards [] with z
    intro e
    cases z (e, false) <;> cases z (e, true) <;> simp_all [joinOfPair, Bool.le_iff_imp]

/-- The general equality theorem applies to this fully explicit law. -/
example (r : w → unitInterval) :
    (bernoulliProduct r : ProbabilityMeasure (Configuration w)) = bernoulliProduct r :=
  eq_of_regionallyExchangeable (joinLaw r)
    (joinLaw_map_first r) (joinLaw_map_second r)
    (measurePreserving_swapInside_joinLaw r)

end FKLimit.JointStoppedKernel.IndependentJoin

#print axioms FK.Disagreement.config_le_of_le_of_le
#print axioms FK.Disagreement.connected_mono_config
#print axioms FK.Disagreement.finite_cluster_of_nonPercolating
#print axioms FK.Disagreement.exists_orderedTriple_ae_finite_clusters
#print axioms FKLimit.JointStoppedKernel.swapInside_swapInside
#print axioms FKLimit.JointStoppedKernel.swapInside_order
#print axioms FKLimit.JointStoppedKernel.config_swapInside
#print axioms FKLimit.JointStoppedKernel.measureReal_second_eq_first_of_measurePreserving_swapInside
#print axioms FKLimit.JointStoppedKernel.measureReal_eq_of_marginals_of_measurePreserving_swapInside
#print axioms FKLimit.JointStoppedKernel.eq_of_regionallyExchangeable
#print axioms FKLimit.JointStoppedKernel.IndependentJoin.map_indexEquiv_pairLaw
#print axioms FKLimit.JointStoppedKernel.IndependentJoin.measurePreserving_swapInside_joinLaw
#print axioms FKLimit.JointStoppedKernel.IndependentJoin.joinLaw_map_first
#print axioms FKLimit.JointStoppedKernel.IndependentJoin.joinLaw_map_second
#print axioms FKLimit.JointStoppedKernel.IndependentJoin.joinLaw_order
