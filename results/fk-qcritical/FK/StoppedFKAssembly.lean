import FK.NonexchangeableClosedFrontier
import FK.DisagreementFKFibres

/-!
# Global stopped interchange for finite FK product--join laws

Two finite FK configurations are sampled independently and their Boolean join
is retained as the dominant configuration. A dominant-dependent vertex region
is admissible when every dominant-open external edge avoids it and both
boundary setoids are free on it. The sealed-region FK factorization proves
invariance under exchanging the two sources on that random region.

The stopped history is fixed by the interchange. Its normalized history
fibres identify the two candidate conditionals on enclosed cylinders, yielding
`CofinalJointStoppedAgreement` for this explicit product--join coupling.
This is scoped to independent finite FK sources and their join, not arbitrary
ordered couplings or general infinite-volume DLR uniqueness.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FKLimit.JointStoppedKernel.StoppedFKAssembly

open FK FK.Finite FK.Finite.LabelledMultigraph
open FK.Finite.MarkovFactorization FK.RegionSeal
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FK.Disagreement.FiniteFibre

universe u

variable {E : Type u} [Fintype E]

/-- Exchange the candidates on the dominant-dependent edge region `R`. -/
def adaptiveSwap (R : Configuration E → Finset E) : Triple E → Triple E :=
  fun z ↦ swapInside (R z.2.2) z

/-- The adaptive interchange is an involution. -/
lemma adaptiveSwap_adaptiveSwap (R : Configuration E → Finset E) (z : Triple E) :
    adaptiveSwap R (adaptiveSwap R z) = z := by
  exact swapInside_swapInside (R z.2.2) z

/-- The adaptive interchange as an explicit equivalence. -/
def adaptiveSwapEquiv (R : Configuration E → Finset E) : Triple E ≃ Triple E where
  toFun := adaptiveSwap R
  invFun := adaptiveSwap R
  left_inv := adaptiveSwap_adaptiveSwap R
  right_inv := adaptiveSwap_adaptiveSwap R

/-- Finite measurable-equivalence packaging. -/
noncomputable def adaptiveSwapMeasurableEquiv (R : Configuration E → Finset E) :
    Triple E ≃ᵐ Triple E :=
  MeasurableEquiv.mk (adaptiveSwapEquiv R)
    (measurable_of_finite _) (measurable_of_finite _)

/-- The two exchanged candidates have the same Boolean join as before. -/
lemma dominant_adaptiveSwap (R : Configuration E → Finset E) (z : Triple E) :
    dominant (adaptiveSwap R z).1 (adaptiveSwap R z).2.1 =
      dominant z.1 z.2.1 := by
  funext e
  by_cases he : e ∈ R z.2.2 <;>
    simp [adaptiveSwap, swapInside, exchangeInside, dominant, he, Bool.or_comm]

/-- Masking erases precisely the coordinates changed by interchange. -/
lemma mask_exchangeInside (R : Finset E) (ω ξ : Configuration E) :
    mask R (exchangeInside R ω ξ) = mask R ω := by
  funext e
  by_cases he : e ∈ R <;> simp [mask, exchangeInside, he]

/-- The genuine stopped history is fixed pointwise by its own interchange. -/
lemma history_adaptiveSwap (T : ℕ → Configuration E → Finset E)
    (n : ℕ) (z : Triple E) :
    history T n (adaptiveSwap (T n) z) = history T n z := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact mask_exchangeInside (T n z.2.2) z.1 z.2.1
    · exact mask_exchangeInside (T n z.2.2) z.2.1 z.1

end FKLimit.JointStoppedKernel.StoppedFKAssembly

namespace FK.Disagreement.StoppedFKAssembly

open FK FK.Finite FK.Finite.LabelledMultigraph
open FK.Finite.MarkovFactorization FK.RegionSeal
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.StoppedFKAssembly
open FK.Disagreement.FiniteFibre

variable {G : LabelledMultigraph}

/-- Every dominant-open external label avoids the selected vertex region. -/
def SealedSelection (U : G.Configuration → Set G.Vertex) : Prop :=
  ∀ (η : G.Configuration) (o : External G (U η)), η o.1 = true →
    G.source o.1 ∉ U η ∧ G.target o.1 ∉ U η

/-- A source boundary setoid is trivial on the selected region. -/
def FreeSelection (α : G.BoundaryPartition) (U : G.Configuration → Set G.Vertex) : Prop :=
  ∀ (η : G.Configuration) (v : G.Vertex), v ∈ U η →
    ∀ w : G.Vertex, α.r v w → v = w

/-- Lower configurations inherit the seal from any dominating configuration. -/
lemma sealed_restrictO_of_le {U : Set G.Vertex} {ω η : G.Configuration}
    (hωη : ω ≤ η)
    (hseal : ∀ o : External G U, η o.1 = true →
      G.source o.1 ∉ U ∧ G.target o.1 ∉ U) :
    ∀ o : External G U, restrictO G U ω o = true →
      G.source o.1 ∉ U ∧ G.target o.1 ∉ U := by
  intro o ho
  apply hseal o
  have hle := hωη o.1
  change ω o.1 = true at ho
  rw [ho] at hle
  exact Bool.eq_true_of_true_le hle

/-- Reassembly of the first exchanged source. -/
lemma exchangeInside_first_eq_glueExt (U : Set G.Vertex)
    [DecidablePred (· ∈ U)] (ω ξ : G.Configuration) :
    exchangeInside (regionLabels (G := G) U) ω ξ =
      glueExt G U (restrictI G U ξ) (restrictO G U ω) := by
  conv_lhs => rw [← glueExt_restrict G U ω, ← glueExt_restrict G U ξ]
  exact exchangeInside_regionLabels_glue U _ _ _ _

/-- Reassembly of the second exchanged source. -/
lemma exchangeInside_second_eq_glueExt (U : Set G.Vertex)
    [DecidablePred (· ∈ U)] (ω ξ : G.Configuration) :
    exchangeInside (regionLabels (G := G) U) ξ ω =
      glueExt G U (restrictI G U ω) (restrictO G U ξ) := by
  conv_lhs => rw [← glueExt_restrict G U ω, ← glueExt_restrict G U ξ]
  exact exchangeInside_regionLabels_glue U _ _ _ _

/-- Exact FK stopped-stratum weight symmetry. -/
theorem fkPMF_pair_adaptiveSwap (U : Set G.Vertex) [DecidablePred (· ∈ U)]
    (α β : G.BoundaryPartition) {η ω ξ : G.Configuration}
    (hωη : ω ≤ η) (hξη : ξ ≤ η)
    (hwireα : ∀ v : G.Vertex, v ∈ U → ∀ w : G.Vertex, α.r v w → v = w)
    (hwireβ : ∀ v : G.Vertex, v ∈ U → ∀ w : G.Vertex, β.r v w → v = w)
    (hseal : ∀ o : External G U, η o.1 = true →
      G.source o.1 ∉ U ∧ G.target o.1 ∉ U)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    G.fkPMF hq hp₁.le α (exchangeInside (regionLabels (G := G) U) ω ξ) *
        G.fkPMF hq hp₁.le β (exchangeInside (regionLabels (G := G) U) ξ ω) =
      G.fkPMF hq hp₁.le α ω * G.fkPMF hq hp₁.le β ξ := by
  have hsealω := sealed_restrictO_of_le hωη hseal
  have hsealξ := sealed_restrictO_of_le hξη hseal
  have hweightα : G.fkWeight q p α ω =
      (regionGraph G U).fkWeight q p (regionGraph G U).freeBoundary
          (restrictI G U ω) * outMass G U α (restrictO G U ω) q p := by
    conv_lhs => rw [← glueExt_restrict G U ω]
    exact fkWeight_glue G U α (restrictO G U ω) (restrictI G U ω)
      hwireα hsealω q p
  have hweightβ : G.fkWeight q p β ξ =
      (regionGraph G U).fkWeight q p (regionGraph G U).freeBoundary
          (restrictI G U ξ) * outMass G U β (restrictO G U ξ) q p := by
    conv_lhs => rw [← glueExt_restrict G U ξ]
    exact fkWeight_glue G U β (restrictO G U ξ) (restrictI G U ξ)
      hwireβ hsealξ q p
  rw [exchangeInside_first_eq_glueExt U ω ξ, exchangeInside_second_eq_glueExt U ω ξ]
  simp only [LabelledMultigraph.fkPMF_apply]
  rw [fkWeight_glue G U α (restrictO G U ω) (restrictI G U ξ)
      hwireα hsealω q p,
    fkWeight_glue G U β (restrictO G U ξ) (restrictI G U ω)
      hwireβ hsealξ q p, hweightα, hweightβ]
  norm_cast
  ring

/-- The vertex-region version of adaptive interchange. -/
def stoppedSwap (U : G.Configuration → Set G.Vertex) : Triple G.Edge → Triple G.Edge := by
  classical
  exact adaptiveSwap (fun η ↦ regionLabels (G := G) (U η))

/-- Global random-region interchange of the actual finite FK product--join law. -/
theorem map_stoppedSwap_law (U : G.Configuration → Set G.Vertex)
    (α β : G.BoundaryPartition) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hseal : SealedSelection U)
    (hwireα : FreeSelection α U) (hwireβ : FreeSelection β U) :
    (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).map (stoppedSwap U) =
      law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β) := by
  classical
  apply PMF.ext
  intro z
  change (law _ _).map (adaptiveSwap (fun η ↦ regionLabels (G := G) (U η))) z = _
  change (law _ _).map (adaptiveSwapEquiv (fun η ↦ regionLabels (G := G) (U η))) z = _
  rw [FK.FinitePlane.pmf_map_equiv_apply]
  change law _ _ (adaptiveSwap (fun η ↦ regionLabels (G := G) (U η)) z) = law _ _ z
  have hjoin : (adaptiveSwap (fun η ↦ regionLabels (G := G) (U η)) z).2.2 =
      dominant (adaptiveSwap (fun η ↦ regionLabels (G := G) (U η)) z).1
        (adaptiveSwap (fun η ↦ regionLabels (G := G) (U η)) z).2.1 ↔
      z.2.2 = dominant z.1 z.2.1 := by
    change z.2.2 = dominant _ _ ↔ z.2.2 = dominant z.1 z.2.1
    rw [dominant_adaptiveSwap]
  rw [law_apply, law_apply]
  by_cases hz : z.2.2 = dominant z.1 z.2.1
  · rw [if_pos hz, if_pos (hjoin.mpr hz)]
    have hωη : z.1 ≤ z.2.2 := by
      rw [hz]
      intro e
      rw [Bool.le_iff_imp]
      intro he
      simp [dominant, he]
    have hξη : z.2.1 ≤ z.2.2 := by
      rw [hz]
      intro e
      rw [Bool.le_iff_imp]
      intro he
      simp [dominant, he]
    exact fkPMF_pair_adaptiveSwap (U z.2.2) α β hωη hξη
      (hwireα z.2.2) (hwireβ z.2.2) (hseal z.2.2) hq hp₀ hp₁
  · rw [if_neg hz, if_neg (fun h ↦ hz (hjoin.mp h))]

/-- Measure-preserving form of global FK stopped interchange. -/
theorem measurePreserving_stoppedSwap_law (U : G.Configuration → Set G.Vertex)
    (α β : G.BoundaryPartition) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hseal : SealedSelection U)
    (hwireα : FreeSelection α U) (hwireβ : FreeSelection β U) :
    MeasurePreserving (stoppedSwap U)
      (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure
      (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure := by
  refine ⟨measurable_of_finite _, ?_⟩
  rw [PMF.toMeasure_map _ _ (measurable_of_finite _), map_stoppedSwap_law U α β
    hq hp₀ hp₁ hseal hwireα hwireβ]

/-- The canonical outer open-cluster region. -/
def outerSelection (B : Set G.Vertex) : G.Configuration → Set G.Vertex :=
  fun η ↦ G.outerRegion G.freeBoundary B η

/-- The canonical outer open-cluster region has a closed frontier. -/
theorem sealedSelection_outerSelection (B : Set G.Vertex) :
    SealedSelection (outerSelection (G := G) B) := by
  intro η o ho
  constructor
  · intro hs
    have ht : G.target o.1 ∉ G.outerRegion G.freeBoundary B η := by
      intro ht
      exact o.2 ⟨hs, ht⟩
    have hf : o.1 ∈ G.frontier G.freeBoundary B η := Or.inl ⟨hs, ht⟩
    have hc := G.frontier_isClosed G.freeBoundary B η hf
    rw [ho] at hc
    exact Bool.noConfusion hc
  · intro ht
    have hs : G.source o.1 ∉ G.outerRegion G.freeBoundary B η := by
      intro hs
      exact o.2 ⟨hs, ht⟩
    have hf : o.1 ∈ G.frontier G.freeBoundary B η := Or.inr ⟨ht, hs⟩
    have hc := G.frontier_isClosed G.freeBoundary B η hf
    rw [ho] at hc
    exact Bool.noConfusion hc

/-- Canonical open-cluster stopped interchange. -/
theorem map_stoppedSwap_outerSelection_law (B : Set G.Vertex)
    (α β : G.BoundaryPartition) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hwireα : FreeSelection α (outerSelection (G := G) B))
    (hwireβ : FreeSelection β (outerSelection (G := G) B)) :
    (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).map
        (stoppedSwap (outerSelection (G := G) B)) =
      law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β) :=
  map_stoppedSwap_law (outerSelection (G := G) B) α β hq hp₀ hp₁
    (sealedSelection_outerSelection B) hwireα hwireβ

end FK.Disagreement.StoppedFKAssembly

namespace FKLimit.JointStoppedKernel.StoppedFKAssembly

open FK FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedRegion

variable {E : Type u} [Fintype E]

/-- **The entire normalized stopped conditional law is interchange-invariant.**
This statement needs no cylinder enclosure and covers attained and null fibres. -/
theorem map_adaptiveSwap_historyCond
    (ν : Measure (Triple E)) [IsFiniteMeasure ν]
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (n : ℕ) (hswap : MeasurePreserving (adaptiveSwap (T n)) ν ν)
    (h : Triple E) :
    Measure.map (adaptiveSwap (T n)) (historyCond ν (history T n) h) =
      historyCond ν (history T n) h := by
  let σ : Triple E → Triple E := adaptiveSwap (T n)
  let F : Set (Triple E) := historyFibre (history T n) h
  have hH : Measurable (history T n) := measurable_history T hT n
  have hF : MeasurableSet F := measurable_historyFibre hH h
  have hpreF : σ ⁻¹' F = F := by
    ext z
    change history T n (adaptiveSwap (T n) z) = h ↔ history T n z = h
    rw [history_adaptiveSwap]
  have hres : MeasurePreserving σ (ν.restrict F) (ν.restrict F) := by
    have hr := hswap.restrict_preimage hF
    rw [hpreF] at hr
    exact hr
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (measurable_of_finite _) hA]
  have hmass := hres.measure_preimage_emb
    (adaptiveSwapMeasurableEquiv (T n)).measurableEmbedding A
  rw [Measure.restrict_apply MeasurableSet.of_discrete,
    Measure.restrict_apply MeasurableSet.of_discrete] at hmass
  rw [historyCond_apply ν hH, historyCond_apply ν hH]
  have hmass' : ν (F ∩ σ ⁻¹' A) = ν (F ∩ A) := by
    simpa only [Set.inter_comm] using hmass
  rw [hmass']

/-- Normalized stopped-fibre interchange on an enclosed cylinder. -/
theorem historyCond_first_eq_second_of_adaptiveSwap
    (ν : Measure (Triple E)) [IsFiniteMeasure ν]
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (n : ℕ) (hswap : MeasurePreserving (adaptiveSwap (T n)) ν ν)
    (h : Triple E) {S : Finset E} {A : Set (Configuration E)}
    (hAS : FKLimit.DependsOnCoordinates A S) (henclose : S ⊆ T n h.1) :
    historyCond ν (history T n) h (firstEvent A) =
      historyCond ν (history T n) h (secondEvent A) := by
  let σ : Triple E → Triple E := adaptiveSwap (T n)
  let F : Set (Triple E) := historyFibre (history T n) h
  have hH : Measurable (history T n) := measurable_history T hT n
  have hF : MeasurableSet F := measurable_historyFibre hH h
  have hpreF : σ ⁻¹' F = F := by
    ext z
    change history T n (adaptiveSwap (T n) z) = h ↔ history T n z = h
    rw [history_adaptiveSwap]
  have hres : MeasurePreserving σ (ν.restrict F) (ν.restrict F) := by
    have hr := hswap.restrict_preimage hF
    rw [hpreF] at hr
    exact hr
  have hpre : σ ⁻¹' (F ∩ secondEvent A) = F ∩ firstEvent A := by
    ext z
    change (history T n (adaptiveSwap (T n) z) = h ∧
        (adaptiveSwap (T n) z).2.1 ∈ A) ↔
      (history T n z = h ∧ z.1 ∈ A)
    rw [history_adaptiveSwap]
    constructor
    · rintro ⟨hzh, hzA⟩
      refine ⟨hzh, ?_⟩
      have hzR : z.2.2 = h.1 := congrArg Prod.fst hzh
      have hdep : FKLimit.DependsOnCoordinates A (T n z.2.2) := by
        intro x y hxy
        apply hAS
        intro e he
        exact hxy e (by rw [hzR]; exact henclose he)
      exact (mem_secondEvent_swapInside_of_dependsOn z hdep).mp hzA
    · rintro ⟨hzh, hzA⟩
      refine ⟨hzh, ?_⟩
      have hzR : z.2.2 = h.1 := congrArg Prod.fst hzh
      have hdep : FKLimit.DependsOnCoordinates A (T n z.2.2) := by
        intro x y hxy
        apply hAS
        intro e he
        exact hxy e (by rw [hzR]; exact henclose he)
      exact (mem_secondEvent_swapInside_of_dependsOn z hdep).mpr hzA
  have hmass := hres.measure_preimage_emb
    (adaptiveSwapMeasurableEquiv (T n)).measurableEmbedding (F ∩ secondEvent A)
  rw [hpre] at hmass
  rw [Measure.restrict_apply MeasurableSet.of_discrete,
    Measure.restrict_apply MeasurableSet.of_discrete] at hmass
  rw [show F ∩ firstEvent A ∩ F = F ∩ firstEvent A by
      ext z; simp [and_assoc, and_comm, and_left_comm],
    show F ∩ secondEvent A ∩ F = F ∩ secondEvent A by
      ext z; simp [and_assoc, and_comm, and_left_comm]] at hmass
  rw [historyCond_apply ν hH, historyCond_apply ν hH, hmass]

/-- Actual joint stopped conditionals agree on every enclosing configuration. -/
theorem condExp_first_eq_second_ae_on_enclosure
    (p : PMF (Triple E)) (T : ℕ → Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n)) (n : ℕ)
    (hswap : MeasurePreserving (adaptiveSwap (T n)) p.toMeasure p.toMeasure)
    {S : Finset E} {A : Set (Configuration E)}
    (hAS : FKLimit.DependsOnCoordinates A S) :
    ∀ᵐ z ∂p.toMeasure, S ⊆ T n z.2.2 →
      (p.toMeasure⟦firstEvent A | stoppedSigma T n⟧) z =
        (p.toMeasure⟦secondEvent A | stoppedSigma T n⟧) z := by
  filter_upwards [FiniteHistory.fibreAverage_ae_eq_condExp p (history T n)
      (firstEvent A), FiniteHistory.fibreAverage_ae_eq_condExp p (history T n)
      (secondEvent A)] with z hz₁ hz₂ hS
  have hfibre := historyCond_first_eq_second_of_adaptiveSwap p.toMeasure T hT n
    hswap (history T n z) hAS (by
      change S ⊆ T n z.2.2
      exact hS)
  change (p.toMeasure⟦firstEvent A |
      MeasurableSpace.comap (history T n) inferInstance⟧) z =
    (p.toMeasure⟦secondEvent A |
      MeasurableSpace.comap (history T n) inferInstance⟧) z
  rw [← hz₁, ← hz₂]
  exact congrArg ENNReal.toReal hfibre

/-- Adaptive FK interchanges supply the exact public stopped-agreement premise. -/
theorem cofinalJointStoppedAgreement_of_adaptiveSwap
    (p : PMF (Triple E)) (T : ℕ → Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n))
    (hswap : ∀ n, MeasurePreserving (adaptiveSwap (T n)) p.toMeasure p.toMeasure) :
    CofinalJointStoppedAgreement
      (⟨p.toMeasure, inferInstance⟩ : ProbabilityMeasure (Triple E)) T := by
  intro S A hAS
  rw [ae_all_iff]
  intro n
  exact condExp_first_eq_second_ae_on_enclosure p T hT n (hswap n) hAS

end FKLimit.JointStoppedKernel.StoppedFKAssembly

/-! ## FK product--join cofinal assembly and a nonexchangeable instance -/

namespace FK.Disagreement.StoppedFKAssembly

open FK FK.Finite FK.Finite.LabelledMultigraph
open FK.Finite.MarkovFactorization FK.RegionSeal
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.StoppedFKAssembly
open FK.Disagreement.FiniteFibre

variable {G : LabelledMultigraph}

/-- Edge regions induced by a sequence of admissible vertex selections give the
public stopped-agreement premise for the exact FK product--join law. -/
theorem cofinalJointStoppedAgreement_fk_law
    (U : ℕ → G.Configuration → Set G.Vertex)
    (α β : G.BoundaryPartition) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hseal : ∀ n, SealedSelection (U n))
    (hwireα : ∀ n, FreeSelection α (U n))
    (hwireβ : ∀ n, FreeSelection β (U n)) :
    CofinalJointStoppedAgreement
      (probabilityLaw (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β))
      (fun n η ↦ regionLabels (G := G) (U n η)) := by
  classical
  apply cofinalJointStoppedAgreement_of_adaptiveSwap
  · intro n
    exact measurable_of_finite _
  · intro n
    exact measurePreserving_stoppedSwap_law (U n) α β hq hp₀ hp₁
      (hseal n) (hwireα n) (hwireβ n)

/-- **Scoped product--join uniqueness criterion.**  If the sealed, regionwise
free selections are increasing and edge-cofinal almost surely under the
independent FK product--join law, the two finite FK sources are equal.  All
geometric hypotheses remain explicit; this is not an arbitrary-dominant or
infinite-volume uniqueness assertion. -/
theorem fkPMF_eq_of_cofinal_sealedSelection
    (U : ℕ → G.Configuration → Set G.Vertex)
    (α β : G.BoundaryPartition) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hseal : ∀ n, SealedSelection (U n))
    (hwireα : ∀ n, FreeSelection α (U n))
    (hwireβ : ∀ n, FreeSelection β (U n))
    (hmono : ∀ η, Monotone (fun n ↦ U n η))
    (hcof : ∀ᵐ z ∂(law (G.fkPMF hq hp₁.le α)
        (G.fkPMF hq hp₁.le β)).toMeasure,
      ∀ K : Finset G.Edge, ∃ n, K ⊆ regionLabels (G := G) (U n z.2.2)) :
    G.fkPMF hq hp₁.le α = G.fkPMF hq hp₁.le β := by
  classical
  let μ := G.fkPMF hq hp₁.le α
  let ν := G.fkPMF hq hp₁.le β
  let T : ℕ → G.Configuration → Finset G.Edge :=
    fun n η ↦ regionLabels (G := G) (U n η)
  have hT : ∀ n, Measurable (T n) := fun _ ↦ measurable_of_finite _
  have hTmono : ∀ η, Monotone (fun n ↦ T n η) := by
    intro η m n hmn e he
    rw [mem_regionLabels] at he ⊢
    exact ⟨hmono η hmn he.1, hmono η hmn he.2⟩
  have hagree : CofinalJointStoppedAgreement (probabilityLaw μ ν) T := by
    exact cofinalJointStoppedAgreement_fk_law U α β hq hp₀ hp₁
      hseal hwireα hwireβ
  let μP : ProbabilityMeasure G.Configuration := ⟨μ.toMeasure, inferInstance⟩
  let νP : ProbabilityMeasure G.Configuration := ⟨ν.toMeasure, inferInstance⟩
  have heq : μP = νP := by
    exact probabilityMeasure_eq_of_cofinalJointStoppedAgreement
      (probabilityLaw μ ν) μP νP
      (probabilityLaw_map_first μ ν) (probabilityLaw_map_second μ ν)
      T hT hTmono hcof hagree
  exact PMF.toMeasure_injective (congrArg
    (fun P : ProbabilityMeasure G.Configuration ↦ (P : Measure G.Configuration)) heq)

/-- The constant selection of the left component of a disjoint sum. -/
def leftSelection (G H : LabelledMultigraph) :
    (disjointSum G H).Configuration → Set (disjointSum G H).Vertex :=
  fun _ ↦ Set.range (Sum.inl : G.Vertex → G.Vertex ⊕ H.Vertex)

/-- A disjoint summand is sealed on every configuration, independently of the
bits on the other summand. -/
theorem sealedSelection_leftSelection (G H : LabelledMultigraph) :
    SealedSelection (leftSelection G H) := by
  intro η o ho
  rcases o with ⟨e, he⟩
  cases e with
  | inl e =>
      exfalso
      apply he
      exact ⟨⟨G.source e, rfl⟩, ⟨G.target e, rfl⟩⟩
  | inr e =>
      constructor
      · rintro ⟨u, hu⟩
        simp [disjointSum] at hu
      · rintro ⟨u, hu⟩
        simp [disjointSum] at hu

/-- Any boundary setoid free on the left summand remains free after taking a
sum boundary, whatever boundary is used on the right summand. -/
theorem freeSelection_sumBoundary_left {G H : LabelledMultigraph}
    (ξ : G.BoundaryPartition) (ζ : H.BoundaryPartition)
    (hξ : ∀ u w : G.Vertex, ξ.r u w → u = w) :
    FreeSelection (sumBoundary ξ ζ) (leftSelection G H) := by
  intro η v hv w hw
  rcases hv with ⟨u, rfl⟩
  cases w with
  | inl w =>
      change ξ.r u w at hw
      exact congrArg Sum.inl (hξ u w hw)
  | inr w => exact hw.elim

end FK.Disagreement.StoppedFKAssembly

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.StoppedAssembly

open FK FK.Finite FK.Finite.LabelledMultigraph
open FK.Finite.MarkovFactorization FK.RegionSeal
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FK.Disagreement.StoppedFKAssembly

/-- **Nonexchangeable, non-null instance.**  The actual product--join of two
different finite FK sources is invariant under interchange of their common
free interior component.  This holds on both open and closed exterior bits. -/
theorem jointLaw_map_stoppedSwap_leftSelection :
    jointLaw.map (stoppedSwap (leftSelection interiorG exteriorG)) = jointLaw := by
  unfold jointLaw firstSource secondSource
  exact map_stoppedSwap_law (leftSelection interiorG exteriorG)
    (sumBoundary interiorG.freeBoundary exteriorG.freeBoundary)
    (sumBoundary interiorG.freeBoundary exteriorG.wiredBoundary)
    (by norm_num) (by norm_num) (by norm_num)
    (sealedSelection_leftSelection interiorG exteriorG)
    (freeSelection_sumBoundary_left interiorG.freeBoundary exteriorG.freeBoundary
      (fun _ _ h ↦ h))
    (freeSelection_sumBoundary_left interiorG.freeBoundary exteriorG.wiredBoundary
      (fun _ _ h ↦ h))

/-- The regional interchange is not a disguised full source exchange: the
public example already proves full exchange changes this same joint law. -/
theorem jointLaw_map_fullSwap_ne :
    jointLaw.map FKLimit.JointStoppedKernel.ExchangeableFinite.swapCandidates ≠
      jointLaw := jointLaw_map_swap_ne

end FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.StoppedAssembly

/-! ## Axiom audit of the principal declarations -/

#print axioms FKLimit.JointStoppedKernel.StoppedFKAssembly.history_adaptiveSwap
#print axioms FK.Disagreement.StoppedFKAssembly.fkPMF_pair_adaptiveSwap
#print axioms FK.Disagreement.StoppedFKAssembly.map_stoppedSwap_law
#print axioms FK.Disagreement.StoppedFKAssembly.sealedSelection_outerSelection
#print axioms FK.Disagreement.StoppedFKAssembly.map_stoppedSwap_outerSelection_law
#print axioms FKLimit.JointStoppedKernel.StoppedFKAssembly.historyCond_first_eq_second_of_adaptiveSwap
#print axioms FKLimit.JointStoppedKernel.StoppedFKAssembly.condExp_first_eq_second_ae_on_enclosure
#print axioms FKLimit.JointStoppedKernel.StoppedFKAssembly.cofinalJointStoppedAgreement_of_adaptiveSwap
#print axioms FKLimit.JointStoppedKernel.StoppedFKAssembly.map_adaptiveSwap_historyCond
#print axioms FK.Disagreement.StoppedFKAssembly.cofinalJointStoppedAgreement_fk_law
#print axioms FK.Disagreement.StoppedFKAssembly.fkPMF_eq_of_cofinal_sealedSelection
#print axioms FK.Disagreement.StoppedFKAssembly.sealedSelection_leftSelection
#print axioms FK.Disagreement.StoppedFKAssembly.freeSelection_sumBoundary_left
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.StoppedAssembly.jointLaw_map_stoppedSwap_leftSelection
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.StoppedAssembly.jointLaw_map_fullSwap_ne

-- Auxiliary declarations, audited explicitly as well.
#print axioms FKLimit.JointStoppedKernel.StoppedFKAssembly.adaptiveSwap
#print axioms FKLimit.JointStoppedKernel.StoppedFKAssembly.adaptiveSwap_adaptiveSwap
#print axioms FKLimit.JointStoppedKernel.StoppedFKAssembly.adaptiveSwapEquiv
#print axioms FKLimit.JointStoppedKernel.StoppedFKAssembly.adaptiveSwapMeasurableEquiv
#print axioms FKLimit.JointStoppedKernel.StoppedFKAssembly.dominant_adaptiveSwap
#print axioms FKLimit.JointStoppedKernel.StoppedFKAssembly.mask_exchangeInside
#print axioms FK.Disagreement.StoppedFKAssembly.SealedSelection
#print axioms FK.Disagreement.StoppedFKAssembly.FreeSelection
#print axioms FK.Disagreement.StoppedFKAssembly.sealed_restrictO_of_le
#print axioms FK.Disagreement.StoppedFKAssembly.exchangeInside_first_eq_glueExt
#print axioms FK.Disagreement.StoppedFKAssembly.exchangeInside_second_eq_glueExt
#print axioms FK.Disagreement.StoppedFKAssembly.stoppedSwap
#print axioms FK.Disagreement.StoppedFKAssembly.measurePreserving_stoppedSwap_law
#print axioms FK.Disagreement.StoppedFKAssembly.outerSelection
#print axioms FK.Disagreement.StoppedFKAssembly.leftSelection
