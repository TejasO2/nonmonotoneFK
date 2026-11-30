import FK.Theorem110Scope
import FK.FiniteClosedRegion
import FK.BlockResampling

/-!
# Nonexchangeable finite FK closed-frontier coupling

This module constructs an ordered triple from two arbitrary finite source PMFs
by sampling them independently and taking their pointwise Boolean join as the
common dominant.  It then proves a *local* stopped-fibre symmetry theorem.  The
source swap need not preserve the global joint law: symmetry is required only
on the stopped history under consideration.

The later sections instantiate this with two different FK sources at the same
parameters.  Their interior marginal is the same free FK law, while their
exterior laws are respectively free and wired.  On a closed exterior, the
product--join point masses are therefore symmetric in the two interiors.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite

open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.ExchangeableFinite
open FKLimit.JointStoppedRegion
open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.MarkovFactorization

universe u

variable {E : Type u} [Fintype E]

/-- The pointwise Boolean join of two configurations. -/
def dominant (ω η : Configuration E) : Configuration E :=
  fun e ↦ ω e || η e

/-- Retain both independent samples and adjoin their pointwise join. -/
def fromPair (z : Configuration E × Configuration E) : Triple E :=
  (z.1, z.2, dominant z.1 z.2)

lemma fromPair_injective : Function.Injective (fromPair (E := E)) := by
  intro x y h
  apply Prod.ext
  · exact congrArg (fun z : Triple E ↦ z.1) h
  · exact congrArg (fun z : Triple E ↦ z.2.1) h

/-- The independent-source product--join law. -/
noncomputable def law (μ ν : PMF (Configuration E)) : PMF (Triple E) :=
  (independentProd μ ν).map fromPair

/-- Its associated probability measure. -/
noncomputable def probabilityLaw (μ ν : PMF (Configuration E)) :
    ProbabilityMeasure (Triple E) :=
  ⟨(law μ ν).toMeasure, inferInstance⟩

lemma independentProd_map_fst {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (ν : PMF β) :
    (independentProd μ ν).map Prod.fst = μ := by
  apply PMF.ext
  intro a
  rw [PMF.map_apply, tsum_fintype]
  calc
    (∑ z : α × β, if a = z.1 then independentProd μ ν z else 0) =
        ∑ x : α, if a = x then μ x else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _hx
      by_cases hax : a = x
      · subst x
        simp only [Prod.fst, if_true, independentProd_apply]
        have hν : (∑' b, ν b) = ∑ b, ν b := tsum_fintype _
        rw [← Finset.mul_sum, ← hν, ν.tsum_coe, mul_one]
      · simp [hax]
    _ = μ a := by simp

lemma independentProd_map_snd {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (ν : PMF β) :
    (independentProd μ ν).map Prod.snd = ν := by
  apply PMF.ext
  intro b
  rw [PMF.map_apply, tsum_fintype]
  calc
    (∑ z : α × β, if b = z.2 then independentProd μ ν z else 0) =
        ∑ y : β, if b = y then ν y else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _hy
      by_cases hby : b = y
      · subst y
        simp only [Prod.snd, if_true, independentProd_apply]
        have hμ : (∑' a, μ a) = ∑ a, μ a := tsum_fintype _
        rw [← Finset.sum_mul, ← hμ, μ.tsum_coe, one_mul]
      · simp [hby]
    _ = ν b := by simp

/-- Point mass at an explicitly retained source pair. -/
@[simp] lemma law_fromPair (μ ν : PMF (Configuration E))
    (z : Configuration E × Configuration E) :
    law μ ν (fromPair z) = μ z.1 * ν z.2 := by
  rw [law, FK.Exploration.Sequential.map_apply_of_injective fromPair_injective,
    independentProd_apply]

/-- Exact point-mass formula, including the zero-mass points whose third
coordinate is not the join of the first two. -/
lemma law_apply (μ ν : PMF (Configuration E)) (z : Triple E) :
    law μ ν z = if z.2.2 = dominant z.1 z.2.1 then μ z.1 * ν z.2.1 else 0 := by
  by_cases hz : z.2.2 = dominant z.1 z.2.1
  · rw [if_pos hz]
    have heq : z = fromPair (z.1, z.2.1) := by
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · exact hz
    rw [heq, law_fromPair]
    rfl
  · rw [if_neg hz]
    unfold law
    rw [PMF.map_apply]
    apply ENNReal.tsum_eq_zero.mpr
    intro x
    have hx : z ≠ fromPair x := by
      intro h
      subst z
      exact hz rfl
    simp [hx]

/-- Exact first source marginal of the product--join PMF. -/
lemma law_map_first (μ ν : PMF (Configuration E)) :
    (law μ ν).map (fun z : Triple E ↦ z.1) = μ := by
  unfold law
  rw [PMF.map_comp]
  change (independentProd μ ν).map Prod.fst = μ
  exact independentProd_map_fst μ ν

/-- Exact second source marginal of the product--join PMF. -/
lemma law_map_second (μ ν : PMF (Configuration E)) :
    (law μ ν).map (fun z : Triple E ↦ z.2.1) = ν := by
  unfold law
  rw [PMF.map_comp]
  change (independentProd μ ν).map Prod.snd = ν
  exact independentProd_map_snd μ ν

/-- Every supported point has both sources below its dominant. -/
lemma ordered_of_mem_support {μ ν : PMF (Configuration E)} {z : Triple E}
    (hz : z ∈ (law μ ν).support) : z.1 ≤ z.2.2 ∧ z.2.1 ≤ z.2.2 := by
  rw [PMF.mem_support_iff] at hz
  have hjoin : z.2.2 = dominant z.1 z.2.1 := by
    by_contra h
    apply hz
    rw [law_apply, if_neg h]
  have hfirst : z.1 ≤ dominant z.1 z.2.1 := by
    intro e
    rw [Bool.le_iff_imp]
    intro he
    simp [dominant, he]
  have hsecond : z.2.1 ≤ dominant z.1 z.2.1 := by
    intro e
    rw [Bool.le_iff_imp]
    intro he
    simp [dominant, he]
  rw [hjoin]
  exact ⟨hfirst, hsecond⟩

/-- The ordered support property in almost-everywhere form. -/
lemma ae_ordered (μ ν : PMF (Configuration E)) :
    ∀ᵐ z ∂(law μ ν).toMeasure, z.1 ≤ z.2.2 ∧ z.2.1 ≤ z.2.2 := by
  apply PMF.ae_of_forall_mem_support
  intro z hz
  exact ordered_of_mem_support hz

/-- Exact probability-measure first marginal. -/
theorem probabilityLaw_map_first (μ ν : PMF (Configuration E)) :
    (probabilityLaw μ ν).map (fun z : Triple E ↦ z.1) =
      (⟨μ.toMeasure, inferInstance⟩ : ProbabilityMeasure (Configuration E)) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map (fun z : Triple E ↦ z.1) (law μ ν).toMeasure = μ.toMeasure
  rw [PMF.toMeasure_map _ _ (measurable_of_finite _), law_map_first]

/-- Exact probability-measure second marginal. -/
theorem probabilityLaw_map_second (μ ν : PMF (Configuration E)) :
    (probabilityLaw μ ν).map (fun z : Triple E ↦ z.2.1) =
      (⟨ν.toMeasure, inferInstance⟩ : ProbabilityMeasure (Configuration E)) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map (fun z : Triple E ↦ z.2.1) (law μ ν).toMeasure = ν.toMeasure
  rw [PMF.toMeasure_map _ _ (measurable_of_finite _), law_map_second]


/-- Source swap preserves a specified history fibre, and the PMF is symmetric
pointwise on it.  Then the swap is measure-preserving after restriction to that
fibre.  No off-fibre exchangeability is used. -/
lemma map_swapCandidates_restrict_of_symmetric (p : PMF (Triple E))
    (H : Triple E → Triple E) (h : Triple E)
    (hfibre : ∀ z, H (swapCandidates z) = h ↔ H z = h)
    (hsym : ∀ z, H z = h → p z = p (swapCandidates z)) :
    Measure.map swapCandidates (p.toMeasure.restrict (historyFibre H h)) =
      p.toMeasure.restrict (historyFibre H h) := by
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton z)]
  have hpre : swapCandidates ⁻¹' {z} = {swapCandidates z} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      simpa using congrArg swapCandidates hx
    · intro hx
      subst x
      exact swapCandidates.left_inv z
  rw [hpre, Measure.restrict_apply MeasurableSet.of_discrete,
    Measure.restrict_apply MeasurableSet.of_discrete]
  by_cases hz : z ∈ historyFibre H h
  · have hsz : swapCandidates z ∈ historyFibre H h := (hfibre z).2 hz
    have hleft : ({swapCandidates z} : Set (Triple E)) ∩ historyFibre H h =
        {swapCandidates z} :=
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hsz)
    have hright : ({z} : Set (Triple E)) ∩ historyFibre H h = {z} :=
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hz)
    rw [hleft, hright, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
      PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
    exact (hsym z hz).symm
  · have hsz : swapCandidates z ∉ historyFibre H h :=
      fun hs ↦ hz ((hfibre z).1 hs)
    rw [Set.singleton_inter_eq_empty.mpr hsz, Set.singleton_inter_eq_empty.mpr hz]

/-- First and second cylinder masses agree on a locally symmetric normalized
stopped-history fibre. -/
theorem historyCond_first_eq_second_of_symmetric
    (p : PMF (Triple E)) (T : ℕ → Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n)) (n : ℕ) (h : Triple E)
    (hread : swapReadout h = h)
    (hsym : ∀ z, history T n z = h → p z = p (swapCandidates z))
    (A : Set (Configuration E)) :
    historyCond p.toMeasure (history T n) h (firstEvent A) =
      historyCond p.toMeasure (history T n) h (secondEvent A) := by
  have hH : Measurable (history T n) := measurable_history T hT n
  have hfibre : ∀ z, history T n (swapCandidates z) = h ↔ history T n z = h := by
    intro z
    rw [history_swapCandidates]
    constructor
    · intro hz
      have hz' := congrArg swapReadout hz
      have hinv : swapReadout (swapReadout (history T n z)) = history T n z :=
        swapReadout.left_inv _
      rw [hinv, hread] at hz'
      exact hz'
    · intro hz
      rw [hz, hread]
  have hmap := map_swapCandidates_restrict_of_symmetric p (history T n) h hfibre hsym
  have hpres : MeasurePreserving swapCandidates
      (p.toMeasure.restrict (historyFibre (history T n) h))
      (p.toMeasure.restrict (historyFibre (history T n) h)) :=
    ⟨measurable_of_finite _, hmap⟩
  have hpre : swapCandidates ⁻¹'
      (historyFibre (history T n) h ∩ secondEvent A) =
      historyFibre (history T n) h ∩ firstEvent A := by
    ext z
    simp only [Set.mem_preimage, Set.mem_inter_iff, historyFibre,
      Set.mem_singleton_iff]
    change (history T n (swapCandidates z) = h ∧ z.1 ∈ A) ↔
      (history T n z = h ∧ z.1 ∈ A)
    rw [show history T n (swapCandidates z) = h ↔ history T n z = h from hfibre z]
  have hmass := hpres.measure_preimage_emb
    swapCandidatesMeasurableEquiv.measurableEmbedding
    (historyFibre (history T n) h ∩ secondEvent A)
  rw [hpre, Measure.restrict_apply MeasurableSet.of_discrete,
    Measure.restrict_apply MeasurableSet.of_discrete] at hmass
  rw [show historyFibre (history T n) h ∩ firstEvent A ∩
      historyFibre (history T n) h =
      historyFibre (history T n) h ∩ firstEvent A by
      ext z; simp [and_assoc, and_comm, and_left_comm],
    show historyFibre (history T n) h ∩ secondEvent A ∩
      historyFibre (history T n) h =
      historyFibre (history T n) h ∩ secondEvent A by
      ext z; simp [and_assoc, and_comm, and_left_comm]] at hmass
  rw [historyCond_apply p.toMeasure hH, historyCond_apply p.toMeasure hH, hmass]

/-- On a locally symmetric stopped fibre, the two actual joint conditional
expectations agree almost everywhere on that fibre. -/
theorem condExp_first_eq_second_ae_on_symmetric_fibre
    (p : PMF (Triple E)) (T : ℕ → Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n)) (n : ℕ) (h : Triple E)
    (hread : swapReadout h = h)
    (hsym : ∀ z, history T n z = h → p z = p (swapCandidates z))
    (A : Set (Configuration E)) :
    ∀ᵐ z ∂p.toMeasure, history T n z = h →
      (p.toMeasure⟦firstEvent A | stoppedSigma T n⟧) z =
        (p.toMeasure⟦secondEvent A | stoppedSigma T n⟧) z := by
  have hfibre := historyCond_first_eq_second_of_symmetric p T hT n h hread hsym A
  filter_upwards [FiniteHistory.fibreAverage_ae_eq_condExp p (history T n)
      (firstEvent A), FiniteHistory.fibreAverage_ae_eq_condExp p (history T n)
      (secondEvent A)] with z hz₁ hz₂ hzh
  change (p.toMeasure⟦firstEvent A |
      MeasurableSpace.comap (history T n) inferInstance⟧) z =
    (p.toMeasure⟦secondEvent A |
      MeasurableSpace.comap (history T n) inferInstance⟧) z
  rw [← hz₁, ← hz₂]
  unfold FiniteHistory.fibreAverage
  rw [hzh, hfibre]

/-- An a.e. equality on a finite PMF holds at every specified positive-mass
atom. -/
lemma eq_of_ae_eq_of_pmf_ne_zero {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : PMF Ω) (f g : Ω → ℝ) (z : Ω)
    (hz : p z ≠ 0) (h : f =ᵐ[p.toMeasure] g) : f z = g z := by
  by_contra hne
  have hnull : p.toMeasure {w | f w ≠ g w} = 0 := ae_iff.mp h
  have hsub : ({z} : Set Ω) ⊆ {w | f w ≠ g w} := by
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst w
    exact hne
  have hle := measure_mono (μ := p.toMeasure) hsub
  rw [hnull, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete] at hle
  exact hz (bot_unique hle)

/-- Pointwise genuine stopped conditional equality at a positive-mass point of
a locally symmetric history fibre. -/
theorem condExp_first_eq_second_at_of_symmetric
    (p : PMF (Triple E)) (T : ℕ → Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n)) (n : ℕ) (h : Triple E)
    (hread : swapReadout h = h)
    (hsym : ∀ z, history T n z = h → p z = p (swapCandidates z))
    (A : Set (Configuration E)) (z : Triple E)
    (hzh : history T n z = h) (hzpos : p z ≠ 0) :
    (p.toMeasure⟦firstEvent A | stoppedSigma T n⟧) z =
      (p.toMeasure⟦secondEvent A | stoppedSigma T n⟧) z := by
  have hfibre := historyCond_first_eq_second_of_symmetric p T hT n h hread hsym A
  have h₁ := eq_of_ae_eq_of_pmf_ne_zero p _ _ z hzpos
    (FiniteHistory.fibreAverage_ae_eq_condExp p (history T n) (firstEvent A))
  have h₂ := eq_of_ae_eq_of_pmf_ne_zero p _ _ z hzpos
    (FiniteHistory.fibreAverage_ae_eq_condExp p (history T n) (secondEvent A))
  calc
    (p.toMeasure⟦firstEvent A | stoppedSigma T n⟧) z =
        FiniteHistory.fibreAverage p (history T n) (firstEvent A) z := h₁.symm
    _ = FiniteHistory.fibreAverage p (history T n) (secondEvent A) z := by
      unfold FiniteHistory.fibreAverage
      rw [hzh, hfibre]
    _ = (p.toMeasure⟦secondEvent A | stoppedSigma T n⟧) z := h₂

end FKLimit.JointStoppedKernel.NonexchangeableFinite

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK

open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.ExchangeableFinite
open FKLimit.JointStoppedRegion
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.MarkovFactorization
open FK.InfiniteVolume.NoncoherentCounterexample
open FK.InfiniteVolume.Scope

/-- Interior one-edge graph of the finite model. -/
abbrev interiorG := oneEdgeBox.graph

/-- Exterior one-edge graph of the finite model. -/
abbrev exteriorG := oneEdgeBox.graph

/-- Two disconnected one-edge components. -/
abbrev ambientG := disjointSum interiorG exteriorG

abbrev Joint := Triple ambientG.Edge

/-- Restriction to the interior component. -/
def interiorRestriction (ω : ambientG.Configuration) : interiorG.Configuration :=
  fun e ↦ ω (Sum.inl e)

/-- Restriction to the exterior component. -/
def exteriorRestriction (ω : ambientG.Configuration) : exteriorG.Configuration :=
  fun e ↦ ω (Sum.inr e)

lemma join_restrictions (ω : ambientG.Configuration) :
    joinConfig (interiorRestriction ω) (exteriorRestriction ω) = ω := by
  funext e
  cases e <;> rfl

/-- Every exterior edge is closed. -/
def ExteriorClosed (ω : ambientG.Configuration) : Prop :=
  ∀ e : exteriorG.Edge, exteriorRestriction ω e = false

/-- The first FK source: free boundaries on both disconnected components,
with explicit parameters `q = p = 1/2`. -/
noncomputable def firstSource : PMF ambientG.Configuration :=
  ambientG.fkPMF (q := 1 / 2) (p := 1 / 2)
    (by norm_num) (by norm_num)
    (sumBoundary interiorG.freeBoundary exteriorG.freeBoundary)

/-- The second FK source: the same free interior law, but a wired exterior. -/
noncomputable def secondSource : PMF ambientG.Configuration :=
  ambientG.fkPMF (q := 1 / 2) (p := 1 / 2)
    (by norm_num) (by norm_num)
    (sumBoundary interiorG.freeBoundary exteriorG.wiredBoundary)

/-- Exact factorization of the first source across the two components. -/
lemma firstSource_join (ω : interiorG.Configuration) (η : exteriorG.Configuration) :
    firstSource (joinConfig ω η) =
      interiorG.fkPMF (q := 1 / 2) (p := 1 / 2)
          (by norm_num) (by norm_num) interiorG.freeBoundary ω *
        exteriorG.fkPMF (q := 1 / 2) (p := 1 / 2)
          (by norm_num) (by norm_num) exteriorG.freeBoundary η := by
  exact fkPMF_disjointSum_join interiorG exteriorG
    (by norm_num) (by norm_num) _ _ ω η

/-- Exact factorization of the second source across the two components. -/
lemma secondSource_join (ω : interiorG.Configuration) (η : exteriorG.Configuration) :
    secondSource (joinConfig ω η) =
      interiorG.fkPMF (q := 1 / 2) (p := 1 / 2)
          (by norm_num) (by norm_num) interiorG.freeBoundary ω *
        exteriorG.fkPMF (q := 1 / 2) (p := 1 / 2)
          (by norm_num) (by norm_num) exteriorG.wiredBoundary η := by
  exact fkPMF_disjointSum_join interiorG exteriorG
    (by norm_num) (by norm_num) _ _ ω η

lemma firstSource_apply (ω : ambientG.Configuration) :
    firstSource ω =
      interiorG.fkPMF (q := 1 / 2) (p := 1 / 2)
          (by norm_num) (by norm_num) interiorG.freeBoundary
          (interiorRestriction ω) *
        exteriorG.fkPMF (q := 1 / 2) (p := 1 / 2)
          (by norm_num) (by norm_num) exteriorG.freeBoundary
          (exteriorRestriction ω) := by
  rw [← join_restrictions ω, firstSource_join]
  rfl

lemma secondSource_apply (ω : ambientG.Configuration) :
    secondSource ω =
      interiorG.fkPMF (q := 1 / 2) (p := 1 / 2)
          (by norm_num) (by norm_num) interiorG.freeBoundary
          (interiorRestriction ω) *
        exteriorG.fkPMF (q := 1 / 2) (p := 1 / 2)
          (by norm_num) (by norm_num) exteriorG.wiredBoundary
          (exteriorRestriction ω) := by
  rw [← join_restrictions ω, secondSource_join]
  rfl

/-- The all-open source mass of the first law is exactly `4/9`. -/
theorem firstSource_allOpen_mass :
    firstSource (joinConfig interiorG.allOpen exteriorG.allOpen) =
    ((4 / 9 : NNReal) : ℝ≥0∞) := by
  rw [firstSource_join, oneEdge_free_allOpen_mass_half]
  exact_mod_cast (show (2 / 3 : NNReal) * (2 / 3 : NNReal) = 4 / 9 by norm_num)

/-- The corresponding all-open mass of the second law is exactly `1/3`. -/
theorem secondSource_allOpen_mass :
    secondSource (joinConfig interiorG.allOpen exteriorG.allOpen) =
    ((1 / 3 : NNReal) : ℝ≥0∞) := by
  rw [secondSource_join, oneEdge_free_allOpen_mass_half,
    oneEdge_wired_allOpen_mass_half]
  exact_mod_cast (show (2 / 3 : NNReal) * (1 / 2 : NNReal) = 1 / 3 by norm_num)

/-- The two finite FK sources are different, despite having the same interior
factor and the same parameters. -/
theorem firstSource_ne_secondSource : firstSource ≠ secondSource := by
  intro h
  have hm := congrArg (fun P : PMF ambientG.Configuration ↦
    P (joinConfig interiorG.allOpen exteriorG.allOpen)) h
  rw [firstSource_allOpen_mass, secondSource_allOpen_mass] at hm
  have hm' := ENNReal.coe_injective hm
  norm_num at hm'

lemma exteriorRestriction_eq_closed {ω : ambientG.Configuration}
    (hω : ExteriorClosed ω) : exteriorRestriction ω = fun _ ↦ false := by
  funext e
  exact hω e

/-- On a closed exterior, cancelling no normalization by hand is needed: the
actual FK factorization makes the ordered product of the two source weights
symmetric in the two complete source configurations. -/
lemma source_weights_swap_of_closed {ω η : ambientG.Configuration}
    (hω : ExteriorClosed ω) (hη : ExteriorClosed η) :
    firstSource ω * secondSource η = firstSource η * secondSource ω := by
  rw [firstSource_apply, secondSource_apply, firstSource_apply, secondSource_apply,
    exteriorRestriction_eq_closed hω, exteriorRestriction_eq_closed hη]
  ac_rfl

/-- The independent product--join law of the two different FK sources. -/
noncomputable def jointLaw : PMF Joint := law firstSource secondSource

lemma jointLaw_fromPair (z : ambientG.Configuration × ambientG.Configuration) :
    jointLaw (fromPair z) = firstSource z.1 * secondSource z.2 := law_fromPair _ _ _

lemma firstSource_ne_zero (ω : ambientG.Configuration) : firstSource ω ≠ 0 := by
  unfold firstSource
  exact FK.Finite.BlockResampling.fkPMF_ne_zero ambientG
    (by norm_num) (by norm_num) (by norm_num) _ ω

lemma secondSource_ne_zero (ω : ambientG.Configuration) : secondSource ω ≠ 0 := by
  unfold secondSource
  exact FK.Finite.BlockResampling.fkPMF_ne_zero ambientG
    (by norm_num) (by norm_num) (by norm_num) _ ω

/-- A supported source pair has positive joint mass. -/
lemma jointLaw_fromPair_ne_zero (z : ambientG.Configuration × ambientG.Configuration) :
    jointLaw (fromPair z) ≠ 0 := by
  rw [jointLaw_fromPair]
  exact mul_ne_zero (firstSource_ne_zero z.1) (secondSource_ne_zero z.2)

/-- Candidate exchange does not preserve the joint PMF: its two candidate
marginals are the two different source laws. -/
theorem jointLaw_map_swap_ne :
    jointLaw.map swapCandidates ≠ jointLaw := by
  intro h
  have hm := congrArg (fun P : PMF Joint ↦ P.map (fun z : Joint ↦ z.1)) h
  rw [PMF.map_comp] at hm
  change (jointLaw.map (fun z : Joint ↦ z.2.1)) =
    jointLaw.map (fun z : Joint ↦ z.1) at hm
  change (law firstSource secondSource).map (fun z : Joint ↦ z.2.1) =
    (law firstSource secondSource).map (fun z : Joint ↦ z.1) at hm
  rw [law_map_second, law_map_first] at hm
  exact firstSource_ne_secondSource hm.symm

/-- If the dominant is compatible with the two sources and its exterior is
closed, both source exteriors are closed as well. -/
lemma sources_closed_of_join {z : Joint}
    (hjoin : z.2.2 = dominant z.1 z.2.1) (hclosed : ExteriorClosed z.2.2) :
    ExteriorClosed z.1 ∧ ExteriorClosed z.2.1 := by
  constructor
  · intro e
    change z.1 (Sum.inr e) = false
    have he := hclosed e
    change z.2.2 (Sum.inr e) = false at he
    have hd := congrFun hjoin (Sum.inr e)
    rw [he] at hd
    cases hx : z.1 (Sum.inr e) with
    | false => rfl
    | true =>
        have ht : false = true := by
          calc
            false = dominant z.1 z.2.1 (Sum.inr e) := hd
            _ = true := by simp [dominant, hx]
        cases ht
  · intro e
    change z.2.1 (Sum.inr e) = false
    have he := hclosed e
    change z.2.2 (Sum.inr e) = false at he
    have hd := congrFun hjoin (Sum.inr e)
    rw [he] at hd
    cases hx : z.2.1 (Sum.inr e) with
    | false => rfl
    | true =>
        have ht : false = true := by
          calc
            false = dominant z.1 z.2.1 (Sum.inr e) := hd
            _ = true := by simp [dominant, hx]
        cases ht

/-- Pointwise local exchange symmetry on exactly the closed-dominant stratum;
there is no assertion on open-dominant triples. -/
theorem jointLaw_swap_apply_of_closed {z : Joint} (hclosed : ExteriorClosed z.2.2) :
    jointLaw z = jointLaw (swapCandidates z) := by
  change law firstSource secondSource z = law firstSource secondSource (swapCandidates z)
  rw [law_apply, law_apply]
  have hcomm : dominant z.2.1 z.1 = dominant z.1 z.2.1 := by
    funext e
    simp [dominant, Bool.or_comm]
  by_cases hjoin : z.2.2 = dominant z.1 z.2.1
  · have hswap : (swapCandidates z).2.2 =
        dominant (swapCandidates z).1 (swapCandidates z).2.1 := by
      change z.2.2 = dominant z.2.1 z.1
      rw [hcomm]
      exact hjoin
    rw [if_pos hjoin, if_pos hswap]
    change firstSource z.1 * secondSource z.2.1 =
      firstSource z.2.1 * secondSource z.1
    have hc := sources_closed_of_join hjoin hclosed
    exact source_weights_swap_of_closed hc.1 hc.2
  · have hswap : ¬ ((swapCandidates z).2.2 =
        dominant (swapCandidates z).1 (swapCandidates z).2.1) := by
      intro hs
      apply hjoin
      change z.2.2 = dominant z.2.1 z.1 at hs
      rwa [hcomm] at hs
    rw [if_neg hjoin, if_neg hswap]

/-- Edge labels in the interior component. -/
noncomputable def interiorEdges : Finset ambientG.Edge := Finset.univ.image Sum.inl

/-- Stage zero selects the interior on a closed exterior.  Positive stages
select the whole finite graph on that event.  Otherwise they select nothing. -/
noncomputable def region : ℕ → ambientG.Configuration → Finset ambientG.Edge
  | 0, η => if ExteriorClosed η then interiorEdges else ∅
  | _ + 1, η => if ExteriorClosed η then Finset.univ else ∅

lemma measurable_region (n : ℕ) : Measurable (region n) := measurable_of_finite _

lemma region_eq_empty_of_not_closed {η : ambientG.Configuration}
    (hη : ¬ ExteriorClosed η) (n : ℕ) : region n η = ∅ := by
  cases n <;> simp [region, hη]

lemma region_zero_eq_interior_of_closed {η : ambientG.Configuration}
    (hη : ExteriorClosed η) : region 0 η = interiorEdges := by
  simp [region, hη]

lemma region_succ_eq_univ_of_closed {η : ambientG.Configuration}
    (hη : ExteriorClosed η) (n : ℕ) : region (n + 1) η = Finset.univ := by
  simp [region, hη]

lemma monotone_region (η : ambientG.Configuration) :
    Monotone (fun n ↦ region n η) := by
  intro m n hmn
  cases m with
  | zero =>
      cases n with
      | zero => exact le_rfl
      | succ n =>
          by_cases hη : ExteriorClosed η
          · simp [region, hη]
          · simp [region, hη]
  | succ m =>
      cases n with
      | zero => omega
      | succ n => exact le_rfl

/-- Closed-dominant selections are cofinal in the finite edge set from stage
one onward. -/
lemma cofinal_region_of_closed {η : ambientG.Configuration}
    (hη : ExteriorClosed η) (K : Finset ambientG.Edge) :
    ∃ n, K ⊆ region n η :=
  ⟨1, by rw [region_succ_eq_univ_of_closed hη]; exact Finset.subset_univ K⟩

/-- Away from the closed exterior, this deliberately stopped family is not
cofinal.  This records exactly where the reverse-limit interface cannot be
applied globally. -/
theorem not_cofinal_region_of_not_closed {η : ambientG.Configuration}
    (hη : ¬ ExteriorClosed η) : ¬ (∀ K : Finset ambientG.Edge, ∃ n, K ⊆ region n η) := by
  intro hcof
  obtain ⟨n, hn⟩ := hcof {Sum.inl (default : interiorG.Edge)}
  have hmem : Sum.inl (default : interiorG.Edge) ∈ region n η := hn (Finset.mem_singleton_self _)
  rw [region_eq_empty_of_not_closed hη] at hmem
  exact Finset.notMem_empty _ hmem

/-- An interior cylinder, still regarded as a set on the whole two-component
configuration space. -/
def interiorEvent (A : Set interiorG.Configuration) : Set ambientG.Configuration :=
  interiorRestriction ⁻¹' A

lemma exteriorClosed_fromPair {a b : ambientG.Configuration}
    (ha : ExteriorClosed a) (hb : ExteriorClosed b) :
    ExteriorClosed (fromPair (a, b)).2.2 := by
  intro e
  have hae := ha e
  change a (Sum.inr e) = false at hae
  have hbe := hb e
  change b (Sum.inr e) = false at hbe
  change (dominant a b) (Sum.inr e) = false
  simp [dominant, hae, hbe]

lemma swapReadout_history_succ_of_closed (n : ℕ) (z : Joint)
    (hz : ExteriorClosed z.2.2) :
    swapReadout (history region (n + 1) z) = history region (n + 1) z := by
  calc
    swapReadout (history region (n + 1) z) =
        history region (n + 1) (swapCandidates z) :=
      (history_swapCandidates region (n + 1) z).symm
    _ = history region (n + 1) z :=
      history_swapCandidates_of_full region (n + 1) z
        (region_succ_eq_univ_of_closed hz n)

/-- **Nonexchangeable FK stopped-interior identity.**  At every positive stage,
for every interior cylinder and every explicitly supported source pair with
closed exterior, the actual first- and second-source stopped conditional
expectations agree pointwise.  Both source laws and their full joint law are
constructed above; no source-exchange invariance is assumed. -/
theorem condExp_interior_eq_at_closed_fromPair (n : ℕ)
    (a b : ambientG.Configuration) (ha : ExteriorClosed a) (hb : ExteriorClosed b)
    (A : Set interiorG.Configuration) :
    (jointLaw.toMeasure⟦firstEvent (interiorEvent A) | stoppedSigma region (n + 1)⟧)
        (fromPair (a, b)) =
      (jointLaw.toMeasure⟦secondEvent (interiorEvent A) | stoppedSigma region (n + 1)⟧)
        (fromPair (a, b)) := by
  have hclosed := exteriorClosed_fromPair ha hb
  have hread := swapReadout_history_succ_of_closed n (fromPair (a, b)) hclosed
  have hsym : ∀ z, history region (n + 1) z =
      history region (n + 1) (fromPair (a, b)) →
      jointLaw z = jointLaw (swapCandidates z) := by
    intro z hz
    apply jointLaw_swap_apply_of_closed
    have hd := congrArg (fun w : Joint ↦ w.1) hz
    change z.2.2 = (fromPair (a, b)).2.2 at hd
    rw [hd]
    exact hclosed
  exact condExp_first_eq_second_at_of_symmetric jointLaw region measurable_region
    (n + 1) _ hread hsym (interiorEvent A) (fromPair (a, b)) rfl
    (jointLaw_fromPair_ne_zero (a, b))

end FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.ExchangeableFinite
open FKLimit.JointStoppedRegion
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.MarkovFactorization
open FK.InfiniteVolume.NoncoherentCounterexample
open FK.InfiniteVolume.Scope

/-- All-closed mass of the free one-edge law at `q = p = 1/2`. -/
lemma oneEdge_free_allClosed_mass_half :
    interiorG.fkPMF (q := 1 / 2) (p := 1 / 2)
      (by norm_num) (by norm_num) interiorG.freeBoundary interiorG.allClosed =
      (1 / 3 : NNReal) := by
  rw [LabelledMultigraph.fkPMF_apply, oneEdge_free_weight_allClosed_half,
    oneEdge_free_partitionFunction_half]
  norm_num

/-- All-closed mass of the wired one-edge law at `q = p = 1/2`. -/
lemma oneEdge_wired_allClosed_mass_half :
    exteriorG.fkPMF (q := 1 / 2) (p := 1 / 2)
      (by norm_num) (by norm_num) exteriorG.wiredBoundary exteriorG.allClosed =
      (1 / 2 : NNReal) := by
  rw [LabelledMultigraph.fkPMF_apply, oneEdge_wired_weight_allClosed_half,
    oneEdge_wired_partitionFunction_half]
  norm_num

/-- Interior-open, exterior-closed source configuration. -/
def sourceOpen : ambientG.Configuration :=
  joinConfig interiorG.allOpen exteriorG.allClosed

/-- Source configuration with both components closed. -/
def sourceClosed : ambientG.Configuration :=
  joinConfig interiorG.allClosed exteriorG.allClosed

lemma sourceOpen_exteriorClosed : ExteriorClosed sourceOpen := by
  intro e
  rfl

lemma sourceClosed_exteriorClosed : ExteriorClosed sourceClosed := by
  intro e
  rfl

lemma sourceOpen_ne_sourceClosed : sourceOpen ≠ sourceClosed := by
  intro h
  have hd := congrFun h (Sum.inl (default : interiorG.Edge))
  have ht : true = false := hd
  cases ht

lemma firstSource_sourceOpen : firstSource sourceOpen = ((2 / 9 : NNReal) : ℝ≥0∞) := by
  rw [sourceOpen, firstSource_join, oneEdge_free_allOpen_mass_half,
    oneEdge_free_allClosed_mass_half]
  exact_mod_cast (show (2 / 3 : NNReal) * (1 / 3 : NNReal) = 2 / 9 by norm_num)

lemma secondSource_sourceOpen : secondSource sourceOpen = ((1 / 3 : NNReal) : ℝ≥0∞) := by
  rw [sourceOpen, secondSource_join, oneEdge_free_allOpen_mass_half,
    oneEdge_wired_allClosed_mass_half]
  exact_mod_cast (show (2 / 3 : NNReal) * (1 / 2 : NNReal) = 1 / 3 by norm_num)

lemma firstSource_sourceClosed : firstSource sourceClosed = ((1 / 9 : NNReal) : ℝ≥0∞) := by
  rw [sourceClosed, firstSource_join, oneEdge_free_allClosed_mass_half]
  exact_mod_cast (show (1 / 3 : NNReal) * (1 / 3 : NNReal) = 1 / 9 by norm_num)

lemma secondSource_sourceClosed : secondSource sourceClosed = ((1 / 6 : NNReal) : ℝ≥0∞) := by
  rw [sourceClosed, secondSource_join, oneEdge_free_allClosed_mass_half,
    oneEdge_wired_allClosed_mass_half]
  exact_mod_cast (show (1 / 3 : NNReal) * (1 / 2 : NNReal) = 1 / 6 by norm_num)

/-- Every one-edge configuration is either all open or all closed. -/
lemma interiorConfig_eq_allOpen_or_allClosed (ω : interiorG.Configuration) :
    ω = interiorG.allOpen ∨ ω = interiorG.allClosed := by
  cases h : ω default with
  | false =>
      right
      funext e
      rw [Subsingleton.elim e default]
      exact h
  | true =>
      left
      funext e
      rw [Subsingleton.elim e default]
      exact h

/-- Closed-exterior ambient configurations have only the two displayed forms. -/
lemma eq_sourceOpen_or_sourceClosed_of_closed {ω : ambientG.Configuration}
    (hω : ExteriorClosed ω) : ω = sourceOpen ∨ ω = sourceClosed := by
  rcases interiorConfig_eq_allOpen_or_allClosed (interiorRestriction ω) with hi | hi
  · left
    rw [← join_restrictions ω, hi, exteriorRestriction_eq_closed hω]
    rfl
  · right
    rw [← join_restrictions ω, hi, exteriorRestriction_eq_closed hω]
    rfl

lemma dominant_sourceOpen_sourceClosed : dominant sourceOpen sourceClosed = sourceOpen := by
  funext e
  cases e <;> rfl

lemma dominant_sourceClosed_sourceOpen : dominant sourceClosed sourceOpen = sourceOpen := by
  rw [show dominant sourceClosed sourceOpen = dominant sourceOpen sourceClosed by
    funext e
    simp [dominant, Bool.or_comm], dominant_sourceOpen_sourceClosed]

lemma dominant_sourceOpen_sourceOpen : dominant sourceOpen sourceOpen = sourceOpen := by
  funext e
  simp [dominant]

/-- The three source pairs with join `sourceOpen`. -/
def pairOC : ambientG.Configuration × ambientG.Configuration := (sourceOpen, sourceClosed)
def pairOO : ambientG.Configuration × ambientG.Configuration := (sourceOpen, sourceOpen)
def pairCO : ambientG.Configuration × ambientG.Configuration := (sourceClosed, sourceOpen)

lemma pairOC_ne_pairOO : pairOC ≠ pairOO := by
  intro h
  exact sourceOpen_ne_sourceClosed (congrArg (fun z : ambientG.Configuration ×
    ambientG.Configuration ↦ z.2) h).symm

lemma pairOC_ne_pairCO : pairOC ≠ pairCO := by
  intro h
  exact sourceOpen_ne_sourceClosed (congrArg (fun z : ambientG.Configuration ×
    ambientG.Configuration ↦ z.1) h)

lemma pairOO_ne_pairCO : pairOO ≠ pairCO := by
  intro h
  exact sourceOpen_ne_sourceClosed (congrArg (fun z : ambientG.Configuration ×
    ambientG.Configuration ↦ z.1) h)

/-- Any pair with that join is one of the three displayed pairs. -/
lemma pair_eq_of_dominant_eq_sourceOpen {z : ambientG.Configuration × ambientG.Configuration}
    (hz : dominant z.1 z.2 = sourceOpen) : z = pairOC ∨ z = pairOO ∨ z = pairCO := by
  have hc : ExteriorClosed z.1 ∧ ExteriorClosed z.2 :=
    sources_closed_of_join (z := (z.1, z.2, sourceOpen)) hz.symm sourceOpen_exteriorClosed
  rcases eq_sourceOpen_or_sourceClosed_of_closed hc.1 with ha | ha <;>
    rcases eq_sourceOpen_or_sourceClosed_of_closed hc.2 with hb | hb
  · right; left
    exact Prod.ext ha hb
  · left
    exact Prod.ext ha hb
  · right; right
    exact Prod.ext ha hb
  · exfalso
    rw [ha, hb] at hz
    have hd := congrFun hz (Sum.inl (default : interiorG.Edge))
    have ht : false = true := by
      calc
        false = dominant sourceClosed sourceClosed (Sum.inl default) := by rfl
        _ = sourceOpen (Sum.inl default) := hd
        _ = true := by rfl
    cases ht

end FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.ExchangeableFinite
open FKLimit.JointStoppedRegion
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.MarkovFactorization

/-- The event that the interior one-edge configuration is all open. -/
def interiorOpenEvent : Set ambientG.Configuration := interiorEvent {interiorG.allOpen}

/-- The common readout after full masking at a closed exterior and open
interior dominant. -/
def openHistory : Joint := (sourceOpen, ambientG.allClosed, ambientG.allClosed)

lemma history_fromPair_eq_openHistory_of_dominant
    {z : ambientG.Configuration × ambientG.Configuration}
    (hz : dominant z.1 z.2 = sourceOpen) :
    history region 1 (fromPair z) = openHistory := by
  have hf : region 1 (dominant z.1 z.2) = Finset.univ := by
    rw [hz]
    exact region_succ_eq_univ_of_closed sourceOpen_exteriorClosed 0
  apply Prod.ext
  · exact hz
  · apply Prod.ext
    · change mask (region 1 (dominant z.1 z.2)) z.1 = ambientG.allClosed
      funext e
      simp [hf, LabelledMultigraph.allClosed]
    · change mask (region 1 (dominant z.1 z.2)) z.2 = ambientG.allClosed
      funext e
      simp [hf, LabelledMultigraph.allClosed]

lemma history_pairOC : history region 1 (fromPair pairOC) = openHistory :=
  history_fromPair_eq_openHistory_of_dominant dominant_sourceOpen_sourceClosed

/-- Exact list of independent pairs mapping into the open stopped history. -/
lemma fromPair_preimage_openHistory :
    fromPair ⁻¹' (historyFibre (history region 1) openHistory) =
      {pairOC, pairOO, pairCO} := by
  ext z
  change history region 1 (fromPair z) = openHistory ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    apply pair_eq_of_dominant_eq_sourceOpen
    exact congrArg (fun w : Joint ↦ w.1) hz
  · rintro (rfl | rfl | rfl)
    · exact history_pairOC
    · exact history_fromPair_eq_openHistory_of_dominant dominant_sourceOpen_sourceOpen
    · exact history_fromPair_eq_openHistory_of_dominant dominant_sourceClosed_sourceOpen

/-- Those pairs whose first interior configuration is open are exactly the
first two of the three pairs in the history. -/
lemma fromPair_preimage_openHistory_first :
    fromPair ⁻¹' (historyFibre (history region 1) openHistory ∩
      firstEvent interiorOpenEvent) = {pairOC, pairOO} := by
  ext z
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hzh, hza⟩
    have hz : history region 1 (fromPair z) = openHistory := hzh
    have hdom := congrArg (fun w : Joint ↦ w.1) hz
    rcases pair_eq_of_dominant_eq_sourceOpen hdom with rfl | rfl | rfl
    · left; rfl
    · right; rfl
    · exfalso
      change interiorRestriction sourceClosed = interiorG.allOpen at hza
      have hd := congrFun hza (default : interiorG.Edge)
      have ht : false = true := hd
      cases ht
  · rintro (rfl | rfl)
    · exact ⟨history_pairOC, rfl⟩
    · exact ⟨history_fromPair_eq_openHistory_of_dominant dominant_sourceOpen_sourceOpen,
        rfl⟩

/-- PMF mass on two explicitly distinct atoms. -/
lemma pmf_toMeasure_pair {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) {a b : α} (hab : a ≠ b) : p.toMeasure {a, b} = p a + p b := by
  have hd : Disjoint ({a} : Set α) {b} := Set.disjoint_left.mpr (by
    intro x hxa hxb
    rw [Set.mem_singleton_iff] at hxa hxb
    exact hab (hxa.symm.trans hxb))
  rw [Set.insert_eq, measure_union hd (measurableSet_singleton b),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]

/-- PMF mass on three explicitly distinct atoms. -/
lemma pmf_toMeasure_triple {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    p.toMeasure {a, b, c} = p a + p b + p c := by
  have hd : Disjoint ({a} : Set α) {b, c} := Set.disjoint_left.mpr (by
    intro x hxa hxbc
    rw [Set.mem_singleton_iff] at hxa
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hxbc
    rcases hxbc with hxb | hxc
    · exact hab (hxa.symm.trans hxb)
    · exact hac (hxa.symm.trans hxc))
  rw [Set.insert_eq, measure_union hd ((measurableSet_singleton c).insert b),
    pmf_toMeasure_pair p hbc,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), add_assoc]

/-- Independent pair law before adjoining the dominant. -/
noncomputable def pairLaw : PMF (ambientG.Configuration × ambientG.Configuration) :=
  independentProd firstSource secondSource

lemma pairLaw_pairOC : pairLaw pairOC = ((1 / 27 : NNReal) : ℝ≥0∞) := by
  rw [pairLaw, pairOC, independentProd_apply, firstSource_sourceOpen,
    secondSource_sourceClosed]
  exact_mod_cast (show (2 / 9 : NNReal) * (1 / 6 : NNReal) = 1 / 27 by norm_num)

lemma pairLaw_pairOO : pairLaw pairOO = ((2 / 27 : NNReal) : ℝ≥0∞) := by
  rw [pairLaw, pairOO, independentProd_apply, firstSource_sourceOpen,
    secondSource_sourceOpen]
  exact_mod_cast (show (2 / 9 : NNReal) * (1 / 3 : NNReal) = 2 / 27 by norm_num)

lemma pairLaw_pairCO : pairLaw pairCO = ((1 / 27 : NNReal) : ℝ≥0∞) := by
  rw [pairLaw, pairCO, independentProd_apply, firstSource_sourceClosed,
    secondSource_sourceOpen]
  exact_mod_cast (show (1 / 9 : NNReal) * (1 / 3 : NNReal) = 1 / 27 by norm_num)

lemma jointLaw_toMeasure :
    jointLaw.toMeasure = Measure.map fromPair pairLaw.toMeasure := by
  change ((pairLaw.map fromPair).toMeasure) = Measure.map fromPair pairLaw.toMeasure
  exact (PMF.toMeasure_map fromPair pairLaw (measurable_of_finite _)).symm

/-- The complete open-history fibre has mass `4/27`. -/
lemma pairLaw_openHistory_mass :
    pairLaw.toMeasure (fromPair ⁻¹' (historyFibre (history region 1) openHistory)) =
      ((4 / 27 : NNReal) : ℝ≥0∞) := by
  rw [fromPair_preimage_openHistory, pmf_toMeasure_triple pairLaw
    pairOC_ne_pairOO pairOC_ne_pairCO pairOO_ne_pairCO,
    pairLaw_pairOC, pairLaw_pairOO, pairLaw_pairCO]
  exact_mod_cast (show (1 / 27 : NNReal) + 2 / 27 + 1 / 27 = 4 / 27 by norm_num)

/-- The numerator carried by first-interior-open pairs has mass `1/9`. -/
lemma pairLaw_openHistory_first_mass :
    pairLaw.toMeasure (fromPair ⁻¹' (historyFibre (history region 1) openHistory ∩
      firstEvent interiorOpenEvent)) = ((1 / 9 : NNReal) : ℝ≥0∞) := by
  rw [fromPair_preimage_openHistory_first, pmf_toMeasure_pair pairLaw pairOC_ne_pairOO,
    pairLaw_pairOC, pairLaw_pairOO]
  exact_mod_cast (show (1 / 27 : NNReal) + 2 / 27 = 1 / 9 by norm_num)

/-- Exact normalized stopped-fibre law for the interior-open cylinder. -/
theorem historyCond_openFirst :
    historyCond jointLaw.toMeasure (history region 1) openHistory
      (firstEvent interiorOpenEvent) = ((3 / 4 : NNReal) : ℝ≥0∞) := by
  rw [historyCond_apply jointLaw.toMeasure (measurable_history region measurable_region 1),
    jointLaw_toMeasure,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    pairLaw_openHistory_mass, pairLaw_openHistory_first_mass]
  have h : (((4 / 27 : NNReal))⁻¹ * (1 / 9 : NNReal) = 3 / 4) := by norm_num
  rw [← ENNReal.coe_inv (by norm_num : (4 / 27 : NNReal) ≠ 0), ← ENNReal.coe_mul]
  exact congrArg (fun r : NNReal ↦ (r : ℝ≥0∞)) h

/-- Actual first-source stopped conditional expectation: the common value is
exactly `3/4`, not an asserted fixed-stage average or a source-swap consequence. -/
theorem condExp_first_interiorOpen_at_pairOC :
    (jointLaw.toMeasure⟦firstEvent interiorOpenEvent | stoppedSigma region 1⟧)
      (fromPair pairOC) = 3 / 4 := by
  have h₁ := eq_of_ae_eq_of_pmf_ne_zero jointLaw _ _ (fromPair pairOC)
    (jointLaw_fromPair_ne_zero pairOC)
    (FiniteHistory.fibreAverage_ae_eq_condExp jointLaw (history region 1)
      (firstEvent interiorOpenEvent))
  calc
    (jointLaw.toMeasure⟦firstEvent interiorOpenEvent | stoppedSigma region 1⟧)
        (fromPair pairOC) =
      FiniteHistory.fibreAverage jointLaw (history region 1)
        (firstEvent interiorOpenEvent) (fromPair pairOC) := h₁.symm
    _ = 3 / 4 := by
      unfold FiniteHistory.fibreAverage
      rw [history_pairOC, historyCond_openFirst]
      norm_num

/-- The second-source conditional has the same exact value. -/
theorem condExp_second_interiorOpen_at_pairOC :
    (jointLaw.toMeasure⟦secondEvent interiorOpenEvent | stoppedSigma region 1⟧)
      (fromPair pairOC) = 3 / 4 := by
  calc
    (jointLaw.toMeasure⟦secondEvent interiorOpenEvent | stoppedSigma region 1⟧)
        (fromPair pairOC) =
      (jointLaw.toMeasure⟦firstEvent interiorOpenEvent | stoppedSigma region 1⟧)
        (fromPair pairOC) := by
      exact (condExp_interior_eq_at_closed_fromPair 0 sourceOpen sourceClosed
        sourceOpen_exteriorClosed sourceClosed_exteriorClosed {interiorG.allOpen}).symm
    _ = 3 / 4 := condExp_first_interiorOpen_at_pairOC

end FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK

open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite

/-- The concrete FK joint law in the native `ProbabilityMeasure` interface. -/
noncomputable def jointProbability : ProbabilityMeasure Joint :=
  probabilityLaw firstSource secondSource

theorem jointProbability_map_first :
    jointProbability.map (fun z : Joint ↦ z.1) =
      (⟨firstSource.toMeasure, inferInstance⟩ : ProbabilityMeasure ambientG.Configuration) :=
  probabilityLaw_map_first firstSource secondSource

theorem jointProbability_map_second :
    jointProbability.map (fun z : Joint ↦ z.2.1) =
      (⟨secondSource.toMeasure, inferInstance⟩ : ProbabilityMeasure ambientG.Configuration) :=
  probabilityLaw_map_second firstSource secondSource

theorem jointProbability_ae_ordered :
    ∀ᵐ z ∂(jointProbability : Measure Joint), z.1 ≤ z.2.2 ∧ z.2.1 ≤ z.2.2 :=
  ae_ordered firstSource secondSource

end FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK

namespace FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK
open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.MarkovFactorization

/-- Interior-closed, exterior-open source, used only to exhibit the exact
failure locus of global cofinality. -/
def sourceExteriorOpen : ambientG.Configuration :=
  joinConfig interiorG.allClosed exteriorG.allOpen

lemma not_exteriorClosed_sourceExteriorOpen : ¬ ExteriorClosed sourceExteriorOpen := by
  intro h
  have hd := h default
  have ht : true = false := hd
  cases ht

lemma dominant_sourceExteriorOpen_sourceExteriorOpen :
    dominant sourceExteriorOpen sourceExteriorOpen = sourceExteriorOpen := by
  funext e
  simp [dominant]

/-- A positive-mass supported point at which the selected family is not
cofinal.  The failure is not confined to the zero--mass part of the coupling. -/
theorem positive_not_cofinal_witness :
    jointLaw (fromPair (sourceExteriorOpen, sourceExteriorOpen)) ≠ 0 ∧
      ¬ (∀ K : Finset ambientG.Edge, ∃ n,
        K ⊆ region n (fromPair (sourceExteriorOpen, sourceExteriorOpen)).2.2) := by
  refine ⟨jointLaw_fromPair_ne_zero _, not_cofinal_region_of_not_closed ?_⟩
  change ¬ ExteriorClosed (dominant sourceExteriorOpen sourceExteriorOpen)
  rw [dominant_sourceExteriorOpen_sourceExteriorOpen]
  exact not_exteriorClosed_sourceExteriorOpen

/-- The positive closed pair used for the `3/4` evaluation has ordinary
pointwise cofinality from stage one. -/
theorem positive_closed_cofinal_witness (K : Finset ambientG.Edge) :
    jointLaw (fromPair pairOC) ≠ 0 ∧
      ∃ n, K ⊆ region n (fromPair pairOC).2.2 := by
  refine ⟨jointLaw_fromPair_ne_zero _, ?_⟩
  change ∃ n, K ⊆ region n (dominant sourceOpen sourceClosed)
  rw [dominant_sourceOpen_sourceClosed]
  exact cofinal_region_of_closed sourceOpen_exteriorClosed K

end FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric

/-! ## Numbered statement types and axiom audit -/

-- 001. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.dominant
-- 001. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.dominant

-- 002. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.fromPair
-- 002. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.fromPair

-- 003. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.fromPair_injective
-- 003. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.fromPair_injective

-- 004. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.law
-- 004. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.law

-- 005. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.probabilityLaw
-- 005. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.probabilityLaw

-- 006. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.independentProd_map_fst
-- 006. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.independentProd_map_fst

-- 007. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.independentProd_map_snd
-- 007. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.independentProd_map_snd

-- 008. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.law_apply
-- 008. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.law_apply

-- 009. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.law_map_first
-- 009. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.law_map_first

-- 010. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.law_map_second
-- 010. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.law_map_second

-- 011. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.ordered_of_mem_support
-- 011. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.ordered_of_mem_support

-- 012. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.ae_ordered
-- 012. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.ae_ordered

-- 013. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.probabilityLaw_map_first
-- 013. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.probabilityLaw_map_first

-- 014. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.probabilityLaw_map_second
-- 014. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.probabilityLaw_map_second

-- 015. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.map_swapCandidates_restrict_of_symmetric
-- 015. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.map_swapCandidates_restrict_of_symmetric

-- 016. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.historyCond_first_eq_second_of_symmetric
-- 016. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.historyCond_first_eq_second_of_symmetric

-- 017. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.condExp_first_eq_second_ae_on_symmetric_fibre
-- 017. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.condExp_first_eq_second_ae_on_symmetric_fibre

-- 018. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.eq_of_ae_eq_of_pmf_ne_zero
-- 018. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.eq_of_ae_eq_of_pmf_ne_zero

-- 019. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.condExp_first_eq_second_at_of_symmetric
-- 019. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.condExp_first_eq_second_at_of_symmetric

-- 020. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.interiorG
-- 020. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.interiorG

-- 021. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.exteriorG
-- 021. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.exteriorG

-- 022. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.ambientG
-- 022. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.ambientG

-- 023. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Joint
-- 023. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Joint

-- 024. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.interiorRestriction
-- 024. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.interiorRestriction

-- 025. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.exteriorRestriction
-- 025. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.exteriorRestriction

-- 026. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.join_restrictions
-- 026. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.join_restrictions

-- 027. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.ExteriorClosed
-- 027. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.ExteriorClosed

-- 028. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.firstSource
-- 028. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.firstSource

-- 029. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.secondSource
-- 029. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.secondSource

-- 030. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.firstSource_join
-- 030. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.firstSource_join

-- 031. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.secondSource_join
-- 031. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.secondSource_join

-- 032. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.firstSource_apply
-- 032. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.firstSource_apply

-- 033. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.secondSource_apply
-- 033. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.secondSource_apply

-- 034. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.firstSource_allOpen_mass
-- 034. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.firstSource_allOpen_mass

-- 035. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.secondSource_allOpen_mass
-- 035. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.secondSource_allOpen_mass

-- 036. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.firstSource_ne_secondSource
-- 036. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.firstSource_ne_secondSource

-- 037. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.exteriorRestriction_eq_closed
-- 037. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.exteriorRestriction_eq_closed

-- 038. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.source_weights_swap_of_closed
-- 038. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.source_weights_swap_of_closed

-- 039. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.jointLaw
-- 039. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.jointLaw

-- 040. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.jointLaw_fromPair
-- 040. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.jointLaw_fromPair

-- 041. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.firstSource_ne_zero
-- 041. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.firstSource_ne_zero

-- 042. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.secondSource_ne_zero
-- 042. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.secondSource_ne_zero

-- 043. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.jointLaw_fromPair_ne_zero
-- 043. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.jointLaw_fromPair_ne_zero

-- 044. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.jointLaw_map_swap_ne
-- 044. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.jointLaw_map_swap_ne

-- 045. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.sources_closed_of_join
-- 045. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.sources_closed_of_join

-- 046. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.jointLaw_swap_apply_of_closed
-- 046. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.jointLaw_swap_apply_of_closed

-- 047. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.interiorEdges
-- 047. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.interiorEdges

-- 048. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.region
-- 048. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.region

-- 049. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.measurable_region
-- 049. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.measurable_region

-- 050. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.region_eq_empty_of_not_closed
-- 050. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.region_eq_empty_of_not_closed

-- 051. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.region_zero_eq_interior_of_closed
-- 051. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.region_zero_eq_interior_of_closed

-- 052. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.region_succ_eq_univ_of_closed
-- 052. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.region_succ_eq_univ_of_closed

-- 053. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.monotone_region
-- 053. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.monotone_region

-- 054. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.cofinal_region_of_closed
-- 054. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.cofinal_region_of_closed

-- 055. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.not_cofinal_region_of_not_closed
-- 055. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.not_cofinal_region_of_not_closed

-- 056. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.interiorEvent
-- 056. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.interiorEvent

-- 057. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.exteriorClosed_fromPair
-- 057. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.exteriorClosed_fromPair

-- 058. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.swapReadout_history_succ_of_closed
-- 058. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.swapReadout_history_succ_of_closed

-- 059. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.condExp_interior_eq_at_closed_fromPair
-- 059. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.condExp_interior_eq_at_closed_fromPair

-- 060. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.oneEdge_free_allClosed_mass_half
-- 060. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.oneEdge_free_allClosed_mass_half

-- 061. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.oneEdge_wired_allClosed_mass_half
-- 061. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.oneEdge_wired_allClosed_mass_half

-- 062. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceOpen
-- 062. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceOpen

-- 063. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceClosed
-- 063. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceClosed

-- 064. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceOpen_exteriorClosed
-- 064. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceOpen_exteriorClosed

-- 065. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceClosed_exteriorClosed
-- 065. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceClosed_exteriorClosed

-- 066. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceOpen_ne_sourceClosed
-- 066. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceOpen_ne_sourceClosed

-- 067. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.firstSource_sourceOpen
-- 067. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.firstSource_sourceOpen

-- 068. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.secondSource_sourceOpen
-- 068. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.secondSource_sourceOpen

-- 069. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.firstSource_sourceClosed
-- 069. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.firstSource_sourceClosed

-- 070. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.secondSource_sourceClosed
-- 070. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.secondSource_sourceClosed

-- 071. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.interiorConfig_eq_allOpen_or_allClosed
-- 071. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.interiorConfig_eq_allOpen_or_allClosed

-- 072. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.eq_sourceOpen_or_sourceClosed_of_closed
-- 072. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.eq_sourceOpen_or_sourceClosed_of_closed

-- 073. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.dominant_sourceOpen_sourceClosed
-- 073. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.dominant_sourceOpen_sourceClosed

-- 074. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.dominant_sourceClosed_sourceOpen
-- 074. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.dominant_sourceClosed_sourceOpen

-- 075. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.dominant_sourceOpen_sourceOpen
-- 075. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.dominant_sourceOpen_sourceOpen

-- 076. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairOC
-- 076. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairOC

-- 077. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairOO
-- 077. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairOO

-- 078. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairCO
-- 078. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairCO

-- 079. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairOC_ne_pairOO
-- 079. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairOC_ne_pairOO

-- 080. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairOC_ne_pairCO
-- 080. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairOC_ne_pairCO

-- 081. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairOO_ne_pairCO
-- 081. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairOO_ne_pairCO

-- 082. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pair_eq_of_dominant_eq_sourceOpen
-- 082. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pair_eq_of_dominant_eq_sourceOpen

-- 083. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.interiorOpenEvent
-- 083. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.interiorOpenEvent

-- 084. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.openHistory
-- 084. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.openHistory

-- 085. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.history_fromPair_eq_openHistory_of_dominant
-- 085. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.history_fromPair_eq_openHistory_of_dominant

-- 086. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.history_pairOC
-- 086. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.history_pairOC

-- 087. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.fromPair_preimage_openHistory
-- 087. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.fromPair_preimage_openHistory

-- 088. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.fromPair_preimage_openHistory_first
-- 088. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.fromPair_preimage_openHistory_first

-- 089. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pmf_toMeasure_pair
-- 089. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pmf_toMeasure_pair

-- 090. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pmf_toMeasure_triple
-- 090. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pmf_toMeasure_triple

-- 091. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw
-- 091. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw

-- 092. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_pairOC
-- 092. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_pairOC

-- 093. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_pairOO
-- 093. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_pairOO

-- 094. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_pairCO
-- 094. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_pairCO

-- 095. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.jointLaw_toMeasure
-- 095. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.jointLaw_toMeasure

-- 096. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_openHistory_mass
-- 096. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_openHistory_mass

-- 097. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_openHistory_first_mass
-- 097. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.pairLaw_openHistory_first_mass

-- 098. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyCond_openFirst
-- 098. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.historyCond_openFirst

-- 099. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.condExp_first_interiorOpen_at_pairOC
-- 099. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.condExp_first_interiorOpen_at_pairOC

-- 100. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.condExp_second_interiorOpen_at_pairOC
-- 100. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.condExp_second_interiorOpen_at_pairOC

-- 101. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.jointProbability
-- 101. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.jointProbability

-- 102. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.jointProbability_map_first
-- 102. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.jointProbability_map_first

-- 103. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.jointProbability_map_second
-- 103. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.jointProbability_map_second

-- 104. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.jointProbability_ae_ordered
-- 104. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.jointProbability_ae_ordered

-- 105. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceExteriorOpen
-- 105. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.sourceExteriorOpen

-- 106. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.not_exteriorClosed_sourceExteriorOpen
-- 106. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.not_exteriorClosed_sourceExteriorOpen

-- 107. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.dominant_sourceExteriorOpen_sourceExteriorOpen
-- 107. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.dominant_sourceExteriorOpen_sourceExteriorOpen

-- 108. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.positive_not_cofinal_witness
-- 108. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.positive_not_cofinal_witness

-- 109. Statement type.
#check FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.positive_closed_cofinal_witness
-- 109. Axiom dependencies.
#print axioms FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.positive_closed_cofinal_witness
