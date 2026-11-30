import FK.FibreCylinder
import FK.ReverseMartingale
import Mathlib.Probability.Kernel.Condexp

/-!
# A genuine joint stopped-history kernel on an ordered triple

For a random region `T n` read from the dominant coordinate, the stopped
history at time `n` retains the whole dominant coordinate and the two candidate
configurations outside `T n`.  Retaining the dominant coordinate is essential:
it computes all later region labels, so masking by a larger region really gives
an antitone sequence of sigma-algebras.  This is not the fixed-region marginal
sigma-algebra diagnosed by `StoppedConditionalObstruction`.

The regular conditional probability on this history is an actual Markov kernel
and mixes back to the joint law.  The generic reverse-martingale theorem proves
almost-everywhere convergence to the infimum stopped history.  If the two
candidate stages eventually agree almost surely, their common limit identifies
the two original cylinder masses after integration.  That eventual agreement
is kept as the precise model-specific input; no fixed-stage or conditional-
independence substitute is asserted.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators

noncomputable section

namespace FKLimit.JointStoppedKernel

universe u

variable {E : Type u}

/-- `(first candidate, second candidate, common dominant)`. -/
abbrev Triple (E : Type*) := Configuration E × Configuration E × Configuration E

/-- Close all edges in `S`, retaining the configuration outside `S`. -/
noncomputable def mask (S : Finset E) (ω : Configuration E) : Configuration E := by
  classical
  exact fun e => if e ∈ S then false else ω e

@[simp] lemma mask_apply_of_mem {S : Finset E} {ω : Configuration E} {e : E}
    (he : e ∈ S) : mask S ω e = false := by
  classical
  simp [mask, he]

@[simp] lemma mask_apply_of_not_mem {S : Finset E} {ω : Configuration E} {e : E}
    (he : e ∉ S) : mask S ω e = ω e := by
  classical
  simp [mask, he]

lemma mask_mask_of_subset {S U : Finset E} (hSU : S ⊆ U) (ω : Configuration E) :
    mask U (mask S ω) = mask U ω := by
  classical
  funext e
  by_cases heU : e ∈ U
  · simp [heU]
  · have heS : e ∉ S := fun heS => heU (hSU heS)
    simp [heU, heS]

lemma measurable_mask (S : Finset E) : Measurable (mask (E := E) S) := by
  classical
  apply Measurable.of_eval
  intro e
  by_cases he : e ∈ S
  · simp [mask, he]
  · simpa [mask, he] using (measurable_pi_apply e)

variable [Countable E]

lemma measurableSet_mem_randomRegion [MeasurableSpace Ω] {T : Ω → Finset E}
    (hT : Measurable T) (e : E) : MeasurableSet {η | e ∈ T η} := by
  have hs : MeasurableSet {S : Finset E | e ∈ S} := MeasurableSet.of_discrete
  simpa only [Set.preimage_ofPred_eq] using hT hs

/-- Mask the first candidate outside its region read from the dominant. -/
noncomputable def firstMasked (T : Configuration E → Finset E) : Triple E → Configuration E :=
  fun z => mask (T z.2.2) z.1

/-- Mask the second candidate outside its region read from the dominant. -/
noncomputable def secondMasked (T : Configuration E → Finset E) : Triple E → Configuration E :=
  fun z => mask (T z.2.2) z.2.1

lemma measurable_firstMasked (T : Configuration E → Finset E) (hT : Measurable T) :
    Measurable (firstMasked T) := by
  classical
  apply Measurable.of_eval
  intro e
  exact Measurable.ite
    (measurableSet_mem_randomRegion (hT.comp measurable_snd.snd) e)
    measurable_const ((measurable_pi_apply e).comp measurable_fst)

lemma measurable_secondMasked (T : Configuration E → Finset E) (hT : Measurable T) :
    Measurable (secondMasked T) := by
  classical
  apply Measurable.of_eval
  intro e
  exact Measurable.ite
    (measurableSet_mem_randomRegion (hT.comp measurable_snd.snd) e)
    measurable_const ((measurable_pi_apply e).comp measurable_snd.fst)

/-- The actual joint stopped readout.  The dominant is retained in full; only
candidate coordinates inside the selected region are hidden. -/
noncomputable def history (T : ℕ → Configuration E → Finset E) (n : ℕ) :
    Triple E → Triple E :=
  fun z => (z.2.2, firstMasked (T n) z, secondMasked (T n) z)

/-- Further masking of an already recorded history at a later region. -/
noncomputable def advance (T : Configuration E → Finset E) : Triple E → Triple E :=
  fun h => (h.1, mask (T h.1) h.2.1, mask (T h.1) h.2.2)

lemma measurable_advance (T : Configuration E → Finset E) (hT : Measurable T) :
    Measurable (advance T) := by
  have hfirst : Measurable (fun h : Triple E => mask (T h.1) h.2.1) := by
    classical
    apply Measurable.of_eval
    intro e
    exact Measurable.ite
      (measurableSet_mem_randomRegion (hT.comp measurable_fst) e)
      measurable_const ((measurable_pi_apply e).comp measurable_snd.fst)
  have hsecond : Measurable (fun h : Triple E => mask (T h.1) h.2.2) := by
    classical
    apply Measurable.of_eval
    intro e
    exact Measurable.ite
      (measurableSet_mem_randomRegion (hT.comp measurable_fst) e)
      measurable_const ((measurable_pi_apply e).comp measurable_snd.snd)
  exact measurable_fst.prodMk (hfirst.prodMk hsecond)

omit [Countable E] in
lemma history_advance (T : ℕ → Configuration E → Finset E)
    (hmono : ∀ η, Monotone (fun n => T n η)) {m n : ℕ} (hnm : n ≤ m) :
    history T m = advance (T m) ∘ history T n := by
  funext z
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact (mask_mask_of_subset (hmono z.2.2 hnm) z.1).symm
    · exact (mask_mask_of_subset (hmono z.2.2 hnm) z.2.1).symm

/-- The stopped-history sigma-algebra on the joint ordered triple. -/
@[instance_reducible] noncomputable def stoppedSigma (T : ℕ → Configuration E → Finset E) (n : ℕ) :
    MeasurableSpace (Triple E) :=
  MeasurableSpace.comap (history T n) inferInstance

lemma measurable_history (T : ℕ → Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n)) (n : ℕ) : Measurable (history T n) :=
  measurable_snd.snd.prodMk
    ((measurable_firstMasked (T n) (hT n)).prodMk
      (measurable_secondMasked (T n) (hT n)))

lemma stoppedSigma_le (T : ℕ → Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n)) (n : ℕ) :
    stoppedSigma T n ≤ (inferInstance : MeasurableSpace (Triple E)) :=
  (measurable_history T hT n).comap_le

lemma measurable_history_later_of_le (T : ℕ → Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n)) (hmono : ∀ η, Monotone (fun n => T n η))
    {m n : ℕ} (hnm : n ≤ m) : Measurable[stoppedSigma T n] (history T m) := by
  rw [history_advance T hmono hnm]
  exact (measurable_advance (T m) (hT m)).comp (comap_measurable _)

/-- The genuine joint stopped histories form a reverse filtration. -/
theorem stoppedSigma_antitone (T : ℕ → Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n)) (hmono : ∀ η, Monotone (fun n => T n η)) :
    Antitone (stoppedSigma T) := by
  intro m n hmn
  exact (measurable_history_later_of_le T hT hmono hmn).comap_le

/-- The normalized regular conditional kernel on the actual stopped history. -/
noncomputable def stoppedKernel
    (γ : ProbabilityMeasure (Triple E)) (T : ℕ → Configuration E → Finset E) (n : ℕ) :
    @Kernel (Triple E) (Triple E) (stoppedSigma T n) inferInstance :=
  condExpKernel (γ : Measure (Triple E)) (stoppedSigma T n)

instance stoppedKernel_isMarkov
    (γ : ProbabilityMeasure (Triple E)) (T : ℕ → Configuration E → Finset E) (n : ℕ) :
    IsMarkovKernel (stoppedKernel γ T n) := by
  unfold stoppedKernel
  infer_instance

/-- Mixing measure on stopped-history indices, normalized by construction. -/
noncomputable def stoppedIndexMeasure
    (γ : ProbabilityMeasure (Triple E)) (T : ℕ → Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n)) (n : ℕ) :
    @ProbabilityMeasure (Triple E) (stoppedSigma T n) :=
  ⟨(γ : Measure (Triple E)).trim (stoppedSigma_le T hT n),
    isProbabilityMeasure_iff.2 (by
      rw [trim_measurableSet_eq (stoppedSigma_le T hT n) MeasurableSet.univ]
      exact measure_univ)⟩

/-- Proper weighted-fibre decomposition: normalized stopped fibres integrate
with their actual history weights back to the original joint law. -/
theorem stoppedKernel_comp_trim
    (γ : ProbabilityMeasure (Triple E)) (T : ℕ → Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n)) (n : ℕ) :
    stoppedKernel γ T n ∘ₘ
      (stoppedIndexMeasure γ T hT n : @Measure (Triple E) (stoppedSigma T n)) =
      (γ : Measure (Triple E)) := by
  exact condExpKernel_comp_trim (stoppedSigma_le T hT n)


/-- Reverse-martingale convergence for an elementary event on the actual joint
stopped filtration.  Cofinality is not needed for this analytic statement. -/
theorem tendsto_ae_condExp_indicator_stoppedSigma
    (γ : ProbabilityMeasure (Triple E)) (T : ℕ → Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n)) (hmono : ∀ η, Monotone (fun n => T n η))
    {B : Set (Triple E)} (hB : MeasurableSet B) :
    ∀ᵐ z ∂(γ : Measure (Triple E)),
      Tendsto (fun n => ((γ : Measure (Triple E))⟦B | stoppedSigma T n⟧) z)
        atTop (𝓝 (((γ : Measure (Triple E))⟦B | ⨅ n, stoppedSigma T n⟧) z)) := by
  have hleInf : (⨅ n, stoppedSigma T n) ≤
      (inferInstance : MeasurableSpace (Triple E)) :=
    (iInf_le (fun n => stoppedSigma T n) 0).trans (stoppedSigma_le T hT 0)
  exact FK.tendsto_ae_condExp_indicator_iInf
    (stoppedSigma_antitone T hT hmono) (stoppedSigma_le T hT) hleInf hB

/-- The observable supported by the first candidate's copy of `A`. -/
abbrev firstEvent (A : Set (Configuration E)) : Set (Triple E) := Prod.fst ⁻¹' A

/-- The observable supported by the second candidate's copy of `A`. -/
abbrev secondEvent (A : Set (Configuration E)) : Set (Triple E) :=
  (fun z : Triple E => z.2.1) ⁻¹' A

/-- Two actual stopped conditional-probability sequences with almost-sure
eventual agreement have the same integrated event mass. -/
theorem measureReal_jointCylinder_eq_of_eventuallyEq_stoppedCondExp
    (γ : ProbabilityMeasure (Triple E)) (T : ℕ → Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n)) (hmono : ∀ η, Monotone (fun n => T n η))
    {A : Set (Configuration E)} (hA : MeasurableSet A)
    (hcommon : ∀ᵐ z ∂(γ : Measure (Triple E)), ∀ᶠ n in atTop,
      (((γ : Measure (Triple E))⟦firstEvent A | stoppedSigma T n⟧) z) =
      (((γ : Measure (Triple E))⟦secondEvent A | stoppedSigma T n⟧) z)) :
    (γ : Measure (Triple E)).real (firstEvent A) =
      (γ : Measure (Triple E)).real (secondEvent A) := by
  have hfirst : MeasurableSet (firstEvent A) := hA.preimage measurable_fst
  have hsecond : MeasurableSet (secondEvent A) := hA.preimage measurable_snd.fst
  have hleInf : (⨅ n, stoppedSigma T n) ≤
      (inferInstance : MeasurableSpace (Triple E)) :=
    (iInf_le (fun n => stoppedSigma T n) 0).trans (stoppedSigma_le T hT 0)
  have hlim₁ := tendsto_ae_condExp_indicator_stoppedSigma γ T hT hmono hfirst
  have hlim₂ := tendsto_ae_condExp_indicator_stoppedSigma γ T hT hmono hsecond
  have heq : ∀ᵐ z ∂(γ : Measure (Triple E)),
      (((γ : Measure (Triple E))⟦firstEvent A | ⨅ n, stoppedSigma T n⟧) z) =
      (((γ : Measure (Triple E))⟦secondEvent A | ⨅ n, stoppedSigma T n⟧) z) := by
    filter_upwards [hlim₁, hlim₂, hcommon] with z hz₁ hz₂ hzc
    exact tendsto_nhds_unique (hz₁.congr' hzc) hz₂
  have hInt := integral_congr_ae heq
  rw [integral_condExp hleInf, integral_condExp hleInf,
    integral_indicator_const (1 : ℝ) hfirst,
    integral_indicator_const (1 : ℝ) hsecond] at hInt
  simpa using hInt

/-- At a fixed cylinder, support enclosure reduces to eventual agreement.
This is exactly where monotonicity and cofinality of the random regions enter. -/
theorem measureReal_jointCylinder_eq_of_stoppedCondExp_eq_on_support
    (γ : ProbabilityMeasure (Triple E)) (T : ℕ → Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n)) (hmono : ∀ η, Monotone (fun n => T n η))
    {S : Finset E} {A : Set (Configuration E)} (hA : MeasurableSet A)
    (hcof : ∀ᵐ z ∂(γ : Measure (Triple E)), ∃ n, S ⊆ T n z.2.2)
    (hstage : ∀ᵐ z ∂(γ : Measure (Triple E)), ∀ n, S ⊆ T n z.2.2 →
      (((γ : Measure (Triple E))⟦firstEvent A | stoppedSigma T n⟧) z) =
      (((γ : Measure (Triple E))⟦secondEvent A | stoppedSigma T n⟧) z)) :
    (γ : Measure (Triple E)).real (firstEvent A) =
      (γ : Measure (Triple E)).real (secondEvent A) := by
  apply measureReal_jointCylinder_eq_of_eventuallyEq_stoppedCondExp γ T hT hmono hA
  filter_upwards [hcof, hstage] with z hz hzs
  obtain ⟨N, hN⟩ := hz
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hzs n (hN.trans (hmono z.2.2 hn))


/-- The normalized fibre computes the same stopped conditional probability. -/
theorem stoppedKernel_real_ae_eq_condExp
    (γ : ProbabilityMeasure (Triple E)) (T : ℕ → Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n)) (n : ℕ) {B : Set (Triple E)}
    (hB : MeasurableSet B) :
    (fun z => ((stoppedKernel γ T n) z).real B) =ᵐ[(γ : Measure (Triple E))]
      (γ : Measure (Triple E))⟦B | stoppedSigma T n⟧ := by
  exact condExpKernel_ae_eq_condExp (stoppedSigma_le T hT n) hB

/-- Model-specific agreement input for every finite-support cylinder.  Only
stages whose random region contains the cylinder support are constrained. -/
def CofinalJointStoppedAgreement
    (γ : ProbabilityMeasure (Triple E)) (T : ℕ → Configuration E → Finset E) : Prop :=
  ∀ (S : Finset E) (A : Set (Configuration E)),
    FKLimit.DependsOnCoordinates A S →
    ∀ᵐ z ∂(γ : Measure (Triple E)), ∀ n, S ⊆ T n z.2.2 →
      (((γ : Measure (Triple E))⟦firstEvent A | stoppedSigma T n⟧) z) =
      (((γ : Measure (Triple E))⟦secondEvent A | stoppedSigma T n⟧) z)

/-- **Joint stopped-kernel cylinder theorem.**  With exact first two marginals,
measurable increasing cofinal dominant regions, and agreement of the actual
joint stopped conditionals after support enclosure, the two candidate laws
have the same mass on every cylinder and hence are equal.  No product coupling,
conditional independence, tail zero-one law, or fixed-stage averaging is used. -/
theorem probabilityMeasure_eq_of_cofinalJointStoppedAgreement
    (γ : ProbabilityMeasure (Triple E))
    (μ₁ μ₂ : ProbabilityMeasure (Configuration E))
    (hm₁ : γ.map (fun z => z.1) = μ₁) (hm₂ : γ.map (fun z => z.2.1) = μ₂)
    (T : ℕ → Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n)) (hmono : ∀ η, Monotone (fun n => T n η))
    (hcof : ∀ᵐ z ∂(γ : Measure (Triple E)),
      ∀ K : Finset E, ∃ n, K ⊆ T n z.2.2)
    (hagree : CofinalJointStoppedAgreement γ T) : μ₁ = μ₂ := by
  apply ProbabilityMeasure.toMeasure_injective
  apply FK.InfiniteVolume.measure_eq_of_forall_real_dependsOn
  intro S A hAS
  have hA : MeasurableSet A := hAS.measurableSet
  have hm₁' : (γ : Measure (Triple E)).map (fun z => z.1) =
      (μ₁ : Measure (Configuration E)) := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg Subtype.val hm₁
  have hm₂' : (γ : Measure (Triple E)).map (fun z => z.2.1) =
      (μ₂ : Measure (Configuration E)) := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg Subtype.val hm₂
  have hcofS : ∀ᵐ z ∂(γ : Measure (Triple E)), ∃ n, S ⊆ T n z.2.2 := by
    filter_upwards [hcof] with z hz
    exact hz S
  have hevent := measureReal_jointCylinder_eq_of_stoppedCondExp_eq_on_support
    γ T hT hmono hA hcofS (hagree S A hAS)
  have hmap₁ : (γ : Measure (Triple E)).real (firstEvent A) =
      (μ₁ : Measure (Configuration E)).real A := by
    unfold Measure.real
    rw [← Measure.map_apply measurable_fst hA, hm₁']
  have hmap₂ : (γ : Measure (Triple E)).real (secondEvent A) =
      (μ₂ : Measure (Configuration E)).real A := by
    unfold Measure.real
    rw [← Measure.map_apply measurable_snd.fst hA, hm₂']
  rw [← hmap₁, ← hmap₂]
  exact hevent

end FKLimit.JointStoppedKernel

/-! Main declaration types, with unique qualified names. -/
#check FKLimit.JointStoppedKernel.history
#check FKLimit.JointStoppedKernel.stoppedSigma
#check FKLimit.JointStoppedKernel.stoppedKernel
#check FKLimit.JointStoppedKernel.stoppedSigma_antitone
#check FKLimit.JointStoppedKernel.stoppedKernel_comp_trim
#check FKLimit.JointStoppedKernel.tendsto_ae_condExp_indicator_stoppedSigma
#check FKLimit.JointStoppedKernel.measureReal_jointCylinder_eq_of_stoppedCondExp_eq_on_support
#check FKLimit.JointStoppedKernel.probabilityMeasure_eq_of_cofinalJointStoppedAgreement

/-! Full axiom audit for every declaration introduced by this module. -/
#print axioms FKLimit.JointStoppedKernel.Triple
#print axioms FKLimit.JointStoppedKernel.mask
#print axioms FKLimit.JointStoppedKernel.mask_apply_of_mem
#print axioms FKLimit.JointStoppedKernel.mask_apply_of_not_mem
#print axioms FKLimit.JointStoppedKernel.mask_mask_of_subset
#print axioms FKLimit.JointStoppedKernel.measurable_mask
#print axioms FKLimit.JointStoppedKernel.measurableSet_mem_randomRegion
#print axioms FKLimit.JointStoppedKernel.firstMasked
#print axioms FKLimit.JointStoppedKernel.secondMasked
#print axioms FKLimit.JointStoppedKernel.measurable_firstMasked
#print axioms FKLimit.JointStoppedKernel.measurable_secondMasked
#print axioms FKLimit.JointStoppedKernel.history
#print axioms FKLimit.JointStoppedKernel.advance
#print axioms FKLimit.JointStoppedKernel.measurable_advance
#print axioms FKLimit.JointStoppedKernel.history_advance
#print axioms FKLimit.JointStoppedKernel.stoppedSigma
#print axioms FKLimit.JointStoppedKernel.measurable_history
#print axioms FKLimit.JointStoppedKernel.stoppedSigma_le
#print axioms FKLimit.JointStoppedKernel.measurable_history_later_of_le
#print axioms FKLimit.JointStoppedKernel.stoppedSigma_antitone
#print axioms FKLimit.JointStoppedKernel.stoppedKernel
#print axioms FKLimit.JointStoppedKernel.stoppedKernel_isMarkov
#print axioms FKLimit.JointStoppedKernel.stoppedIndexMeasure
#print axioms FKLimit.JointStoppedKernel.stoppedKernel_comp_trim
#print axioms FKLimit.JointStoppedKernel.tendsto_ae_condExp_indicator_stoppedSigma
#print axioms FKLimit.JointStoppedKernel.firstEvent
#print axioms FKLimit.JointStoppedKernel.secondEvent
#print axioms FKLimit.JointStoppedKernel.measureReal_jointCylinder_eq_of_eventuallyEq_stoppedCondExp
#print axioms FKLimit.JointStoppedKernel.measureReal_jointCylinder_eq_of_stoppedCondExp_eq_on_support
#print axioms FKLimit.JointStoppedKernel.stoppedKernel_real_ae_eq_condExp
#print axioms FKLimit.JointStoppedKernel.CofinalJointStoppedAgreement
#print axioms FKLimit.JointStoppedKernel.probabilityMeasure_eq_of_cofinalJointStoppedAgreement
