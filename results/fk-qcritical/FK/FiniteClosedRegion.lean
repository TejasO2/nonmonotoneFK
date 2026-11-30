import FK.JointStoppedKernel
import FK.StoppedSelection

/-!
# A stopped finite closed-region model with exact joint conditional agreement

For an exchangeable ordered triple, swapping the two sources transports the
actual stopped conditional expectation of a first-source cylinder to that of
the corresponding second-source cylinder.  After a full-region enclosure the
stopped history is fixed by this swap, so the two conditional expectations
agree at that history.  Normalized history-fibre conditionals agree as well,
including null fibres by the standard zero convention.

A concrete two-coordinate, two-stage model instantiates every hypothesis of
`CofinalJointStoppedAgreement`.  This is a finite closed-region example, not an
infinite-volume DLR theorem or an arbitrary-dominant Theorem 5.1 proof.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators

noncomputable section

namespace FKLimit.JointStoppedKernel.ExchangeableFinite

open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedRegion

universe u
variable {E : Type u} [Fintype E]

/-- Exchange the two sources, retaining the common dominant configuration. -/
def swapCandidates : Triple E ≃ Triple E where
  toFun z := (z.2.1, z.1, z.2.2)
  invFun z := (z.2.1, z.1, z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exchange the two masked readouts of a stopped history. -/
def swapReadout : Triple E ≃ Triple E where
  toFun h := (h.1, h.2.2, h.2.1)
  invFun h := (h.1, h.2.2, h.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma swapCandidates_apply (z : Triple E) :
    swapCandidates z = (z.2.1, z.1, z.2.2) := rfl

@[simp] lemma swapReadout_apply (h : Triple E) :
    swapReadout h = (h.1, h.2.2, h.2.1) := rfl

/-- Source exchange acts on the stopped history by readout exchange. -/
@[simp] lemma history_swapCandidates (T : ℕ → Configuration E → Finset E) (n : ℕ)
    (z : Triple E) :
    history T n (swapCandidates z) = swapReadout (history T n z) := by
  rfl

/-- Full-region masking erases both candidates, so source exchange fixes the
history itself rather than merely permuting its two readouts. -/
lemma history_swapCandidates_of_full (T : ℕ → Configuration E → Finset E) (n : ℕ)
    (z : Triple E) (hfull : T n z.2.2 = Finset.univ) :
    history T n (swapCandidates z) = history T n z := by
  have hm (ω : Configuration E) : mask (Finset.univ : Finset E) ω = fun _ ↦ false := by
    funext e
    simp
  simp [history, firstMasked, secondMasked, hfull, hm]

/-- The source exchange as a measurable automorphism on finite configurations. -/
noncomputable def swapCandidatesMeasurableEquiv : Triple E ≃ᵐ Triple E :=
  MeasurableEquiv.mk swapCandidates (measurable_of_finite _) (measurable_of_finite _)

/-- The preimage of a stopped-measurable set is stopped-measurable. -/
lemma measurableSet_preimage_swapCandidates
    (T : ℕ → Configuration E → Finset E) (n : ℕ) {s : Set (Triple E)}
    (hs : MeasurableSet[stoppedSigma T n] s) :
    MeasurableSet[stoppedSigma T n] (swapCandidates ⁻¹' s) := by
  rcases hs with ⟨t, ht, rfl⟩
  refine ⟨swapReadout ⁻¹' t, (measurable_of_finite _) ht, ?_⟩
  ext z
  change history T n (swapCandidates z) ∈ t ↔
    swapReadout (history T n z) ∈ t
  rw [history_swapCandidates]

/-- Source exchange as an endomorphism of each stopped-history measurable space. -/
lemma measurable_swapCandidates_stopped
    (T : ℕ → Configuration E → Finset E) (n : ℕ) :
    @Measurable (Triple E) (Triple E) (stoppedSigma T n) (stoppedSigma T n)
      swapCandidates := by
  intro s hs
  exact measurableSet_preimage_swapCandidates T n hs

@[simp] lemma swapCandidates_preimage_preimage (s : Set (Triple E)) :
    swapCandidates ⁻¹' (swapCandidates ⁻¹' s) = s := by
  ext z
  have hzz : swapCandidates (swapCandidates z) = z := by rfl
  change swapCandidates (swapCandidates z) ∈ s ↔ z ∈ s
  rw [hzz]

/-- Change of variables for the transported first-source conditional stage. -/
lemma setIntegral_condExp_first_comp_swap
    (ν : Measure (Triple E)) [IsProbabilityMeasure ν]
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (hswap : MeasurePreserving swapCandidates ν ν)
    (n : ℕ) (A : Set (Configuration E)) {s : Set (Triple E)}
    (hs : MeasurableSet[stoppedSigma T n] s) :
    (∫ z in s,
      (ν[(firstEvent A).indicator (fun _ ↦ (1 : ℝ)) | stoppedSigma T n])
        (swapCandidates z) ∂ν) =
      ∫ z in s, (secondEvent A).indicator (fun _ ↦ (1 : ℝ)) z ∂ν := by
  have hcond := hswap.setIntegral_preimage_emb
    swapCandidatesMeasurableEquiv.measurableEmbedding
    (ν[(firstEvent A).indicator (fun _ ↦ (1 : ℝ)) | stoppedSigma T n])
    (swapCandidates ⁻¹' s)
  rw [swapCandidates_preimage_preimage] at hcond
  have hobs := hswap.setIntegral_preimage_emb
    swapCandidatesMeasurableEquiv.measurableEmbedding
    ((firstEvent A).indicator (fun _ ↦ (1 : ℝ))) (swapCandidates ⁻¹' s)
  rw [swapCandidates_preimage_preimage] at hobs
  have heq : (fun z : Triple E ↦
      (firstEvent A).indicator (fun _ ↦ (1 : ℝ)) (swapCandidates z)) =
      (secondEvent A).indicator (fun _ ↦ (1 : ℝ)) := by
    funext z
    rfl
  rw [heq] at hobs
  calc
    (∫ z in s,
      (ν[(firstEvent A).indicator (fun _ ↦ (1 : ℝ)) | stoppedSigma T n])
        (swapCandidates z) ∂ν) =
        ∫ z in swapCandidates ⁻¹' s,
          (ν[(firstEvent A).indicator (fun _ ↦ (1 : ℝ)) | stoppedSigma T n]) z ∂ν := hcond
    _ = ∫ z in swapCandidates ⁻¹' s,
        (firstEvent A).indicator (fun _ ↦ (1 : ℝ)) z ∂ν := by
      rw [setIntegral_condExp (stoppedSigma_le T hT n) Integrable.of_finite
        (measurableSet_preimage_swapCandidates T n hs)]
    _ = ∫ z in s, (secondEvent A).indicator (fun _ ↦ (1 : ℝ)) z ∂ν := hobs.symm

/-- **Conditional-expectation equivariance under source exchange.**  This holds
before support enclosure and does not falsely assert that partial histories are
pointwise fixed by the swap. -/
theorem condExp_first_comp_swap_ae_eq_second
    (ν : Measure (Triple E)) [IsProbabilityMeasure ν]
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (hswap : MeasurePreserving swapCandidates ν ν)
    (n : ℕ) (A : Set (Configuration E)) :
    (fun z ↦ (ν[(firstEvent A).indicator (fun _ ↦ (1 : ℝ)) | stoppedSigma T n])
      (swapCandidates z)) =ᵐ[ν]
      ν[(secondEvent A).indicator (fun _ ↦ (1 : ℝ)) | stoppedSigma T n] := by
  apply ae_eq_condExp_of_forall_setIntegral_eq (stoppedSigma_le T hT n)
    (f := (secondEvent A).indicator (fun _ ↦ (1 : ℝ)))
    (g := fun z ↦
      (ν[(firstEvent A).indicator (fun _ ↦ (1 : ℝ)) | stoppedSigma T n])
        (swapCandidates z))
    Integrable.of_finite (fun s hs hfin ↦ Integrable.of_finite)
  · intro s hs hfin
    exact setIntegral_condExp_first_comp_swap ν T hT hswap n A hs
  · exact (stronglyMeasurable_condExp.comp_measurable
      (measurable_swapCandidates_stopped T n)).aestronglyMeasurable

/-- A stopped-measurable function cannot distinguish histories identified by a
full-region source swap. -/
lemma apply_swapCandidates_of_measurable_stopped
    (T : ℕ → Configuration E → Finset E) (n : ℕ)
    {g : Triple E → ℝ} (hg : Measurable[stoppedSigma T n] g)
    (z : Triple E) (hfull : T n z.2.2 = Finset.univ) :
    g (swapCandidates z) = g z := by
  have hs : MeasurableSet[stoppedSigma T n] (g ⁻¹' {g z}) :=
    hg (measurableSet_singleton _)
  rcases hs with ⟨t, ht, hs⟩
  have hz : z ∈ g ⁻¹' {g z} := by simp
  rw [← hs] at hz
  have hfz : swapCandidates z ∈ g ⁻¹' {g z} := by
    rw [← hs]
    change history T n (swapCandidates z) ∈ t
    rw [history_swapCandidates_of_full T n z hfull]
    exact hz
  simpa using hfz

/-- On full-region histories, the actual stopped conditional expectations of
the two source cylinders agree almost everywhere. -/
theorem condExp_first_eq_second_ae_on_full
    (ν : Measure (Triple E)) [IsProbabilityMeasure ν]
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (hswap : MeasurePreserving swapCandidates ν ν)
    (n : ℕ) (A : Set (Configuration E)) :
    ∀ᵐ z ∂ν, T n z.2.2 = Finset.univ →
      (ν⟦firstEvent A | stoppedSigma T n⟧) z =
        (ν⟦secondEvent A | stoppedSigma T n⟧) z := by
  filter_upwards [condExp_first_comp_swap_ae_eq_second ν T hT hswap n A] with z hz hfull
  exact (apply_swapCandidates_of_measurable_stopped T n
    stronglyMeasurable_condExp.measurable z hfull).symm.trans hz

/-- Normalized stopped-fibre laws also agree on every full-region history.
This formula covers attained fibres and null fibres uniformly. -/
theorem historyCond_first_eq_second_of_full
    (ν : Measure (Triple E)) [IsFiniteMeasure ν]
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (hswap : MeasurePreserving swapCandidates ν ν)
    (n : ℕ) (h : Triple E) (A : Set (Configuration E))
    (hfull : ∀ z : Triple E, T n z.2.2 = Finset.univ) :
    historyCond ν (history T n) h (firstEvent A) =
      historyCond ν (history T n) h (secondEvent A) := by
  have hH : Measurable (history T n) := measurable_history T hT n
  rw [historyCond_apply ν hH, historyCond_apply ν hH]
  have hpre : swapCandidates ⁻¹'
      (historyFibre (history T n) h ∩ secondEvent A) =
      historyFibre (history T n) h ∩ firstEvent A := by
    ext z
    simp only [Set.mem_preimage, Set.mem_inter_iff, historyFibre, Set.mem_singleton_iff]
    change (history T n (swapCandidates z) = h ∧ (swapCandidates z).2.1 ∈ A) ↔
      (history T n z = h ∧ z.1 ∈ A)
    rw [history_swapCandidates_of_full T n z (hfull z)]
    rfl
  have hmass : ν (historyFibre (history T n) h ∩ firstEvent A) =
      ν (historyFibre (history T n) h ∩ secondEvent A) := by
    rw [← hpre]
    exact hswap.measure_preimage_emb swapCandidatesMeasurableEquiv.measurableEmbedding _
  rw [hmass]

end FKLimit.JointStoppedKernel.ExchangeableFinite

namespace FKLimit.JointStoppedKernel.TwoCoordinateUniform

open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.ExchangeableFinite
open FKLimit.JointStoppedRegion

/-- Two coordinates; configurations have four states and the joint triple 64. -/
abbrev Edge := Bool
abbrev Config := Configuration Edge
abbrev Joint := Triple Edge

/-- At stage zero the dominant all-open configuration selects the whole region
and every other dominant configuration selects the empty region.  Every
positive stage is full.  Thus the stop genuinely depends on the common dominant
coordinate, while both possible regimes are closed regions. -/
def region : ℕ → Config → Finset Edge
  | 0, η => if η = (fun _ ↦ true) then Finset.univ else ∅
  | _ + 1, _ => Finset.univ

lemma measurable_region (n : ℕ) : Measurable (region n) := measurable_of_finite _

lemma monotone_region (η : Config) : Monotone (fun n ↦ region n η) := by
  intro m n hmn
  cases m with
  | zero =>
      cases n with
      | zero => exact le_rfl
      | succ n =>
          by_cases h : η = (fun _ ↦ true)
          · simp [region, h]
          · simp [region, h]
  | succ m =>
      cases n with
      | zero => omega
      | succ n => exact le_rfl

lemma cofinal_region (η : Config) (K : Finset Edge) : ∃ n, K ⊆ region n η := by
  exact ⟨1, Finset.subset_univ K⟩

/-- Every selected interior edge is literally closed in the first stopped
mask; this is the closed-frontier device used by the model. -/
lemma firstMasked_eq_false_of_mem (n : ℕ) (z : Joint) {e : Edge}
    (he : e ∈ region n z.2.2) : firstMasked (region n) z e = false :=
  mask_apply_of_mem he

/-- The same closed-frontier fact holds for the second stopped mask. -/
lemma secondMasked_eq_false_of_mem (n : ℕ) (z : Joint) {e : Edge}
    (he : e ∈ region n z.2.2) : secondMasked (region n) z e = false :=
  mask_apply_of_mem he

/-- Uniform joint weights, kept as a PMF so all finite integrals can be checked
by exact finite sums. -/
def weight : Joint → ℝ≥0∞ := fun _ ↦ 1 / 64

lemma weight_sum : ∑ z, weight z = 1 := by
  simp only [weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]
  exact ENNReal.mul_inv_cancel (by norm_num) (by finiteness)

noncomputable def law : PMF Joint := PMF.ofFintype weight weight_sum

noncomputable def probabilityLaw : ProbabilityMeasure Joint :=
  ⟨law.toMeasure, inferInstance⟩

@[simp] lemma law_apply (z : Joint) : law z = 1 / 64 := rfl

@[simp] lemma law_singleton (z : Joint) : law.toMeasure {z} = 1 / 64 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z), law_apply]

/-- The uniform stochastic joint law is source-exchange invariant. -/
theorem measurePreserving_swap :
    MeasurePreserving swapCandidates law.toMeasure law.toMeasure := by
  refine ⟨measurable_of_finite _, ?_⟩
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton z)]
  have hpre : swapCandidates ⁻¹' {z} = {swapCandidates z} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      simpa using congrArg swapCandidates h
    · intro h
      subst x
      exact swapCandidates.left_inv z
  rw [hpre, law_singleton, law_singleton]

/-- Every normalized history fibre obeys exactly one of the two conventions:
on a null fibre it is zero, and otherwise it is a probability measure. -/
theorem historyCond_eq_zero_or_isProbabilityMeasure (n : ℕ) (h : Joint) :
    historyCond law.toMeasure (history region n) h = 0 ∨
      IsProbabilityMeasure (historyCond law.toMeasure (history region n) h) := by
  by_cases hi : law.toMeasure (historyFibre (history region n) h) = 0
  · exact Or.inl (historyCond_eq_zero_of_null law.toMeasure (history region n) hi)
  · exact Or.inr (historyCond_isProbabilityMeasure_of_nonzero law.toMeasure
      (history region n) hi)

/-- Full-stage normalized fibres agree on the two source events. -/
theorem historyCond_first_eq_second_at_succ
    (k : ℕ) (h : Joint) (A : Set Config) :
    historyCond law.toMeasure (history region (k + 1)) h (firstEvent A) =
      historyCond law.toMeasure (history region (k + 1)) h (secondEvent A) := by
  exact historyCond_first_eq_second_of_full law.toMeasure region measurable_region
    measurePreserving_swap (k + 1) h A (fun z ↦ rfl)

/-- **The exact missing joint stopped agreement hypothesis.**  Nonempty support
forces a positive, full-region stage.  An empty-support event is either empty
or universal, so its two source copies are literally identical. -/
theorem uniform_cofinalJointStoppedAgreement :
    CofinalJointStoppedAgreement probabilityLaw region := by
  intro S A hAS
  by_cases hS : S.Nonempty
  · have hstage : ∀ n, ∀ᵐ z ∂law.toMeasure, S ⊆ region n z.2.2 →
        (law.toMeasure⟦firstEvent A | stoppedSigma region n⟧) z =
          (law.toMeasure⟦secondEvent A | stoppedSigma region n⟧) z := by
      intro n
      filter_upwards [condExp_first_comp_swap_ae_eq_second law.toMeasure region
        measurable_region measurePreserving_swap n A] with z hz hSn
      have hfull : region n z.2.2 = Finset.univ := by
        cases n with
        | zero =>
            by_cases hd : z.2.2 = (fun _ ↦ true)
            · simp [region, hd]
            · simp only [region, hd, if_false] at hSn
              exact (hS.ne_empty (Finset.subset_empty.mp hSn)).elim
        | succ n => rfl
      exact (apply_swapCandidates_of_measurable_stopped region n
        stronglyMeasurable_condExp.measurable z hfull).symm.trans hz
    filter_upwards [ae_all_iff.2 hstage] with z hz
    exact hz
  · have hSE : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    have hA : A = ∅ ∨ A = Set.univ := by
      by_cases hA0 : A.Nonempty
      · right
        ext ω
        simp only [Set.mem_univ, iff_true]
        obtain ⟨η, hη⟩ := hA0
        exact (hAS ω η (by simp)).2 hη
      · left
        exact Set.not_nonempty_iff_eq_empty.mp hA0
    cases hA with
    | inl h => subst A; simp
    | inr h => subst A; simp

/-- Cofinality is discharged pointwise, with finite support enclosed at stage 1. -/
theorem uniform_cofinal : ∀ᵐ z ∂law.toMeasure,
    ∀ K : Finset Edge, ∃ n, K ⊆ region n z.2.2 := by
  filter_upwards [] with z K
  exact cofinal_region z.2.2 K

/-- Cylinder-supported equality from the public joint stopped theorem, stated
as an exact unconditional instance of its `hstage` and `hcof` inputs. -/
theorem uniform_jointCylinder_measureReal_eq
    {S : Finset Edge} {A : Set Config} (hAS : FKLimit.DependsOnCoordinates A S) :
    law.toMeasure.real (firstEvent A) = law.toMeasure.real (secondEvent A) := by
  apply measureReal_jointCylinder_eq_of_stoppedCondExp_eq_on_support
    probabilityLaw region measurable_region monotone_region hAS.measurableSet
  · filter_upwards [] with z
    exact cofinal_region z.2.2 S
  · exact uniform_cofinalJointStoppedAgreement S A hAS

end FKLimit.JointStoppedKernel.TwoCoordinateUniform



namespace FKLimit.JointStoppedRegion.FiniteHistory
open scoped Classical
open FKLimit.JointStoppedRegion
variable {Ω ι : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

lemma sum_toReal_indicator (p : PMF Ω) (B : Set Ω) :
    (∑ z, B.indicator (fun z ↦ (p z).toReal) z) = p.toMeasure.real B := by
  classical
  rw [Measure.real, PMF.toMeasure_apply_fintype]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro z hz
    simp only [Set.indicator]
    split_ifs <;> simp
  · intro z hz
    simp only [Set.indicator]
    split_ifs
    · exact p.apply_ne_top z
    · exact ENNReal.zero_ne_top

lemma sum_toReal_filter (p : PMF Ω) (B : Set Ω) :
    (∑ z ∈ Finset.univ.filter (fun z ↦ z ∈ B), (p z).toReal) = p.toMeasure.real B := by
  classical
  rw [← sum_toReal_indicator]
  simp only [Set.indicator, Finset.sum_filter]

/-- Exact mass and intersection mass on one finite history fibre. -/
lemma sum_fibre_indicator (p : PMF Ω) (H : Ω → ι) (i : ι) (B : Set Ω) :
    (∑ z ∈ Finset.univ.filter (fun z ↦ H z = i),
      B.indicator (fun z ↦ (p z).toReal) z) =
      p.toMeasure.real (historyFibre H i ∩ B) := by
  rw [← sum_toReal_indicator]
  simp only [Set.indicator, historyFibre, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_filter]
  rw [Finset.sum_filter]

noncomputable def fibreAverage (p : PMF Ω) (H : Ω → ι) (A : Set Ω) (z : Ω) : ℝ :=
  (historyCond p.toMeasure H (H z) A).toReal

lemma sum_fibre_average (p : PMF Ω) (H : Ω → ι) (i : ι) (A : Set Ω) :
    (∑ z ∈ Finset.univ.filter (fun z ↦ H z = i),
      (p z).toReal * fibreAverage p H A z) =
      p.toMeasure.real (historyFibre H i ∩ A) := by
  classical
  have hs : ∀ z ∈ Finset.univ.filter (fun z ↦ H z = i),
      (p z).toReal * fibreAverage p H A z =
        (p z).toReal * (historyCond p.toMeasure H i A).toReal := by
    intro z hz
    rw [Finset.mem_filter] at hz
    simp [fibreAverage, hz.2]
  rw [Finset.sum_congr rfl hs, ← Finset.sum_mul]
  rw [show (∑ z ∈ Finset.univ.filter (fun z ↦ H z = i), (p z).toReal) =
      p.toMeasure.real (historyFibre H i) by
    have h := sum_fibre_indicator p H i Set.univ
    simpa using h]
  rw [historyCond_apply p.toMeasure (measurable_of_finite H)]
  rw [Measure.real, Measure.real, ENNReal.toReal_mul, ENNReal.toReal_inv]
  by_cases hm : p.toMeasure (historyFibre H i) = 0
  · rw [hm]
    simp only [ENNReal.toReal_zero, inv_zero, zero_mul]
    have hzero : p.toMeasure (historyFibre H i ∩ A) = 0 :=
      measure_mono_null (Set.inter_subset_left) hm
    rw [hzero]
    simp
  · have hmreal : p.toMeasure.real (historyFibre H i) ≠ 0 := by
      rw [Measure.real, ENNReal.toReal_ne_zero]
      exact ⟨hm, measure_ne_top _ _⟩
    change (p.toMeasure (historyFibre H i)).toReal ≠ 0 at hmreal
    rw [← mul_assoc, mul_inv_cancel₀ hmreal, one_mul]


/-- The fibre average is the actual conditional expectation on the comap history. -/
theorem fibreAverage_ae_eq_condExp (p : PMF Ω) (H : Ω → ι) (A : Set Ω) :
    fibreAverage p H A =ᵐ[p.toMeasure]
      p.toMeasure⟦A | MeasurableSpace.comap H inferInstance⟧ := by
  apply ae_eq_condExp_of_forall_setIntegral_eq (measurable_of_finite H).comap_le
    (f := A.indicator (fun _ ↦ (1 : ℝ))) (g := fibreAverage p H A)
    Integrable.of_finite (fun s hs hfin ↦ Integrable.of_finite)
  · intro s hs hfin
    rcases hs with ⟨t, ht, rfl⟩
    rw [← integral_indicator (MeasurableSet.of_discrete),
      ← integral_indicator (MeasurableSet.of_discrete)]
    rw [PMF.integral_eq_sum, PMF.integral_eq_sum]
    simp only [Set.indicator, Set.mem_preimage, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_fiberwise (g := H), ← Finset.sum_fiberwise (g := H)]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hit : i ∈ t
    · have hleft : ∀ z ∈ Finset.univ.filter (fun z ↦ H z = i),
          (if H z ∈ t then (p z).toReal * fibreAverage p H A z else 0) =
            (p z).toReal * fibreAverage p H A z := by
        intro z hz
        rw [Finset.mem_filter] at hz
        simp [hz.2, hit]
      rw [Finset.sum_congr rfl hleft]
      rw [show (∑ x ∈ Finset.univ.filter (fun x ↦ H x = i),
          (p x).toReal * fibreAverage p H A x) = _ from sum_fibre_average p H i A]
      rw [← sum_fibre_indicator p H i A]
      apply Finset.sum_congr rfl
      intro z hz
      rw [Finset.mem_filter] at hz
      simp [Set.indicator, hz.2, hit]
    · apply Finset.sum_congr rfl
      intro z hz
      rw [Finset.mem_filter] at hz
      simp [hz.2, hit]
  · have hmeas : Measurable[MeasurableSpace.comap H inferInstance] (fibreAverage p H A) :=
      (measurable_of_finite (fun i : ι ↦
        (historyCond p.toMeasure H i A).toReal)).comp (comap_measurable H)
    exact hmeas.aestronglyMeasurable

end FKLimit.JointStoppedRegion.FiniteHistory

namespace FKLimit.JointStoppedKernel.TwoCoordinateUniform.Numeric
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.TwoCoordinateUniform
open FKLimit.JointStoppedRegion

/-- The all-closed configuration. -/
def closedConfig : Config := fun _ ↦ false

/-- A fixed attained full-history readout, with dominant all open. -/
def attainedHistory : Joint := (fun _ ↦ true, closedConfig, closedConfig)

@[simp] lemma history_succ_apply (k : ℕ) (z : Joint) :
    history region (k + 1) z = (z.2.2, closedConfig, closedConfig) := by
  have hm (ω : Config) : mask ({true, false} : Finset Edge) ω = closedConfig := by
    funext e
    simp [closedConfig]
  simp [history, firstMasked, secondMasked, region, hm]

lemma attained_history_fibre (k : ℕ) :
    historyFibre (history region (k + 1)) attainedHistory =
      {z | z.2.2 = fun _ ↦ true} := by
  ext z
  simp [historyFibre, history_succ_apply, attainedHistory]

/-- The full attained history fibre has mass `1/4`. -/
lemma attained_history_fibre_mass (k : ℕ) :
    law.toMeasure (historyFibre (history region (k + 1)) attainedHistory) = 1 / 4 := by
  rw [attained_history_fibre, PMF.toMeasure_apply_fintype]
  simp [Set.indicator, Fintype.sum_prod_type, law_apply]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- The random stage-zero stop selects its full regime with probability `1/4`;
the remaining `3/4` mass is the empty regime. -/
theorem stageZero_full_probability :
    law.toMeasure {z | region 0 z.2.2 = Finset.univ} = 1 / 4 := by
  have h := attained_history_fibre_mass 0
  rw [attained_history_fibre] at h
  convert h using 1
  congr 1
  have hne : (∅ : Finset Edge) ≠ Finset.univ := by decide
  ext z
  by_cases hd : z.2.2 = (fun _ ↦ true)
  · simp [region, hd]
  · have hne' : (∅ : Finset Edge) ≠ ({true, false} : Finset Edge) := by decide
    simp [region, hd, hne']

/-- Open the `false` coordinate and leave the other coordinate arbitrary. -/
def singleOpen : Set Config := {ω | ω false = true}

lemma attained_history_fibre_first_singleOpen_mass (k : ℕ) :
    law.toMeasure (historyFibre (history region (k + 1)) attainedHistory ∩
      firstEvent singleOpen) = 1 / 8 := by
  have hcard : (Finset.univ.filter (fun ω : Config ↦ ω false = true)).card = 2 := by
    decide
  have hcardJoint : (Finset.univ.filter (fun z : Joint ↦
      z.2.2 = (fun _ ↦ true) ∧ z.1 false = true)).card = 8 := by
    decide
  rw [attained_history_fibre, PMF.toMeasure_apply_fintype]
  simp [Set.indicator, singleOpen, Fintype.sum_prod_type, law_apply, ite_and,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Finset.sum_ite, hcard, Finset.filter_filter, hcardJoint]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- The common normalized stopped law gives the non-singleton one-coordinate
cylinder its genuine value `1/2`. -/
theorem attained_historyCond_singleOpen (k : ℕ) :
    historyCond law.toMeasure (history region (k + 1)) attainedHistory
      (firstEvent singleOpen) = 1 / 2 := by
  rw [historyCond_apply law.toMeasure (measurable_history region measurable_region (k + 1)),
    attained_history_fibre_mass, attained_history_fibre_first_singleOpen_mass]
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by norm_num)) (by norm_num))
    (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]


/-- One common normalized stopped-history value used for both sources. -/
noncomputable def commonStage (k : ℕ) (A : Set Config) (z : Joint) : ℝ :=
  FKLimit.JointStoppedRegion.FiniteHistory.fibreAverage law
    (history region (k + 1)) (firstEvent A) z

/-- The common normalized history law computes the actual first-source joint
conditional expectation, for every event and every full stage. -/
theorem commonStage_first_ae_eq_condExp (k : ℕ) (A : Set Config) :
    commonStage k A =ᵐ[law.toMeasure]
      law.toMeasure⟦firstEvent A | stoppedSigma region (k + 1)⟧ := by
  exact FKLimit.JointStoppedRegion.FiniteHistory.fibreAverage_ae_eq_condExp
    law (history region (k + 1)) (firstEvent A)

/-- The same normalized law also computes the second-source conditional, by
source-swap symmetry of every full-region history fibre. -/
theorem commonStage_second_ae_eq_condExp (k : ℕ) (A : Set Config) :
    commonStage k A =ᵐ[law.toMeasure]
      law.toMeasure⟦secondEvent A | stoppedSigma region (k + 1)⟧ := by
  have hpoint (z : Joint) : commonStage k A z =
      FKLimit.JointStoppedRegion.FiniteHistory.fibreAverage law
        (history region (k + 1)) (secondEvent A) z := by
    exact congrArg ENNReal.toReal
      (historyCond_first_eq_second_at_succ k (history region (k + 1) z) A)
  filter_upwards [FKLimit.JointStoppedRegion.FiniteHistory.fibreAverage_ae_eq_condExp
    law (history region (k + 1)) (secondEvent A)] with z hz
  exact (hpoint z).trans hz

/-- A positive-mass sample attaining the numerical full history. -/
def sample : Joint := (closedConfig, closedConfig, fun _ ↦ true)

lemma history_sample (k : ℕ) : history region (k + 1) sample = attainedHistory := by
  simp [history_succ_apply, sample, attainedHistory]

lemma commonStage_sample_singleOpen (k : ℕ) :
    commonStage k singleOpen sample = 1 / 2 := by
  rw [commonStage, FKLimit.JointStoppedRegion.FiniteHistory.fibreAverage,
    history_sample, attained_historyCond_singleOpen]
  norm_num

/-- Since every joint atom has positive mass, an a.e. identity is pointwise. -/
lemma eq_of_ae_eq (f g : Joint → ℝ) (z : Joint) (h : f =ᵐ[law.toMeasure] g) :
    f z = g z := by
  by_contra hne
  have hnull : law.toMeasure {w | f w ≠ g w} = 0 := ae_iff.mp h
  have hsub : ({z} : Set Joint) ⊆ {w | f w ≠ g w} := by
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst w
    exact hne
  have hle := measure_mono (μ := law.toMeasure) hsub
  rw [hnull, law_singleton] at hle
  norm_num at hle

/-- At the specified positive-mass sample, the actual first-source joint
conditional expectation is exactly `1/2`. -/
theorem condExp_first_singleOpen_at_sample (k : ℕ) :
    (law.toMeasure⟦firstEvent singleOpen | stoppedSigma region (k + 1)⟧) sample =
      1 / 2 := by
  rw [← eq_of_ae_eq (commonStage k singleOpen)
    (law.toMeasure⟦firstEvent singleOpen | stoppedSigma region (k + 1)⟧)
    sample (commonStage_first_ae_eq_condExp k singleOpen)]
  exact commonStage_sample_singleOpen k

/-- The same exact value is the second-source joint conditional expectation. -/
theorem condExp_second_singleOpen_at_sample (k : ℕ) :
    (law.toMeasure⟦secondEvent singleOpen | stoppedSigma region (k + 1)⟧) sample =
      1 / 2 := by
  rw [← eq_of_ae_eq (commonStage k singleOpen)
    (law.toMeasure⟦secondEvent singleOpen | stoppedSigma region (k + 1)⟧)
    sample (commonStage_second_ae_eq_condExp k singleOpen)]
  exact commonStage_sample_singleOpen k

end FKLimit.JointStoppedKernel.TwoCoordinateUniform.Numeric

namespace FKLimit.JointStoppedKernel.TwoCoordinateUniform

/-- Exact first and second candidate marginals from the concrete joint law. -/
noncomputable def firstSourceLaw : ProbabilityMeasure Config :=
  probabilityLaw.map (fun z ↦ z.1)
noncomputable def secondSourceLaw : ProbabilityMeasure Config :=
  probabilityLaw.map (fun z ↦ z.2.1)

/-- Full application of the public joint stopped-kernel theorem with every
hypothesis independently instantiated by the concrete model. -/
theorem source_marginals_equal : firstSourceLaw = secondSourceLaw := by
  apply probabilityMeasure_eq_of_cofinalJointStoppedAgreement
    probabilityLaw firstSourceLaw secondSourceLaw rfl rfl
    region measurable_region monotone_region uniform_cofinal
  exact uniform_cofinalJointStoppedAgreement

end FKLimit.JointStoppedKernel.TwoCoordinateUniform
