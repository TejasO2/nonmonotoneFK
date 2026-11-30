import FK.ProperInfiniteResidual
import FK.TailSigmaBridge
import FK.AGPackingDensity
import FK.AGShift

/-!
# A proper infinite nonexchangeable residual mechanism on the exterior tail

Two independent inhomogeneous Bernoulli sources are coupled by their pointwise
join.  The sources may have different rates on a finite set.  At stage `n`, the
selected event is that the join has an open coordinate strictly below `n`.
These stages are proper, strictly increasing, and exhaust a full-mass event.

For every exterior-tail event, raw selected first/second intersections factor
against the finite-prefix stage.  Finite-coordinate rate changes do not alter
the mass of a tail event, so the selected posterior deviation is exactly zero.
This is not proved by source exchange.  Indeed, when the two source laws differ,
source exchange cannot preserve their joint law, and full-mass recovery on every
cylinder would force the two marginals to coincide.

The example is a tail/likelihood mechanism.  A finite inhomogeneous modification
is not claimed to belong to the constant-parameter FK-DLR class.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual

open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.ExchangeableFinite
open FKLimit.JointStoppedKernel.NonexchangeableFinite
open FKLimit.JointStoppedKernel.SelectiveTail
open FKLimit.JointStoppedKernel.WeightedResidual
open FK.InfiniteVolume

/-- The countably infinite coordinate space. -/
abbrev Config := Configuration ℕ

/-- The joint space of two candidates and their join. -/
abbrev Joint := Triple ℕ

/-- Two independent Boolean coordinates for each natural-number edge. -/
abbrev DoubleConfig := Configuration (ℕ × Bool)

/-- An inhomogeneous independent product source. -/
noncomputable def sourceLaw {E : Type*} (r : E → unitInterval) :
    ProbabilityMeasure (Configuration E) :=
  FKLimit.bernoulliProduct r

/-- The two source rates on the doubled coordinate space. -/
def pairRate (r s : ℕ → unitInterval) : ℕ × Bool → unitInterval
  | (k, false) => r k
  | (k, true) => s k

/-- Read the first source from a doubled configuration. -/
def firstRead (ω : DoubleConfig) : Config := fun k => ω (k, false)

/-- Read the second source from a doubled configuration. -/
def secondRead (ω : DoubleConfig) : Config := fun k => ω (k, true)

/-- The pointwise Boolean join of the two reads. -/
def dominantRead (ω : DoubleConfig) : Config :=
  fun k => ω (k, false) || ω (k, true)

/-- Retain both independent sources and their join. -/
def jointOfDouble (ω : DoubleConfig) : Joint :=
  (firstRead ω, secondRead ω, dominantRead ω)

lemma measurable_firstRead : Measurable firstRead :=
  Measurable.of_eval fun k => measurable_pi_apply (k, false)

lemma measurable_secondRead : Measurable secondRead :=
  Measurable.of_eval fun k => measurable_pi_apply (k, true)

lemma measurable_dominantRead : Measurable dominantRead := by
  apply Measurable.of_eval
  intro k
  have h₁ : Measurable (fun ω : DoubleConfig => ω (k, false)) :=
    measurable_pi_apply (k, false)
  have h₂ : Measurable (fun ω : DoubleConfig => ω (k, true)) :=
    measurable_pi_apply (k, true)
  exact (measurable_of_finite (fun b : Bool × Bool => b.1 || b.2)).comp (h₁.prodMk h₂)

lemma measurable_jointOfDouble : Measurable jointOfDouble :=
  measurable_firstRead.prodMk (measurable_secondRead.prodMk measurable_dominantRead)

/-- The independent product on all doubled coordinates. -/
noncomputable def baseLaw (r s : ℕ → unitInterval) : ProbabilityMeasure DoubleConfig :=
  sourceLaw (pairRate r s)

/-- The actual independent-product/join law. -/
noncomputable def jointLaw (r s : ℕ → unitInterval) : ProbabilityMeasure Joint :=
  (baseLaw r s).map jointOfDouble

@[simp] lemma jointLaw_toMeasure (r s : ℕ → unitInterval) :
    (jointLaw r s : Measure Joint) =
      Measure.map jointOfDouble (baseLaw r s : Measure DoubleConfig) := rfl

lemma baseLaw_map_firstRead (r s : ℕ → unitInterval) :
    Measure.map firstRead (baseLaw r s : Measure DoubleConfig) =
      (sourceLaw r : Measure Config) := by
  have hall : iIndepFun (fun i (ω : DoubleConfig) => ω i)
      (baseLaw r s : Measure DoubleConfig) := by
    exact iIndepFun_infinitePi (P := fun i => bernoulliMeasure true false (pairRate r s i))
      (X := fun _ (b : Bool) => b) (fun _ => measurable_id)
  have hinj : Function.Injective (fun k : ℕ => (k, false)) := by
    intro a b hab
    exact congrArg Prod.fst hab
  have hi := hall.precomp hinj
  have hmap := hi.map_fun_eq_infinitePi_map
    (fun k => measurable_pi_apply (k, false))
  change Measure.map (fun ω : DoubleConfig => fun k => ω (k, false))
    (Measure.infinitePi (fun i => bernoulliMeasure true false (pairRate r s i))) =
    Measure.infinitePi (fun k => bernoulliMeasure true false (r k))
  calc
    _ = Measure.infinitePi (fun k => Measure.map (fun ω : DoubleConfig => ω (k, false))
        (Measure.infinitePi (fun i => bernoulliMeasure true false (pairRate r s i)))) := hmap
    _ = _ := by
      congr 1
      funext k
      rw [Measure.infinitePi_map_eval]
      rfl

lemma baseLaw_map_secondRead (r s : ℕ → unitInterval) :
    Measure.map secondRead (baseLaw r s : Measure DoubleConfig) =
      (sourceLaw s : Measure Config) := by
  have hall : iIndepFun (fun i (ω : DoubleConfig) => ω i)
      (baseLaw r s : Measure DoubleConfig) := by
    exact iIndepFun_infinitePi (P := fun i => bernoulliMeasure true false (pairRate r s i))
      (X := fun _ (b : Bool) => b) (fun _ => measurable_id)
  have hinj : Function.Injective (fun k : ℕ => (k, true)) := by
    intro a b hab
    exact congrArg Prod.fst hab
  have hi := hall.precomp hinj
  have hmap := hi.map_fun_eq_infinitePi_map
    (fun k => measurable_pi_apply (k, true))
  change Measure.map (fun ω : DoubleConfig => fun k => ω (k, true))
    (Measure.infinitePi (fun i => bernoulliMeasure true false (pairRate r s i))) =
    Measure.infinitePi (fun k => bernoulliMeasure true false (s k))
  calc
    _ = Measure.infinitePi (fun k => Measure.map (fun ω : DoubleConfig => ω (k, true))
        (Measure.infinitePi (fun i => bernoulliMeasure true false (pairRate r s i)))) := hmap
    _ = _ := by
      congr 1
      funext k
      rw [Measure.infinitePi_map_eval]
      rfl

/-- Exact first-source marginal. -/
theorem jointLaw_map_first (r s : ℕ → unitInterval) :
    (jointLaw r s).map (fun z : Joint => z.1) = sourceLaw r := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, jointLaw_toMeasure,
    Measure.map_map measurable_fst measurable_jointOfDouble]
  exact baseLaw_map_firstRead r s

/-- Exact second-source marginal. -/
theorem jointLaw_map_second (r s : ℕ → unitInterval) :
    (jointLaw r s).map (fun z : Joint => z.2.1) = sourceLaw s := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, jointLaw_toMeasure,
    Measure.map_map measurable_snd.fst measurable_jointOfDouble]
  exact baseLaw_map_secondRead r s

/-- The exterior marginal of an inhomogeneous product is the product with the
same rates restricted to the complementary coordinates. -/
lemma map_exteriorRestriction_sourceLaw {E : Type*} (F : Finset E)
    (r : E → unitInterval) :
    Measure.map (FKLimit.exteriorRestriction F) (sourceLaw r : Measure (Configuration E)) =
      Measure.infinitePi (fun e : {e : E // e ∉ F} =>
        bernoulliMeasure true false (r e.1)) := by
  exact Measure.infinitePi_map_restrict'
    (fun e => bernoulliMeasure true false (r e))

/-- **Finite-likelihood tail invariance.**  Changing the independent product
rates on a finite set does not change the mass of any exterior-tail event. -/
theorem sourceLaw_tail_eq_of_agree_off {E : Type*} (F : Finset E)
    (r s : E → unitInterval) (hrs : ∀ e, e ∉ F → r e = s e)
    {A : Set (Configuration E)} (hA : MeasurableSet[FKLimit.tailSigma] A) :
    (sourceLaw r : Measure (Configuration E)) A = (sourceLaw s : Measure (Configuration E)) A := by
  obtain ⟨hAmeas, hdep⟩ := FK.ClusterTail.measurableSet_tailSigma_iff.mp hA
  let B : Set ({e : E // e ∉ F} → Bool) :=
    {x | FK.ClusterTail.extendOff F x ∈ A}
  have hB : MeasurableSet B := hAmeas.preimage (FK.ClusterTail.measurable_extendOff F)
  have hset : A = FKLimit.exteriorRestriction F ⁻¹' B := by
    ext ω
    constructor
    · intro hω
      have hsat := hdep F (FK.ClusterTail.extendOff_agrees F ω)
      exact Eq.mpr hsat hω
    · intro hω
      have hsat := hdep F (FK.ClusterTail.extendOff_agrees F ω)
      exact Eq.mp hsat hω
  have hmaps : Measure.map (FKLimit.exteriorRestriction F)
      (sourceLaw r : Measure (Configuration E)) =
      Measure.map (FKLimit.exteriorRestriction F)
        (sourceLaw s : Measure (Configuration E)) := by
    rw [map_exteriorRestriction_sourceLaw, map_exteriorRestriction_sourceLaw]
    congr 1
    funext e
    rw [hrs e.1 e.2]
  calc
    (sourceLaw r : Measure (Configuration E)) A =
        (sourceLaw r : Measure (Configuration E))
          (FKLimit.exteriorRestriction F ⁻¹' B) := by rw [← hset]
    _ = Measure.map (FKLimit.exteriorRestriction F)
        (sourceLaw r : Measure (Configuration E)) B :=
      (Measure.map_apply (FKLimit.measurable_exteriorRestriction F) hB).symm
    _ = Measure.map (FKLimit.exteriorRestriction F)
        (sourceLaw s : Measure (Configuration E)) B := by rw [hmaps]
    _ = (sourceLaw s : Measure (Configuration E))
        (FKLimit.exteriorRestriction F ⁻¹' B) :=
      Measure.map_apply (FKLimit.measurable_exteriorRestriction F) hB
    _ = (sourceLaw s : Measure (Configuration E)) A := by rw [← hset]


/-- The finite readout is the prefix once the join has appeared there. -/
def selection (n : ℕ) (η : Config) : Finset ℕ :=
  if (∃ k, k < n ∧ η k = true) then Finset.range n else ∅

lemma measurable_selection (n : ℕ) : Measurable (selection n) := by
  have hopen : Measurable (fun η : Config => ∃ k, k < n ∧ η k = true) := by
    apply Measurable.exists
    intro k
    have heval : Measurable (fun η : Config => η k) := measurable_pi_apply k
    have he : Measurable (fun η : Config => η k = true) := heval.eq_const true
    exact Measurable.and measurable_const he
  exact Measurable.ite hopen.setOf measurable_const measurable_const

/-- A proper finite-prefix closed stage. -/
def prefixStage (n : ℕ) : Set Joint :=
  {z | ∃ k, k < n ∧ z.2.2 k = true}

/-- The full residual event: some join coordinate is open. -/
def residualEvent : Set Joint := {z | ∃ k, z.2.2 k = true}

lemma measurable_dominant_apply (k : ℕ) : Measurable (fun z : Joint => z.2.2 k) :=
  (measurable_pi_apply k).comp measurable_snd.snd

lemma measurable_prefixStage (n : ℕ) : MeasurableSet (prefixStage n) := by
  have hopen (k : ℕ) : Measurable (fun z : Joint => k < n ∧ z.2.2 k = true) :=
    Measurable.and measurable_const ((measurable_dominant_apply k).eq_const true)
  exact (Measurable.exists hopen).setOf

lemma measurable_residualEvent : MeasurableSet residualEvent := by
  have hopen (k : ℕ) : Measurable (fun z : Joint => z.2.2 k = true) :=
    (measurable_dominant_apply k).eq_const true
  exact (Measurable.exists hopen).setOf

lemma monotone_selection (η : Config) : Monotone (fun n => selection n η) := by
  intro m n hmn
  by_cases hm : ∃ k, k < m ∧ η k = true
  · have hn : ∃ k, k < n ∧ η k = true := by
      obtain ⟨k, hkm, hk⟩ := hm
      exact ⟨k, hkm.trans_le hmn, hk⟩
    simp [selection, hm, hn, Finset.range_mono hmn]
  · simp [selection, hm]

lemma monotone_prefixStage : Monotone prefixStage := by
  intro m n hmn z hz
  obtain ⟨k, hkm, hk⟩ := hz
  exact ⟨k, hkm.trans_le hmn, hk⟩

/-- Selected stages are exactly the nonempty finite-prefix readouts. -/
theorem prefixStage_eq_selection_ne_empty (n : ℕ) :
    prefixStage n = {z | selection n z.2.2 ≠ ∅} := by
  ext z
  change (∃ k, k < n ∧ z.2.2 k = true) ↔ selection n z.2.2 ≠ ∅
  by_cases hopen : ∃ k, k < n ∧ z.2.2 k = true
  · have hn : n ≠ 0 := by
      intro hn
      obtain ⟨k, hk, _⟩ := hopen
      omega
    simp [selection, hopen, hn]
  · simp [selection, hopen]

lemma firstMasked_closed_of_mem {z : Joint} {n : ℕ} {e : ℕ}
    (he : e ∈ selection n z.2.2) : firstMasked (selection n) z e = false := by
  exact mask_apply_of_mem he

lemma secondMasked_closed_of_mem {z : Joint} {n : ℕ} {e : ℕ}
    (he : e ∈ selection n z.2.2) : secondMasked (selection n) z e = false := by
  exact mask_apply_of_mem he

/-- The stages use only the dominant. -/
theorem measurable_prefixStage_jointTail (n : ℕ) :
    MeasurableSet[jointTailSigma] (prefixStage n) := by
  rw [measurableSet_jointTailSigma_iff]
  refine ⟨measurable_prefixStage n, ?_⟩
  intro S z z' hdom _ _
  simp only [prefixStage, Set.mem_ofPred_eq, hdom]

theorem measurable_residualEvent_jointTail : MeasurableSet[jointTailSigma] residualEvent := by
  rw [measurableSet_jointTailSigma_iff]
  refine ⟨measurable_residualEvent, ?_⟩
  intro S z z' hdom _ _
  simp only [residualEvent, Set.mem_ofPred_eq, hdom]

/-- The union is exactly the stated residual event, with no all-closed branch
artificially inserted. -/
theorem iUnion_prefixStage : (⋃ n, prefixStage n) = residualEvent := by
  ext z
  constructor
  · intro hz
    obtain ⟨n, k, hkn, hk⟩ := Set.mem_iUnion.mp hz
    exact ⟨k, hk⟩
  · intro hz
    obtain ⟨k, hk⟩ := hz
    exact Set.mem_iUnion.mpr ⟨k + 1, k, Nat.lt_succ_self k, hk⟩

/-- The same explicit delayed-open witnesses used by the equal-source example
show that every finite stage is proper and every successor is strict. -/
theorem strict_proper_step (n : ℕ) :
    ProperInfiniteResidual.delayedOpen n ∈ prefixStage (n + 1) ∧
      ProperInfiniteResidual.delayedOpen n ∉ prefixStage n := by
  constructor
  · exact ⟨n, Nat.lt_succ_self n, by
      simp [ProperInfiniteResidual.delayedOpen_dominant]⟩
  · rintro ⟨k, hkn, hk⟩
    rw [ProperInfiniteResidual.delayedOpen_dominant] at hk
    have hkeq : k = n := by simpa using hk
    omega

theorem prefixStage_ne_univ (n : ℕ) : prefixStage n ≠ Set.univ := by
  intro h
  have hz : ProperInfiniteResidual.delayedOpen n ∈ prefixStage n := by
    rw [h]
    exact Set.mem_univ _
  exact (strict_proper_step n).2 hz

/-- The globally all-closed configuration, retained as a separate measurable
set rather than identified with a finite-stage complement. -/
def allClosedGlobal {E : Type*} : Set (Configuration E) := {ω | ∀ e, ω e = false}

lemma measurable_allClosedGlobal {E : Type*} [Countable E] :
    MeasurableSet (allClosedGlobal (E := E)) := by
  have h : Measurable (fun ω : Configuration E => ∀ e, ω e = false) := by
    apply Measurable.forall
    intro e
    have he : Measurable (fun ω : Configuration E => ω e) := measurable_pi_apply e
    exact he.eq_const false
  exact h.setOf

/-- A uniform positive lower rate gives an exponential bound for the globally
all-closed event through every finite prefix. -/
theorem source_allClosedGlobal_real_le (r : ℕ → unitInterval) (p : unitInterval) (n : ℕ)
    (hpr : ∀ k, p ≤ r k) :
    (sourceLaw r : Measure Config).real allClosedGlobal ≤
      (1 - (p : ℝ)) ^ n := by
  have hsub : allClosedGlobal ⊆ FK.AGPackingDensity.allClosed (Finset.range n) := by
    intro ω hω k hk
    exact hω k
  have hle : (sourceLaw r : Measure Config) allClosedGlobal ≤
      (sourceLaw r : Measure Config)
        (FK.AGPackingDensity.allClosed (Finset.range n)) := measure_mono hsub
  calc
    (sourceLaw r : Measure Config).real allClosedGlobal ≤
        (sourceLaw r : Measure Config).real
          (FK.AGPackingDensity.allClosed (Finset.range n)) :=
      ENNReal.toReal_mono (measure_ne_top _ _) hle
    _ ≤ (1 - (p : ℝ)) ^ (Finset.range n).card := by
      exact FK.AGPackingDensity.bernoulliProduct_allClosed_toReal_le
        r (Finset.range n) p (fun k _ => hpr k)
    _ = (1 - (p : ℝ)) ^ n := by simp

/-- In particular the globally all-closed event is null at every uniform
positive lower rate. -/
theorem source_allClosedGlobal_eq_zero (r : ℕ → unitInterval) (p : unitInterval)
    (hp : 0 < p) (hpr : ∀ k, p ≤ r k) :
    (sourceLaw r : Measure Config) allClosedGlobal = 0 := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hpow : Tendsto (fun n : ℕ => (1 - (p : ℝ)) ^ n) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_lt_one
    · exact sub_nonneg.mpr p.2.2
    · linarith
  have hle : (sourceLaw r : Measure Config).real allClosedGlobal ≤ 0 := by
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hpow
      (fun n => source_allClosedGlobal_real_le r p n hpr)
  have hreal : (sourceLaw r : Measure Config).real allClosedGlobal = 0 :=
    le_antisymm hle ENNReal.toReal_nonneg
  unfold Measure.real at hreal
  rcases (ENNReal.toReal_eq_zero_iff _).mp hreal with hzero | htop
  · exact hzero
  · exact (measure_ne_top _ _ htop).elim

lemma measurable_existsOpen : MeasurableSet {ω : Config | ∃ k, ω k = true} := by
  have h : Measurable (fun ω : Config => ∃ k, ω k = true) := by
    apply Measurable.exists
    intro k
    have he : Measurable (fun ω : Config => ω k) := measurable_pi_apply k
    exact he.eq_const true
  exact h.setOf

/-- Almost surely an infinite independent source with uniform positive lower
rate has an open coordinate. -/
theorem ae_existsOpen_source (r : ℕ → unitInterval) (p : unitInterval)
    (hp : 0 < p) (hpr : ∀ k, p ≤ r k) :
    ∀ᵐ ω ∂(sourceLaw r : Measure Config), ∃ k, ω k = true := by
  rw [MeasureTheory.ae_iff]
  have hset : {ω : Config | ¬ ∃ k, ω k = true} = allClosedGlobal := by
    ext ω
    simp only [Set.mem_ofPred_eq, allClosedGlobal]
    constructor
    · intro h k
      exact Bool.eq_false_of_not_eq_true (fun hk => h ⟨k, hk⟩)
    · intro h hex
      obtain ⟨k, hk⟩ := hex
      rw [h k] at hk
      contradiction
  rw [hset]
  exact source_allClosedGlobal_eq_zero r p hp hpr

/-- Every retained join dominates both candidate reads. -/
lemma ordered_jointOfDouble (ω : DoubleConfig) :
    (jointOfDouble ω).1 ≤ (jointOfDouble ω).2.2 ∧
      (jointOfDouble ω).2.1 ≤ (jointOfDouble ω).2.2 := by
  constructor
  · intro k
    rw [Bool.le_iff_imp]
    intro hk
    change ω (k, false) = true at hk
    change ω (k, false) || ω (k, true) = true
    simp [hk]
  · intro k
    rw [Bool.le_iff_imp]
    intro hk
    change ω (k, true) = true at hk
    change ω (k, false) || ω (k, true) = true
    simp [hk]

/-- The independent-product coupling is genuinely ordered almost everywhere. -/
theorem ae_ordered (r s : ℕ → unitInterval) :
    ∀ᵐ z ∂(jointLaw r s : Measure Joint), z.1 ≤ z.2.2 ∧ z.2.1 ≤ z.2.2 := by
  have hle (f g : Joint → Config) (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun z => f z ≤ g z) := by
    apply Measurable.forall
    intro k
    have hb : Measurable (fun b : Bool × Bool => b.1 ≤ b.2) := measurable_of_finite _
    exact hb.comp ((((measurable_pi_apply k).comp hf).prodMk
      ((measurable_pi_apply k).comp hg)))
  have hm : MeasurableSet {z : Joint | z.1 ≤ z.2.2 ∧ z.2.1 ≤ z.2.2} :=
    (Measurable.and (hle (fun z => z.1) (fun z => z.2.2) measurable_fst measurable_snd.snd)
      (hle (fun z => z.2.1) (fun z => z.2.2) measurable_snd.fst measurable_snd.snd)).setOf
  rw [jointLaw_toMeasure, ae_map_iff measurable_jointOfDouble.aemeasurable hm]
  exact Filter.Eventually.of_forall ordered_jointOfDouble

/-- The residual union is almost sure under the independent-product/join law. -/
theorem ae_residualEvent (r s : ℕ → unitInterval) (p : unitInterval)
    (hp : 0 < p) (hpr : ∀ k, p ≤ r k) :
    ∀ᵐ z ∂(jointLaw r s : Measure Joint), z ∈ residualEvent := by
  have hmap : Measure.map (fun z : Joint => z.1) (jointLaw r s : Measure Joint) =
      (sourceLaw r : Measure Config) := by
    rw [← ProbabilityMeasure.toMeasure_map, jointLaw_map_first]
  have hmapped : ∀ᵐ ω ∂(Measure.map (fun z : Joint => z.1)
      (jointLaw r s : Measure Joint)), ∃ k, ω k = true := by
    rw [hmap]
    exact ae_existsOpen_source r p hp hpr
  have hfirst : ∀ᵐ z ∂(jointLaw r s : Measure Joint), ∃ k, z.1 k = true := by
    exact (ae_map_iff measurable_fst.aemeasurable measurable_existsOpen).mp hmapped
  filter_upwards [hfirst, ae_ordered r s] with z hz horder
  obtain ⟨k, hk⟩ := hz
  refine ⟨k, ?_⟩
  exact horder.1 k hk


/-- Coordinates of either source in the finite prefix used by a stage. -/
def stageCoordinates (n : ℕ) : Set (ℕ × Bool) := {i | i.1 < n}

/-- First-source coordinates outside the finite prefix. -/
def firstTailCoordinates (n : ℕ) : Set (ℕ × Bool) :=
  {i | n ≤ i.1 ∧ i.2 = false}

/-- Second-source coordinates outside the finite prefix. -/
def secondTailCoordinates (n : ℕ) : Set (ℕ × Bool) :=
  {i | n ≤ i.1 ∧ i.2 = true}

lemma disjoint_stage_firstTail (n : ℕ) :
    Disjoint (stageCoordinates n) (firstTailCoordinates n) := by
  rw [Set.disjoint_left]
  intro i hiS hiF
  change i.1 < n at hiS
  change n ≤ i.1 ∧ i.2 = false at hiF
  omega

lemma disjoint_stage_secondTail (n : ℕ) :
    Disjoint (stageCoordinates n) (secondTailCoordinates n) := by
  rw [Set.disjoint_left]
  intro i hiS hiF
  change i.1 < n at hiS
  change n ≤ i.1 ∧ i.2 = true at hiF
  omega

lemma dependsOn_stage (n : ℕ) :
    DependsOn (fun ω : DoubleConfig => ω ∈ jointOfDouble ⁻¹' prefixStage n)
      (stageCoordinates n) := by
  intro ω ω' hagree
  apply propext
  constructor
  · rintro ⟨k, hkn, hk⟩
    refine ⟨k, hkn, ?_⟩
    have hf := hagree (k, false) hkn
    have ht := hagree (k, true) hkn
    change ω (k, false) || ω (k, true) = true at hk
    change ω' (k, false) || ω' (k, true) = true
    rw [← hf, ← ht]
    exact hk
  · rintro ⟨k, hkn, hk⟩
    refine ⟨k, hkn, ?_⟩
    have hf := hagree (k, false) hkn
    have ht := hagree (k, true) hkn
    change ω' (k, false) || ω' (k, true) = true at hk
    change ω (k, false) || ω (k, true) = true
    rw [hf, ht]
    exact hk

lemma dependsOn_first_tail {A : Set Config} (hA : MeasurableSet[FKLimit.tailSigma] A)
    (n : ℕ) :
    DependsOn (fun ω : DoubleConfig => ω ∈ jointOfDouble ⁻¹' firstEvent A)
      (firstTailCoordinates n) := by
  intro ω ω' hagree
  have hdep := (FK.ClusterTail.measurableSet_tailSigma_iff.mp hA).2 (Finset.range n)
  apply hdep
  intro k hk
  apply hagree (k, false)
  have hnot : ¬ k < n := by simpa using hk
  exact ⟨Nat.le_of_not_gt hnot, rfl⟩

lemma dependsOn_second_tail {A : Set Config} (hA : MeasurableSet[FKLimit.tailSigma] A)
    (n : ℕ) :
    DependsOn (fun ω : DoubleConfig => ω ∈ jointOfDouble ⁻¹' secondEvent A)
      (secondTailCoordinates n) := by
  intro ω ω' hagree
  have hdep := (FK.ClusterTail.measurableSet_tailSigma_iff.mp hA).2 (Finset.range n)
  apply hdep
  intro k hk
  apply hagree (k, true)
  have hnot : ¬ k < n := by simpa using hk
  exact ⟨Nat.le_of_not_gt hnot, rfl⟩

/-- Exact finite-likelihood factorization of a prefix stage against a first-source
exterior-tail event on the doubled product space. -/
theorem base_stage_first_inter (r s : ℕ → unitInterval) (n : ℕ)
    {A : Set Config} (hA : MeasurableSet[FKLimit.tailSigma] A) :
    (baseLaw r s : Measure DoubleConfig)
        ((jointOfDouble ⁻¹' prefixStage n) ∩ (jointOfDouble ⁻¹' firstEvent A)) =
      (baseLaw r s : Measure DoubleConfig) (jointOfDouble ⁻¹' prefixStage n) *
        (baseLaw r s : Measure DoubleConfig) (jointOfDouble ⁻¹' firstEvent A) := by
  have hA0 := FKLimit.tailSigma_le A hA
  exact FK.AGShift.measure_inter_eq_mul_of_dependsOn_bernoulliProduct
    (pairRate r s)
    ((measurable_prefixStage n).preimage measurable_jointOfDouble)
    ((measurable_fst hA0).preimage measurable_jointOfDouble)
    (dependsOn_stage n) (dependsOn_first_tail hA n) (disjoint_stage_firstTail n)

/-- The analogous factorization for the second source. -/
theorem base_stage_second_inter (r s : ℕ → unitInterval) (n : ℕ)
    {A : Set Config} (hA : MeasurableSet[FKLimit.tailSigma] A) :
    (baseLaw r s : Measure DoubleConfig)
        ((jointOfDouble ⁻¹' prefixStage n) ∩ (jointOfDouble ⁻¹' secondEvent A)) =
      (baseLaw r s : Measure DoubleConfig) (jointOfDouble ⁻¹' prefixStage n) *
        (baseLaw r s : Measure DoubleConfig) (jointOfDouble ⁻¹' secondEvent A) := by
  have hA0 := FKLimit.tailSigma_le A hA
  exact FK.AGShift.measure_inter_eq_mul_of_dependsOn_bernoulliProduct
    (pairRate r s)
    ((measurable_prefixStage n).preimage measurable_jointOfDouble)
    ((measurable_snd.fst hA0).preimage measurable_jointOfDouble)
    (dependsOn_stage n) (dependsOn_second_tail hA n) (disjoint_stage_secondTail n)

theorem joint_stage_first_inter (r s : ℕ → unitInterval) (n : ℕ)
    {A : Set Config} (hA : MeasurableSet[FKLimit.tailSigma] A) :
    (jointLaw r s : Measure Joint) (prefixStage n ∩ firstEvent A) =
      (jointLaw r s : Measure Joint) (prefixStage n) *
        (jointLaw r s : Measure Joint) (firstEvent A) := by
  have hA0 := FKLimit.tailSigma_le A hA
  have hfirst : MeasurableSet (firstEvent A) := measurable_fst hA0
  rw [jointLaw_toMeasure,
    Measure.map_apply measurable_jointOfDouble ((measurable_prefixStage n).inter hfirst),
    Measure.map_apply measurable_jointOfDouble (measurable_prefixStage n),
    Measure.map_apply measurable_jointOfDouble hfirst]
  exact base_stage_first_inter r s n hA

theorem joint_stage_second_inter (r s : ℕ → unitInterval) (n : ℕ)
    {A : Set Config} (hA : MeasurableSet[FKLimit.tailSigma] A) :
    (jointLaw r s : Measure Joint) (prefixStage n ∩ secondEvent A) =
      (jointLaw r s : Measure Joint) (prefixStage n) *
        (jointLaw r s : Measure Joint) (secondEvent A) := by
  have hA0 := FKLimit.tailSigma_le A hA
  have hsecond : MeasurableSet (secondEvent A) := measurable_snd.fst hA0
  rw [jointLaw_toMeasure,
    Measure.map_apply measurable_jointOfDouble ((measurable_prefixStage n).inter hsecond),
    Measure.map_apply measurable_jointOfDouble (measurable_prefixStage n),
    Measure.map_apply measurable_jointOfDouble hsecond]
  exact base_stage_second_inter r s n hA

theorem joint_firstEvent_apply (r s : ℕ → unitInterval) {A : Set Config}
    (hA : MeasurableSet A) :
    (jointLaw r s : Measure Joint) (firstEvent A) = (sourceLaw r : Measure Config) A := by
  have hmap : Measure.map (fun z : Joint => z.1) (jointLaw r s : Measure Joint) =
      (sourceLaw r : Measure Config) := by
    rw [← ProbabilityMeasure.toMeasure_map, jointLaw_map_first]
  rw [← hmap, Measure.map_apply measurable_fst hA]

theorem joint_secondEvent_apply (r s : ℕ → unitInterval) {A : Set Config}
    (hA : MeasurableSet A) :
    (jointLaw r s : Measure Joint) (secondEvent A) = (sourceLaw s : Measure Config) A := by
  have hmap : Measure.map (fun z : Joint => z.2.1) (jointLaw r s : Measure Joint) =
      (sourceLaw s : Measure Config) := by
    rw [← ProbabilityMeasure.toMeasure_map, jointLaw_map_second]
  rw [← hmap, Measure.map_apply measurable_snd.fst hA]

/-- Real-valued exact raw posterior numerators. -/
theorem joint_stage_first_real_inter (r s : ℕ → unitInterval) (n : ℕ)
    {A : Set Config} (hA : MeasurableSet[FKLimit.tailSigma] A) :
    (jointLaw r s : Measure Joint).real (prefixStage n ∩ firstEvent A) =
      (jointLaw r s : Measure Joint).real (prefixStage n) *
        (sourceLaw r : Measure Config).real A := by
  have hA0 := FKLimit.tailSigma_le A hA
  unfold Measure.real
  rw [joint_stage_first_inter r s n hA, joint_firstEvent_apply r s hA0,
    ENNReal.toReal_mul]

theorem joint_stage_second_real_inter (r s : ℕ → unitInterval) (n : ℕ)
    {A : Set Config} (hA : MeasurableSet[FKLimit.tailSigma] A) :
    (jointLaw r s : Measure Joint).real (prefixStage n ∩ secondEvent A) =
      (jointLaw r s : Measure Joint).real (prefixStage n) *
        (sourceLaw s : Measure Config).real A := by
  have hA0 := FKLimit.tailSigma_le A hA
  unfold Measure.real
  rw [joint_stage_second_inter r s n hA, joint_secondEvent_apply r s hA0,
    ENNReal.toReal_mul]

/-- **Exact selected-posterior agreement on the entire exterior tail.**  No
source exchange is used.  The proof also covers a null stage, where both
selected conditional measures have the standard zero value. -/
theorem condReal_first_eq_second_tail (F : Finset ℕ) (r s : ℕ → unitInterval)
    (hrs : ∀ k, k ∉ F → r k = s k) (n : ℕ)
    {A : Set Config} (hA : MeasurableSet[FKLimit.tailSigma] A) :
    ((jointLaw r s : Measure Joint)[|prefixStage n]).real (firstEvent A) =
      ((jointLaw r s : Measure Joint)[|prefixStage n]).real (secondEvent A) := by
  have htail : (sourceLaw r : Measure Config).real A =
      (sourceLaw s : Measure Config).real A := by
    exact congrArg ENNReal.toReal (sourceLaw_tail_eq_of_agree_off F r s hrs hA)
  rw [cond_real_eq_div (jointLaw r s : Measure Joint) (measurable_prefixStage n),
    cond_real_eq_div (jointLaw r s : Measure Joint) (measurable_prefixStage n),
    joint_stage_first_real_inter r s n hA,
    joint_stage_second_real_inter r s n hA, htail]

/-- Selected-posterior deviation is identically zero on every tail event. -/
theorem tendsto_selected_posterior_deviation_tail (F : Finset ℕ)
    (r s : ℕ → unitInterval) (hrs : ∀ k, k ∉ F → r k = s k)
    {A : Set Config} (hA : MeasurableSet[FKLimit.tailSigma] A) :
    Tendsto
      (fun n => ((jointLaw r s : Measure Joint)[|prefixStage n]).real (firstEvent A) -
        ((jointLaw r s : Measure Joint)[|prefixStage n]).real (secondEvent A))
      atTop (𝓝 0) := by
  have heq : (fun n =>
      ((jointLaw r s : Measure Joint)[|prefixStage n]).real (firstEvent A) -
        ((jointLaw r s : Measure Joint)[|prefixStage n]).real (secondEvent A)) =
      (fun _ : ℕ => (0 : ℝ)) := by
    funext n
    rw [condReal_first_eq_second_tail F r s hrs n hA]
    exact sub_self _
  rw [heq]
  exact tendsto_const_nhds

/-- Proper increasing stage normalizers tend to one on the proved full-mass
residual event. -/
theorem tendsto_prefixStage_mass_one (r s : ℕ → unitInterval) (p : unitInterval)
    (hp : 0 < p) (hpr : ∀ k, p ≤ r k) :
    Tendsto (fun n => (jointLaw r s : Measure Joint).real (prefixStage n))
      atTop (𝓝 1) := by
  exact tendsto_measureReal_one_of_monotone_union_jointTail
    (jointLaw r s) prefixStage monotone_prefixStage residualEvent
    measurable_residualEvent_jointTail iUnion_prefixStage (ae_residualEvent r s p hp hpr)

/-- **Full-mass residual recovery for tail source events.**  This is the main
nonexchangeable instance: both exact marginals and every residual interface
hypothesis are supplied by the preceding actual product/FK-likelihood proofs. -/
theorem tail_source_measureReal_eq_of_residual (F : Finset ℕ)
    (r s : ℕ → unitInterval) (hrs : ∀ k, k ∉ F → r k = s k)
    (p : unitInterval) (hp : 0 < p) (hpr : ∀ k, p ≤ r k)
    {A : Set Config} (hA : MeasurableSet[FKLimit.tailSigma] A) :
    (sourceLaw r : Measure Config).real A = (sourceLaw s : Measure Config).real A := by
  exact measureReal_sourceCylinder_eq_of_selectedStage_deviation
    (jointLaw r s) (sourceLaw r) (sourceLaw s)
    (jointLaw_map_first r s) (jointLaw_map_second r s)
    prefixStage measurable_prefixStage (tendsto_prefixStage_mass_one r s p hp hpr)
    (FKLimit.tailSigma_le A hA) (tendsto_selected_posterior_deviation_tail F r s hrs hA)


/-- A coordinate has exactly its prescribed independent Bernoulli mass. -/
theorem source_coordinate_open_real {E : Type*} (r : E → unitInterval) (k : E) :
    (sourceLaw r : Measure (Configuration E)).real {ω | ω k = true} = (r k : ℝ) := by
  have hpre := (measurePreserving_eval_infinitePi
    (fun k : E => bernoulliMeasure true false (r k)) k).measure_preimage
      (measurableSet_singleton true).nullMeasurableSet
  change (Measure.infinitePi (fun k : E => bernoulliMeasure true false (r k)))
      {ω | ω k = true} = bernoulliMeasure true false (r k) {true} at hpre
  change (Measure.infinitePi (fun k : E => bernoulliMeasure true false (r k))).real
      {ω | ω k = true} = (r k : ℝ)
  rw [Measure.real, hpre,
    CurvatureVariance.Infra.Percolation.bernoulliMeasure_true]
  exact ENNReal.toReal_ofReal (r k).2.1

/-- Different coordinate likelihoods give genuinely different source laws. -/
theorem sourceLaw_ne_of_rate_ne {r s : ℕ → unitInterval} {k : ℕ}
    (hne : r k ≠ s k) : sourceLaw r ≠ sourceLaw s := by
  intro heq
  have hm := congrArg
    (fun μ : ProbabilityMeasure Config => (μ : Measure Config).real {ω | ω k = true}) heq
  rw [source_coordinate_open_real, source_coordinate_open_real] at hm
  apply hne
  exact Subtype.ext hm

/-- Source exchange is measurable in the present infinite joint space. -/
lemma measurable_swap : Measurable (swapCandidates (E := ℕ)) :=
  ProperInfiniteResidual.measurable_swapCandidates

/-- If the original marginals differ, the independent-product/join law is not
source-exchange invariant. -/
theorem not_measurePreserving_swap_of_source_ne {r s : ℕ → unitInterval}
    (hne : sourceLaw r ≠ sourceLaw s) :
    ¬ MeasurePreserving (swapCandidates (E := ℕ))
      (jointLaw r s : Measure Joint) (jointLaw r s : Measure Joint) := by
  intro hswap
  have hc := congrArg (Measure.map (fun z : Joint => z.2.1)) hswap.map_eq
  rw [Measure.map_map measurable_snd.fst measurable_swap] at hc
  change Measure.map (fun z : Joint => z.1) (jointLaw r s : Measure Joint) =
    Measure.map (fun z : Joint => z.2.1) (jointLaw r s : Measure Joint) at hc
  have hcP : (jointLaw r s).map (fun z : Joint => z.1) =
      (jointLaw r s).map (fun z : Joint => z.2.1) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    exact hc
  apply hne
  rw [← jointLaw_map_first r s, ← jointLaw_map_second r s]
  exact hcP

/-- On any event separating the original sources, no full-mass residual
argument with these exact stages and marginals can have vanishing posterior
deviation.  This is the exact all-cylinder obstruction. -/
theorem not_tendsto_deviation_of_separating_event
    (r s : ℕ → unitInterval) (p : unitInterval) (hp : 0 < p)
    (hpr : ∀ k, p ≤ r k) {A : Set Config} (hA : MeasurableSet A)
    (hsep : (sourceLaw r : Measure Config).real A ≠
      (sourceLaw s : Measure Config).real A) :
    ¬ Tendsto
      (fun n => ((jointLaw r s : Measure Joint)[|prefixStage n]).real (firstEvent A) -
        ((jointLaw r s : Measure Joint)[|prefixStage n]).real (secondEvent A))
      atTop (𝓝 0) := by
  intro hdev
  have heq := measureReal_sourceCylinder_eq_of_selectedStage_deviation
    (jointLaw r s) (sourceLaw r) (sourceLaw s)
    (jointLaw_map_first r s) (jointLaw_map_second r s)
    prefixStage measurable_prefixStage (tendsto_prefixStage_mass_one r s p hp hpr)
    hA hdev
  exact hsep heq

/-- **Exact eventwise remaining input.**  Full-mass convergence of both
selected posteriors makes vanishing deviation equivalent to the original
source masses agreeing.  Thus no likelihood or tail condition weaker than
this eventwise equality can suffice for the residual conclusion. -/
theorem tendsto_deviation_iff_source_real_eq
    (r s : ℕ → unitInterval) (p : unitInterval) (hp : 0 < p)
    (hpr : ∀ k, p ≤ r k) {A : Set Config} (hA : MeasurableSet A) :
    Tendsto
      (fun n => ((jointLaw r s : Measure Joint)[|prefixStage n]).real (firstEvent A) -
        ((jointLaw r s : Measure Joint)[|prefixStage n]).real (secondEvent A))
      atTop (𝓝 0) ↔
    (sourceLaw r : Measure Config).real A = (sourceLaw s : Measure Config).real A := by
  constructor
  · intro hdev
    exact measureReal_sourceCylinder_eq_of_selectedStage_deviation
      (jointLaw r s) (sourceLaw r) (sourceLaw s)
      (jointLaw_map_first r s) (jointLaw_map_second r s)
      prefixStage measurable_prefixStage (tendsto_prefixStage_mass_one r s p hp hpr)
      hA hdev
  · intro heq
    have hmass := tendsto_prefixStage_mass_one r s p hp hpr
    have h₁ := tendsto_cond_real_of_selected_mass_tendsto_one
      (jointLaw r s : Measure Joint) prefixStage measurable_prefixStage hmass (firstEvent A)
    have h₂ := tendsto_cond_real_of_selected_mass_tendsto_one
      (jointLaw r s : Measure Joint) prefixStage measurable_prefixStage hmass (secondEvent A)
    have hfirst := congrArg ENNReal.toReal (joint_firstEvent_apply r s hA)
    have hsecond := congrArg ENNReal.toReal (joint_secondEvent_apply r s hA)
    change (jointLaw r s : Measure Joint).real (firstEvent A) =
      (sourceLaw r : Measure Config).real A at hfirst
    change (jointLaw r s : Measure Joint).real (secondEvent A) =
      (sourceLaw s : Measure Config).real A at hsecond
    have ht := h₁.sub h₂
    rw [hfirst, hsecond, heq, sub_self] at ht
    exact ht

/-- Consequently, zero posterior deviation on every measurable source event
forces the original candidate laws to be equal. -/
theorem sourceLaw_eq_of_all_measurable_deviation
    (r s : ℕ → unitInterval) (p : unitInterval) (hp : 0 < p)
    (hpr : ∀ k, p ≤ r k)
    (hdev : ∀ (A : Set Config), MeasurableSet A →
      Tendsto
        (fun n => ((jointLaw r s : Measure Joint)[|prefixStage n]).real (firstEvent A) -
          ((jointLaw r s : Measure Joint)[|prefixStage n]).real (secondEvent A))
        atTop (𝓝 0)) :
    sourceLaw r = sourceLaw s := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro A hA
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  exact measureReal_sourceCylinder_eq_of_selectedStage_deviation
    (jointLaw r s) (sourceLaw r) (sourceLaw s)
    (jointLaw_map_first r s) (jointLaw_map_second r s)
    prefixStage measurable_prefixStage (tendsto_prefixStage_mass_one r s p hp hpr)
    hA (hdev A hA)

/-- Change only the zero-coordinate likelihood of a homogeneous base profile. -/
def modifiedRate (p a : unitInterval) : ℕ → unitInterval :=
  fun k => if k = 0 then a else p

lemma modifiedRate_zero (p a : unitInterval) : modifiedRate p a 0 = a := by
  simp [modifiedRate]

lemma modifiedRate_off_singleton (p a b : unitInterval) :
    ∀ k, k ∉ ({0} : Finset ℕ) → modifiedRate p a k = modifiedRate p b k := by
  intro k hk
  simp only [Finset.mem_singleton] at hk
  simp [modifiedRate, hk]

/-- Explicit interior rates used in the nonexchangeable instance. -/
def lowerQuarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
def leftHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
def rightThreeQuarter : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩

/-- Both sources have rate `1/4` away from zero; their zero-coordinate rates
are respectively `1/2` and `3/4`. -/
def firstProfile : ℕ → unitInterval := modifiedRate lowerQuarter leftHalf
def secondProfile : ℕ → unitInterval := modifiedRate lowerQuarter rightThreeQuarter

lemma lowerQuarter_le_firstProfile (k : ℕ) : lowerQuarter ≤ firstProfile k := by
  by_cases hk : k = 0
  · subst k
    rw [firstProfile, modifiedRate_zero]
    change (1 / 4 : ℝ) ≤ 1 / 2
    norm_num
  · simp [firstProfile, modifiedRate, hk]

lemma leftHalf_ne_rightThreeQuarter : leftHalf ≠ rightThreeQuarter := by
  intro h
  have hc : (1 / 2 : ℝ) = 3 / 4 := congrArg (fun x : unitInterval => (x : ℝ)) h
  norm_num at hc

lemma firstProfile_zero_ne_secondProfile : firstProfile 0 ≠ secondProfile 0 := by
  rw [firstProfile, secondProfile, modifiedRate_zero, modifiedRate_zero]
  exact leftHalf_ne_rightThreeQuarter

/-- The concrete candidates differ as probability measures, not merely in
their descriptions. -/
theorem concrete_source_ne : sourceLaw firstProfile ≠ sourceLaw secondProfile :=
  sourceLaw_ne_of_rate_ne firstProfile_zero_ne_secondProfile

/-- Their actual joint law is not source-exchange invariant. -/
theorem concrete_not_measurePreserving_swap :
    ¬ MeasurePreserving (swapCandidates (E := ℕ))
      (jointLaw firstProfile secondProfile : Measure Joint)
      (jointLaw firstProfile secondProfile : Measure Joint) :=
  not_measurePreserving_swap_of_source_ne concrete_source_ne

/-- The two original coordinate-zero masses are exactly `1/2` and `3/4`. -/
theorem concrete_coordinate_zero_masses :
    (sourceLaw firstProfile : Measure Config).real {ω | ω 0 = true} = 1 / 2 ∧
      (sourceLaw secondProfile : Measure Config).real {ω | ω 0 = true} = 3 / 4 := by
  rw [source_coordinate_open_real, source_coordinate_open_real]
  constructor <;> norm_num [firstProfile, secondProfile, modifiedRate,
    leftHalf, rightThreeQuarter]

/-- The constructive tail theorem instantiated at the genuinely distinct pair. -/
theorem concrete_tail_residual {A : Set Config}
    (hA : MeasurableSet[FKLimit.tailSigma] A) :
    (sourceLaw firstProfile : Measure Config).real A =
      (sourceLaw secondProfile : Measure Config).real A := by
  exact tail_source_measureReal_eq_of_residual ({0} : Finset ℕ)
    firstProfile secondProfile
    (modifiedRate_off_singleton lowerQuarter leftHalf rightThreeQuarter)
    lowerQuarter (by change (0 : ℝ) < 1 / 4; norm_num) lowerQuarter_le_firstProfile hA

/-- The zero-coordinate cylinder sharply separates the two candidates, so its
selected-posterior deviation does not tend to zero. -/
theorem concrete_not_tendsto_coordinate_zero_deviation :
    ¬ Tendsto
      (fun n =>
        ((jointLaw firstProfile secondProfile : Measure Joint)[|prefixStage n]).real
            (firstEvent {ω : Config | ω 0 = true}) -
          ((jointLaw firstProfile secondProfile : Measure Joint)[|prefixStage n]).real
            (secondEvent {ω : Config | ω 0 = true})) atTop (𝓝 0) := by
  apply not_tendsto_deviation_of_separating_event
    firstProfile secondProfile lowerQuarter
    (by change (0 : ℝ) < 1 / 4; norm_num) lowerQuarter_le_firstProfile
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
  rw [source_coordinate_open_real, source_coordinate_open_real]
  intro h
  apply firstProfile_zero_ne_secondProfile
  exact Subtype.ext h


/-- Every positive stage contains the first-source zero-open event almost
everywhere, giving an explicit positive lower bound on its mass. -/
theorem sourceRate_zero_le_prefixStage_real (r s : ℕ → unitInterval) (n : ℕ) :
    (r 0 : ℝ) ≤ (jointLaw r s : Measure Joint).real (prefixStage (n + 1)) := by
  let A : Set Config := {ω | ω 0 = true}
  have hA : MeasurableSet A :=
    measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  have hle : (jointLaw r s : Measure Joint) (firstEvent A) ≤
      (jointLaw r s : Measure Joint) (prefixStage (n + 1)) := by
    apply measure_mono_ae
    filter_upwards [ae_ordered r s] with z hz hzA
    exact ⟨0, Nat.zero_lt_succ n, hz.1 0 hzA⟩
  calc
    (r 0 : ℝ) = (sourceLaw r : Measure Config).real A :=
      (source_coordinate_open_real r 0).symm
    _ = (jointLaw r s : Measure Joint).real (firstEvent A) := by
      exact congrArg ENNReal.toReal (joint_firstEvent_apply r s hA).symm
    _ ≤ (jointLaw r s : Measure Joint).real (prefixStage (n + 1)) :=
      ENNReal.toReal_mono (measure_ne_top _ _) hle

/-- At a uniform positive lower rate, every positive selected stage has
strictly positive actual joint mass. -/
theorem prefixStage_real_pos (r s : ℕ → unitInterval) (p : unitInterval)
    (hp : 0 < p) (hpr : ∀ k, p ≤ r k) (n : ℕ) :
    0 < (jointLaw r s : Measure Joint).real (prefixStage (n + 1)) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hr : (p : ℝ) ≤ (r 0 : ℝ) := by exact_mod_cast hpr 0
  exact (hpR.trans_le hr).trans_le (sourceRate_zero_le_prefixStage_real r s n)

end FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual

/-! Fully qualified checks and axiom audits for the principal declarations. -/

#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.jointLaw_map_first
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.jointLaw_map_first
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.jointLaw_map_second
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.jointLaw_map_second
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.sourceLaw_tail_eq_of_agree_off
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.sourceLaw_tail_eq_of_agree_off
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.prefixStage_eq_selection_ne_empty
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.prefixStage_eq_selection_ne_empty
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.strict_proper_step
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.strict_proper_step
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.prefixStage_ne_univ
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.prefixStage_ne_univ
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.iUnion_prefixStage
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.iUnion_prefixStage
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.source_allClosedGlobal_eq_zero
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.source_allClosedGlobal_eq_zero
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.ae_ordered
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.ae_ordered
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.ae_residualEvent
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.ae_residualEvent
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.base_stage_first_inter
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.base_stage_first_inter
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.base_stage_second_inter
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.base_stage_second_inter
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.joint_stage_first_real_inter
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.joint_stage_first_real_inter
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.joint_stage_second_real_inter
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.joint_stage_second_real_inter
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.condReal_first_eq_second_tail
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.condReal_first_eq_second_tail
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.tendsto_selected_posterior_deviation_tail
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.tendsto_selected_posterior_deviation_tail
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.tendsto_prefixStage_mass_one
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.tendsto_prefixStage_mass_one
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.tail_source_measureReal_eq_of_residual
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.tail_source_measureReal_eq_of_residual
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.source_coordinate_open_real
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.source_coordinate_open_real
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.sourceLaw_ne_of_rate_ne
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.sourceLaw_ne_of_rate_ne
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.not_measurePreserving_swap_of_source_ne
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.not_measurePreserving_swap_of_source_ne
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.not_tendsto_deviation_of_separating_event
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.not_tendsto_deviation_of_separating_event
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.tendsto_deviation_iff_source_real_eq
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.tendsto_deviation_iff_source_real_eq
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.sourceLaw_eq_of_all_measurable_deviation
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.sourceLaw_eq_of_all_measurable_deviation
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.sourceRate_zero_le_prefixStage_real
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.sourceRate_zero_le_prefixStage_real
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.prefixStage_real_pos
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.prefixStage_real_pos
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.concrete_source_ne
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.concrete_source_ne
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.concrete_not_measurePreserving_swap
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.concrete_not_measurePreserving_swap
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.concrete_coordinate_zero_masses
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.concrete_coordinate_zero_masses
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.concrete_tail_residual
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.concrete_tail_residual
#check FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.concrete_not_tendsto_coordinate_zero_deviation
#print axioms FKLimit.JointStoppedKernel.NonexchangeableInfiniteResidual.concrete_not_tendsto_coordinate_zero_deviation
