import FK.Literature.AGStrictShift
import FK.BernoulliDuality

/-!
# Source-form complements of the AG strict-shift profiles

This module proves parameter/event complementation, rather than asserting any
instance of the Aizenman--Grimmett enhancement theorem. In particular, it
never identifies primal percolation with a complemented event: the dual event
is part of every statement explicitly.
-/

open Classical
open Set MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal

namespace FK.AGShift

universe u

variable {E : Type u} [Countable E]

/-- Open/closed complementation on the same configuration space. -/
noncomputable def configurationComplement : (E → Bool) ≃ᵐ (E → Bool) :=
  FK.Configuration.dualMeasurableEquiv (Equiv.refl E)

/-- The event, after open/closed complementation, of failing to lie in `A`. -/
def complementedFailure (A : Set (E → Bool)) : Set (E → Bool) :=
  configurationComplement '' Aᶜ

lemma measurableSet_complementedFailure {A : Set (E → Bool)}
    (hA : MeasurableSet A) : MeasurableSet (complementedFailure A) :=
  configurationComplement.measurableSet_image.mpr hA.compl

@[simp] lemma coe_configurationComplement_apply (ω : E → Bool) (e : E) :
    configurationComplement ω e = !(ω e) := rfl

/-- Complementing the thinned law at `b` gives the activated law at `1-b`. -/
theorem map_complement_deactProfile (S : Set E) {b s : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Measure.map configurationComplement
        ((FKLimit.bernoulliProduct (deactProfile S b s)) : Measure (E → Bool)) =
      ((FKLimit.bernoulliProduct (actProfile S (1 - b) s)) : Measure (E → Bool)) := by
  change Measure.map (fun (ω : E → Bool) e => !(ω e))
    (FK.Configuration.bernoulliProduct (deactProfile S b s)) =
      FK.Configuration.bernoulliProduct (actProfile S (1 - b) s)
  rw [FK.Configuration.map_not_bernoulliProduct]
  congr 1
  funext e
  apply Subtype.ext
  rw [unitInterval.coe_symm_eq, coe_deactProfile hb0 hb1 hs0 hs1,
    coe_actProfile (by linarith) (by linarith) hs0 hs1]
  unfold deactWeight actWeight
  split_ifs <;> ring

/-- Complementing the activated law at `a` gives the thinned law at `1-a`. -/
theorem map_complement_actProfile (S : Set E) {a s : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Measure.map configurationComplement
        ((FKLimit.bernoulliProduct (actProfile S a s)) : Measure (E → Bool)) =
      ((FKLimit.bernoulliProduct (deactProfile S (1 - a) s)) : Measure (E → Bool)) := by
  change Measure.map (fun (ω : E → Bool) e => !(ω e))
    (FK.Configuration.bernoulliProduct (actProfile S a s)) =
      FK.Configuration.bernoulliProduct (deactProfile S (1 - a) s)
  rw [FK.Configuration.map_not_bernoulliProduct]
  congr 1
  funext e
  apply Subtype.ext
  rw [unitInterval.coe_symm_eq, coe_actProfile ha0 ha1 hs0 hs1,
    coe_deactProfile (by linarith) (by linarith) hs0 hs1]
  unfold actWeight deactWeight
  split_ifs <;> ring

end FK.AGShift

namespace FK.AGShift

variable {E : Type u} [Countable E]

/-- Since complementation is involutive, the image form is also a preimage. -/
theorem complementedFailure_eq_preimage (A : Set (E → Bool)) :
    complementedFailure A = configurationComplement ⁻¹' Aᶜ := by
  rw [complementedFailure]
  have hInv : Function.Involutive
      (fun ω : E → Bool => configurationComplement ω) := by
    intro ω
    funext e
    simp
  exact congrFun hInv.image_eq_preimage_symm Aᶜ

/-- Complementation evaluates `complementedFailure A` at `μ` as `μ Aᶜ`. -/
theorem map_complement_complementedFailure (μ : Measure (E → Bool))
    {A : Set (E → Bool)} (hA : MeasurableSet A) :
    (Measure.map configurationComplement μ) (complementedFailure A) = μ Aᶜ := by
  rw [Measure.map_apply configurationComplement.measurable
    (measurableSet_complementedFailure hA)]
  congr 1
  exact configurationComplement.toEquiv.injective.preimage_image Aᶜ

/-- Activation on the complemented failure event at `1-pc` is exactly the
thinning-side strict shift for `A` at `pc`. -/
theorem deactivationShift_of_activationShift_complement
    {A : Set (E → Bool)} {pc : ℝ} {S : Set E} (hA : MeasurableSet A)
    (h : ActivationShift (complementedFailure A) (1 - pc) S) :
    DeactivationShift A pc S := by
  intro s hs0 hs1
  obtain ⟨π, hπ, hper⟩ := h s hs0 hs1
  refine ⟨1 - π, by linarith, ?_⟩
  intro b hb0 hb1 hpcb hbπ
  have hone := hper (1 - b) (by linarith) (by linarith) (by linarith) (by linarith)
  let μ : Measure (E → Bool) := FKLimit.bernoulliProduct (deactProfile S b s)
  have hmap : Measure.map configurationComplement μ =
      ((FKLimit.bernoulliProduct (actProfile S (1 - b) s)) : Measure (E → Bool)) :=
    map_complement_deactProfile S hb0 hb1 hs0.le hs1
  have hcompl : μ Aᶜ = 1 := by
    rw [← map_complement_complementedFailure μ hA, hmap]
    exact hone
  exact (prob_compl_eq_one_iff hA).1 hcompl

/-- Conversely, thinning on `A` at `1-pc` gives activation on its complemented
failure event at `pc`. -/
theorem activationShift_of_deactivationShift_complement
    {A : Set (E → Bool)} {pc : ℝ} {S : Set E} (hA : MeasurableSet A)
    (h : DeactivationShift A (1 - pc) S) :
    ActivationShift (complementedFailure A) pc S := by
  intro s hs0 hs1
  obtain ⟨π, hπ, hzero⟩ := h s hs0 hs1
  refine ⟨1 - π, by linarith, ?_⟩
  intro a ha0 ha1 hπa hapc
  have hnull := hzero (1 - a) (by linarith) (by linarith) (by linarith) (by linarith)
  let μ : Measure (E → Bool) := FKLimit.bernoulliProduct (actProfile S a s)
  have hmap : Measure.map configurationComplement μ =
      ((FKLimit.bernoulliProduct (deactProfile S (1 - a) s)) : Measure (E → Bool)) :=
    map_complement_actProfile S ha0 ha1 hs0.le hs1
  change μ (complementedFailure A) = 1
  rw [complementedFailure_eq_preimage,
    ← Measure.map_apply configurationComplement.measurable hA.compl, hmap]
  exact (prob_compl_eq_one_iff hA).2 hnull

/-- The two source-form strict shifts are equivalent under explicit event and
parameter complementation. -/
theorem activationShift_complement_iff_deactivationShift
    {A : Set (E → Bool)} {pc : ℝ} {S : Set E} (hA : MeasurableSet A) :
    ActivationShift (complementedFailure A) (1 - pc) S ↔ DeactivationShift A pc S := by
  constructor
  · exact deactivationShift_of_activationShift_complement hA
  · intro h
    apply activationShift_of_deactivationShift_complement hA (pc := 1 - pc)
    simpa only [sub_sub_cancel] using h

end FK.AGShift

namespace FK.AGShift

variable {E : Type u} [Countable E]

/-- Open/closed complementation of an arbitrary inhomogeneous product. -/
theorem map_complement_bernoulliProduct (r : E → unitInterval) :
    Measure.map configurationComplement
        ((FKLimit.bernoulliProduct (fun e => σ (r e))) : Measure (E → Bool)) =
      ((FKLimit.bernoulliProduct r) : Measure (E → Bool)) := by
  change Measure.map (fun (ω : E → Bool) e => !(ω e))
    (FK.Configuration.bernoulliProduct (fun e => σ (r e))) =
      FK.Configuration.bernoulliProduct r
  rw [FK.Configuration.map_not_bernoulliProduct]
  congr 1
  funext e
  exact unitInterval.symm_symm (r e)

/-- If an event has zero--one probability under every inhomogeneous product,
so does its complemented failure event. -/
theorem complementedFailure_zeroOrOne {A : Set (E → Bool)}
    (hA : MeasurableSet A)
    (hzeroOne : ∀ r : E → unitInterval,
      ((FKLimit.bernoulliProduct r) : Measure (E → Bool)) A = 0 ∨
      ((FKLimit.bernoulliProduct r) : Measure (E → Bool)) A = 1)
    (r : E → unitInterval) :
    ((FKLimit.bernoulliProduct r) : Measure (E → Bool)) (complementedFailure A) = 0 ∨
      ((FKLimit.bernoulliProduct r) : Measure (E → Bool)) (complementedFailure A) = 1 := by
  let μ : Measure (E → Bool) := FKLimit.bernoulliProduct (fun e => σ (r e))
  have hmap : Measure.map configurationComplement μ =
      ((FKLimit.bernoulliProduct r) : Measure (E → Bool)) :=
    map_complement_bernoulliProduct r
  have heval : ((FKLimit.bernoulliProduct r) : Measure (E → Bool))
      (complementedFailure A) = μ Aᶜ := by
    rw [← hmap, map_complement_complementedFailure μ hA]
  rcases hzeroOne (fun e => σ (r e)) with hzero | hone
  · right
    rw [heval]
    exact (prob_compl_eq_one_iff hA).2 hzero
  · left
    rw [heval]
    exact (prob_compl_eq_zero_iff hA).2 hone

end FK.AGShift

namespace FK.Literature

open FK.AGShift

variable {E : Type u} [Countable E]

/-- The weak positive-probability AG statement becomes the full-mass activation
shift whenever the event has a proved inhomogeneous-product zero--one law. -/
theorem AGStrictActivationShift.of_positiveProbability_of_zeroOne
    (A : Set (E → Bool)) (pc : ℝ) (S : Set E)
    (hzeroOne : ∀ r : E → unitInterval,
      ((FKLimit.bernoulliProduct r) : Measure (E → Bool)) A = 0 ∨
      ((FKLimit.bernoulliProduct r) : Measure (E → Bool)) A = 1)
    (h : AGPositiveProbabilityStrictShift A pc S) : AGStrictActivationShift A pc S := by
  intro s hs0 hs1
  obtain ⟨π, hπ, hpos⟩ := h s hs0 hs1
  refine ⟨π, hπ, ?_⟩
  intro p hp0 hp1 hpπ hppc
  rcases hzeroOne (actProfile S p s) with hzero | hone
  · exact absurd hzero (ne_of_gt (hpos p hp0 hp1 hpπ hppc))
  · exact hone

/-- The thinning-side strict shift likewise follows from the weak AG statement
on complemented failure and the original event's zero--one law. -/
theorem AGStrictShift.of_positiveProbability_complement_of_zeroOne
    {A : Set (E → Bool)} (hA : MeasurableSet A) (pc : ℝ) (S : Set E)
    (hzeroOne : ∀ r : E → unitInterval,
      ((FKLimit.bernoulliProduct r) : Measure (E → Bool)) A = 0 ∨
      ((FKLimit.bernoulliProduct r) : Measure (E → Bool)) A = 1)
    (h : AGPositiveProbabilityStrictShift (complementedFailure A) (1 - pc) S) :
    AGStrictShift A pc S := by
  apply deactivationShift_of_activationShift_complement hA
  exact AGStrictActivationShift.of_positiveProbability_of_zeroOne
    (complementedFailure A) (1 - pc) S
    (complementedFailure_zeroOrOne hA hzeroOne) h

end FK.Literature

namespace FK.Literature

open FK.AGShift
open CurvatureVariance.Infra.Percolation

universe v

/-- For the genuine graph percolation event, BBR's positive-probability form is
already the full activation shift by the proved product zero--one law. -/
theorem percolating_activationShift_of_positiveProbability
    {V : Type v} [Countable V] (G : SimpleGraph V) [G.LocallyFinite] (o : V)
    (hG : G.Connected) {S : Set G.edgeSet}
    (h : AGPositiveProbabilityStrictShift
      (FK.EssentialWindow.Percolating G) (criticalProb G o) S) :
    AGStrictActivationShift (FK.EssentialWindow.Percolating G) (criticalProb G o) S := by
  exact AGStrictActivationShift.of_positiveProbability_of_zeroOne
    (FK.EssentialWindow.Percolating G) (criticalProb G o) S
    (fun r => percolating_zero_or_one G hG r) h

/-- The complementary weak AG input gives the thinning shift on the actual
percolation event.  This is a statement about an explicitly complemented
closed-edge law, not an unproved planar-duality assertion. -/
theorem percolating_deactivationShift_of_positiveProbability_complement
    {V : Type v} [Countable V] (G : SimpleGraph V) [G.LocallyFinite] (o : V)
    (hG : G.Connected) {S : Set G.edgeSet}
    (h : AGPositiveProbabilityStrictShift
      (complementedFailure (FK.EssentialWindow.Percolating G))
        (1 - criticalProb G o) S) :
    AGStrictShift (FK.EssentialWindow.Percolating G) (criticalProb G o) S := by
  exact AGStrictShift.of_positiveProbability_complement_of_zeroOne
    (FK.EssentialWindow.measurableSet_percolating G hG) (criticalProb G o) S
    (fun r => percolating_zero_or_one G hG r) h

/-- The exact two-sided `PaperShiftInput` consumed by the source-scope Theorem
1.4, obtained from the two weak positive-probability AG statements. -/
theorem paperShiftInput_of_positiveProbability
    {V : Type v} [Countable V] (G : SimpleGraph V) [G.LocallyFinite] (o : V)
    (hG : G.Connected) {Eb Ee : Set G.edgeSet}
    (hact : AGPositiveProbabilityStrictShift
      (FK.EssentialWindow.Percolating G) (criticalProb G o) Eb)
    (hdeact : AGPositiveProbabilityStrictShift
      (complementedFailure (FK.EssentialWindow.Percolating G))
        (1 - criticalProb G o) Ee) :
    FK.AGShift.PaperShiftInput G o Eb Ee := by
  exact ⟨percolating_activationShift_of_positiveProbability G o hG hact,
    percolating_deactivationShift_of_positiveProbability_complement G o hG hdeact⟩

/-- BBR's fixed-root positive-probability statement is definitionally the
existing `RootShift` interface. -/
theorem rootShift_of_positiveProbability
    {V : Type v} [Countable V] (G : SimpleGraph V) [G.LocallyFinite] (o : V)
    {pc : ℝ} {S : Set G.edgeSet}
    (h : AGPositiveProbabilityStrictShift (RootPercolating G o) pc S) :
    RootShift G o pc S := h

/-- The fixed-root BBR statement also gives full-mass existence percolation. -/
theorem percolating_activationShift_of_rootPositiveProbability
    {V : Type v} [Countable V] (G : SimpleGraph V) [G.LocallyFinite] (o : V)
    (hG : G.Connected) {pc : ℝ} {S : Set G.edgeSet}
    (h : AGPositiveProbabilityStrictShift (RootPercolating G o) pc S) :
    AGStrictActivationShift (FK.EssentialWindow.Percolating G) pc S := by
  exact activationShift_of_rootShift G o hG (rootShift_of_positiveProbability G o h)

end FK.Literature

#print axioms FK.AGShift.map_complement_deactProfile
#print axioms FK.AGShift.map_complement_actProfile
#print axioms FK.AGShift.deactivationShift_of_activationShift_complement
#print axioms FK.AGShift.activationShift_of_deactivationShift_complement
#print axioms FK.AGShift.activationShift_complement_iff_deactivationShift
#print axioms FK.Literature.AGStrictActivationShift.of_positiveProbability_of_zeroOne
#print axioms FK.Literature.AGStrictShift.of_positiveProbability_complement_of_zeroOne
#print axioms FK.Literature.percolating_activationShift_of_positiveProbability
#print axioms FK.Literature.percolating_deactivationShift_of_positiveProbability_complement
#print axioms FK.Literature.paperShiftInput_of_positiveProbability
#print axioms FK.Literature.percolating_activationShift_of_rootPositiveProbability

namespace FK.Literature

open FK.AGShift
open CurvatureVariance.Infra.Percolation

/-- Integration form with BBR's literal fixed-root activation input and the
named strict thinning input.  No extra geometric or comparison hypothesis is
introduced. -/
theorem paperShiftInput_of_rootPositiveProbability_of_AGStrictShift
    {V : Type v} [Countable V] (G : SimpleGraph V) [G.LocallyFinite] (o : V)
    (hG : G.Connected) {Eb Ee : Set G.edgeSet}
    (hact : AGPositiveProbabilityStrictShift
      (RootPercolating G o) (criticalProb G o) Eb)
    (hdeact : AGStrictShift
      (FK.EssentialWindow.Percolating G) (criticalProb G o) Ee) :
    FK.AGShift.PaperShiftInput G o Eb Ee := by
  exact ⟨percolating_activationShift_of_rootPositiveProbability G o hG hact, hdeact⟩

end FK.Literature

#print axioms FK.Literature.paperShiftInput_of_rootPositiveProbability_of_AGStrictShift

#print axioms FK.AGShift.measurableSet_complementedFailure
#print axioms FK.AGShift.complementedFailure_eq_preimage
#print axioms FK.AGShift.map_complement_complementedFailure
#print axioms FK.AGShift.map_complement_bernoulliProduct
#print axioms FK.AGShift.complementedFailure_zeroOrOne
#print axioms FK.Literature.rootShift_of_positiveProbability
