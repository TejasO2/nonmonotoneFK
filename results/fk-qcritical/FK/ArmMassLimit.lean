import FK.AGCylinderLocalPivot
import FK.SubcriticalBaseline
import FK.AGShift
import FK.SourceWindow

/-!
# Decreasing arm limits for the actual inhomogeneous AG profiles

The shift theorem in `FK.AGCylinderLocalPivot` requires convergence of its
cylinder events.  The existing profile-mass convergence results treat
increasing unions, whereas a root's arm events are decreasing and their
intersection is the infinite root cluster.  This file proves the missing
continuity-from-above statement for every inhomogeneous Bernoulli product,
specializes it to the decrement and increment profiles, and supplies an
explicit finite support for `armEvent`.

It then discharges the convergence and subcritical-baseline inputs of the
existing cylinder local-modification theorem.  Only the actual local geometric
maps and their uniform support/multiplicity/likelihood bounds remain.  No
stationarity, root uniformity, essential-enhancement theorem, or source FK
conclusion is assumed here.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology unitInterval Classical

namespace FK.ArmMassLimit

open CurvatureVariance.Infra.Percolation
open FK.AGDifferentialShift FK.AGMassDerivative FK.MargulisRussoFinite

noncomputable section

/-- Continuity from above for arbitrary inhomogeneous product masses. -/
theorem bernoulliProduct_tendsto_toReal_of_iInter {E : Type*} [Countable E]
    (r : E → unitInterval) (A : Set (E → Bool)) (An : ℕ → Set (E → Bool))
    (hanti : Antitone An) (hInter : A = ⋂ n, An n)
    (hmeas : ∀ n, MeasurableSet (An n)) :
    Tendsto (fun n => (((FKLimit.bernoulliProduct r : Measure (E → Bool)) (An n)).toReal))
      atTop (𝓝 (((FKLimit.bernoulliProduct r : Measure (E → Bool)) A).toReal)) := by
  have htend : Tendsto (fun n => ((FKLimit.bernoulliProduct r : Measure (E → Bool)) (An n)))
      atTop (𝓝 (((FKLimit.bernoulliProduct r : Measure (E → Bool)) (⋂ n, An n)))) :=
    tendsto_measure_iInter_atTop (fun n => (hmeas n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  have hfin : (((FKLimit.bernoulliProduct r : Measure (E → Bool)) (⋂ n, An n))) ≠ ∞ :=
    measure_ne_top _ _
  have hcomp := (ENNReal.tendsto_toReal hfin).comp htend
  rw [hInter]
  simpa [Function.comp_def] using hcomp

/-- Decrement-profile masses converge along every decreasing measurable family. -/
theorem mass_tendsto_of_iInter {E : Type*} [Countable E] (A : Set (E → Bool))
    (An : ℕ → Set (E → Bool)) (S : Set E) (b ε : ℝ)
    (hanti : Antitone An) (hInter : A = ⋂ n, An n)
    (hmeas : ∀ n, MeasurableSet (An n)) :
    Tendsto (fun n => mass (An n) S b ε) atTop (𝓝 (mass A S b ε)) :=
  bernoulliProduct_tendsto_toReal_of_iInter (decrementWeight S b ε) A An
    hanti hInter hmeas

/-- Increment-profile masses converge along every decreasing measurable family. -/
theorem incMass_tendsto_of_iInter {E : Type*} [Countable E] (A : Set (E → Bool))
    (An : ℕ → Set (E → Bool)) (S : Set E) (a ε : ℝ)
    (hanti : Antitone An) (hInter : A = ⋂ n, An n)
    (hmeas : ∀ n, MeasurableSet (An n)) :
    Tendsto (fun n => incMass (An n) S a ε) atTop (𝓝 (incMass A S a ε)) :=
  bernoulliProduct_tendsto_toReal_of_iInter (incrementWeight S a ε) A An
    hanti hInter hmeas

/-- The finite edge support supplied by the graph metric for an arm event. -/
noncomputable def armSupport {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (o : V) (n : ℕ) : Finset G.edgeSet :=
  (finite_innerEdges hG o n).toFinset

lemma mem_armSupport {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (o : V) (n : ℕ) (e : G.edgeSet) :
    e ∈ armSupport hG o n ↔ e.1 ∈ innerEdges G o n := by
  exact (finite_innerEdges hG o n).mem_toFinset

/-- `armEvent` is a genuine cylinder on its metric edge support. -/
theorem armEvent_dependsOnCoordinates {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) (o : V) (n : ℕ) :
    FKLimit.DependsOnCoordinates (armEvent G o n) (armSupport hG o n) := by
  intro ω η hωη
  apply Iff.of_eq
  apply dependsOn_armEvent hG o n
  intro e he
  exact hωη e ((mem_armSupport hG o n e).2 he)

/-- Decrement masses of the nested arms converge to the infinite root cluster. -/
theorem tendsto_mass_armEvent_root {V : Type*} [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (hG : G.Connected) (o : V)
    (S : Set G.edgeSet) (b ε : ℝ) :
    Tendsto (fun n => mass (armEvent G o n) S b ε) atTop
      (𝓝 (mass (FK.AGShift.RootPercolating G o) S b ε)) := by
  exact mass_tendsto_of_iInter (FK.AGShift.RootPercolating G o) (armEvent G o) S b ε
    (armEvent_antitone o) (setOf_infinite_eq_iInter_armEvent hG o)
    (fun n => measurableSet_armEvent o n)

/-- Increment masses of the nested arms converge to the infinite root cluster. -/
theorem tendsto_incMass_armEvent_root {V : Type*} [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (hG : G.Connected) (o : V)
    (S : Set G.edgeSet) (a ε : ℝ) :
    Tendsto (fun n => incMass (armEvent G o n) S a ε) atTop
      (𝓝 (incMass (FK.AGShift.RootPercolating G o) S a ε)) := by
  exact incMass_tendsto_of_iInter (FK.AGShift.RootPercolating G o) (armEvent G o) S a ε
    (armEvent_antitone o) (setOf_infinite_eq_iInter_armEvent hG o)
    (fun n => measurableSet_armEvent o n)

/-- The zero-decrement baseline for the fixed root, below its ordinary
critical parameter. -/
theorem mass_rootPercolating_eq_zero {V : Type*} [Countable V]
    {G : SimpleGraph V} [G.LocallyFinite] {o : V}
    (hG : G.Connected) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : b < criticalProb G o) (S : Set G.edgeSet) :
    mass (FK.AGShift.RootPercolating G o) S b 0 = 0 := by
  have hb1 : b ≤ 1 := le_trans hb.le (criticalProb_mem_Icc G o).2
  let r : unitInterval := ⟨b, hb0, hb1⟩
  have hz : (percolation G r) (FK.AGShift.RootPercolating G o) = 0 := by
    change (percolation G r) {ω | {x | OpenConnected G ω Set.univ o x}.Infinite} = 0
    rw [← percolationProb_eq]
    exact percolationProb_eq_zero_of_lt_criticalProb hG hb
  rw [FK.PercolationRoot.mass_zero_eq_percolation G (FK.AGShift.RootPercolating G o) S hb0 hb1]
  change ((percolation G r) (FK.AGShift.RootPercolating G o)).toReal = 0
  rw [hz]
  rfl

/-- The fixed-root event is increasing. -/
theorem isUpperSet_rootPercolating {V : Type*} (G : SimpleGraph V) (o : V) :
    IsUpperSet (FK.AGShift.RootPercolating G o) := by
  intro ω η hωη hω
  exact hω.mono (fun _ hx => OpenConnected.mono_config hx hωη)

/-- **Fixed-root strict deactivation from actual arm-local pivot maps.**
The finite metric support, arm-mass convergence and ordinary subcritical
baseline are proved internally. The remaining hypotheses are exactly the
configurationwise local maps and their uniform bounds. -/
theorem root_deactivationShift_of_arm_local_modifications
    {V : Type*} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (o : V) (S : Set G.edgeSet)
    (hpc0 : 0 < criticalProb G o) (hpc1 : criticalProb G o < 1)
    (R : (p : FK.AGLocalPivot.DecrementPoint (criticalProb G o)) →
      armSupport hG o p.n → Finset (armSupport hG o p.n))
    (candidate : (p : FK.AGLocalPivot.DecrementPoint (criticalProb G o)) →
      armSupport hG o p.n → Finset (armSupport hG o p.n))
    (T : (p : FK.AGLocalPivot.DecrementPoint (criticalProb G o)) →
      armSupport hG o p.n → (armSupport hG o p.n → Bool) →
        (armSupport hG o p.n → Bool))
    (N K : ℕ) (hK : 0 < K) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδlaw : ∀ (p : FK.AGLocalPivot.DecrementPoint (criticalProb G o))
      (e : armSupport hG o p.n) b,
      δ ≤ coordinateWeight
        (FK.AGLocalPivot.Cylinder.decrementSupportRate S (armSupport hG o) p e) b)
    (hsupport : ∀ p e, (R p e).card ≤ N)
    (hlocal : ∀ p e, FK.AGPeeling.IsLocalModification (R p e) (T p e))
    (hcand : ∀ p e z, z ∈ candidate p e → (z : G.edgeSet) ∈ S)
    (hmap : ∀ p e ω, FK.AGPeeling.Pivotal
      ((armSupport hG o p.n).restrict '' armEvent G o p.n) e ω →
      ∃ z ∈ candidate p e, FK.AGPeeling.Pivotal
        ((armSupport hG o p.n).restrict '' armEvent G o p.n) z (T p e ω))
    (hmultiplicity : ∀ (p : FK.AGLocalPivot.DecrementPoint (criticalProb G o))
      (z : armSupport hG o p.n), Nat.card {e // z ∈ candidate p e} ≤ K) :
    FK.AGShift.DeactivationShift (FK.AGShift.RootPercolating G o)
      (criticalProb G o) S := by
  have hAG := FK.AGLocalPivot.Cylinder.decrement_AGInput_of_cylinder_local_modifications
    (A := FK.AGShift.RootPercolating G o) (An := armEvent G o) S (armSupport hG o)
    (fun n => armEvent_dependsOnCoordinates hG o n) (criticalProb G o) hpc0 hpc1
    R candidate T N K hK δ hδ0 hδ1 hδlaw hsupport hlocal hcand hmap hmultiplicity
    (fun n => isUpperSet_armEvent o n)
    (fun b ε => tendsto_mass_armEvent_root G hG o S b ε)
    (fun b hb0 hb => mass_rootPercolating_eq_zero hG hb0 hb S)
    (isUpperSet_rootPercolating G o)
    (FK.AGShift.measurableSet_rootPercolating G o hG)
  exact FK.AGShift.deactivationShift_of_hAGupper
    (isUpperSet_rootPercolating G o)
    (FK.AGShift.measurableSet_rootPercolating G o hG) hpc0 hAG

/-- **Source-FK fixed-root upper window.** Proposition 4.2's actual
`upperLaw` dominates the source weak limit; its zero root-percolation mass
therefore descends to every such limit. uniqueness and nested equation (9)
are not used. -/
theorem sourceWeakLimit_root_eq_zero_of_deactivationShift
    {V : Type*} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (o : V)
    (hpc0 : 0 < criticalProb G o) (hpc1 : criticalProb G o < 1)
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1)
    (D : FK.SourceWindow.SourceEnhancementDevices G) (e₀ : G.edgeSet)
    (hdeact : FK.AGShift.DeactivationShift (FK.AGShift.RootPercolating G o)
      (criticalProb G o) D.Scycle) :
    ∃ δ' : ℝ, 0 < δ' ∧
      ∀ {μ : ProbabilityMeasure (FK.InfiniteVolume.Configuration G.edgeSet)},
        μ ∈ FK.SourceUniqueness.SourceWeakLimits (G := G) hq hp1.le →
          (max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) <
              criticalProb G o + δ' →
            (μ : Measure (G.edgeSet → Bool)) (FK.AGShift.RootPercolating G o) = 0) := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1R : (q : ℝ) < 1 := by exact_mod_cast hq1
  obtain ⟨δ', hδ', hwin⟩ :=
    FK.AGShift.upperWindow_of_deactivationShift_q_lt_one
      D.Sstar D.Scycle (D.Delta - 1) (D.L - 1) (q : ℝ) hqR hq1R
      (isUpperSet_rootPercolating G o)
      (FK.AGShift.measurableSet_rootPercolating G o hG) hdeact hpc0 hpc1
  refine ⟨δ', hδ', fun {μ} hμ hpwindow => ?_⟩
  let ρ := FK.SourceWindow.upperLaw D.Sstar D.Scycle D.Delta D.L hq hp1.le
  have hpIcc : (p : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by exact_mod_cast hp1.le⟩
  have hzero : (ρ : Measure (G.edgeSet → Bool)) (FK.AGShift.RootPercolating G o) = 0 :=
    hwin (p : ℝ) hpIcc hpwindow
  have hdom : FKLimit.StochasticallyDominates ρ μ := by
    exact FK.SourceWindow.upperLaw_dominates_q_lt_one hq hp0 hp1 hq1 D e₀ hμ
  exact FK.EssentialWindow.measure_eq_zero_of_stochasticallyDominates hdom
    (FK.AGShift.measurableSet_rootPercolating G o hG) (isUpperSet_rootPercolating G o) hzero

end

end FK.ArmMassLimit

#check @FK.ArmMassLimit.armSupport
#check @FK.ArmMassLimit.mem_armSupport
#check @FK.ArmMassLimit.bernoulliProduct_tendsto_toReal_of_iInter
#check @FK.ArmMassLimit.mass_tendsto_of_iInter
#check @FK.ArmMassLimit.incMass_tendsto_of_iInter
#check @FK.ArmMassLimit.armEvent_dependsOnCoordinates
#check @FK.ArmMassLimit.tendsto_mass_armEvent_root
#check @FK.ArmMassLimit.tendsto_incMass_armEvent_root
#check @FK.ArmMassLimit.mass_rootPercolating_eq_zero
#print axioms FK.ArmMassLimit.armSupport
#print axioms FK.ArmMassLimit.mem_armSupport
#print axioms FK.ArmMassLimit.bernoulliProduct_tendsto_toReal_of_iInter
#print axioms FK.ArmMassLimit.mass_tendsto_of_iInter
#print axioms FK.ArmMassLimit.incMass_tendsto_of_iInter
#print axioms FK.ArmMassLimit.armEvent_dependsOnCoordinates
#print axioms FK.ArmMassLimit.tendsto_mass_armEvent_root
#print axioms FK.ArmMassLimit.tendsto_incMass_armEvent_root
#print axioms FK.ArmMassLimit.mass_rootPercolating_eq_zero
#check @FK.ArmMassLimit.isUpperSet_rootPercolating
#check @FK.ArmMassLimit.root_deactivationShift_of_arm_local_modifications
#print axioms FK.ArmMassLimit.isUpperSet_rootPercolating
#print axioms FK.ArmMassLimit.root_deactivationShift_of_arm_local_modifications
#check @FK.ArmMassLimit.sourceWeakLimit_root_eq_zero_of_deactivationShift
#print axioms FK.ArmMassLimit.sourceWeakLimit_root_eq_zero_of_deactivationShift
