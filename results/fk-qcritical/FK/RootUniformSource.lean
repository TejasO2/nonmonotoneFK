import FK.ArmMassLimit
import FK.SourceAutomorphismInvariance
import FK.AGSourceHypotheses

/-!
# Finite-orbit source nonpercolation from fixed-root deactivation

The fixed-root upper window is transported together with its separated device
family. This is necessary: the packed enhancement sets need not be invariant
under graph automorphisms. A finite minimum over vertex-orbit representatives
then gives one radius for all roots and for the global percolation event.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Topology SimpleGraph Sym2 BigOperators
open CurvatureVariance.Infra.Percolation

namespace FK.RootUniformSource

open FK.QuasiTransitive FK.SourceWindow FK.AGShift
open FK.BurtonKeane.Automorphism

universe u

noncomputable section

variable {V : Type u} {G : SimpleGraph V}

/-- The image of a finite device support under a graph automorphism. -/
noncomputable def translateDeviceSet (φ : G ≃g G) (S : Set G.edgeSet) : Set G.edgeSet :=
  φ.mapEdgeSet '' S

@[simp] lemma mem_translateDeviceSet_iff {φ : G ≃g G} {S : Set G.edgeSet}
    {e : G.edgeSet} :
    φ.symm.mapEdgeSet e ∈ S ↔ e ∈ translateDeviceSet φ S := by
  constructor
  · intro he
    exact ⟨φ.symm.mapEdgeSet e, he, FK.QuasiTransitive.iso_mapEdgeSet_symm_map φ e⟩
  · rintro ⟨f, hf, rfl⟩
    simp only [FK.QuasiTransitive.iso_symm_mapEdgeSet_map]
    exact hf

/-- Transport the complete separated star/cycle device package, not merely its
two Bernoulli profiles. -/
noncomputable def translateSourceDevices (φ : G ≃g G)
    [G.LocallyFinite] (D : SourceEnhancementDevices G) : SourceEnhancementDevices G where
  Delta := D.Delta
  L := D.L
  Sstar := translateDeviceSet φ D.Sstar
  Scycle := translateDeviceSet φ D.Scycle
  Dstar := fun e => translateSupport φ (D.Dstar (φ.symm.mapEdgeSet e))
  Dcycle := fun e => translateSupport φ (D.Dcycle (φ.symm.mapEdgeSet e))
  separatedStar := by
    intro e he
    have heS : φ.symm.mapEdgeSet e ∈ D.Sstar := mem_translateDeviceSet_iff.mpr he
    have hsep := D.separatedStar (φ.symm.mapEdgeSet e) heS
    constructor
    · exact (mem_translateSupport_preimage_iff).mp hsep.1
    · intro f hf hfe hfS
      have hforig : φ.symm.mapEdgeSet f ∈ D.Dstar (φ.symm.mapEdgeSet e) :=
        (mem_translateSupport_preimage_iff).mpr hf
      have hfne : φ.symm.mapEdgeSet f ≠ φ.symm.mapEdgeSet e := by
        intro heq
        apply hfe
        rw [← FK.QuasiTransitive.iso_mapEdgeSet_symm_map φ f,
          ← FK.QuasiTransitive.iso_mapEdgeSet_symm_map φ e, heq]
      exact (hsep.2 _ hforig hfne) (mem_translateDeviceSet_iff.mpr hfS)
  separatedCycle := by
    intro e he
    have heS : φ.symm.mapEdgeSet e ∈ D.Scycle := mem_translateDeviceSet_iff.mpr he
    have hsep := D.separatedCycle (φ.symm.mapEdgeSet e) heS
    constructor
    · exact (mem_translateSupport_preimage_iff).mp hsep.1
    · intro f hf hfe hfS
      have hforig : φ.symm.mapEdgeSet f ∈ D.Dcycle (φ.symm.mapEdgeSet e) :=
        (mem_translateSupport_preimage_iff).mpr hf
      have hfne : φ.symm.mapEdgeSet f ≠ φ.symm.mapEdgeSet e := by
        intro heq
        apply hfe
        rw [← FK.QuasiTransitive.iso_mapEdgeSet_symm_map φ f,
          ← FK.QuasiTransitive.iso_mapEdgeSet_symm_map φ e, heq]
      exact (hsep.2 _ hforig hfne) (mem_translateDeviceSet_iff.mpr hfS)
  boundedStar := by
    obtain ⟨R, hR⟩ := D.boundedStar
    refine ⟨R, fun e => ?_⟩
    obtain ⟨f, hf, hdist⟩ := hR (φ.symm.mapEdgeSet e)
    refine ⟨φ.mapEdgeSet f, ⟨f, hf, rfl⟩, ?_⟩
    have hfe : φ.lineGraph f = φ.mapEdgeSet f := by apply Subtype.ext; rfl
    have hee : φ.lineGraph (φ.symm.mapEdgeSet e) = e := by
      apply Subtype.ext
      exact congrArg Subtype.val (FK.QuasiTransitive.iso_mapEdgeSet_symm_map φ e)
    rw [← hfe, ← hee, FK.QuasiTransitive.iso_dist_eq]
    exact hdist
  boundedCycle := by
    obtain ⟨R, hR⟩ := D.boundedCycle
    refine ⟨R, fun e => ?_⟩
    obtain ⟨f, hf, hdist⟩ := hR (φ.symm.mapEdgeSet e)
    refine ⟨φ.mapEdgeSet f, ⟨f, hf, rfl⟩, ?_⟩
    have hfe : φ.lineGraph f = φ.mapEdgeSet f := by apply Subtype.ext; rfl
    have hee : φ.lineGraph (φ.symm.mapEdgeSet e) = e := by
      apply Subtype.ext
      exact congrArg Subtype.val (FK.QuasiTransitive.iso_mapEdgeSet_symm_map φ e)
    rw [← hfe, ← hee, FK.QuasiTransitive.iso_dist_eq]
    exact hdist
  rayStar := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := he
    exact FK.QuasiTransitive.onDoubleRay_mapEdgeSet (D.rayStar f hf) φ
  rayCycle := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := he
    exact FK.QuasiTransitive.onDoubleRay_mapEdgeSet (D.rayCycle f hf) φ
  cardStar := by
    intro e he
    have heS : φ.symm.mapEdgeSet e ∈ D.Sstar := mem_translateDeviceSet_iff.mpr he
    rw [card_translateSupport]
    exact D.cardStar _ heS
  cardCycle := by
    intro e he
    have heS : φ.symm.mapEdgeSet e ∈ D.Scycle := mem_translateDeviceSet_iff.mpr he
    rw [card_translateSupport]
    exact D.cardCycle _ heS
  starDevice := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := he
    obtain ⟨v, hv, hvf⟩ := D.starDevice f hf
    refine ⟨φ v, ?_, FK.QuasiTransitive.iso_mem_mapEdgeSet φ hvf⟩
    simp only [FK.QuasiTransitive.iso_symm_mapEdgeSet_map]
    rw [hv, translateSupport_starDevice]
  cycleDevice := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := he
    obtain ⟨v, c, hc, hlen, hdev, hfc⟩ := D.cycleDevice f hf
    refine ⟨φ v, c.map φ.toHom, hc.map φ.injective, ?_, ?_, ?_⟩
    · exact (SimpleGraph.Walk.length_map φ.toHom c).trans hlen
    · simp only [FK.QuasiTransitive.iso_symm_mapEdgeSet_map]
      rw [hdev, translateSupport_walkDevice]
    · rw [FK.QuasiTransitive.iso_coe_mapEdgeSet, SimpleGraph.Walk.edges_map]
      exact List.mem_map.mpr ⟨(f : Sym2 V), hfc, rfl⟩

@[simp] lemma translateSourceDevices_Sstar [G.LocallyFinite] (φ : G ≃g G)
    (D : SourceEnhancementDevices G) :
    (translateSourceDevices φ D).Sstar = φ.mapEdgeSet '' D.Sstar := rfl

@[simp] lemma translateSourceDevices_Scycle [G.LocallyFinite] (φ : G ≃g G)
    (D : SourceEnhancementDevices G) :
    (translateSourceDevices φ D).Scycle = φ.mapEdgeSet '' D.Scycle := rfl

@[simp] lemma translateSourceDevices_Delta [G.LocallyFinite] (φ : G ≃g G)
    (D : SourceEnhancementDevices G) :
    (translateSourceDevices φ D).Delta = D.Delta := rfl

@[simp] lemma translateSourceDevices_L [G.LocallyFinite] (φ : G ≃g G)
    (D : SourceEnhancementDevices G) :
    (translateSourceDevices φ D).L = D.L := rfl

/-- `upperWeights` is covariant under an edge equivalence. -/
lemma upperWeights_apply_equiv {E F : Type*} (T : E ≃ F) (Eb Ee : Set E)
    (n m : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q) (f : F) :
    FK.Phases.upperWeights Eb Ee n m hp0 hp1 hq (T.symm f) =
      FK.Phases.upperWeights (T '' Eb) (T '' Ee) n m hp0 hp1 hq f := by
  apply Subtype.ext
  change FK.Phases.upperWeightsReal Eb Ee n m p q (T.symm f) =
    FK.Phases.upperWeightsReal (T '' Eb) (T '' Ee) n m p q f
  have hb : T.symm f ∈ Eb ↔ f ∈ T '' Eb := by
    constructor
    · intro h
      exact ⟨T.symm f, h, T.apply_symm_apply f⟩
    · rintro ⟨e, he, rfl⟩
      simpa
  have he : T.symm f ∈ Ee ↔ f ∈ T '' Ee := by
    constructor
    · intro h
      exact ⟨T.symm f, h, T.apply_symm_apply f⟩
    · rintro ⟨e, he, rfl⟩
      simpa
  simp only [FK.Phases.upperWeightsReal, hb, he]

/-- General inhomogeneous product covariance under a graph automorphism. -/
lemma map_permConfig_bernoulliProduct [Countable V] (φ : G ≃g G)
    (r : G.edgeSet → unitInterval) :
    Measure.map (permConfig φ)
      (FKLimit.bernoulliProduct r : Measure (G.edgeSet → Bool)) =
      FKLimit.bernoulliProduct (fun e => r (φ.symm.mapEdgeSet e)) := by
  have h := Measure.infinitePi_map_piCongrLeft
    (fun e => bernoulliMeasure true false (r (φ.symm.mapEdgeSet e))) φ.mapEdgeSet
  have heq : permConfig φ =
      MeasurableEquiv.piCongrLeft (fun _ : G.edgeSet => Bool) φ.mapEdgeSet := by
    funext ω
    exact (piCongrLeft_eq_permConfig φ ω).symm
  rw [heq]
  change Measure.map (MeasurableEquiv.piCongrLeft (fun _ : G.edgeSet => Bool) φ.mapEdgeSet)
    (Measure.infinitePi (fun e => bernoulliMeasure true false (r e))) =
      Measure.infinitePi (fun e => bernoulliMeasure true false (r (φ.symm.mapEdgeSet e)))
  simpa only [FK.QuasiTransitive.iso_symm_mapEdgeSet_map] using h

/-- Exact covariance of the actual Proposition 4.2 upper law and its complete
translated device package. -/
lemma map_permConfig_upperLaw [Countable V] [G.LocallyFinite] (φ : G ≃g G)
    (D : SourceEnhancementDevices G) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) :
    Measure.map (permConfig φ)
      (upperLaw D.Sstar D.Scycle D.Delta D.L hq hp : Measure (G.edgeSet → Bool)) =
      (upperLaw (translateSourceDevices φ D).Sstar (translateSourceDevices φ D).Scycle
        (translateSourceDevices φ D).Delta (translateSourceDevices φ D).L hq hp :
          Measure (G.edgeSet → Bool)) := by
  unfold upperLaw
  rw [map_permConfig_bernoulliProduct]
  apply congrArg (fun r : G.edgeSet → unitInterval =>
    (FKLimit.bernoulliProduct r : Measure (G.edgeSet → Bool)))
  funext e
  exact upperWeights_apply_equiv φ.mapEdgeSet D.Sstar D.Scycle
    (D.Delta - 1) (D.L - 1) (by positivity) (by exact_mod_cast hp)
    (by exact_mod_cast hq) e

/-- Rooted percolation is exactly equivariant under automorphism transport. -/
lemma preimage_rootPercolating_permConfig (φ : G ≃g G) (o : V) :
    permConfig φ ⁻¹' RootPercolating G (φ o) = RootPercolating G o := by
  ext ω
  exact infiniteClusterAt_permConfig_iff φ ω o

lemma measurable_permConfig (φ : G ≃g G) : Measurable (permConfig (G := G) φ) := by
  unfold permConfig
  fun_prop

/-- Measure transport formula for a root event. -/
lemma map_measure_rootPercolating [Countable V] [G.LocallyFinite]
    (hG : G.Connected) (φ : G ≃g G) (o : V) (μ : Measure (G.edgeSet → Bool)) :
    (Measure.map (permConfig φ) μ) (RootPercolating G (φ o)) =
      μ (RootPercolating G o) := by
  rw [Measure.map_apply (measurable_permConfig φ) (measurableSet_rootPercolating G (φ o) hG),
    preimage_rootPercolating_permConfig]

/-- **Root-uniform source upper window from representative-indexed genuine
fixed-root deactivation shifts.**

For each vertex orbit `q`, `D₀ q` is the device package at its representative
`q.out`. At another root `o`, we use the automorphic translate of `D₀ q` taking
`q.out` to `o`; we do not assume that the original packed enhancement sets are
invariant. The single fixed edge `e₀` is used only to make box tails nonempty
in Proposition 4.2 and hence needs no root transport.

The parameters `p,q` are shared literally in every window and every source
weak-limit comparison. The conclusion is conditional on the displayed genuine
representative shifts, not an unconditional critical-phase theorem. -/
theorem sourceWeakLimits_root_uniform_eq_zero_of_orbit_deactivationShift
    [Countable V] [G.LocallyFinite] (hG : G.Connected)
    (hqt : FK.QuasiTransitive.IsQuasiTransitive G) (o₀ : V)
    (hpc1 : criticalProb G o₀ < 1)
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1)
    (D₀ : MulAction.orbitRel.Quotient (G ≃g G) V → SourceEnhancementDevices G)
    (e₀ : G.edgeSet)
    (hdeact : ∀ r : MulAction.orbitRel.Quotient (G ≃g G) V,
      DeactivationShift (RootPercolating G r.out) (criticalProb G r.out)
        (D₀ r).Scycle) :
    ∃ δ' : ℝ, 0 < δ' ∧
      ∀ {μ : ProbabilityMeasure (FK.InfiniteVolume.Configuration G.edgeSet)},
        μ ∈ FK.SourceUniqueness.SourceWeakLimits (G := G) hq hp1.le →
          (max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) <
              criticalProb G o₀ + δ') →
            ∀ o : V,
              (μ : Measure (G.edgeSet → Bool)) (RootPercolating G o) = 0 := by
  have hpc0 : 0 < criticalProb G o₀ :=
    FK.AGShift.criticalProb_pos_of_quasiTransitive G o₀ hG hqt
  letI : Nonempty V := hG.nonempty
  letI : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  letI : Nonempty (MulAction.orbitRel.Quotient (G ≃g G) V) :=
    ⟨Quotient.mk'' (Classical.choice (inferInstance : Nonempty V))⟩
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1R : (q : ℝ) < 1 := by exact_mod_cast hq1
  have hpIcc : (p : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by exact_mod_cast hp1.le⟩
  have hwidth : ∀ r : MulAction.orbitRel.Quotient (G ≃g G) V,
      ∃ δ' : ℝ, 0 < δ' ∧
        (max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) <
            criticalProb G r.out + δ' →
          (upperLaw (D₀ r).Sstar (D₀ r).Scycle (D₀ r).Delta (D₀ r).L hq hp1.le :
            Measure (G.edgeSet → Bool)) (RootPercolating G r.out) = 0) := by
    intro r
    have hpcr : criticalProb G r.out = criticalProb G o₀ :=
      FK.PercolationRoot.criticalProb_eq_of_connected (o := r.out) (x := o₀) hG
    have hpc0r : 0 < criticalProb G r.out := hpcr.trans_gt hpc0
    have hpc1r : criticalProb G r.out < 1 := hpcr.trans_lt hpc1
    obtain ⟨δ', hδ', hwin⟩ :=
      FK.AGShift.upperWindow_of_deactivationShift_q_lt_one
        (D₀ r).Sstar (D₀ r).Scycle ((D₀ r).Delta - 1) ((D₀ r).L - 1)
        (q : ℝ) hqR hq1R
        (FK.ArmMassLimit.isUpperSet_rootPercolating G r.out)
        (FK.AGShift.measurableSet_rootPercolating G r.out hG)
        (hdeact r) hpc0r hpc1r
    refine ⟨δ', hδ', fun hpwindow => ?_⟩
    exact hwin (p : ℝ) hpIcc hpwindow
  choose δ hδpos hδzero using hwidth
  obtain ⟨rmin, hrmin⟩ := Finite.exists_min δ
  refine ⟨δ rmin, hδpos rmin, fun {μ} hμ hpwindow o => ?_⟩
  let r : MulAction.orbitRel.Quotient (G ≃g G) V := Quotient.mk'' o
  obtain ⟨φ, hφ⟩ := FK.QuasiTransitive.exists_iso_out_apply (G := G) o
  change φ r.out = o at hφ
  let Do := translateSourceDevices φ (D₀ r)
  let ρr := upperLaw (D₀ r).Sstar (D₀ r).Scycle (D₀ r).Delta (D₀ r).L hq hp1.le
  let ρo := upperLaw Do.Sstar Do.Scycle Do.Delta Do.L hq hp1.le
  have hpwindowr : max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) <
      criticalProb G r.out + δ r := by
    calc
      max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) <
          criticalProb G o₀ + δ rmin := hpwindow
      _ = criticalProb G r.out + δ rmin := by
        rw [FK.PercolationRoot.criticalProb_eq_of_connected (o := o₀) (x := r.out) hG]
      _ ≤ criticalProb G r.out + δ r := add_le_add (le_refl _) (hrmin r)
  have hzr : (ρr : Measure (G.edgeSet → Bool)) (RootPercolating G r.out) = 0 :=
    hδzero r hpwindowr
  have hmap : Measure.map (permConfig φ) (ρr : Measure (G.edgeSet → Bool)) =
      (ρo : Measure (G.edgeSet → Bool)) := by
    exact map_permConfig_upperLaw φ (D₀ r) hq hp1.le
  have hzo : (ρo : Measure (G.edgeSet → Bool)) (RootPercolating G o) = 0 := by
    calc
      (ρo : Measure (G.edgeSet → Bool)) (RootPercolating G o) =
          (Measure.map (permConfig φ) (ρr : Measure (G.edgeSet → Bool)))
            (RootPercolating G o) := by rw [hmap]
      _ = (Measure.map (permConfig φ) (ρr : Measure (G.edgeSet → Bool)))
            (RootPercolating G (φ r.out)) := by rw [hφ]
      _ = (ρr : Measure (G.edgeSet → Bool)) (RootPercolating G r.out) :=
        map_measure_rootPercolating hG φ r.out (ρr : Measure (G.edgeSet → Bool))
      _ = 0 := hzr
  have hdom : FKLimit.StochasticallyDominates ρo μ := by
    exact FK.SourceWindow.upperLaw_dominates_q_lt_one hq hp0 hp1 hq1 Do e₀ hμ
  exact FK.EssentialWindow.measure_eq_zero_of_stochasticallyDominates hdom
    (FK.AGShift.measurableSet_rootPercolating G o hG)
    (FK.ArmMassLimit.isUpperSet_rootPercolating G o) hzo

/-- The global existence event is precisely the union of all root events. -/
lemma percolating_eq_iUnion_rootPercolating (G : SimpleGraph V) :
    FK.EssentialWindow.Percolating G = ⋃ o : V, RootPercolating G o := by
  ext ω
  simp only [FK.EssentialWindow.Percolating, RootPercolating, Set.mem_ofPred_eq,
    Set.mem_iUnion]

/-- **Global nonpercolation of every source weak limit at the exact shared
parameters**, under the same representative-indexed deactivation hypotheses. -/
theorem sourceWeakLimits_global_eq_zero_of_orbit_deactivationShift
    [Countable V] [G.LocallyFinite] (hG : G.Connected)
    (hqt : FK.QuasiTransitive.IsQuasiTransitive G) (o₀ : V)
    (hpc1 : criticalProb G o₀ < 1)
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1)
    (D₀ : MulAction.orbitRel.Quotient (G ≃g G) V → SourceEnhancementDevices G)
    (e₀ : G.edgeSet)
    (hdeact : ∀ r : MulAction.orbitRel.Quotient (G ≃g G) V,
      DeactivationShift (RootPercolating G r.out) (criticalProb G r.out)
        (D₀ r).Scycle) :
    ∃ δ' : ℝ, 0 < δ' ∧
      ∀ {μ : ProbabilityMeasure (FK.InfiniteVolume.Configuration G.edgeSet)},
        μ ∈ FK.SourceUniqueness.SourceWeakLimits (G := G) hq hp1.le →
          (max (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (q : ℝ)) <
              criticalProb G o₀ + δ') →
            (μ : Measure (G.edgeSet → Bool))
              (FK.EssentialWindow.Percolating G) = 0 := by
  obtain ⟨δ', hδ', hroots⟩ :=
    sourceWeakLimits_root_uniform_eq_zero_of_orbit_deactivationShift
      hG hqt o₀ hpc1 hq hp0 hp1 hq1 D₀ e₀ hdeact
  refine ⟨δ', hδ', fun {μ} hμ hpwindow => ?_⟩
  rw [percolating_eq_iUnion_rootPercolating]
  exact measure_iUnion_null (hroots hμ hpwindow)

end

end FK.RootUniformSource

-- Complete audit of every declaration introduced by this file.
#check @FK.RootUniformSource.translateDeviceSet
#print axioms FK.RootUniformSource.translateDeviceSet
#check @FK.RootUniformSource.mem_translateDeviceSet_iff
#print axioms FK.RootUniformSource.mem_translateDeviceSet_iff
#check @FK.RootUniformSource.translateSourceDevices
#print axioms FK.RootUniformSource.translateSourceDevices
#check @FK.RootUniformSource.translateSourceDevices_Sstar
#print axioms FK.RootUniformSource.translateSourceDevices_Sstar
#check @FK.RootUniformSource.translateSourceDevices_Scycle
#print axioms FK.RootUniformSource.translateSourceDevices_Scycle
#check @FK.RootUniformSource.translateSourceDevices_Delta
#print axioms FK.RootUniformSource.translateSourceDevices_Delta
#check @FK.RootUniformSource.translateSourceDevices_L
#print axioms FK.RootUniformSource.translateSourceDevices_L
#check @FK.RootUniformSource.upperWeights_apply_equiv
#print axioms FK.RootUniformSource.upperWeights_apply_equiv
#check @FK.RootUniformSource.map_permConfig_bernoulliProduct
#print axioms FK.RootUniformSource.map_permConfig_bernoulliProduct
#check @FK.RootUniformSource.map_permConfig_upperLaw
#print axioms FK.RootUniformSource.map_permConfig_upperLaw
#check @FK.RootUniformSource.preimage_rootPercolating_permConfig
#print axioms FK.RootUniformSource.preimage_rootPercolating_permConfig
#check @FK.RootUniformSource.measurable_permConfig
#print axioms FK.RootUniformSource.measurable_permConfig
#check @FK.RootUniformSource.map_measure_rootPercolating
#print axioms FK.RootUniformSource.map_measure_rootPercolating
#check @FK.RootUniformSource.sourceWeakLimits_root_uniform_eq_zero_of_orbit_deactivationShift
#print axioms FK.RootUniformSource.sourceWeakLimits_root_uniform_eq_zero_of_orbit_deactivationShift
#check @FK.RootUniformSource.percolating_eq_iUnion_rootPercolating
#print axioms FK.RootUniformSource.percolating_eq_iUnion_rootPercolating
#check @FK.RootUniformSource.sourceWeakLimits_global_eq_zero_of_orbit_deactivationShift
#print axioms FK.RootUniformSource.sourceWeakLimits_global_eq_zero_of_orbit_deactivationShift
