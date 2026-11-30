import FK.AGDeviceEssentiality

/-!
# Finite edge-orbit covers on quasi-transitive graphs

The separated packing in `FK.FKQuasiTransitiveDevices` gives a bounded-distance
supply of devices. Some local shared-support arguments instead need every
edge to belong to a translate of a fixed finite template. This file constructs
such a template from the finitely many vertex orbits. No lattice structure,
edge-transitivity, or separated-packing hypothesis is needed.

The cover is graph-theoretic only. It does not assert the general
Aizenman--Grimmett rerouting lemma or a critical-point shift.
-/

open Set
open scoped SimpleGraph Sym2 BigOperators

namespace FK.QuasiTransitive

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- The union of the incidence stars at one representative of each vertex
orbit. It is finite because the vertex-orbit quotient is finite and the graph
is locally finite. -/
noncomputable def vertexOrbitStarTemplate (G : SimpleGraph V) [G.LocallyFinite]
    (hqt : IsQuasiTransitive G) : Finset G.edgeSet := by
  classical
  letI : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  letI := Fintype.ofFinite (MulAction.orbitRel.Quotient (G ≃g G) V)
  exact Finset.univ.biUnion fun q : MulAction.orbitRel.Quotient (G ≃g G) V =>
    starDevice G q.out

@[simp] lemma mem_vertexOrbitStarTemplate_iff (G : SimpleGraph V) [G.LocallyFinite]
    (hqt : IsQuasiTransitive G) {e : G.edgeSet} :
    e ∈ vertexOrbitStarTemplate G hqt ↔
      ∃ q : MulAction.orbitRel.Quotient (G ≃g G) V, q.out ∈ (e : Sym2 V) := by
  classical
  letI : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  letI := Fintype.ofFinite (MulAction.orbitRel.Quotient (G ≃g G) V)
  simp [vertexOrbitStarTemplate]

/-- Every edge is in an automorphic translate of the finite union of
vertex-orbit-representative stars. The translate is explicit: it moves an
orbit representative to either endpoint of the edge. -/
theorem exists_mem_translateSupport_vertexOrbitStarTemplate
    (G : SimpleGraph V) [G.LocallyFinite]
    (hqt : IsQuasiTransitive G) (e : G.edgeSet) :
    ∃ φ : G ≃g G, e ∈ translateSupport φ (vertexOrbitStarTemplate G hqt) := by
  classical
  letI : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  let u : V := (e : Sym2 V).out.1
  have hu : u ∈ (e : Sym2 V) := Sym2.out_fst_mem _
  obtain ⟨φ, hφ⟩ := exists_iso_out_apply (G := G) u
  refine ⟨φ, ?_⟩
  rw [← mem_translateSupport_preimage_iff]
  apply (mem_vertexOrbitStarTemplate_iff G hqt).mpr
  let q : MulAction.orbitRel.Quotient (G ≃g G) V := Quotient.mk'' u
  have hφq : φ q.out = u := hφ
  refine ⟨q, ?_⟩
  have hmem := iso_mem_mapEdgeSet φ.symm hu
  have hq : φ.symm u = q.out := by
    rw [← hφq]
    exact φ.toEquiv.symm_apply_apply q.out
  rwa [hq] at hmem

/-- The sum of degrees at the chosen vertex-orbit representatives. -/
noncomputable def vertexOrbitDegreeSum (G : SimpleGraph V) [G.LocallyFinite]
    (hqt : IsQuasiTransitive G) : ℕ := by
  classical
  letI : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  letI := Fintype.ofFinite (MulAction.orbitRel.Quotient (G ≃g G) V)
  exact ∑ q : MulAction.orbitRel.Quotient (G ≃g G) V, G.degree q.out

/-- The covering template has the expected degree-sum cardinality bound. -/
theorem card_vertexOrbitStarTemplate_le (G : SimpleGraph V) [G.LocallyFinite]
    (hqt : IsQuasiTransitive G) :
    (vertexOrbitStarTemplate G hqt).card ≤ vertexOrbitDegreeSum G hqt := by
  classical
  letI : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  letI := Fintype.ofFinite (MulAction.orbitRel.Quotient (G ≃g G) V)
  unfold vertexOrbitStarTemplate vertexOrbitDegreeSum
  simpa [card_starDevice] using
    (Finset.card_biUnion_le (s := (Finset.univ :
      Finset (MulAction.orbitRel.Quotient (G ≃g G) V)))
      (t := fun q : MulAction.orbitRel.Quotient (G ≃g G) V => starDevice G q.out))

/-- A connected quasi-transitive graph has a uniform cardinality bound for
its covering template, namely the number of vertex orbits times any uniform
maximal-degree bound. -/
theorem card_vertexOrbitStarTemplate_le_mul (G : SimpleGraph V)
    (hconn : G.Connected) [G.LocallyFinite] (hqt : IsQuasiTransitive G) :
    ∃ Delta : ℕ, (∀ v, G.degree v ≤ Delta) ∧
      (vertexOrbitStarTemplate G hqt).card ≤
        Nat.card (MulAction.orbitRel.Quotient (G ≃g G) V) * Delta := by
  classical
  letI : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  letI := Fintype.ofFinite (MulAction.orbitRel.Quotient (G ≃g G) V)
  obtain ⟨Delta, hDelta⟩ := exists_degree_bound G hconn hqt
  refine ⟨Delta, hDelta, ?_⟩
  calc
    (vertexOrbitStarTemplate G hqt).card ≤
        ∑ q : MulAction.orbitRel.Quotient (G ≃g G) V, G.degree q.out := by
      unfold vertexOrbitStarTemplate
      simpa [card_starDevice] using
        (Finset.card_biUnion_le (s := (Finset.univ :
          Finset (MulAction.orbitRel.Quotient (G ≃g G) V)))
          (t := fun q : MulAction.orbitRel.Quotient (G ≃g G) V => starDevice G q.out))
    _ ≤ ∑ _q : MulAction.orbitRel.Quotient (G ≃g G) V, Delta :=
      Finset.sum_le_sum fun q _ => hDelta q.out
    _ = Nat.card (MulAction.orbitRel.Quotient (G ≃g G) V) * Delta := by
      simp [Nat.card_eq_fintype_card]

/-- A chosen automorphism putting an edge into the translated covering
template. -/
noncomputable def coveringAut (G : SimpleGraph V) [G.LocallyFinite]
    (hqt : IsQuasiTransitive G) (e : G.edgeSet) : G ≃g G :=
  Classical.choose (exists_mem_translateSupport_vertexOrbitStarTemplate G hqt e)

lemma coveringAut_spec (G : SimpleGraph V) [G.LocallyFinite]
    (hqt : IsQuasiTransitive G) (e : G.edgeSet) :
    e ∈ translateSupport (coveringAut G hqt e) (vertexOrbitStarTemplate G hqt) :=
  Classical.choose_spec (exists_mem_translateSupport_vertexOrbitStarTemplate G hqt e)

/-- A genuine matched shared-activation family. Activation `e` opens a
translate of the common finite template which contains `e` itself. These
supports need not be disjoint; no separated-packing claim is made. -/
noncomputable def coveringSupport (G : SimpleGraph V) [G.LocallyFinite]
    (hqt : IsQuasiTransitive G) (e : G.edgeSet) : Finset G.edgeSet :=
  translateSupport (coveringAut G hqt e) (vertexOrbitStarTemplate G hqt)

@[simp] lemma mem_coveringSupport (G : SimpleGraph V) [G.LocallyFinite]
    (hqt : IsQuasiTransitive G) (e : G.edgeSet) :
    e ∈ coveringSupport G hqt e :=
  coveringAut_spec G hqt e

@[simp] lemma card_coveringSupport (G : SimpleGraph V) [G.LocallyFinite]
    (hqt : IsQuasiTransitive G) (e : G.edgeSet) :
    (coveringSupport G hqt e).card = (vertexOrbitStarTemplate G hqt).card :=
  card_translateSupport _ _

/-- The matched covering support is genuinely essential for the actual
open-double-ray event whenever its distinguished edge lies on a double ray.
No double-ray hypothesis is imposed on the other edges. -/
theorem deviceEssential_coveringSupport (G : SimpleGraph V) [G.LocallyFinite]
    (hqt : IsQuasiTransitive G) {e : G.edgeSet}
    (he : EssentialEnhancement.OnDoubleRay e) :
    AGImplant.DeviceEssential G
      (fun z => (↑(coveringSupport G hqt z) : Set G.edgeSet)) e := by
  apply AGImplant.deviceEssential_of_onDoubleRay _ e _ he
  exact_mod_cast mem_coveringSupport G hqt e

end FK.QuasiTransitive

-- Audit report 1: `FK.QuasiTransitive.mem_vertexOrbitStarTemplate_iff`.
#check FK.QuasiTransitive.mem_vertexOrbitStarTemplate_iff
#print axioms FK.QuasiTransitive.mem_vertexOrbitStarTemplate_iff
-- Audit report 2: `FK.QuasiTransitive.exists_mem_translateSupport_vertexOrbitStarTemplate`.
#check FK.QuasiTransitive.exists_mem_translateSupport_vertexOrbitStarTemplate
#print axioms FK.QuasiTransitive.exists_mem_translateSupport_vertexOrbitStarTemplate
-- Audit report 3: `FK.QuasiTransitive.card_vertexOrbitStarTemplate_le`.
#check FK.QuasiTransitive.card_vertexOrbitStarTemplate_le
#print axioms FK.QuasiTransitive.card_vertexOrbitStarTemplate_le
-- Audit report 4: `FK.QuasiTransitive.card_vertexOrbitStarTemplate_le_mul`.
#check FK.QuasiTransitive.card_vertexOrbitStarTemplate_le_mul
#print axioms FK.QuasiTransitive.card_vertexOrbitStarTemplate_le_mul
-- Audit report 5: `FK.QuasiTransitive.coveringAut_spec`.
#check FK.QuasiTransitive.coveringAut_spec
#print axioms FK.QuasiTransitive.coveringAut_spec
-- Audit report 6: `FK.QuasiTransitive.mem_coveringSupport`.
#check FK.QuasiTransitive.mem_coveringSupport
#print axioms FK.QuasiTransitive.mem_coveringSupport
-- Audit report 7: `FK.QuasiTransitive.card_coveringSupport`.
#check FK.QuasiTransitive.card_coveringSupport
#print axioms FK.QuasiTransitive.card_coveringSupport
-- Audit report 8: `FK.QuasiTransitive.deviceEssential_coveringSupport`.
#check FK.QuasiTransitive.deviceEssential_coveringSupport
#print axioms FK.QuasiTransitive.deviceEssential_coveringSupport


namespace FK.AGImplant

open FK.EssentialEnhancement FK.AGPeeling

universe a b

/-- Activation after closing a self-covered bond dominates the original
configuration with that bond open. At the bond itself this uses membership in
the activated support; elsewhere it is ordinary coordinatewise monotonicity. -/
lemma deviceConfig_force_edge_true_le_implantClose_on_of_mem
    {E : Type a} {F : Type b} (support : F → Set E) (z : F) (e : E)
    (he : e ∈ support z) (χ : JointConfig E F) :
    deviceConfig support (forceEdge χ (Sum.inl e) true) ≤
      deviceConfig support
        (forceEdge (implantClose e χ) (Sum.inr z) true) := by
  intro f
  by_cases hf : f = e
  · subst f
    have hopen : deviceConfig support
        (forceEdge (implantClose e χ) (Sum.inr z) true) e = true :=
      deviceConfig_eq_true_of_mem support _ z e (forceEdge_same _ _ _) he
    rw [hopen]
    exact le_top
  · apply deviceConfig_mono_at
    · have hne : (Sum.inl f : E ⊕ F) ≠ Sum.inl e := by simpa using hf
      rw [forceEdge_of_ne χ hne true]
      rw [forceEdge_of_ne _ (by simp : (Sum.inl f : E ⊕ F) ≠ Sum.inr z) true]
      unfold implantClose
      rw [forceEdge_of_ne χ hne false]
    · intro y
      have hle := le_forceEdge_true (implantClose e χ) (Sum.inr z) (Sum.inr y)
      simpa only [forceEdge_of_ne _ (by simp : (Sum.inr y : E ⊕ F) ≠ Sum.inl e),
        implantClose, forceEdge_of_ne] using hle

/-- Activation-off after closing the bond is below the original
bond-closed enhanced configuration. -/
lemma deviceConfig_implantClose_off_le_general
    {E : Type a} {F : Type b} (support : F → Set E) (z : F) (e : E)
    (χ : JointConfig E F) :
    deviceConfig support (forceEdge (implantClose e χ) (Sum.inr z) false) ≤
      deviceConfig support (forceEdge χ (Sum.inl e) false) := by
  exact deviceConfig_mono support (forceEdge_false_le (implantClose e χ) (Sum.inr z))

/-- Direct pivot transport for an arbitrary increasing enhanced event. This is
specific to the shared-support model: activating `z` reopens the distinguished
bond because that bond belongs to `support z`. -/
theorem activationPivotal_implantClose_of_mem
    {E : Type a} {F : Type b} {B : Set (E → Bool)} (hB : IsUpperSet B)
    (support : F → Set E) (z : F) {e : E} (he : e ∈ support z)
    {χ : JointConfig E F} (hpiv : EdgePivotal (deviceEvent support B) e χ) :
    ActivationPivotal (deviceEvent support B) z (implantClose e χ) := by
  constructor
  · exact hB (deviceConfig_force_edge_true_le_implantClose_on_of_mem
      support z e he χ) hpiv.1
  · intro hmem
    apply hpiv.2
    exact hB (deviceConfig_implantClose_off_le_general support z e χ) hmem

/-- Exact one-coordinate likelihood/fibre comparison for every increasing
enhanced event when the activated support contains the bond pivot. -/
theorem joint_edgePivotal_event_mul_le_of_mem_support
    {E : Type a} {F : Type b} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F]
    (bond : E → OpenPath.FinProb Bool) (activation : F → OpenPath.FinProb Bool)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbond : ∀ e b, δ ≤ (bond e).mass b)
    (hactivation : ∀ z b, δ ≤ (activation z).mass b)
    {B : Set (E → Bool)} (hB : IsUpperSet B)
    (support : F → Set E) (z : F) {e : E} (he : e ∈ support z) :
    let μ := OpenPath.FinProb.pi (Sum.elim bond activation)
    δ * μ.event {χ | EdgePivotal (deviceEvent support B) e χ} ≤
      2 * μ.event {χ | ActivationPivotal (deviceEvent support B) z χ} := by
  classical
  dsimp only
  have h := local_joint_edgePivotal_event_mul_le bond activation
    {Sum.inl e} δ hδ hbond hactivation (implantClose e)
    (implantClose_isLocalModification e) (deviceEvent support B) e [z]
    (fun χ hpiv => ⟨z, by simp,
      activationPivotal_implantClose_of_mem hB support z he hpiv⟩)
  simpa using h

/-- Sum of the direct comparisons over all bond coordinates. Self-covering is
the exact geometric input; disjointness or separated devices are not used. -/
theorem sum_joint_edgePivotal_event_mul_le_of_self_cover
    {E : Type a} [Fintype E] [DecidableEq E]
    (bond : E → OpenPath.FinProb Bool)
    (activation : E → OpenPath.FinProb Bool)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbond : ∀ e b, δ ≤ (bond e).mass b)
    (hactivation : ∀ z b, δ ≤ (activation z).mass b)
    {B : Set (E → Bool)} (hB : IsUpperSet B)
    (support : E → Set E) (hsupport : ∀ e, e ∈ support e) :
    let μ := OpenPath.FinProb.pi (Sum.elim bond activation)
    δ * (∑ e, μ.event {χ | EdgePivotal (deviceEvent support B) e χ}) ≤
      2 * (∑ e, μ.event {χ | ActivationPivotal (deviceEvent support B) e χ}) := by
  classical
  dsimp only
  calc
    δ * (∑ e, (OpenPath.FinProb.pi (Sum.elim bond activation)).event
        {χ | EdgePivotal (deviceEvent support B) e χ}) =
        ∑ e, δ * (OpenPath.FinProb.pi (Sum.elim bond activation)).event
          {χ | EdgePivotal (deviceEvent support B) e χ} := by
            rw [Finset.mul_sum]
    _ ≤ ∑ e, 2 * (OpenPath.FinProb.pi (Sum.elim bond activation)).event
          {χ | ActivationPivotal (deviceEvent support B) e χ} := by
      apply Finset.sum_le_sum
      intro e _he
      exact joint_edgePivotal_event_mul_le_of_mem_support bond activation
        δ hδ hbond hactivation hB support e (hsupport e)
    _ = 2 * (∑ e, (OpenPath.FinProb.pi (Sum.elim bond activation)).event
          {χ | ActivationPivotal (deviceEvent support B) e χ}) := by
            rw [Finset.mul_sum]

end FK.AGImplant

namespace FK.QuasiTransitive

open FK.EssentialEnhancement FK.AGPeeling
open CurvatureVariance.Infra.Percolation

/-- A finite set of representatives for all automorphism edge orbits, with its
cardinality bounded by the sum of representative vertex degrees. Unlike a
bounded-distance supply, every edge is exactly one of these finitely many
orbits. -/
theorem exists_finite_edge_orbit_representatives
    (G : SimpleGraph V) [G.LocallyFinite] (hqt : IsQuasiTransitive G) :
    ∃ T : Finset G.edgeSet, T.card ≤ vertexOrbitDegreeSum G hqt ∧
      ∀ e : G.edgeSet, ∃ f ∈ T, ∃ φ : G ≃g G, φ.mapEdgeSet f = e := by
  refine ⟨vertexOrbitStarTemplate G hqt,
    card_vertexOrbitStarTemplate_le G hqt, fun e => ?_⟩
  obtain ⟨φ, he⟩ := exists_mem_translateSupport_vertexOrbitStarTemplate G hqt e
  obtain ⟨f, hf, hfe⟩ := mem_translateSupport_iff.mp he
  exact ⟨f, hf, φ, hfe⟩

/-- On a finite edge space, the quasi-transitive matched cover gives the full
summed bond-pivot/activation-pivot comparison for any increasing enhanced
event. This is a finite-product statement, not an infinite-volume phase shift. -/
theorem coveringSupport_sum_joint_edgePivotal_event_mul_le
    {V : Type u} {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [G.LocallyFinite] (hqt : IsQuasiTransitive G)
    (bond : G.edgeSet → OpenPath.FinProb Bool)
    (activation : G.edgeSet → OpenPath.FinProb Bool)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbond : ∀ e b, δ ≤ (bond e).mass b)
    (hactivation : ∀ z b, δ ≤ (activation z).mass b)
    {B : Set (G.edgeSet → Bool)} (hB : IsUpperSet B) :
    let support : G.edgeSet → Set G.edgeSet :=
      fun z => ↑(coveringSupport G hqt z)
    let μ := OpenPath.FinProb.pi (Sum.elim bond activation)
    δ * (∑ e, μ.event {χ | EdgePivotal (AGImplant.deviceEvent support B) e χ}) ≤
      2 * (∑ e, μ.event {χ |
        ActivationPivotal (AGImplant.deviceEvent support B) e χ}) := by
  classical
  dsimp only
  exact AGImplant.sum_joint_edgePivotal_event_mul_le_of_self_cover
    bond activation δ hδ hbond hactivation hB _
    (fun e => mem_coveringSupport G hqt e)

/-- The same comparison for the repository's actual finite-volume one-arm
event. No exchange of a derivative with a limit, infinite-volume reference
law, or critical-point conclusion is included. -/
theorem coveringSupport_sum_deviceArmEvent_edgePivotal_event_mul_le
    {V : Type u} {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [G.LocallyFinite] (hqt : IsQuasiTransitive G)
    (bond : G.edgeSet → OpenPath.FinProb Bool)
    (activation : G.edgeSet → OpenPath.FinProb Bool)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbond : ∀ e b, δ ≤ (bond e).mass b)
    (hactivation : ∀ z b, δ ≤ (activation z).mass b)
    (o : V) (n : ℕ) :
    let support : G.edgeSet → Set G.edgeSet :=
      fun z => ↑(coveringSupport G hqt z)
    let μ := OpenPath.FinProb.pi (Sum.elim bond activation)
    δ * (∑ e, μ.event {χ |
      EdgePivotal (AGImplant.deviceArmEvent G support o n) e χ}) ≤
      2 * (∑ e, μ.event {χ |
        ActivationPivotal (AGImplant.deviceArmEvent G support o n) e χ}) := by
  classical
  dsimp only
  simpa only [AGImplant.deviceArmEvent] using
    (coveringSupport_sum_joint_edgePivotal_event_mul_le hqt bond activation
      δ hδ hbond hactivation (B := armEvent G o n) (isUpperSet_armEvent o n))

/-- Every chosen support has uniformly bounded line-graph radius about its
distinguished edge. The finite maximum is taken over all possible template
preimages; connectedness is not needed for this formal distance statement. -/
theorem exists_coveringSupport_lineGraph_range
    (G : SimpleGraph V) [G.LocallyFinite] (hqt : IsQuasiTransitive G) :
    ∃ R : ℕ, ∀ (e f : G.edgeSet), f ∈ coveringSupport G hqt e →
      G.lineGraph.dist f e ≤ R := by
  classical
  let T := vertexOrbitStarTemplate G hqt
  let radius : {t // t ∈ T} → ℕ := fun t =>
    Classical.choose (exists_translateSupport_diam T t.property)
  refine ⟨Finset.univ.sup radius, fun e f hf => ?_⟩
  have he : e ∈ translateSupport (coveringAut G hqt e) T :=
    mem_coveringSupport G hqt e
  obtain ⟨t, ht, hte⟩ := mem_translateSupport_iff.mp he
  let t' : {t // t ∈ T} := ⟨t, ht⟩
  have hf' : f ∈ translateSupport (coveringAut G hqt e) T := hf
  have hbound := (Classical.choose_spec
    (exists_translateSupport_diam T ht)) (coveringAut G hqt e) f hf'
  have hle : G.lineGraph.dist f e ≤ radius t' := by
    rw [← hte]
    simpa only [radius, t'] using hbound
  exact hle.trans (Finset.le_sup (f := radius) (Finset.mem_univ t'))

end FK.QuasiTransitive

-- Audit report 9: `FK.AGImplant.deviceConfig_force_edge_true_le_implantClose_on_of_mem`.
#check FK.AGImplant.deviceConfig_force_edge_true_le_implantClose_on_of_mem
#print axioms FK.AGImplant.deviceConfig_force_edge_true_le_implantClose_on_of_mem
-- Audit report 10: `FK.AGImplant.deviceConfig_implantClose_off_le_general`.
#check FK.AGImplant.deviceConfig_implantClose_off_le_general
#print axioms FK.AGImplant.deviceConfig_implantClose_off_le_general
-- Audit report 11: `FK.AGImplant.activationPivotal_implantClose_of_mem`.
#check FK.AGImplant.activationPivotal_implantClose_of_mem
#print axioms FK.AGImplant.activationPivotal_implantClose_of_mem
-- Audit report 12: `FK.AGImplant.joint_edgePivotal_event_mul_le_of_mem_support`.
#check FK.AGImplant.joint_edgePivotal_event_mul_le_of_mem_support
#print axioms FK.AGImplant.joint_edgePivotal_event_mul_le_of_mem_support
-- Audit report 13: `FK.AGImplant.sum_joint_edgePivotal_event_mul_le_of_self_cover`.
#check FK.AGImplant.sum_joint_edgePivotal_event_mul_le_of_self_cover
#print axioms FK.AGImplant.sum_joint_edgePivotal_event_mul_le_of_self_cover
-- Audit report 14: `FK.QuasiTransitive.exists_finite_edge_orbit_representatives`.
#check FK.QuasiTransitive.exists_finite_edge_orbit_representatives
#print axioms FK.QuasiTransitive.exists_finite_edge_orbit_representatives
-- Audit report 15: `FK.QuasiTransitive.coveringSupport_sum_joint_edgePivotal_event_mul_le`.
#check FK.QuasiTransitive.coveringSupport_sum_joint_edgePivotal_event_mul_le
#print axioms FK.QuasiTransitive.coveringSupport_sum_joint_edgePivotal_event_mul_le
-- Audit report 16: `FK.QuasiTransitive.coveringSupport_sum_deviceArmEvent_edgePivotal_event_mul_le`.
#check FK.QuasiTransitive.coveringSupport_sum_deviceArmEvent_edgePivotal_event_mul_le
#print axioms FK.QuasiTransitive.coveringSupport_sum_deviceArmEvent_edgePivotal_event_mul_le

-- Audit report 17: `FK.QuasiTransitive.exists_coveringSupport_lineGraph_range`.
#check FK.QuasiTransitive.exists_coveringSupport_lineGraph_range
#print axioms FK.QuasiTransitive.exists_coveringSupport_lineGraph_range


namespace FK.AGImplant

/-- A finite fibre-counting estimate for sums of arbitrary nonnegative real
weights. The map `g` assigns each source coordinate to its target coordinate. -/
theorem sum_apply_comp_le_of_fiber_card_le
    {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (g : E → V) (A : V → ℝ) (Delta : ℕ) (hA : ∀ v, 0 ≤ A v)
    (hcard : ∀ v, (Finset.univ.filter fun e => g e = v).card ≤ Delta) :
    (∑ e, A (g e)) ≤ (Delta : ℝ) * ∑ v, A v := by
  classical
  calc
    (∑ e, A (g e)) = ∑ v, ∑ _e ∈ Finset.univ.filter (fun e => g e = v), A v := by
      have hmaps : ∀ e ∈ (Finset.univ : Finset E), g e ∈ (Finset.univ : Finset V) :=
        fun _ _ => Finset.mem_univ _
      simpa using (Finset.sum_fiberwise_of_maps_to' hmaps A).symm
    _ = ∑ v, ((Finset.univ.filter fun e => g e = v).card : ℝ) * A v := by
      apply Finset.sum_congr rfl
      intro v _hv
      simp [nsmul_eq_mul]
    _ ≤ ∑ v, (Delta : ℝ) * A v := by
      apply Finset.sum_le_sum
      intro v _hv
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard v)) (hA v)
    _ = (Delta : ℝ) * ∑ v, A v := by rw [Finset.mul_sum]

end FK.AGImplant

namespace FK.QuasiTransitive

open FK.EssentialEnhancement FK.AGPeeling
open CurvatureVariance.Infra.Percolation

/-- At most `degree v` edges have their `Sym2.out` first endpoint equal to
`v`. Injection is simply inclusion of each edge into the incidence finset. -/
theorem card_out_fst_fiber_le_degree
    {V : Type u} {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableEq V] [G.LocallyFinite] (v : V) :
    (Finset.univ.filter fun e : G.edgeSet => (e : Sym2 V).out.1 = v).card ≤
      G.degree v := by
  classical
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  apply Finset.card_le_card_of_injOn (fun e : G.edgeSet => (e : Sym2 V))
  · intro e he
    have heq : (e : Sym2 V).out.1 = v := (Finset.mem_filter.mp he).2
    apply SimpleGraph.mem_incidenceFinset.mpr
    apply G.edge_mem_incidenceSet_iff.mpr
    rw [← heq]
    exact Sym2.out_fst_mem _
  · intro a _ha b _hb hab
    exact Subtype.ext hab

/-- All edges in an incidence star are at line-graph distance at most one. -/
theorem lineGraph_dist_le_one_of_mem_starDevice
    {V : Type u} {G : SimpleGraph V} [G.LocallyFinite] {v : V} {e f : G.edgeSet}
    (he : e ∈ starDevice G v) (hf : f ∈ starDevice G v) :
    G.lineGraph.dist f e ≤ 1 := by
  obtain ⟨p, hp⟩ := SimpleGraph.lineGraph_walk_one
    ((mem_starDevice G).mp hf) ((mem_starDevice G).mp he)
  exact (G.lineGraph.dist_le p).trans hp

/-- The automorphism-covariant vertex-star profile gives a full finite-product
pivot comparison with vertex-indexed activations. The factor `Delta` counts
first-endpoint fibres; covariance itself is the existing exact identity
`translateSupport_starDevice`. -/
theorem starSupport_sum_joint_edgePivotal_event_mul_le
    {V : Type u} {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [Fintype V] [DecidableEq V] [G.LocallyFinite]
    (bond : G.edgeSet → OpenPath.FinProb Bool)
    (activation : V → OpenPath.FinProb Bool)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbond : ∀ e b, δ ≤ (bond e).mass b)
    (hactivation : ∀ z b, δ ≤ (activation z).mass b)
    {B : Set (G.edgeSet → Bool)} (hB : IsUpperSet B)
    (Delta : ℕ) (hdegree : ∀ v, G.degree v ≤ Delta) :
    let support : V → Set G.edgeSet := fun v => ↑(starDevice G v)
    let μ := OpenPath.FinProb.pi (Sum.elim bond activation)
    δ * (∑ e, μ.event {χ | EdgePivotal (AGImplant.deviceEvent support B) e χ}) ≤
      (2 * (Delta : ℝ)) * ∑ v, μ.event {χ |
        ActivationPivotal (AGImplant.deviceEvent support B) v χ} := by
  classical
  dsimp only
  let μ := OpenPath.FinProb.pi (Sum.elim bond activation)
  have hsum : δ * (∑ e : G.edgeSet, μ.event {χ | EdgePivotal
      (AGImplant.deviceEvent (fun v => (↑(starDevice G v) : Set G.edgeSet)) B) e χ}) ≤
      2 * (∑ e : G.edgeSet, μ.event {χ | ActivationPivotal
        (AGImplant.deviceEvent (fun v => (↑(starDevice G v) : Set G.edgeSet)) B)
        (e : Sym2 V).out.1 χ}) := by
    calc
      _ = ∑ e : G.edgeSet, δ * μ.event {χ | EdgePivotal
          (AGImplant.deviceEvent (fun v => (↑(starDevice G v) : Set G.edgeSet)) B) e χ} := by
            rw [Finset.mul_sum]
      _ ≤ ∑ e : G.edgeSet, 2 * μ.event {χ | ActivationPivotal
          (AGImplant.deviceEvent (fun v => (↑(starDevice G v) : Set G.edgeSet)) B)
          (e : Sym2 V).out.1 χ} := by
        apply Finset.sum_le_sum (s := (Finset.univ : Finset G.edgeSet))
        intro e _he
        apply AGImplant.joint_edgePivotal_event_mul_le_of_mem_support
          bond activation δ hδ hbond hactivation hB
        exact_mod_cast (mem_starDevice G).mpr (Sym2.out_fst_mem (e : Sym2 V))
      _ = _ := by rw [Finset.mul_sum]
  have hfiber : (∑ e : G.edgeSet, μ.event {χ | ActivationPivotal
      (AGImplant.deviceEvent (fun v => (↑(starDevice G v) : Set G.edgeSet)) B)
      (e : Sym2 V).out.1 χ}) ≤ (Delta : ℝ) * ∑ v, μ.event {χ |
        ActivationPivotal
          (AGImplant.deviceEvent (fun v => (↑(starDevice G v) : Set G.edgeSet)) B) v χ} := by
    exact AGImplant.sum_apply_comp_le_of_fiber_card_le
      (g := fun e : G.edgeSet => (e : Sym2 V).out.1)
      (A := fun v => μ.event {χ | ActivationPivotal
        (AGImplant.deviceEvent (fun v => (↑(starDevice G v) : Set G.edgeSet)) B) v χ})
      Delta (fun _ => μ.event_nonneg _)
      (fun v => (card_out_fst_fiber_le_degree v).trans (hdegree v))
  change δ * (∑ e : G.edgeSet, μ.event {χ | EdgePivotal
    (AGImplant.deviceEvent (fun v => (↑(starDevice G v) : Set G.edgeSet)) B) e χ}) ≤ _
  calc
    _ ≤ 2 * (∑ e : G.edgeSet, μ.event {χ | ActivationPivotal
        (AGImplant.deviceEvent (fun v => (↑(starDevice G v) : Set G.edgeSet)) B)
        (e : Sym2 V).out.1 χ}) := hsum
    _ ≤ 2 * ((Delta : ℝ) * ∑ v, μ.event {χ | ActivationPivotal
        (AGImplant.deviceEvent (fun v => (↑(starDevice G v) : Set G.edgeSet)) B) v χ}) :=
      mul_le_mul_of_nonneg_left hfiber (by norm_num)
    _ = (2 * (Delta : ℝ)) * ∑ v, μ.event {χ | ActivationPivotal
        (AGImplant.deviceEvent (fun v => (↑(starDevice G v) : Set G.edgeSet)) B) v χ} := by
      ring

/-- The covariant vertex-star comparison specialized to the actual finite
one-arm event. -/
theorem starSupport_sum_deviceArmEvent_edgePivotal_event_mul_le
    {V : Type u} {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [Fintype V] [DecidableEq V] [G.LocallyFinite]
    (bond : G.edgeSet → OpenPath.FinProb Bool)
    (activation : V → OpenPath.FinProb Bool)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbond : ∀ e b, δ ≤ (bond e).mass b)
    (hactivation : ∀ z b, δ ≤ (activation z).mass b)
    (Delta : ℕ) (hdegree : ∀ v, G.degree v ≤ Delta) (o : V) (n : ℕ) :
    let support : V → Set G.edgeSet := fun v => ↑(starDevice G v)
    let μ := OpenPath.FinProb.pi (Sum.elim bond activation)
    δ * (∑ e, μ.event {χ |
      EdgePivotal (AGImplant.deviceArmEvent G support o n) e χ}) ≤
      (2 * (Delta : ℝ)) * ∑ v, μ.event {χ |
        ActivationPivotal (AGImplant.deviceArmEvent G support o n) v χ} := by
  classical
  dsimp only
  simpa only [AGImplant.deviceArmEvent] using
    (starSupport_sum_joint_edgePivotal_event_mul_le bond activation δ hδ
      hbond hactivation (B := armEvent G o n) (isUpperSet_armEvent o n)
      Delta hdegree)

end FK.QuasiTransitive

-- Audit report 18: `FK.AGImplant.sum_apply_comp_le_of_fiber_card_le`.
#check FK.AGImplant.sum_apply_comp_le_of_fiber_card_le
#print axioms FK.AGImplant.sum_apply_comp_le_of_fiber_card_le
-- Audit report 19: `FK.QuasiTransitive.card_out_fst_fiber_le_degree`.
#check FK.QuasiTransitive.card_out_fst_fiber_le_degree
#print axioms FK.QuasiTransitive.card_out_fst_fiber_le_degree
-- Audit report 20: `FK.QuasiTransitive.lineGraph_dist_le_one_of_mem_starDevice`.
#check FK.QuasiTransitive.lineGraph_dist_le_one_of_mem_starDevice
#print axioms FK.QuasiTransitive.lineGraph_dist_le_one_of_mem_starDevice
-- Audit report 21: `FK.QuasiTransitive.starSupport_sum_joint_edgePivotal_event_mul_le`.
#check FK.QuasiTransitive.starSupport_sum_joint_edgePivotal_event_mul_le
#print axioms FK.QuasiTransitive.starSupport_sum_joint_edgePivotal_event_mul_le
-- Audit report 22: `FK.QuasiTransitive.starSupport_sum_deviceArmEvent_edgePivotal_event_mul_le`.
#check FK.QuasiTransitive.starSupport_sum_deviceArmEvent_edgePivotal_event_mul_le
#print axioms FK.QuasiTransitive.starSupport_sum_deviceArmEvent_edgePivotal_event_mul_le


namespace FK.QuasiTransitive

open FK.EssentialEnhancement FK.AGPeeling
open CurvatureVariance.Infra.Percolation

/-- In the covariant vertex-star model, an activation is essential whenever
its star contains the supplied double-ray edge. -/
theorem deviceEssential_starSupport
    {V : Type u} {G : SimpleGraph V} [G.LocallyFinite] (v : V) {e : G.edgeSet}
    (he : e ∈ starDevice G v) (hr : OnDoubleRay e) :
    AGImplant.DeviceEssential G (fun w => (↑(starDevice G w) : Set G.edgeSet)) v := by
  apply AGImplant.deviceEssential_of_onDoubleRay _ v _ hr
  exact_mod_cast he

/-- Quasi-transitivity supplies the uniform degree bound used by the covariant
star comparison; it is not left as an additional unproved hypothesis. -/
theorem quasiTransitive_starSupport_sum_deviceArmEvent_edgePivotal_event_mul_le
    {V : Type u} {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [Fintype V] [DecidableEq V] [G.LocallyFinite]
    (hconn : G.Connected) (hqt : IsQuasiTransitive G)
    (bond : G.edgeSet → OpenPath.FinProb Bool)
    (activation : V → OpenPath.FinProb Bool)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbond : ∀ e b, δ ≤ (bond e).mass b)
    (hactivation : ∀ z b, δ ≤ (activation z).mass b)
    (o : V) (n : ℕ) :
    ∃ Delta : ℕ, (∀ v, G.degree v ≤ Delta) ∧
      (let support : V → Set G.edgeSet := fun v => ↑(starDevice G v)
      let μ := OpenPath.FinProb.pi (Sum.elim bond activation)
      δ * (∑ e, μ.event {χ |
        EdgePivotal (AGImplant.deviceArmEvent G support o n) e χ}) ≤
        (2 * (Delta : ℝ)) * ∑ v, μ.event {χ |
          ActivationPivotal (AGImplant.deviceArmEvent G support o n) v χ}) := by
  obtain ⟨Delta, hDelta⟩ := exists_degree_bound G hconn hqt
  exact ⟨Delta, hDelta,
    starSupport_sum_deviceArmEvent_edgePivotal_event_mul_le bond activation
      δ hδ hbond hactivation Delta hDelta o n⟩

end FK.QuasiTransitive

-- Audit report 23: `FK.QuasiTransitive.deviceEssential_starSupport`.
#check FK.QuasiTransitive.deviceEssential_starSupport
#print axioms FK.QuasiTransitive.deviceEssential_starSupport
-- Audit report 24: `FK.QuasiTransitive.quasiTransitive_starSupport_sum_deviceArmEvent_edgePivotal_event_mul_le`.
#check FK.QuasiTransitive.quasiTransitive_starSupport_sum_deviceArmEvent_edgePivotal_event_mul_le
#print axioms FK.QuasiTransitive.quasiTransitive_starSupport_sum_deviceArmEvent_edgePivotal_event_mul_le
