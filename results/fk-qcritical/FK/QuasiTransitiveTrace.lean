import FK.QuasiTransitiveOrbitCover
import FK.AGSleeveInfinite
import FK.AGPackingDensity

/-!
# Pair-closed traces for self-covered shared activations

Finite-trace pivot transport and the two uniform coordinate derivatives for a
self-covered shared-activation model on an arbitrary coordinate type.  The
trace is explicitly enlarged to contain both coordinates in every matched
bond/activation pair.  No finiteness assumption is made on the ambient type.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical BigOperators SimpleGraph Sym2 Topology

namespace FK.QuasiTransitive.Trace

open FK.EssentialEnhancement FK.AGPeeling
open FK.Finite.Comparison FK.MargulisRussoFinite
open FK.AGImplant.Sleeve FK.AGImplant.Sleeve.Infinite

universe u

/-- Exchange a bond coordinate with its matched activation coordinate. -/
def jointSwap {E : Type u} : E ⊕ E → E ⊕ E
  | Sum.inl e => Sum.inr e
  | Sum.inr e => Sum.inl e

@[simp] lemma jointSwap_jointSwap {E : Type u} (x : E ⊕ E) :
    jointSwap (jointSwap x) = x := by cases x <;> rfl

/-- Close a finite joint-coordinate set under bond/activation pairing. -/
noncomputable def pairedCoordinates {E : Type u} (K : Finset (E ⊕ E)) :
    Finset (E ⊕ E) := by
  classical
  exact K ∪ K.image jointSwap

lemma subset_pairedCoordinates {E : Type u} (K : Finset (E ⊕ E)) :
    K ⊆ pairedCoordinates K := by
  classical
  exact Finset.subset_union_left

lemma jointSwap_mem_pairedCoordinates {E : Type u} {K : Finset (E ⊕ E)}
    {x : E ⊕ E} (hx : x ∈ pairedCoordinates K) :
    jointSwap x ∈ pairedCoordinates K := by
  classical
  simp only [pairedCoordinates, Finset.mem_union, Finset.mem_image] at hx ⊢
  rcases hx with hx | ⟨y, hy, rfl⟩
  · exact Or.inr ⟨x, hx, rfl⟩
  · exact Or.inl (by simpa using hy)

/-- The paired trace is symmetrized by swapping the two coordinate classes. -/
noncomputable def pairedSwap {E : Type u} (K : Finset (E ⊕ E)) :
    pairedCoordinates K ≃ pairedCoordinates K where
  toFun x := ⟨jointSwap x.1, jointSwap_mem_pairedCoordinates x.2⟩
  invFun x := ⟨jointSwap x.1, jointSwap_mem_pairedCoordinates x.2⟩
  left_inv x := Subtype.ext (jointSwap_jointSwap x.1)
  right_inv x := Subtype.ext (jointSwap_jointSwap x.1)

@[simp] lemma pairedSwap_apply_val {E : Type u} (K : Finset (E ⊕ E))
    (x : pairedCoordinates K) : (pairedSwap K x : E ⊕ E) = jointSwap x.1 := rfl

@[simp] lemma pairedSwap_symm_apply_val {E : Type u} (K : Finset (E ⊕ E))
    (x : pairedCoordinates K) :
    ((pairedSwap K).symm x : E ⊕ E) = jointSwap x.1 := rfl

/-- Velocity one on bond coordinates and zero on activations. -/
def bondVelocity {E : Type u} {K : Finset (E ⊕ E)} (x : K) : ℝ :=
  match x.1 with
  | Sum.inl _ => 1
  | Sum.inr _ => 0

/-- Velocity zero on bond coordinates and one on activations. -/
def activationVelocity {E : Type u} {K : Finset (E ⊕ E)} (x : K) : ℝ :=
  match x.1 with
  | Sum.inl _ => 0
  | Sum.inr _ => 1

@[simp] lemma activationVelocity_pairedSwap {E : Type u} (K : Finset (E ⊕ E))
    (x : pairedCoordinates K) :
    activationVelocity (pairedSwap K x) = bondVelocity x := by
  rcases x with ⟨(_ | _), hx⟩ <;> rfl

/-- Closed extension and closing one matched bond commute. -/
lemma traceExtend_traceClose_eq_implantClose {E : Type u}
    {K : Finset (E ⊕ E)} {e : E} (he : Sum.inl e ∈ K)
    (ξ : K → Bool) :
    traceExtend K (traceClose {Sum.inl e} ξ) =
      AGImplant.implantClose e (traceExtend K ξ) := by
  classical
  have hRK : ({Sum.inl e} : Finset (E ⊕ E)) ⊆ K := by simpa using he
  rw [traceExtend_traceClose hRK]
  funext y
  by_cases hy : y = Sum.inl e
  · subst y
    simp [AGImplant.implantClose, forceEdge]
  · simp [AGImplant.implantClose, forceEdge, hy]

/-- One-coordinate likelihood transport on a pair-closed trace. -/
theorem paired_trace_pivotal_event_mul_le {E : Type u}
    {support : E → Set E} {B : Set (E → Bool)} (hB : IsUpperSet B)
    (hsupport : ∀ e, e ∈ support e) (K : Finset (E ⊕ E))
    (r : pairedCoordinates K → ℝ) (hr : ∀ x, r x ∈ Icc (0 : ℝ) 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hδlaw : ∀ x b, δ ≤ (boolLaw (r x) (hr x)).mass b)
    (e : E) (he : Sum.inl e ∈ pairedCoordinates K) :
    δ * eventWeight r {ξ | Pivotal
      (traceEvent (pairedCoordinates K) (AGImplant.deviceEvent support B))
      (⟨Sum.inl e, he⟩ : pairedCoordinates K) ξ} ≤
    2 * eventWeight r {ξ | Pivotal
      (traceEvent (pairedCoordinates K) (AGImplant.deviceEvent support B))
      (pairedSwap K ⟨Sum.inl e, he⟩) ξ} := by
  classical
  let K' := pairedCoordinates K
  let x : K' := ⟨Sum.inl e, he⟩
  let y : K' := pairedSwap K x
  let A : Set ((E ⊕ E) → Bool) := AGImplant.deviceEvent support B
  have hRK : ({Sum.inl e} : Finset (E ⊕ E)) ⊆ K' := by simpa [K', x] using he
  have hmap (ξ : K' → Bool)
      (hp : Pivotal (traceEvent K' A) x ξ) :
      Pivotal (traceEvent K' A) y (traceClose {Sum.inl e} ξ) := by
    have hp' : Pivotal A (Sum.inl e) (traceExtend K' ξ) :=
      (pivotal_traceEvent K' A x ξ).1 hp
    have ha := AGImplant.activationPivotal_implantClose_of_mem
      hB support e (hsupport e) hp'
    apply (pivotal_traceEvent K' A y _).2
    rw [traceExtend_traceClose_eq_implantClose he]
    exact ha
  let ν : K' → OpenPath.FinProb Bool := fun z => boolLaw (r z) (hr z)
  have htransport := AGPeeling.local_pi_event_mul_le ν
    (traceFinset {Sum.inl e} K' hRK) δ hδ
    (fun z b => hδlaw z b) (traceClose {Sum.inl e})
    (traceClose_isLocalModification hRK)
    {ξ | Pivotal (traceEvent K' A) x ξ}
    {ξ | Pivotal (traceEvent K' A) y ξ} hmap
  change δ * eventWeight r {ξ | Pivotal (traceEvent K' A) x ξ} ≤
    2 * eventWeight r {ξ | Pivotal (traceEvent K' A) y ξ}
  rw [eventWeight_eq_boolProduct_event r hr, eventWeight_eq_boolProduct_event r hr]
  simpa [ν, boolProduct, card_traceFinset] using htransport

/-- Sum the one-coordinate comparisons over the paired trace.  The right-hand
sum is reindexed by the paired involution, so every term is counted once. -/
theorem paired_trace_sum_pivotal_event_mul_le {E : Type u}
    {support : E → Set E} {B : Set (E → Bool)} (hB : IsUpperSet B)
    (hsupport : ∀ e, e ∈ support e) (K : Finset (E ⊕ E))
    (r : pairedCoordinates K → ℝ) (hr : ∀ x, r x ∈ Icc (0 : ℝ) 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hδlaw : ∀ x b, δ ≤ (boolLaw (r x) (hr x)).mass b) :
    let A : Set ((E ⊕ E) → Bool) := AGImplant.deviceEvent support B
    let P : pairedCoordinates K → ℝ := fun x =>
      eventWeight r {ξ | Pivotal (traceEvent (pairedCoordinates K) A) x ξ}
    δ * (∑ x, bondVelocity x * P x) ≤
      2 * (∑ x, activationVelocity x * P x) := by
  classical
  dsimp only
  let A : Set ((E ⊕ E) → Bool) := AGImplant.deviceEvent support B
  let P : pairedCoordinates K → ℝ := fun x =>
    eventWeight r {ξ | Pivotal (traceEvent (pairedCoordinates K) A) x ξ}
  have hswap : (∑ x, bondVelocity x * P (pairedSwap K x)) =
      ∑ x, activationVelocity x * P x := by
    calc
      (∑ x, bondVelocity x * P (pairedSwap K x)) =
          ∑ x, activationVelocity (pairedSwap K x) * P (pairedSwap K x) := by
        apply Finset.sum_congr rfl
        intro x _hx
        rw [activationVelocity_pairedSwap]
      _ = ∑ x, activationVelocity x * P x :=
        Equiv.sum_comp (pairedSwap K) (fun x => activationVelocity x * P x)
  have hpoint (x : pairedCoordinates K) :
      δ * (bondVelocity x * P x) ≤
        2 * (bondVelocity x * P (pairedSwap K x)) := by
    rcases x with ⟨x, hx⟩
    cases x with
    | inl e =>
      have h := paired_trace_pivotal_event_mul_le hB hsupport K r hr δ hδ hδlaw e hx
      simpa [P, A, bondVelocity, pairedSwap, jointSwap] using h
    | inr e => simp [bondVelocity]
  change δ * (∑ x, bondVelocity x * P x) ≤ 2 * (∑ x, activationVelocity x * P x)
  calc
    δ * (∑ x, bondVelocity x * P x) =
        ∑ x, δ * (bondVelocity x * P x) := by rw [Finset.mul_sum]
    _ ≤ ∑ x, 2 * (bondVelocity x * P (pairedSwap K x)) :=
      Finset.sum_le_sum fun x _hx => hpoint x
    _ = 2 * (∑ x, bondVelocity x * P (pairedSwap K x)) := by rw [Finset.mul_sum]
    _ = 2 * (∑ x, activationVelocity x * P x) := by rw [hswap]

/-- Finite dependence of an event implies finite dependence of every pivotal
event at a coordinate in the same trace. -/
lemma dependsOn_pivotal {J : Type u} (K : Finset J) (A : Set (J → Bool))
    {x : J} (_hx : x ∈ K) (hdep : DependsOn (fun χ => χ ∈ A) (K : Set J)) :
    DependsOn (fun χ => Pivotal A x χ) (K : Set J) := by
  classical
  intro χ ξ hagree
  have hagreeForce (b : Bool) (y : J) (hy : y ∈ (K : Set J)) :
      forceEdge χ x b y = forceEdge ξ x b y := by
    by_cases hyx : y = x
    · subst y
      simp
    · rw [forceEdge_of_ne _ hyx, forceEdge_of_ne _ hyx]
      exact hagree y hy
  have ht : (forceEdge χ x true ∈ A) = (forceEdge ξ x true ∈ A) :=
    hdep (hagreeForce true)
  have hf : (forceEdge χ x false ∈ A) = (forceEdge ξ x false ∈ A) :=
    hdep (hagreeForce false)
  change (forceEdge χ x true ∈ A ∧ forceEdge χ x false ∉ A) =
    (forceEdge ξ x true ∈ A ∧ forceEdge ξ x false ∉ A)
  rw [ht, hf]

lemma dependsOn_pairedCoordinates {E : Type u} (K : Finset (E ⊕ E))
    (A : Set ((E ⊕ E) → Bool))
    (hdep : DependsOn (fun χ => χ ∈ A) (K : Set (E ⊕ E))) :
    DependsOn (fun χ => χ ∈ A) (pairedCoordinates K : Set (E ⊕ E)) :=
  hdep.mono (subset_pairedCoordinates K)

/-- A finite-trace pivotal probability is the corresponding actual
infinite-product probability, provided the original event has that trace. -/
lemma eventWeight_tracePivotal {J : Type u} (r : J → unitInterval)
    (K : Finset J) (A : Set (J → Bool))
    (hdep : DependsOn (fun χ => χ ∈ A) (K : Set J))
    {x : J} (hx : x ∈ K) :
    eventWeight (fun y : K => (r y.1 : ℝ))
      {ξ | Pivotal (traceEvent K A) (⟨x, hx⟩ : K) ξ} =
      (infiniteProductLaw r {χ | Pivotal A x χ}).toReal := by
  classical
  have heq : traceEvent K {χ | Pivotal A x χ} =
      {ξ | Pivotal (traceEvent K A) (⟨x, hx⟩ : K) ξ} := by
    ext ξ
    change Pivotal A x (traceExtend K ξ) ↔
      Pivotal (traceEvent K A) (⟨x, hx⟩ : K) ξ
    exact (pivotal_traceEvent K A ⟨x, hx⟩ ξ).symm
  rw [← heq]
  exact eventWeight_traceEvent r K {χ | Pivotal A x χ}
    (dependsOn_pivotal K A hx hdep)

/-- A proof-free clamp used to vary an infinite product profile through an
interior point of the unit cube. -/
noncomputable def unitClamp (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma coe_unitClamp_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (unitClamp t : ℝ) = t := by
  change max 0 (min 1 t) = t
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Uniform bond rate `p` and activation rate `s` on the joint state. -/
def uniformJointRates {E : Type u} (p s : ℝ) : E ⊕ E → ℝ :=
  AGGadget.leftRates (fun _ : E => s) p

@[simp] lemma uniformJointRates_inl {E : Type u} (p s : ℝ) (e : E) :
    uniformJointRates p s (Sum.inl e) = p := rfl

@[simp] lemma uniformJointRates_inr {E : Type u} (p s : ℝ) (e : E) :
    uniformJointRates p s (Sum.inr e) = s := rfl

noncomputable def uniformJointProfile {E : Type u} (p s : ℝ) : E ⊕ E → unitInterval :=
  fun x => unitClamp (uniformJointRates p s x)

lemma coe_uniformJointProfile {E : Type u} {p s : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (x : E ⊕ E) :
    (uniformJointProfile p s x : ℝ) = uniformJointRates p s x := by
  cases x with
  | inl e => exact coe_unitClamp_of_mem hp
  | inr e => exact coe_unitClamp_of_mem hs

lemma uniformJointRates_mem_Icc {E : Type u} {K : Finset (E ⊕ E)}
    {p s : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (x : pairedCoordinates K) : uniformJointRates p s x.1 ∈ Icc (0 : ℝ) 1 := by
  rcases x with ⟨x, hx⟩
  cases x <;> assumption

lemma uniformJointRates_bond_affine {E : Type u} (K : Finset (E ⊕ E))
    (s t : ℝ) :
    (fun x : pairedCoordinates K => uniformJointRates t s x.1) =
      affineRates (fun x : pairedCoordinates K => uniformJointRates 0 s x.1)
        bondVelocity t := by
  funext x
  rcases x with ⟨x, hx⟩
  cases x <;> simp [affineRates, bondVelocity]

lemma uniformJointRates_activation_affine {E : Type u} (K : Finset (E ⊕ E))
    (p t : ℝ) :
    (fun x : pairedCoordinates K => uniformJointRates p t x.1) =
      affineRates (fun x : pairedCoordinates K => uniformJointRates p 0 x.1)
        activationVelocity t := by
  funext x
  rcases x with ⟨x, hx⟩
  cases x <;> simp [affineRates, activationVelocity]

/-- The two actual coordinate derivatives of a self-covered enhanced event on
an arbitrary finite trace.  The ambient type need not be finite. -/
theorem paired_trace_deviceEvent_differential_comparison {E : Type u}
    {support : E → Set E} {B : Set (E → Bool)} (hB : IsUpperSet B)
    (hsupport : ∀ e, e ∈ support e) (K : Finset (E ⊕ E))
    (p s : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbond : ∀ (_e : E) (b : Bool), δ ≤ (boolLaw p hp).mass b)
    (hactivation : ∀ (_e : E) (b : Bool), δ ≤ (boolLaw s hs).mass b) :
    let K' := pairedCoordinates K
    let A : Set ((E ⊕ E) → Bool) := AGImplant.deviceEvent support B
    let Dp := ∑ x : K', bondVelocity x *
      eventWeight (fun y : K' => uniformJointRates p s y.1)
        {ξ | Pivotal (traceEvent K' A) x ξ}
    let Ds := ∑ x : K', activationVelocity x *
      eventWeight (fun y : K' => uniformJointRates p s y.1)
        {ξ | Pivotal (traceEvent K' A) x ξ}
    HasDerivAt (fun t => eventWeight (fun y : K' => uniformJointRates t s y.1)
        (traceEvent K' A)) Dp p ∧
    HasDerivAt (fun t => eventWeight (fun y : K' => uniformJointRates p t y.1)
        (traceEvent K' A)) Ds s ∧
    (δ / 2) * Dp ≤ Ds := by
  classical
  dsimp only
  let K' := pairedCoordinates K
  let A : Set ((E ⊕ E) → Bool) := AGImplant.deviceEvent support B
  have hupper : IsUpperSet (traceEvent K' A) :=
    isUpperSet_traceEvent K' (AGImplant.isUpperSet_deviceEvent support hB)
  have hbondDeriv (t : ℝ) : HasDerivAt
      (fun y => eventWeight (fun x : K' => uniformJointRates y s x.1)
        (traceEvent K' A))
      (∑ x : K', bondVelocity x *
        eventWeight (fun z : K' => uniformJointRates t s z.1)
          {ξ | Pivotal (traceEvent K' A) x ξ}) t := by
    have h := hasDerivAt_eventWeight_affine_pivotal
      (fun x : K' => uniformJointRates 0 s x.1) bondVelocity hupper t
    simpa only [K', ← uniformJointRates_bond_affine K s] using h
  have hactivationDeriv (t : ℝ) : HasDerivAt
      (fun y => eventWeight (fun x : K' => uniformJointRates p y x.1)
        (traceEvent K' A))
      (∑ x : K', activationVelocity x *
        eventWeight (fun z : K' => uniformJointRates p t z.1)
          {ξ | Pivotal (traceEvent K' A) x ξ}) t := by
    have h := hasDerivAt_eventWeight_affine_pivotal
      (fun x : K' => uniformJointRates p 0 x.1) activationVelocity hupper t
    simpa only [K', ← uniformJointRates_activation_affine K p] using h
  have hr : ∀ x : K', uniformJointRates p s x.1 ∈ Icc (0 : ℝ) 1 :=
    uniformJointRates_mem_Icc hp hs
  have hδlaw : ∀ (x : K') (b : Bool),
      δ ≤ (boolLaw (uniformJointRates p s x.1) (hr x)).mass b := by
    rintro ⟨x, hx⟩ b
    cases x with
    | inl e => exact hbond e b
    | inr e => exact hactivation e b
  have hsum := paired_trace_sum_pivotal_event_mul_le hB hsupport K
    (fun x : K' => uniformJointRates p s x.1) hr δ hδ hδlaw
  dsimp only at hsum
  refine ⟨hbondDeriv p, hactivationDeriv s, ?_⟩
  change (δ / 2) * (∑ x : K', bondVelocity x *
    eventWeight (fun y : K' => uniformJointRates p s y.1)
      {ξ | Pivotal (traceEvent K' A) x ξ}) ≤ _
  change δ * (∑ x : K', bondVelocity x *
    eventWeight (fun y : K' => uniformJointRates p s y.1)
      {ξ | Pivotal (traceEvent K' A) x ξ}) ≤ 2 * _ at hsum
  linarith

/-- Near an interior bond rate, the actual infinite-product curve is exactly
the finite trace polynomial. -/
lemma infiniteProduct_uniform_bond_eventuallyEq {E : Type u}
    (K : Finset (E ⊕ E)) (A : Set ((E ⊕ E) → Bool))
    (hdep : DependsOn (fun χ => χ ∈ A) (K : Set (E ⊕ E)))
    {p s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    (fun t => (infiniteProductLaw (uniformJointProfile t s) A).toReal) =ᶠ[𝓝 p]
      (fun t => eventWeight (fun x : pairedCoordinates K => uniformJointRates t s x.1)
        (traceEvent (pairedCoordinates K) A)) := by
  classical
  have hdep' := dependsOn_pairedCoordinates K A hdep
  filter_upwards [Ioo_mem_nhds hp0 hp1] with t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hwt := eventWeight_traceEvent (uniformJointProfile t s)
    (pairedCoordinates K) A hdep'
  calc
    (infiniteProductLaw (uniformJointProfile t s) A).toReal =
        eventWeight (fun x : pairedCoordinates K =>
          (uniformJointProfile t s x.1 : ℝ)) (traceEvent (pairedCoordinates K) A) :=
      hwt.symm
    _ = eventWeight (fun x : pairedCoordinates K => uniformJointRates t s x.1)
        (traceEvent (pairedCoordinates K) A) := by
      congr 1
      funext x
      exact coe_uniformJointProfile ht' hs x.1

/-- Near an interior activation rate, the actual infinite-product curve is
exactly the finite trace polynomial. -/
lemma infiniteProduct_uniform_activation_eventuallyEq {E : Type u}
    (K : Finset (E ⊕ E)) (A : Set ((E ⊕ E) → Bool))
    (hdep : DependsOn (fun χ => χ ∈ A) (K : Set (E ⊕ E)))
    {p s : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hs0 : 0 < s) (hs1 : s < 1) :
    (fun t => (infiniteProductLaw (uniformJointProfile p t) A).toReal) =ᶠ[𝓝 s]
      (fun t => eventWeight (fun x : pairedCoordinates K => uniformJointRates p t x.1)
        (traceEvent (pairedCoordinates K) A)) := by
  classical
  have hdep' := dependsOn_pairedCoordinates K A hdep
  filter_upwards [Ioo_mem_nhds hs0 hs1] with t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hwt := eventWeight_traceEvent (uniformJointProfile p t)
    (pairedCoordinates K) A hdep'
  calc
    (infiniteProductLaw (uniformJointProfile p t) A).toReal =
        eventWeight (fun x : pairedCoordinates K =>
          (uniformJointProfile p t x.1 : ℝ)) (traceEvent (pairedCoordinates K) A) :=
      hwt.symm
    _ = eventWeight (fun x : pairedCoordinates K => uniformJointRates p t x.1)
        (traceEvent (pairedCoordinates K) A) := by
      congr 1
      funext x
      exact coe_uniformJointProfile hp ht' x.1

/-- At a unit-cube point, every finite-trace pivotal weight is the actual
infinite-product pivotal probability. -/
lemma paired_trace_pivotal_weight_eq_infinite {E : Type u}
    (K : Finset (E ⊕ E)) (A : Set ((E ⊕ E) → Bool))
    (hdep : DependsOn (fun χ => χ ∈ A) (K : Set (E ⊕ E)))
    {p s : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (x : pairedCoordinates K) :
    eventWeight (fun y : pairedCoordinates K => uniformJointRates p s y.1)
      {ξ | Pivotal (traceEvent (pairedCoordinates K) A) x ξ} =
    (infiniteProductLaw (uniformJointProfile p s) {χ | Pivotal A x.1 χ}).toReal := by
  classical
  have hwt := eventWeight_tracePivotal (uniformJointProfile p s)
    (pairedCoordinates K) A (dependsOn_pairedCoordinates K A hdep) x.2
  simp only [coe_uniformJointProfile hp hs] at hwt
  convert hwt using 1
  congr 2

/-- Actual infinite-product derivatives for a self-covered enhanced event with
a finite dependent trace.  Differentiation occurs only at interior rates; the
proof-free clamp is equal to the ordinary rate on a neighborhood of the point. -/
theorem infiniteProduct_deviceEvent_differential_comparison {E : Type u}
    {support : E → Set E} {B : Set (E → Bool)} (hB : IsUpperSet B)
    (hsupport : ∀ e, e ∈ support e) (K : Finset (E ⊕ E))
    (hdep : DependsOn (fun χ => χ ∈ AGImplant.deviceEvent support B)
      (K : Set (E ⊕ E)))
    {p s : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbond : ∀ (_e : E) (b : Bool),
      δ ≤ (boolLaw p ⟨hp.1.le, hp.2.le⟩).mass b)
    (hactivation : ∀ (_e : E) (b : Bool),
      δ ≤ (boolLaw s ⟨hs.1.le, hs.2.le⟩).mass b) :
    let K' := pairedCoordinates K
    let A : Set ((E ⊕ E) → Bool) := AGImplant.deviceEvent support B
    let Dp := ∑ x : K', bondVelocity x *
      (infiniteProductLaw (uniformJointProfile p s) {χ | Pivotal A x.1 χ}).toReal
    let Ds := ∑ x : K', activationVelocity x *
      (infiniteProductLaw (uniformJointProfile p s) {χ | Pivotal A x.1 χ}).toReal
    HasDerivAt (fun t => (infiniteProductLaw (uniformJointProfile t s) A).toReal) Dp p ∧
    HasDerivAt (fun t => (infiniteProductLaw (uniformJointProfile p t) A).toReal) Ds s ∧
    (δ / 2) * Dp ≤ Ds := by
  classical
  dsimp only
  let hpI : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  let hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have h := paired_trace_deviceEvent_differential_comparison hB hsupport K p s
    hpI hsI δ hδ (fun e b => hbond e b) (fun e b => hactivation e b)
  dsimp only at h
  have hDp : (∑ x : pairedCoordinates K, bondVelocity x *
        eventWeight (fun y : pairedCoordinates K => uniformJointRates p s y.1)
          {ξ | Pivotal (traceEvent (pairedCoordinates K)
            (AGImplant.deviceEvent support B)) x ξ}) =
      ∑ x : pairedCoordinates K, bondVelocity x *
        (infiniteProductLaw (uniformJointProfile p s)
          {χ | Pivotal (AGImplant.deviceEvent support B) x.1 χ}).toReal := by
    apply Finset.sum_congr rfl
    intro x _hx
    rw [paired_trace_pivotal_weight_eq_infinite K
      (AGImplant.deviceEvent support B) hdep hpI hsI x]
  have hDs : (∑ x : pairedCoordinates K, activationVelocity x *
        eventWeight (fun y : pairedCoordinates K => uniformJointRates p s y.1)
          {ξ | Pivotal (traceEvent (pairedCoordinates K)
            (AGImplant.deviceEvent support B)) x ξ}) =
      ∑ x : pairedCoordinates K, activationVelocity x *
        (infiniteProductLaw (uniformJointProfile p s)
          {χ | Pivotal (AGImplant.deviceEvent support B) x.1 χ}).toReal := by
    apply Finset.sum_congr rfl
    intro x _hx
    rw [paired_trace_pivotal_weight_eq_infinite K
      (AGImplant.deviceEvent support B) hdep hpI hsI x]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hDp]
    exact h.1.congr_of_eventuallyEq
      (infiniteProduct_uniform_bond_eventuallyEq K
        (AGImplant.deviceEvent support B) hdep hp.1 hp.2 hsI)
  · rw [← hDs]
    exact h.2.1.congr_of_eventuallyEq
      (infiniteProduct_uniform_activation_eventuallyEq K
        (AGImplant.deviceEvent support B) hdep hpI hs.1 hs.2)
  · rw [← hDp, ← hDs]
    exact h.2.2

/-- A finite coordinate trace for an enhanced arm: it suffices to include all
metric-arm bonds and every activation whose support meets that metric set. -/
lemma dependsOn_deviceArmEvent_of_mem_coordinates {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) {F : Type*}
    (support : F → Set G.edgeSet) (o : V) (n : ℕ) (K : Finset (G.edgeSet ⊕ F))
    (hbond : ∀ f ∈ FK.InfiniteVolume.NestedMetricGeometry.metricEdges hG o n,
      Sum.inl f ∈ K)
    (hactivation : ∀ z, (∃ f ∈ FK.InfiniteVolume.NestedMetricGeometry.metricEdges hG o n,
      f ∈ support z) → Sum.inr z ∈ K) :
    DependsOn (fun χ => χ ∈ AGImplant.deviceArmEvent G support o n)
      (K : Set (G.edgeSet ⊕ F)) := by
  classical
  intro χ ξ hagree
  apply CurvatureVariance.Infra.Percolation.dependsOn_armEvent hG o n
  intro f hf
  have hfL : f ∈ FK.InfiniteVolume.NestedMetricGeometry.metricEdges hG o n :=
    (FK.InfiniteVolume.NestedMetricGeometry.mem_metricEdges hG o n f).2 hf
  have hbond' : χ (Sum.inl f) = ξ (Sum.inl f) := hagree _ (hbond f hfL)
  have hadd : AGImplant.AddsEdge support χ f ↔ AGImplant.AddsEdge support ξ f := by
    constructor
    · rintro ⟨z, hz, hfS⟩
      have hzK := hactivation z ⟨f, hfL, hfS⟩
      exact ⟨z, by rwa [← hagree _ hzK], hfS⟩
    · rintro ⟨z, hz, hfS⟩
      have hzK := hactivation z ⟨f, hfL, hfS⟩
      exact ⟨z, by rwa [hagree _ hzK], hfS⟩
  change (if AGImplant.AddsEdge support χ f then true else χ (Sum.inl f)) =
    (if AGImplant.AddsEdge support ξ f then true else ξ (Sum.inl f))
  simp only [hadd, hbond']

/-- Activation indices whose support can meet the radius-`n` arm lie in the
finite union of line-graph balls around the metric edges. -/
noncomputable def coveringActivationWindow {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] [Nonempty G.edgeSet] (hG : G.Connected) (R : ℕ) (o : V) (n : ℕ) :
    Finset G.edgeSet := by
  classical
  letI : G.lineGraph.LocallyFinite := AGPackingDensity.lineGraph_locallyFinite G
  exact (FK.InfiniteVolume.NestedMetricGeometry.metricEdges hG o n).biUnion fun f =>
    (AGPackingDensity.finite_dist_ball G.lineGraph
      (FK.QuasiTransitive.lineGraph_connected G hG) f R).toFinset

lemma mem_coveringActivationWindow {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] [Nonempty G.edgeSet] (hG : G.Connected) (R : ℕ) (o : V) (n : ℕ)
    (z : G.edgeSet) :
    z ∈ coveringActivationWindow G hG R o n ↔
      ∃ f ∈ FK.InfiniteVolume.NestedMetricGeometry.metricEdges hG o n,
        G.lineGraph.dist f z ≤ R := by
  classical
  let _ : G.lineGraph.LocallyFinite := AGPackingDensity.lineGraph_locallyFinite G
  simp [coveringActivationWindow]

/-- The finite trace before pair closure for a matched covering arm. -/
noncomputable def coveringArmCoordinates {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] [Nonempty G.edgeSet] (hG : G.Connected) (R : ℕ) (o : V) (n : ℕ) :
    Finset (G.edgeSet ⊕ G.edgeSet) := by
  classical
  exact (FK.InfiniteVolume.NestedMetricGeometry.metricEdges hG o n).map
      ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (coveringActivationWindow G hG R o n).map ⟨Sum.inr, Sum.inr_injective⟩

lemma inl_mem_coveringArmCoordinates {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] [Nonempty G.edgeSet] (hG : G.Connected) (R : ℕ) (o : V) (n : ℕ)
    {f : G.edgeSet}
    (hf : f ∈ FK.InfiniteVolume.NestedMetricGeometry.metricEdges hG o n) :
    Sum.inl f ∈ coveringArmCoordinates G hG R o n := by
  classical
  simp [coveringArmCoordinates, hf]

lemma inr_mem_coveringArmCoordinates {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] [Nonempty G.edgeSet] (hG : G.Connected) (R : ℕ) (o : V) (n : ℕ)
    {z : G.edgeSet} (hz : z ∈ coveringActivationWindow G hG R o n) :
    Sum.inr z ∈ coveringArmCoordinates G hG R o n := by
  classical
  simp [coveringArmCoordinates, hz]

/-- The matched quasi-transitive cover has an explicit finite dependent trace
for every actual arm. -/
theorem dependsOn_deviceArmEvent_coveringSupport {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] [Nonempty G.edgeSet] (hG : G.Connected) (hqt : FK.QuasiTransitive.IsQuasiTransitive G)
    {R : ℕ}
    (hR : ∀ e f, f ∈ FK.QuasiTransitive.coveringSupport G hqt e →
      G.lineGraph.dist f e ≤ R)
    (o : V) (n : ℕ) :
    DependsOn (fun χ => χ ∈ AGImplant.deviceArmEvent G
      (fun z => (FK.QuasiTransitive.coveringSupport G hqt z : Set G.edgeSet)) o n)
      (coveringArmCoordinates G hG R o n : Set (G.edgeSet ⊕ G.edgeSet)) := by
  apply dependsOn_deviceArmEvent_of_mem_coordinates hG
  · intro f hf
    exact inl_mem_coveringArmCoordinates hG R o n hf
  · intro z hz
    obtain ⟨f, hfL, hfS⟩ := hz
    apply inr_mem_coveringArmCoordinates hG R o n
    apply (mem_coveringActivationWindow hG R o n z).2
    exact ⟨f, hfL, hR z f hfS⟩

/-- The actual matched-cover arm probabilities on an arbitrary connected
locally finite quasi-transitive graph have the two infinite-product
derivatives and their uniform pivot comparison. -/
theorem coveringSupport_infiniteProduct_deviceArmEvent_differential_comparison
    {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] [Nonempty G.edgeSet]
    (hG : G.Connected) (hqt : FK.QuasiTransitive.IsQuasiTransitive G)
    {R : ℕ}
    (hR : ∀ e f, f ∈ FK.QuasiTransitive.coveringSupport G hqt e →
      G.lineGraph.dist f e ≤ R)
    (o : V) (n : ℕ) {p s : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbond : ∀ (_e : G.edgeSet) (b : Bool),
      δ ≤ (boolLaw p ⟨hp.1.le, hp.2.le⟩).mass b)
    (hactivation : ∀ (_e : G.edgeSet) (b : Bool),
      δ ≤ (boolLaw s ⟨hs.1.le, hs.2.le⟩).mass b) :
    let K' := pairedCoordinates (coveringArmCoordinates G hG R o n)
    let A : Set ((G.edgeSet ⊕ G.edgeSet) → Bool) := AGImplant.deviceArmEvent G
      (fun z => (FK.QuasiTransitive.coveringSupport G hqt z : Set G.edgeSet)) o n
    let Dp := ∑ x : K', bondVelocity x *
      (infiniteProductLaw (uniformJointProfile p s) {χ | Pivotal A x.1 χ}).toReal
    let Ds := ∑ x : K', activationVelocity x *
      (infiniteProductLaw (uniformJointProfile p s) {χ | Pivotal A x.1 χ}).toReal
    HasDerivAt (fun t => (infiniteProductLaw (uniformJointProfile t s) A).toReal) Dp p ∧
    HasDerivAt (fun t => (infiniteProductLaw (uniformJointProfile p t) A).toReal) Ds s ∧
    (δ / 2) * Dp ≤ Ds := by
  have hmain := infiniteProduct_deviceEvent_differential_comparison
    (E := G.edgeSet)
    (support := fun z => (FK.QuasiTransitive.coveringSupport G hqt z : Set G.edgeSet))
    (B := CurvatureVariance.Infra.Percolation.armEvent G o n)
    (CurvatureVariance.Infra.Percolation.isUpperSet_armEvent o n)
    (fun e => by exact_mod_cast FK.QuasiTransitive.mem_coveringSupport G hqt e)
    (coveringArmCoordinates G hG R o n)
    (dependsOn_deviceArmEvent_coveringSupport G hG hqt hR o n)
    hp hs δ hδ hbond hactivation
  simpa only [AGImplant.deviceArmEvent] using hmain

/-- Interior-rate form with the explicit strictly positive mass minorant and
no additional coordinate-law hypotheses. -/
theorem coveringSupport_infiniteProduct_deviceArmEvent_differential_comparison_pos
    {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] [Nonempty G.edgeSet]
    (hG : G.Connected) (hqt : FK.QuasiTransitive.IsQuasiTransitive G)
    {R : ℕ}
    (hR : ∀ e f, f ∈ FK.QuasiTransitive.coveringSupport G hqt e →
      G.lineGraph.dist f e ≤ R)
    (o : V) (n : ℕ) {p s : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    let K' := pairedCoordinates (coveringArmCoordinates G hG R o n)
    let A : Set ((G.edgeSet ⊕ G.edgeSet) → Bool) := AGImplant.deviceArmEvent G
      (fun z => (FK.QuasiTransitive.coveringSupport G hqt z : Set G.edgeSet)) o n
    let Dp := ∑ x : K', bondVelocity x *
      (infiniteProductLaw (uniformJointProfile p s) {χ | Pivotal A x.1 χ}).toReal
    let Ds := ∑ x : K', activationVelocity x *
      (infiniteProductLaw (uniformJointProfile p s) {χ | Pivotal A x.1 χ}).toReal
    0 < AGGadget.orMinorant p s ∧
    HasDerivAt (fun t => (infiniteProductLaw (uniformJointProfile t s) A).toReal) Dp p ∧
    HasDerivAt (fun t => (infiniteProductLaw (uniformJointProfile p t) A).toReal) Ds s ∧
    (AGGadget.orMinorant p s / 2) * Dp ≤ Ds := by
  have hmain := coveringSupport_infiniteProduct_deviceArmEvent_differential_comparison
    G hG hqt hR o n hp hs (AGGadget.orMinorant p s)
    (AGGadget.orMinorant_nonneg ⟨hp.1.le, hp.2.le⟩ ⟨hs.1.le, hs.2.le⟩)
    (fun _e b => AGGadget.orMinorant_le_bondLaw ⟨hp.1.le, hp.2.le⟩ b)
    (fun _e b => AGGadget.orMinorant_le_activationLaw (p := p) ⟨hs.1.le, hs.2.le⟩ b)
  exact ⟨AGGadget.orMinorant_pos hp.1 hp.2 hs.1 hs.2,
    hmain.1, hmain.2.1, hmain.2.2⟩

end FK.QuasiTransitive.Trace

-- Fully qualified audit reports for the new declaration chain.
#check FK.QuasiTransitive.Trace.paired_trace_pivotal_event_mul_le
#print axioms FK.QuasiTransitive.Trace.paired_trace_pivotal_event_mul_le
#check FK.QuasiTransitive.Trace.paired_trace_sum_pivotal_event_mul_le
#print axioms FK.QuasiTransitive.Trace.paired_trace_sum_pivotal_event_mul_le
#check FK.QuasiTransitive.Trace.paired_trace_deviceEvent_differential_comparison
#print axioms FK.QuasiTransitive.Trace.paired_trace_deviceEvent_differential_comparison
#check FK.QuasiTransitive.Trace.eventWeight_tracePivotal
#print axioms FK.QuasiTransitive.Trace.eventWeight_tracePivotal
#check FK.QuasiTransitive.Trace.infiniteProduct_deviceEvent_differential_comparison
#print axioms FK.QuasiTransitive.Trace.infiniteProduct_deviceEvent_differential_comparison
#check FK.QuasiTransitive.Trace.dependsOn_deviceArmEvent_of_mem_coordinates
#print axioms FK.QuasiTransitive.Trace.dependsOn_deviceArmEvent_of_mem_coordinates
#check FK.QuasiTransitive.Trace.mem_coveringActivationWindow
#print axioms FK.QuasiTransitive.Trace.mem_coveringActivationWindow
#check FK.QuasiTransitive.Trace.dependsOn_deviceArmEvent_coveringSupport
#print axioms FK.QuasiTransitive.Trace.dependsOn_deviceArmEvent_coveringSupport
#check FK.QuasiTransitive.Trace.coveringSupport_infiniteProduct_deviceArmEvent_differential_comparison
#print axioms FK.QuasiTransitive.Trace.coveringSupport_infiniteProduct_deviceArmEvent_differential_comparison
#check FK.QuasiTransitive.Trace.coveringSupport_infiniteProduct_deviceArmEvent_differential_comparison_pos
#print axioms FK.QuasiTransitive.Trace.coveringSupport_infiniteProduct_deviceArmEvent_differential_comparison_pos
