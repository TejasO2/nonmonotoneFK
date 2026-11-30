import FK.UpperPathStationarity
import FK.CanonicalDynamics

/-!
# Random-translation periodization of upper open-path profiles

A uniform random translation of the existing finite ordered upper-path pair law
produces a translation-invariant ordered coupling.  The lower marginal remains
the ordinary product law.  The upper marginal is the *average* of the shifted
upper product laws; keeping the original inhomogeneous upper product fixed is
obstructed by any non-invariant one-edge rate.

The construction applies in particular to oriented east/north bonds on the
square-grid torus `(ZMod n × ZMod n)`, defined at the end of the file.
-/

noncomputable section

open scoped Classical BigOperators
open Set

namespace FK.UpperProfilePeriodization

open OpenPath
open FKEnhancement

variable {E B G : Type*} [Fintype E] [DecidableEq E]
variable [AddGroup G] [Fintype G] [AddAction G E]

/-- Translate a configuration by moving its coordinate indices. -/
def translateConfig (g : G) : (E → B) ≃ (E → B) where
  toFun ω e := ω (g +ᵥ e)
  invFun ω e := ω ((-g) +ᵥ e)
  left_inv ω := by
    funext e
    simp [vadd_vadd]
  right_inv ω := by
    funext e
    simp [vadd_vadd]

omit [Fintype E] [DecidableEq E] [Fintype G] in
@[simp] lemma translateConfig_apply (g : G) (ω : E → B) (e : E) :
    translateConfig g ω e = ω (g +ᵥ e) := rfl

omit [Fintype E] [DecidableEq E] [Fintype G] in
@[simp] lemma translateConfig_symm_apply (g : G) (ω : E → B) (e : E) :
    (translateConfig g).symm ω e = ω ((-g) +ᵥ e) := rfl

omit [Fintype E] [DecidableEq E] [Fintype G] in
lemma translateConfig_comp (g h : G) (ω : E → B) :
    translateConfig g (translateConfig h ω) = translateConfig (h + g) ω := by
  funext e
  simp [vadd_vadd]

omit [Fintype E] [DecidableEq E] [Fintype G] in
@[simp] lemma translateConfig_zero (ω : E → B) :
    translateConfig (0 : G) ω = ω := by
  funext e
  simp

omit [Fintype G] in
lemma map_translateConfig [Fintype B] (μ : FinProb (E → B)) (g h : G) :
    (μ.map (translateConfig g)).map (translateConfig h) =
      μ.map (translateConfig (g + h)) := by
  rw [GlauberCoupling.map_map]
  congr 1
  funext ω
  exact translateConfig_comp h g ω

omit [Fintype G] in
lemma map_translateConfig_lower [Fintype B]
    (μ : FinProb (E → B × B)) (g : G) :
    (μ.map (translateConfig g)).map (fun ω e => (ω e).1) =
      (μ.map (fun ω e => (ω e).1)).map (translateConfig g) := by
  rw [GlauberCoupling.map_map, GlauberCoupling.map_map]
  rfl

omit [Fintype G] in
lemma map_translateConfig_upper [Fintype B]
    (μ : FinProb (E → B × B)) (g : G) :
    (μ.map (translateConfig g)).map (fun ω e => (ω e).2) =
      (μ.map (fun ω e => (ω e).2)).map (translateConfig g) := by
  rw [GlauberCoupling.map_map, GlauberCoupling.map_map]
  rfl

/-- Binding a constant kernel does not change its value. -/
lemma bind_const {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinProb α) (ν : FinProb β) :
    μ.bind (fun _ => ν) = ν := by
  apply FinProb.ext
  intro b
  simp only [FinProb.mass_bind]
  rw [← Finset.sum_mul, μ.sum_mass, one_mul]

omit [Fintype G] in
/-- An independent product transforms by exactly the same coordinate shift. -/
lemma productLaw_translateConfig (r : E → ℝ)
    (hr : ∀ e, r e ∈ Icc (0 : ℝ) 1) (g : G) :
    (productLaw r hr).map (translateConfig g) =
      productLaw (fun e => r (g +ᵥ e)) (fun e => hr (g +ᵥ e)) := by
  apply FinProb.ext
  intro ω
  rw [FinProb.mass_map_equiv (translateConfig g)]
  simp only [productLaw, FinProb.pi_mass, translateConfig_symm_apply]
  let D : E ≃ E := (AddAction.toPerm g).symm
  have hprod := D.prod_comp
    (fun e => (bitLaw (r (g +ᵥ e)) (hr (g +ᵥ e))).mass (ω e))
  simpa only [D, AddAction.toPerm_symm_apply, vadd_vadd,
    add_neg_cancel, zero_vadd] using hprod

omit [Fintype G] in
lemma productLaw_translateConfig_const (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (g : G) :
    (productLaw (fun _ : E => p) (fun _ => hp)).map (translateConfig g) =
      productLaw (fun _ : E => p) (fun _ => hp) := by
  simpa using productLaw_translateConfig (E := E) (G := G)
    (fun _ : E => p) (fun _ => hp) g

/-- The uniform random-translation average of the actual upper ordered pair. -/
noncomputable def periodizedUpperPathLaw
    (enhanced : Finset E) {p p' : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hp'1 : p' ≤ 1) (h : p ≤ p')
    (Γ : E → Set (Finset E)) : FinProb (E → Bit × Bit) :=
  (CanonicalDynamics.uniformClock G).bind (fun g =>
    (upperPathPairLaw enhanced hp hp'1 h Γ).map (translateConfig g))

/-- Exact ordinary lower marginal after random translation. -/
theorem periodizedUpperPathLaw_map_lower
    (enhanced : Finset E) {p p' : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hp'1 : p' ≤ 1) (h : p ≤ p')
    (Γ : E → Set (Finset E)) :
    (periodizedUpperPathLaw (G := G) enhanced hp hp'1 h Γ).map (fun ω e => (ω e).1) =
      productLaw (fun _ : E => p) (fun _ => hp) := by
  unfold periodizedUpperPathLaw
  rw [FinProb.map_bind]
  simp_rw [map_translateConfig_lower, upperPathPairLaw_map_lower,
    productLaw_translateConfig_const]
  exact bind_const _ _

/-- Exact upper marginal: it is the stationary mixture, not generally the raw
inhomogeneous upper product. -/
theorem periodizedUpperPathLaw_map_upper
    (enhanced : Finset E) {p p' : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hp'1 : p' ≤ 1) (h : p ≤ p')
    (Γ : E → Set (Finset E)) :
    (periodizedUpperPathLaw (G := G) enhanced hp hp'1 h Γ).map (fun ω e => (ω e).2) =
      (CanonicalDynamics.uniformClock G).bind (fun g =>
        (upperProductLaw enhanced hp hp'1 h Γ).map (translateConfig g)) := by
  unfold periodizedUpperPathLaw
  rw [FinProb.map_bind]
  simp_rw [map_translateConfig_upper, upperPathPairLaw_map_upper]

/-- Full joint stationarity under every translation. -/
theorem periodizedUpperPathLaw_stationary
    (enhanced : Finset E) {p p' : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hp'1 : p' ≤ 1) (h : p ≤ p')
    (Γ : E → Set (Finset E)) (k : G) :
    (periodizedUpperPathLaw (G := G) enhanced hp hp'1 h Γ).map (translateConfig k) =
      periodizedUpperPathLaw (G := G) enhanced hp hp'1 h Γ := by
  unfold periodizedUpperPathLaw
  rw [FinProb.map_bind]
  simp_rw [map_translateConfig]
  apply FinProb.ext
  intro ω
  simp only [FinProb.mass_bind, CanonicalDynamics.uniformClock]
  exact Equiv.sum_comp (Equiv.addRight k) (fun g =>
    (Fintype.card G : ℝ)⁻¹ *
      ((upperPathPairLaw enhanced hp hp'1 h Γ).map (translateConfig g)).mass ω)

/-- Every positive-mass state is coordinatewise ordered. -/
theorem periodizedUpperPathLaw_ordered
    (enhanced : Finset E) {p p' : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hp'1 : p' ≤ 1) (h : p ≤ p')
    (Γ : E → Set (Finset E)) {ω : E → Bit × Bit}
    (hω : (periodizedUpperPathLaw (G := G) enhanced hp hp'1 h Γ).mass ω ≠ 0) (e : E) :
    (ω e).1 ≤ (ω e).2 := by
  obtain ⟨g, _, hg⟩ := GlauberCoupling.exists_of_mass_bind_ne_zero hω
  obtain ⟨η, hη, rfl⟩ := GlauberCoupling.exists_of_mass_map_ne_zero hg
  change (η (g +ᵥ e)).1 ≤ (η (g +ᵥ e)).2
  exact upperPathPairLaw_ordered enhanced hp hp'1 h Γ hη (g +ᵥ e)

/-- The periodized law packaged as an actual ordered coupling of its exact
finite-tile marginals. -/
noncomputable def periodizedOrderedCoupling
    (enhanced : Finset E) {p p' : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hp'1 : p' ≤ 1) (h : p ≤ p')
    (Γ : E → Set (Finset E)) :
    FinProb.OrderedCoupling
      (productLaw (fun _ : E => p) (fun _ => hp))
      ((CanonicalDynamics.uniformClock G).bind (fun g =>
        (upperProductLaw enhanced hp hp'1 h Γ).map (translateConfig g))) where
  law := (periodizedUpperPathLaw (G := G) enhanced hp hp'1 h Γ).map
    (fun ω => ((fun e => (ω e).1), (fun e => (ω e).2)))
  fst := by
    rw [GlauberCoupling.map_map]
    exact periodizedUpperPathLaw_map_lower (G := G) enhanced hp hp'1 h Γ
  snd := by
    rw [GlauberCoupling.map_map]
    exact periodizedUpperPathLaw_map_upper (G := G) enhanced hp hp'1 h Γ
  ordered := by
    intro a ha e
    obtain ⟨ω, hω, rfl⟩ := GlauberCoupling.exists_of_mass_map_ne_zero ha
    exact periodizedUpperPathLaw_ordered (G := G) enhanced hp hp'1 h Γ hω e

/-- One-sided stochastic domination for every increasing finite-tile event. -/
theorem periodizedUpperPathLaw_stochLe
    (enhanced : Finset E) {p p' : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hp'1 : p' ≤ 1) (h : p ≤ p')
    (Γ : E → Set (Finset E)) :
    FinProb.StochLe (productLaw (fun _ : E => p) (fun _ => hp))
      ((CanonicalDynamics.uniformClock G).bind (fun g =>
        (upperProductLaw enhanced hp hp'1 h Γ).map (translateConfig g))) :=
  FinProb.stochLe_of_orderedCoupling
    (periodizedOrderedCoupling (G := G) enhanced hp hp'1 h Γ)

/-! ## One-edge formulas and strictness -/

/-- The event that one coordinate is open. -/
def openAt (e : E) : Set (Config E) := {ω | ω e = 1}

/-- A finite product has the expected evaluation marginal. -/
lemma pi_map_configSplit {B : Type*} [Fintype B]
    (ν : E → FinProb B) (e : E) :
    (FinProb.pi ν).map (Glauber.configSplit B e) =
      (FinProb.pi (fun a : {a : E // a ≠ e} => ν a.1)).prod (ν e) := by
  apply FinProb.ext
  rintro ⟨off, b⟩
  rw [FinProb.mass_map_equiv (Glauber.configSplit B e)]
  rw [Glauber.pi_mass_configSplit_symm]
  exact mul_comm _ _

lemma pi_map_eval {B : Type*} [Fintype B] (ν : E → FinProb B) (e : E) :
    (FinProb.pi ν).map (fun ω => ω e) = ν e := by
  change (FinProb.pi ν).map (Prod.snd ∘ Glauber.configSplit B e) = ν e
  rw [← GlauberCoupling.map_map, pi_map_configSplit, FinProb.prod_map_snd]

lemma productLaw_openAt (r : E → ℝ) (hr : ∀ e, r e ∈ Icc (0 : ℝ) 1) (e : E) :
    (productLaw r hr).event (openAt e) = r e := by
  change (productLaw r hr).event ((fun ω => ω e) ⁻¹' {1}) = r e
  rw [FinProb.event_preimage_map]
  change ((FinProb.pi (fun e => bitLaw (r e) (hr e))).map (fun ω => ω e)).event {1} = _
  rw [pi_map_eval]
  simp [FinProb.event]

omit [Fintype G] in
lemma productLaw_translate_openAt (r : E → ℝ)
    (hr : ∀ e, r e ∈ Icc (0 : ℝ) 1) (g : G) (e : E) :
    ((productLaw r hr).map (translateConfig g)).event (openAt e) = r (g +ᵥ e) := by
  rw [← FinProb.event_preimage_map]
  exact productLaw_openAt r hr (g +ᵥ e)

/-- Exact probability of a bind event as the weighted sum of fibre events. -/
lemma event_bind {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinProb α) (κ : α → FinProb β) (A : Set β) :
    (μ.bind κ).event A = ∑ a, μ.mass a * (κ a).event A := by
  simp only [FinProb.event, FinProb.mass_bind]
  calc
    (∑ b, if b ∈ A then (∑ a, μ.mass a * (κ a).mass b) else 0) =
        ∑ b, ∑ a, if b ∈ A then μ.mass a * (κ a).mass b else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : b ∈ A <;> simp [hb]
    _ = ∑ a, ∑ b, if b ∈ A then μ.mass a * (κ a).mass b else 0 := Finset.sum_comm
    _ = ∑ a, μ.mass a * (∑ b, if b ∈ A then (κ a).mass b else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : b ∈ A <;> simp [hb]

/-- Exact one-edge upper probability, including its random-translation weights. -/
theorem periodizedUpperPathLaw_upper_openAt
    (enhanced : Finset E) {p p' : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hp'1 : p' ≤ 1) (h : p ≤ p')
    (Γ : E → Set (Finset E)) (e : E) :
    ((periodizedUpperPathLaw (G := G) enhanced hp hp'1 h Γ).map
      (fun ω e => (ω e).2)).event (openAt e) =
      ∑ g : G, (Fintype.card G : ℝ)⁻¹ *
        upperProductParameters enhanced p p' hp Γ (g +ᵥ e) := by
  rw [periodizedUpperPathLaw_map_upper (G := G), event_bind]
  simp only [upperProductLaw]
  apply Finset.sum_congr rfl
  intro g _
  rw [productLaw_translate_openAt]
  rfl

/-- Exact one-edge lower probability. -/
theorem periodizedUpperPathLaw_lower_openAt
    (enhanced : Finset E) {p p' : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hp'1 : p' ≤ 1) (h : p ≤ p')
    (Γ : E → Set (Finset E)) (e : E) :
    ((periodizedUpperPathLaw (G := G) enhanced hp hp'1 h Γ).map
      (fun ω e => (ω e).1)).event (openAt e) = p := by
  rw [periodizedUpperPathLaw_map_lower, productLaw_openAt]

/-- Nonempty admissible paths force the open-path probability to be below one:
the all-closed configuration is a positive-mass complementary witness. -/
lemma pathEventProbability_lt_one_of_nonempty
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hr0 : 0 < r) (hr1 : r < 1)
    {S : Set (Finset E)} (hS : ∀ γ ∈ S, γ.Nonempty) :
    pathEventProbability r hr S < 1 := by
  let μ := productLaw (fun _ : E => r) (fun _ => hr)
  have hcomp : 0 < μ.event {ω : Config E | SomePathOpen S ω}ᶜ := by
    apply OpenPath.event_pos_of_mass_pos (productLaw_mass_pos _ (fun _ => ⟨hr0, hr1⟩))
    refine ⟨fun _ => 0, ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    rintro ⟨γ, hγ, hopen⟩
    obtain ⟨e, he⟩ := hS γ hγ
    have hz : (0 : Bit) = 1 := hopen e he
    simp at hz
  rw [FinProb.event_complement] at hcomp
  change 0 < 1 - pathEventProbability r hr S at hcomp
  linarith

/-- Strict enhancement at an enhanced edge with no empty admissible path. -/
lemma upperProductParameters_gt_of_nonempty
    (enhanced : Finset E) {p p' : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hp0 : 0 < p) (hp1 : p < 1)
    (h : p < p') (Γ : E → Set (Finset E)) {e : E} (he : e ∈ enhanced)
    (hpaths : ∀ γ ∈ Γ e, γ.Nonempty) :
    p < upperProductParameters enhanced p p' hp Γ e := by
  have hprob : pathEventProbability p hp (Γ e) < 1 :=
    pathEventProbability_lt_one_of_nonempty hp hp0 hp1 hpaths
  simp only [upperProductParameters, he, ↓reduceIte]
  change p < enhancedUpper p p' (pathEventProbability p hp (Γ e))
  unfold enhancedUpper
  have hm := mul_lt_mul_of_pos_left hprob (sub_pos.mpr h)
  nlinarith

/-- The stationary one-sided comparison is strict at the distinguished edge.
The extra nonempty-path hypothesis is necessary in general: an empty path gives
path probability one and makes the enhanced upper rate equal to `p`. -/
theorem periodizedUpperPathLaw_strict_openAt
    (enhanced : Finset E) {p p' : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hp'1 : p' ≤ 1) (h : p < p') (Γ : E → Set (Finset E))
    {e : E} (he : e ∈ enhanced) (hpaths : ∀ γ ∈ Γ e, γ.Nonempty) :
    ((periodizedUpperPathLaw (G := G) enhanced hp hp'1 h.le Γ).map
      (fun ω e => (ω e).1)).event (openAt e) <
    ((periodizedUpperPathLaw (G := G) enhanced hp hp'1 h.le Γ).map
      (fun ω e => (ω e).2)).event (openAt e) := by
  rw [periodizedUpperPathLaw_lower_openAt, periodizedUpperPathLaw_upper_openAt]
  let r : G → ℝ := fun g => upperProductParameters enhanced p p' hp Γ (g +ᵥ e)
  let w : G → ℝ := fun _ => (Fintype.card G : ℝ)⁻¹
  have hw : ∀ g, 0 < w g := fun g =>
    CanonicalDynamics.uniformClock_mass_pos (E := G) g
  have hr : ∀ g, p ≤ r g := fun g =>
    upperProductParameters_ge enhanced hp h.le Γ (g +ᵥ e)
  have hr0 : p < r 0 := by
    simpa [r] using upperProductParameters_gt_of_nonempty
      enhanced hp hp0 hp1 h Γ he hpaths
  have hsum : (∑ g : G, w g * p) < ∑ g : G, w g * r g := by
    apply Finset.sum_lt_sum
    · intro g _
      exact mul_le_mul_of_nonneg_left (hr g) (hw g).le
    · refine ⟨0, Finset.mem_univ _, ?_⟩
      exact mul_lt_mul_of_pos_left hr0 (hw 0)
  calc
    p = (∑ g : G, (CanonicalDynamics.uniformClock G).mass g) * p := by
      rw [(CanonicalDynamics.uniformClock G).sum_mass, one_mul]
    _ = ∑ g : G, w g * p := by
      rw [Finset.sum_mul]
      rfl
    _ < ∑ g : G, w g * r g := hsum
    _ = ∑ g : G, (Fintype.card G : ℝ)⁻¹ *
        upperProductParameters enhanced p p' hp Γ (g +ᵥ e) := rfl

/-! ## Exact raw-marginal obstruction -/

omit [Fintype G] in
/-- A non-invariant one-edge rate is an exact obstruction to stationarity of the
*unshifted* inhomogeneous product marginal.  Periodization evades this only by
changing that marginal to the averaged mixture above. -/
theorem no_stationary_unshifted_upper_of_rate_ne
    (μ : FinProb (E → Bit × Bit)) (r : E → ℝ)
    (hr : ∀ e, r e ∈ Icc (0 : ℝ) 1) (g : G)
    (hstat : μ.map (translateConfig g) = μ)
    (hupper : μ.map (fun ω e => (ω e).2) = productLaw r hr)
    {e : E} (hne : r (g +ᵥ e) ≠ r e) : False := by
  have hu : (productLaw r hr).map (translateConfig g) = productLaw r hr := by
    rw [← hupper, ← map_translateConfig_upper, hstat]
  have he := congrArg (fun ν : FinProb (Config E) => ν.event (openAt e)) hu
  rw [productLaw_translate_openAt, productLaw_openAt] at he
  exact hne he

/-! ## The square-grid finite tile -/

/-- Vertices of the `n` by `n` periodic square-grid tile. -/
abbrev SquareTile (n : ℕ) := ZMod n × ZMod n

/-- Oriented bonds: `(v,false)` is east from `v`, `(v,true)` is north from `v`. -/
abbrev SquareTileEdge (n : ℕ) := SquareTile n × Bool

/-- Endpoint incidence of an oriented square-grid bond. -/
def squareTileEndpoints {n : ℕ} : SquareTileEdge n → SquareTile n × SquareTile n
  | (v, false) => (v, v + (1, 0))
  | (v, true) => (v, v + (0, 1))

/-- Lattice translations act on oriented bonds without changing orientation. -/
instance squareTileEdgeAddAction (n : ℕ) [NeZero n] :
    AddAction (SquareTile n) (SquareTileEdge n) where
  vadd g e := (g + e.1, e.2)
  zero_vadd _e := Prod.ext (zero_add _) rfl
  add_vadd _g _h _e := Prod.ext (add_assoc _ _ _) rfl

/-- The specialized stationary upper coupling on a square-grid torus. -/
noncomputable def squareTileUpperCoupling (n : ℕ) [NeZero n]
    (enhanced : Finset (SquareTileEdge n)) {p p' : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hp'1 : p' ≤ 1) (h : p ≤ p')
    (Γ : SquareTileEdge n → Set (Finset (SquareTileEdge n))) :=
  periodizedUpperPathLaw (G := SquareTile n) enhanced hp hp'1 h Γ

/-- Square-grid instance: exact finite-tile marginals, stationarity and order. -/
theorem squareTileUpperCoupling_spec (n : ℕ) [NeZero n]
    (enhanced : Finset (SquareTileEdge n)) {p p' : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hp'1 : p' ≤ 1) (h : p ≤ p')
    (Γ : SquareTileEdge n → Set (Finset (SquareTileEdge n))) :
    ((squareTileUpperCoupling n enhanced hp hp'1 h Γ).map
      (fun ω e => (ω e).1) = productLaw (fun _ => p) (fun _ => hp)) ∧
    ((squareTileUpperCoupling n enhanced hp hp'1 h Γ).map
      (fun ω e => (ω e).2) = (CanonicalDynamics.uniformClock (SquareTile n)).bind
        (fun g => (upperProductLaw enhanced hp hp'1 h Γ).map (translateConfig g))) ∧
    (∀ k : SquareTile n, (squareTileUpperCoupling n enhanced hp hp'1 h Γ).map
      (translateConfig k) = squareTileUpperCoupling n enhanced hp hp'1 h Γ) ∧
    (∀ ω, (squareTileUpperCoupling n enhanced hp hp'1 h Γ).mass ω ≠ 0 →
      ∀ e, (ω e).1 ≤ (ω e).2) := by
  exact ⟨periodizedUpperPathLaw_map_lower (G := SquareTile n) enhanced hp hp'1 h Γ,
    periodizedUpperPathLaw_map_upper (G := SquareTile n) enhanced hp hp'1 h Γ,
    periodizedUpperPathLaw_stationary (G := SquareTile n) enhanced hp hp'1 h Γ,
    fun _ hω => periodizedUpperPathLaw_ordered (G := SquareTile n) enhanced hp hp'1 h Γ hω⟩

/-- Strict stationary comparison on the actual square-grid tile. -/
theorem squareTileUpperCoupling_strict_openAt (n : ℕ) [NeZero n]
    (enhanced : Finset (SquareTileEdge n)) {p p' : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hp'1 : p' ≤ 1) (h : p < p')
    (Γ : SquareTileEdge n → Set (Finset (SquareTileEdge n)))
    {e : SquareTileEdge n} (he : e ∈ enhanced)
    (hpaths : ∀ γ ∈ Γ e, γ.Nonempty) :
    ((squareTileUpperCoupling n enhanced hp hp'1 h.le Γ).map
      (fun ω e => (ω e).1)).event (openAt e) <
    ((squareTileUpperCoupling n enhanced hp hp'1 h.le Γ).map
      (fun ω e => (ω e).2)).event (openAt e) := by
  exact periodizedUpperPathLaw_strict_openAt (G := SquareTile n)
    enhanced hp hp0 hp1 hp'1 h Γ he hpaths

/-- The nonempty-path certificate cannot be dropped: an empty admissible path
makes the path event certain and collapses the enhanced upper rate to `p`. -/
lemma upperProductParameters_eq_self_of_empty_path
    (enhanced : Finset E) {p p' : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (Γ : E → Set (Finset E)) {e : E} (he : e ∈ enhanced)
    (hempty : ∅ ∈ Γ e) :
    upperProductParameters enhanced p p' hp Γ e = p := by
  have hevent : {ω : Config E | SomePathOpen (Γ e) ω} = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro ω
    exact ⟨∅, hempty, by simp [OpenEdges]⟩
  have hprob : pathEventProbability p hp (Γ e) = 1 := by
    unfold pathEventProbability
    rw [hevent]
    simpa [FinProb.event] using
      (productLaw (fun _ : E => p) (fun _ => hp)).sum_mass
  simp only [upperProductParameters, he, ↓reduceIte]
  change enhancedUpper p p' (pathEventProbability p hp (Γ e)) = p
  rw [hprob]
  simp [enhancedUpper]

end FK.UpperProfilePeriodization

#print axioms FK.UpperProfilePeriodization.periodizedUpperPathLaw_map_lower
#print axioms FK.UpperProfilePeriodization.periodizedUpperPathLaw_map_upper
#print axioms FK.UpperProfilePeriodization.periodizedUpperPathLaw_stationary
#print axioms FK.UpperProfilePeriodization.periodizedUpperPathLaw_stochLe
#print axioms FK.UpperProfilePeriodization.periodizedUpperPathLaw_strict_openAt
#print axioms FK.UpperProfilePeriodization.no_stationary_unshifted_upper_of_rate_ne
#print axioms FK.UpperProfilePeriodization.squareTileUpperCoupling_spec
#print axioms FK.UpperProfilePeriodization.squareTileUpperCoupling_strict_openAt
#print axioms FK.UpperProfilePeriodization.upperProductParameters_eq_self_of_empty_path
