import FK.BBRProductBridgeObstruction

/-!
# Translation invariance of BBR one-point marginals

Finite-range measurability is proved directly for the membership cylinders
and then for the full enhancement map.  Both the whole enhanced law and its
one-point marginals are shown to be translation invariant.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical

namespace FK.BBRBridge

open BBR

/-- A finite box membership cylinder is measurable. -/
lemma measurableSet_membershipCylinder {d : ℕ} (Λ η : Finset (Site d)) :
    MeasurableSet {ω : Set (Site d) | ∀ x ∈ Λ, (x ∈ ω ↔ x ∈ η)} := by
  refine measurableSet_setOfPred.2 ?_
  fun_prop

/-- A predicate depending only on a fixed finite set is measurable. -/
lemma measurable_of_finite_support {d : ℕ} {φ : Set (Site d) → Prop}
    (F : Finset (Site d))
    (hφ : ∀ ω ω' : Set (Site d), (∀ x ∈ F, (x ∈ ω ↔ x ∈ ω')) → (φ ω ↔ φ ω')) :
    Measurable φ := by
  classical
  refine measurableSet_setOfPred.1 ?_
  have hset : {ω | φ ω} = ⋃ (S : Finset (Site d))
      (_ : S ∈ F.powerset.filter (fun S : Finset (Site d) ↦ φ (S : Set (Site d)))),
        {ω : Set (Site d) | ∀ x ∈ F, (x ∈ ω ↔ x ∈ S)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro hω
      refine ⟨F.filter (· ∈ ω), ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
      · exact (hφ ω _ (fun x hx ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, hx, true_and])).1 hω
      · intro x hx
        rw [Finset.mem_filter]
        exact (and_iff_right hx).symm
    · rintro ⟨S, ⟨-, hφS⟩, hω⟩
      exact (hφ ω S fun x hx ↦ by
        simp only [hω x hx, Finset.mem_coe]).2 hφS
  rw [hset]
  exact Finset.measurableSet_biUnion _ (fun S _ ↦ measurableSet_membershipCylinder F S)

/-- Membership of a site in a finite-range BBR enhancement is measurable. -/
lemma measurable_enhanced_mem {d : ℕ} (E0 : Set (Site d) → Set (Site d)) (rE : ℕ)
    (hE : HasRange E0 rE) (z : Site d) :
    Measurable (fun ωα : Set (Site d) × Set (Site d) ↦
      z ∈ enhanced E0 ωα.1 ωα.2) := by
  have hlocal : ∀ v : Site d,
      Measurable (fun ω : Set (Site d) ↦ z ∈ translate (E0 (translate ω (-v))) v) := by
    intro v
    refine measurable_of_finite_support (ball_finite v rE).toFinset (fun ω ω' hωω' ↦ ?_)
    have heq : E0 (translate ω (-v)) = E0 (translate ω' (-v)) := by
      refine hE.1 _ _ (Set.ext fun y ↦ ?_)
      simp only [Set.mem_inter_iff, mem_translate, sub_neg_eq_add]
      refine and_congr_left fun hy ↦ hωω' (y + v) ?_
      have hdist := dist1_add_right y 0 v
      rw [zero_add] at hdist
      rw [Set.Finite.mem_toFinset, mem_ball, hdist]
      exact hy
    rw [heq]
  simp only [enhanced, Set.mem_union, Set.mem_iUnion, exists_prop]
  refine Measurable.or ?_ (Measurable.exists fun v ↦ Measurable.and ?_ ?_)
  · exact (measurable_set_mem z).comp measurable_fst
  · exact (measurable_set_mem v).comp measurable_snd
  · exact (hlocal v).comp measurable_fst

/-- The full finite-range enhancement map is measurable on set configurations. -/
lemma measurable_enhanced {d : ℕ} (E0 : Set (Site d) → Set (Site d)) (rE : ℕ)
    (hE : HasRange E0 rE) :
    Measurable (fun ωα : Set (Site d) × Set (Site d) ↦ enhanced E0 ωα.1 ωα.2) := by
  rw [measurable_set_iff]
  exact measurable_enhanced_mem E0 rE hE

/-- The actual law of a BBR enhanced configuration. -/
noncomputable def enhancedLaw {d : ℕ} (E0 : Set (Site d) → Set (Site d))
    (p s : unitInterval) : Measure (Set (Site d)) :=
  Measure.map (fun ωα : Set (Site d) × Set (Site d) ↦ enhanced E0 ωα.1 ωα.2)
    (jointLaw d p s)

/-- The whole enhanced law is translation invariant, not merely its crossing
probabilities or one-point marginals. -/
theorem map_translate_enhancedLaw {d : ℕ} (E0 : Set (Site d) → Set (Site d))
    (rE : ℕ) (hE : HasRange E0 rE) (p s : unitInterval) (v : Site d) :
    Measure.map (fun A : Set (Site d) ↦ translate A v) (enhancedLaw E0 p s) =
      enhancedLaw E0 p s := by
  have he := measurable_enhanced E0 rE hE
  have ht := measurable_translate v
  have hj := measurable_jointTranslate v
  have hcov : (fun A : Set (Site d) ↦ translate A v) ∘
      (fun ωα : Set (Site d) × Set (Site d) ↦ enhanced E0 ωα.1 ωα.2) =
      (fun ωα : Set (Site d) × Set (Site d) ↦ enhanced E0 ωα.1 ωα.2) ∘
        jointTranslate v := by
    funext ωα
    rcases ωα with ⟨ω, α⟩
    exact (enhanced_jointTranslate E0 ω α v).symm
  unfold enhancedLaw
  rw [Measure.map_map ht he, hcov, ← Measure.map_map he hj,
    map_jointTranslate_jointLaw]

/-- The one-point marginal of BBR's enhanced joint configuration. -/
noncomputable def enhancedOnePoint {d : ℕ} (E0 : Set (Site d) → Set (Site d))
    (p s : unitInterval) (x : Site d) : ℝ≥0∞ :=
  jointLaw d p s {ωα | x ∈ enhanced E0 ωα.1 ωα.2}

/-- Translation covariance plus homogeneity makes every enhanced one-point
marginal independent of the site. -/
theorem enhancedOnePoint_translate {d : ℕ} (E0 : Set (Site d) → Set (Site d))
    (rE : ℕ) (hE : HasRange E0 rE) (p s : unitInterval) (x v : Site d) :
    enhancedOnePoint E0 p s (x + v) = enhancedOnePoint E0 p s x := by
  let A : Set (Set (Site d) × Set (Site d)) :=
    {ωα | x + v ∈ enhanced E0 ωα.1 ωα.2}
  have hA : MeasurableSet A := measurableSet_setOfPred.2
    (measurable_enhanced_mem E0 rE hE (x + v))
  have hmap := congrArg (fun μ : Measure (Set (Site d) × Set (Site d)) ↦ μ A)
    (map_jointTranslate_jointLaw p s v)
  rw [Measure.map_apply (measurable_jointTranslate v) hA] at hmap
  unfold enhancedOnePoint
  rw [← hmap]
  congr 1
  ext ωα
  rcases ωα with ⟨ω, α⟩
  change x + v ∈ enhanced E0 (translate ω v) (translate α v) ↔
    x ∈ enhanced E0 ω α
  rw [enhanced_jointTranslate, mem_translate]
  simp

/-- The one-point marginal at an arbitrary second site equals the one at zero. -/
theorem enhancedOnePoint_eq_origin {d : ℕ} (E0 : Set (Site d) → Set (Site d))
    (rE : ℕ) (hE : HasRange E0 rE) (p s : unitInterval) (x : Site d) :
    enhancedOnePoint E0 p s x = enhancedOnePoint E0 p s 0 := by
  simpa using enhancedOnePoint_translate E0 rE hE p s 0 x

/-- Any two enhanced one-point marginals coincide. -/
theorem enhancedOnePoint_eq {d : ℕ} (E0 : Set (Site d) → Set (Site d))
    (rE : ℕ) (hE : HasRange E0 rE) (p s : unitInterval) (x y : Site d) :
    enhancedOnePoint E0 p s x = enhancedOnePoint E0 p s y := by
  rw [enhancedOnePoint_eq_origin E0 rE hE p s x,
    enhancedOnePoint_eq_origin E0 rE hE p s y]

/-- The one-point marginal of an inhomogeneous set-Bernoulli product. -/
noncomputable def productOnePoint {E : Type*} (r : E → unitInterval) (x : E) : ℝ≥0∞ :=
  PercLib.Probability.prodBernoulli r {A | x ∈ A}

/-- Exact finite-cylinder probability for the inhomogeneous product law. -/
theorem productOnePoint_eq {E : Type*} (r : E → unitInterval) (x : E) :
    productOnePoint r x = ENNReal.ofReal (r x : ℝ) := by
  let μ := Measure.infinitePi fun i : E ↦ Ber(True, False, r i)
  let F : (E → Prop) → Set E := fun P ↦ {i | P i}
  have hF : Measurable F := measurable_setOfPred
  have hT : MeasurableSet ({True} : Set Prop) := MeasurableSpace.measurableSet_top
  calc
    productOnePoint r x = (Measure.map F μ) {A | x ∈ A} := by
      rw [productOnePoint, PercLib.Probability.prodBernoulli_eq_map]
    _ = μ (F ⁻¹' {A | x ∈ A}) := Measure.map_apply hF (measurableSet_mem x)
    _ = μ ((fun P : E → Prop ↦ P x) ⁻¹' {True}) := by
      congr 1
      ext P
      simp [F]
    _ = (Measure.map (fun P : E → Prop ↦ P x) μ) {True} := by
      rw [Measure.map_apply (measurable_pi_apply x) hT]
    _ = Ber(True, False, r x) {True} := by
      rw [Measure.infinitePi_map_eval]
    _ = ENNReal.ofReal (r x : ℝ) := by
      rw [bernoulliMeasure_apply _ hT]
      simp only [Set.mem_singleton_iff, ↓reduceIte]
      rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (r x).2.1]
      rfl

/-- Evaluating the whole enhanced law on a membership cylinder gives the
one-point marginal above. -/
theorem enhancedLaw_mem {d : ℕ} (E0 : Set (Site d) → Set (Site d)) (rE : ℕ)
    (hE : HasRange E0 rE) (p s : unitInterval) (x : Site d) :
    enhancedLaw E0 p s {A | x ∈ A} = enhancedOnePoint E0 p s x := by
  rw [enhancedLaw, Measure.map_apply (measurable_enhanced E0 rE hE) (measurableSet_mem x)]
  rfl

/-- Any literal whole-law representation implies equality of all one-point
marginals. -/
theorem enhancedOnePoint_eq_productOnePoint_of_law_eq {d : ℕ}
    (E0 : Set (Site d) → Set (Site d)) (rE : ℕ) (hE : HasRange E0 rE)
    (p s : unitInterval) (r : Site d → unitInterval)
    (hlaw : enhancedLaw E0 p s = PercLib.Probability.prodBernoulli r) (x : Site d) :
    enhancedOnePoint E0 p s x = productOnePoint r x := by
  rw [← enhancedLaw_mem E0 rE hE p s x, hlaw]
  rfl

end FK.BBRBridge
