import FK.WideCrossingSymmetry

/-!
# Uniform upper-contact square crossings at the self-dual rate

For an even-height public box, `UpperLeftCrossing` selects horizontal
crossings whose left-wall contact is in the upper half.  The lower-half event
is defined symmetrically.  Their union is the whole horizontal-crossing event,
and reflection in the horizontal midline exchanges their Bernoulli laws.
Ordinary-product FKG then gives the classical square-root bound.  At the
self-dual rate this yields a scale-uniform positive lower bound for the
selected event.  This is one probabilistic input to the lowest-crossing RSW
argument; it is not itself a hard-aspect RSW theorem.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.OrdinaryUpperLeftCrossing

open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.PrimalClosedDuality
open FK.PlaneTopology.BoxSeamBridge
open FK.OrdinarySelfDualCrossing
open FK.OrdinaryWideCrossingSymmetry
open FK.Configuration
open FK.BernoulliShift.SquareGrid
open FK.BurtonKeane.Automorphism

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A horizontal crossing of the `2*m`-high box whose left-wall contact lies
in the upper half `m ≤ y`. -/
def UpperLeftCrossing (ω : gridGraph.edgeSet → Bool) (k m : ℕ) : Prop :=
  ∃ u v : BVert k (2 * m), u ∈ leftWall k (2 * m) ∧
    (m : ℤ) ≤ u.1.2 ∧ v ∈ rightWall k (2 * m) ∧
    (primalGraph ω k (2 * m)).Reachable u v

/-- A horizontal crossing of the `2*m`-high box whose left-wall contact lies
in the lower half `y ≤ m`. -/
def LowerLeftCrossing (ω : gridGraph.edgeSet → Bool) (k m : ℕ) : Prop :=
  ∃ u v : BVert k (2 * m), u ∈ leftWall k (2 * m) ∧
    u.1.2 ≤ (m : ℤ) ∧ v ∈ rightWall k (2 * m) ∧
    (primalGraph ω k (2 * m)).Reachable u v

lemma upperLeftCrossing_subset {ω : gridGraph.edgeSet → Bool} {k m : ℕ}
    (h : UpperLeftCrossing ω k m) : PrimalOpenCrossing ω k (2 * m) := by
  obtain ⟨u, v, hu, _, hv, hw⟩ := h
  exact ⟨u, v, hu, hv, hw⟩

lemma lowerLeftCrossing_subset {ω : gridGraph.edgeSet → Bool} {k m : ℕ}
    (h : LowerLeftCrossing ω k m) : PrimalOpenCrossing ω k (2 * m) := by
  obtain ⟨u, v, hu, _, hv, hw⟩ := h
  exact ⟨u, v, hu, hv, hw⟩

/-- The upper/lower split is exhaustive, including the common midline. -/
theorem upper_or_lower_of_primalOpenCrossing {ω : gridGraph.edgeSet → Bool}
    {k m : ℕ} (h : PrimalOpenCrossing ω k (2 * m)) :
    UpperLeftCrossing ω k m ∨ LowerLeftCrossing ω k m := by
  obtain ⟨u, v, hu, hv, hw⟩ := h
  by_cases hm : (m : ℤ) ≤ u.1.2
  · exact Or.inl ⟨u, v, hu, hm, hv, hw⟩
  · exact Or.inr ⟨u, v, hu, by omega, hv, hw⟩

/-- The two selected events are literally a partition-by-contact (with a
possible midline overlap) of the ordinary crossing event. -/
theorem upper_union_lower (k m : ℕ) :
    {ω | UpperLeftCrossing ω k m} ∪ {ω | LowerLeftCrossing ω k m} =
      {ω | PrimalOpenCrossing ω k (2 * m)} := by
  ext ω
  constructor
  · rintro (h | h)
    exact upperLeftCrossing_subset h
    exact lowerLeftCrossing_subset h
  · exact upper_or_lower_of_primalOpenCrossing

lemma dependsOnCoordinates_upperLeftCrossing (k m : ℕ) :
    FKLimit.DependsOnCoordinates {ω | UpperLeftCrossing ω k m}
      (boxEdges k (2 * m)) := by
  intro ω η hωη
  change UpperLeftCrossing ω k m ↔ UpperLeftCrossing η k m
  unfold UpperLeftCrossing
  rw [primalGraph_congr_of_agree hωη]

lemma dependsOnCoordinates_lowerLeftCrossing (k m : ℕ) :
    FKLimit.DependsOnCoordinates {ω | LowerLeftCrossing ω k m}
      (boxEdges k (2 * m)) := by
  intro ω η hωη
  change LowerLeftCrossing ω k m ↔ LowerLeftCrossing η k m
  unfold LowerLeftCrossing
  rw [primalGraph_congr_of_agree hωη]

theorem measurableSet_upperLeftCrossing (k m : ℕ) :
    MeasurableSet {ω | UpperLeftCrossing ω k m} :=
  (dependsOnCoordinates_upperLeftCrossing k m).measurableSet

theorem measurableSet_lowerLeftCrossing (k m : ℕ) :
    MeasurableSet {ω | LowerLeftCrossing ω k m} :=
  (dependsOnCoordinates_lowerLeftCrossing k m).measurableSet

theorem isUpperSet_upperLeftCrossing (k m : ℕ) :
    IsUpperSet {ω | UpperLeftCrossing ω k m} := by
  intro ω η hωη h
  obtain ⟨u, v, hu, hm, hv, hw⟩ := h
  exact ⟨u, v, hu, hm, hv, hw.map (primalGraphMono hωη)⟩

theorem isUpperSet_lowerLeftCrossing (k m : ℕ) :
    IsUpperSet {ω | LowerLeftCrossing ω k m} := by
  intro ω η hωη h
  obtain ⟨u, v, hu, hm, hv, hw⟩ := h
  exact ⟨u, v, hu, hm, hv, hw.map (primalGraphMono hωη)⟩

/-- Reflection of the second lattice coordinate in the horizontal line
`y = c/2`. -/
def reflectHeightPoint (c : ℤ) (v : GridV) : GridV := (v.1, c - v.2)

/-- Horizontal-midline reflection as a square-grid automorphism. -/
def gridHeightReflectIso (c : ℤ) : gridGraph ≃g gridGraph where
  toEquiv :=
    { toFun := reflectHeightPoint c
      invFun := reflectHeightPoint c
      left_inv := by
        intro v
        apply Prod.ext <;> simp [reflectHeightPoint]
      right_inv := by
        intro v
        apply Prod.ext <;> simp [reflectHeightPoint] }
  map_rel_iff' := by
    intro p q
    rcases p with ⟨x, y⟩
    rcases q with ⟨u, v⟩
    change gridAdj (x, c - y) (u, c - v) ↔ gridAdj (x, y) (u, v)
    unfold gridAdj
    omega

/-- Pull back a bond configuration along horizontal-midline reflection. -/
def reflectHeightPrimal (c : ℤ) (ω : gridGraph.edgeSet → Bool) :
    gridGraph.edgeSet → Bool :=
  permConfig (gridHeightReflectIso c).symm ω

lemma bondOpen_reflectHeightPrimal_iff {c : ℤ} {ω : gridGraph.edgeSet → Bool}
    {p q : GridV} (hadj : gridAdj p q) :
    bondOpen (reflectHeightPrimal c ω) p q ↔
      bondOpen ω (reflectHeightPoint c p) (reflectHeightPoint c q) := by
  have hr : gridAdj (reflectHeightPoint c p) (reflectHeightPoint c q) :=
    (gridHeightReflectIso c).map_rel_iff.mpr hadj
  have he : (gridHeightReflectIso c).symm.mapEdgeSet
      (⟨s(p, q), hadj⟩ : gridGraph.edgeSet) =
      (⟨s(reflectHeightPoint c p, reflectHeightPoint c q), hr⟩ :
        gridGraph.edgeSet) := by
    apply Subtype.ext
    rfl
  rw [bondOpen_iff hadj, bondOpen_iff hr]
  change ω ((gridHeightReflectIso c).symm.mapEdgeSet
      (⟨s(p, q), hadj⟩ : gridGraph.edgeSet)) = true ↔ _
  rw [he]

/-- Adjacency-free form of reflected bond transport. -/
theorem bondOpen_reflectHeightPrimal (c : ℤ) (ω : gridGraph.edgeSet → Bool)
    (u v : GridV) :
    bondOpen (reflectHeightPrimal c ω) u v ↔
      bondOpen ω (reflectHeightPoint c u) (reflectHeightPoint c v) := by
  constructor
  · intro hbo
    have h : gridAdj u v := by
      obtain ⟨h, -⟩ := hbo
      exact h
    exact (bondOpen_reflectHeightPrimal_iff h).mp hbo
  · intro hbo
    have hr : gridAdj (reflectHeightPoint c u) (reflectHeightPoint c v) := by
      obtain ⟨hr, -⟩ := hbo
      exact hr
    have h : gridAdj u v := (gridHeightReflectIso c).map_rel_iff.mp hr
    exact (bondOpen_reflectHeightPrimal_iff h).mpr hbo

/-- Reflection of a box vertex about the horizontal midline. -/
def reflectHeightBoxVertex (k m : ℕ) (v : BVert k (2 * m)) :
    BVert k (2 * m) where
  val := reflectHeightPoint (2 * (m : ℤ)) v.1
  property := by
    have hv := v.2
    simp only [inBox, reflectHeightPoint] at hv ⊢
    omega

lemma reflectHeightBoxVertex_reflectHeightBoxVertex {k m : ℕ}
    (v : BVert k (2 * m)) :
    reflectHeightBoxVertex k m (reflectHeightBoxVertex k m v) = v := by
  apply Subtype.ext
  apply Prod.ext <;> simp [reflectHeightBoxVertex, reflectHeightPoint]

/-- The mirrored finite open-box graph, as a genuine graph isomorphism. -/
def reflectHeightBoxIso (ω : gridGraph.edgeSet → Bool) (k m : ℕ) :
    primalGraph (reflectHeightPrimal (2 * (m : ℤ)) ω) k (2 * m) ≃g
      primalGraph ω k (2 * m) where
  toEquiv :=
    { toFun := reflectHeightBoxVertex k m
      invFun := reflectHeightBoxVertex k m
      left_inv := reflectHeightBoxVertex_reflectHeightBoxVertex
      right_inv := reflectHeightBoxVertex_reflectHeightBoxVertex }
  map_rel_iff' := by
    intro u v
    exact (bondOpen_reflectHeightPrimal (2 * (m : ℤ)) ω u.1 v.1).symm

lemma reflectHeightBoxVertex_left {k m : ℕ} {v : BVert k (2 * m)}
    (hv : v ∈ leftWall k (2 * m)) :
    reflectHeightBoxVertex k m v ∈ leftWall k (2 * m) := by
  exact hv

lemma reflectHeightBoxVertex_right {k m : ℕ} {v : BVert k (2 * m)}
    (hv : v ∈ rightWall k (2 * m)) :
    reflectHeightBoxVertex k m v ∈ rightWall k (2 * m) := by
  exact hv

/-- Midline reflection exchanges the upper and lower selected events. -/
theorem upperLeftCrossing_reflectHeightPrimal_iff {ω : gridGraph.edgeSet → Bool}
    (k m : ℕ) :
    UpperLeftCrossing (reflectHeightPrimal (2 * (m : ℤ)) ω) k m ↔
      LowerLeftCrossing ω k m := by
  constructor
  · rintro ⟨u, v, hu, hm, hv, hw⟩
    refine ⟨reflectHeightBoxVertex k m u, reflectHeightBoxVertex k m v,
      reflectHeightBoxVertex_left hu, ?_, reflectHeightBoxVertex_right hv,
      hw.map (reflectHeightBoxIso ω k m).toHom⟩
    change (2 : ℤ) * (m : ℤ) - u.1.2 ≤ (m : ℤ)
    omega
  · rintro ⟨u, v, hu, hm, hv, hw⟩
    refine ⟨reflectHeightBoxVertex k m u, reflectHeightBoxVertex k m v,
      reflectHeightBoxVertex_left hu, ?_, reflectHeightBoxVertex_right hv, ?_⟩
    · change (m : ℤ) ≤ (2 : ℤ) * (m : ℤ) - u.1.2
      omega
    · change (primalGraph (reflectHeightPrimal (2 * (m : ℤ)) ω) k
        (2 * m)).Reachable ((reflectHeightBoxIso ω k m).symm u)
        ((reflectHeightBoxIso ω k m).symm v)
      exact hw.map (reflectHeightBoxIso ω k m).symm.toHom

/-- Homogeneous Bernoulli percolation gives the upper and lower selected
crossings exactly the same mass. -/
theorem measure_upperLeftCrossing_eq_lower (p : unitInterval) (k m : ℕ) :
    (percolation gridGraph p) {ω | UpperLeftCrossing ω k m} =
      (percolation gridGraph p) {ω | LowerLeftCrossing ω k m} := by
  have hmp : MeasurePreserving (reflectHeightPrimal (2 * (m : ℤ)))
      (percolation gridGraph p) (percolation gridGraph p) := by
    exact measurePreserving_permConfig_percolation p
      (gridHeightReflectIso (2 * (m : ℤ))).symm
  have hpre : (reflectHeightPrimal (2 * (m : ℤ))) ⁻¹'
      {ω | UpperLeftCrossing ω k m} = {ω | LowerLeftCrossing ω k m} := by
    ext ω
    exact upperLeftCrossing_reflectHeightPrimal_iff k m
  have h := hmp.measure_preimage (measurableSet_upperLeftCrossing k m).nullMeasurableSet
  rw [hpre] at h
  exact h.symm

/-- Real-probability square-root trick for two equal-mass events satisfying
FKG.  The proof uses only the union/intersection identity and elementary
algebra; in particular, no decreasing-event extension of FKG is assumed. -/
theorem one_sub_sqrt_le_of_fkg_real {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A B : Set Ω}
    (hB : MeasurableSet B) (hfkg : μ A * μ B ≤ μ (A ∩ B))
    (heq : μ A = μ B) :
    1 - Real.sqrt (1 - (μ (A ∪ B)).toReal) ≤ (μ A).toReal := by
  have hfkgReal : (μ A).toReal * (μ B).toReal ≤ (μ (A ∩ B)).toReal := by
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hfkg
  have hunion : (μ (A ∪ B)).toReal + (μ (A ∩ B)).toReal =
      (μ A).toReal + (μ B).toReal := by
    have h := measure_union_add_inter (μ := μ) A hB
    have hr := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hr
    exact hr
  rw [← heq] at hfkgReal hunion
  have hcomp : (1 - (μ A).toReal) * (1 - (μ A).toReal) ≤
      1 - (μ (A ∪ B)).toReal := by
    nlinarith
  have ha1 : (μ A).toReal ≤ 1 := by
    simpa only [Measure.real] using (measureReal_le_one (μ := μ) (s := A))
  have hsquare : (1 - (μ A).toReal) ^ 2 ≤
      1 - (μ (A ∪ B)).toReal := by
    nlinarith
  have hroot : 1 - (μ A).toReal ≤ Real.sqrt (1 - (μ (A ∪ B)).toReal) := by
    have h := Real.sqrt_le_sqrt hsquare
    rwa [Real.sqrt_sq (by linarith : 0 ≤ 1 - (μ A).toReal)] at h
  linarith

/-- The actual selected square crossings obey the square-root bound in terms
of the ordinary horizontal-crossing probability. -/
theorem one_sub_sqrt_le_upperLeftCrossing_real (p : unitInterval) (k m : ℕ) :
    1 - Real.sqrt (1 -
      ((percolation gridGraph p) {ω | PrimalOpenCrossing ω k (2 * m)}).toReal) ≤
    ((percolation gridGraph p) {ω | UpperLeftCrossing ω k m}).toReal := by
  have h := one_sub_sqrt_le_of_fkg_real (percolation gridGraph p)
    (measurableSet_lowerLeftCrossing k m)
    (mul_le_inter_percolation p
      (measurableSet_upperLeftCrossing k m) (isUpperSet_upperLeftCrossing k m)
      (measurableSet_lowerLeftCrossing k m) (isUpperSet_lowerLeftCrossing k m))
    (measure_upperLeftCrossing_eq_lower p k m)
  rwa [upper_union_lower] at h

/-- At the self-dual rate, every even-scale square has upper-half left-contact
crossing real probability at least `1 - sqrt (1/2)`.  The bound is independent
of `m`; it concerns this selected event, not a wide rectangle. -/
theorem selfdual_one_sub_sqrt_half_le_upperLeftCrossing_real {m : ℕ}
    (hm : 0 < m) :
    1 - Real.sqrt (1 / 2 : ℝ) ≤
      ((percolation gridGraph halfRate)
        {ω | UpperLeftCrossing ω (2 * m) m}).toReal := by
  have h := one_sub_sqrt_le_upperLeftCrossing_real halfRate (2 * m) m
  have hc := FK.OrdinarySelfDualCrossing.primalCrossing_mass_ge_half
    (n := 2 * m) (by omega)
  have hcReal : (1 / 2 : ℝ) ≤
      ((percolation gridGraph halfRate)
        {ω | PrimalOpenCrossing ω (2 * m) (2 * m)}).toReal := by
    have hr := ENNReal.toReal_mono (measure_ne_top _ _) hc
    norm_num at hr ⊢
    exact hr
  have hu1 : ((percolation gridGraph halfRate)
      {ω | PrimalOpenCrossing ω (2 * m) (2 * m)}).toReal ≤ 1 := by
    simpa only [Measure.real] using
      (measureReal_le_one (μ := percolation gridGraph halfRate)
        (s := {ω | PrimalOpenCrossing ω (2 * m) (2 * m)}))
  have hsqrt : Real.sqrt (1 -
      ((percolation gridGraph halfRate)
        {ω | PrimalOpenCrossing ω (2 * m) (2 * m)}).toReal) ≤
      Real.sqrt (1 / 2 : ℝ) := by
    exact Real.sqrt_le_sqrt (by linarith)
  linarith

/-- The same uniform bound holds for lower-half left contacts. -/
theorem selfdual_one_sub_sqrt_half_le_lowerLeftCrossing_real {m : ℕ}
    (hm : 0 < m) :
    1 - Real.sqrt (1 / 2 : ℝ) ≤
      ((percolation gridGraph halfRate)
        {ω | LowerLeftCrossing ω (2 * m) m}).toReal := by
  rw [← measure_upperLeftCrossing_eq_lower halfRate (2 * m) m]
  exact selfdual_one_sub_sqrt_half_le_upperLeftCrossing_real hm

/-- An explicit rational, scale-uniform lower bound for upper-half left
contacts at the self-dual rate. -/
theorem selfdual_one_div_four_le_upperLeftCrossing_real {m : ℕ} (hm : 0 < m) :
    (1 / 4 : ℝ) ≤
      ((percolation gridGraph halfRate)
        {ω | UpperLeftCrossing ω (2 * m) m}).toReal := by
  have h := selfdual_one_sub_sqrt_half_le_upperLeftCrossing_real hm
  have hs : Real.sqrt (1 / 2 : ℝ) < 3 / 4 := by
    apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 4)).2
    norm_num
  linarith

/-- The explicit rational bound also holds for lower-half left contacts. -/
theorem selfdual_one_div_four_le_lowerLeftCrossing_real {m : ℕ} (hm : 0 < m) :
    (1 / 4 : ℝ) ≤
      ((percolation gridGraph halfRate)
        {ω | LowerLeftCrossing ω (2 * m) m}).toReal := by
  rw [← measure_upperLeftCrossing_eq_lower halfRate (2 * m) m]
  exact selfdual_one_div_four_le_upperLeftCrossing_real hm

end

end FK.OrdinaryUpperLeftCrossing

#print axioms FK.OrdinaryUpperLeftCrossing.upper_union_lower
#print axioms FK.OrdinaryUpperLeftCrossing.measurableSet_upperLeftCrossing
#print axioms FK.OrdinaryUpperLeftCrossing.measurableSet_lowerLeftCrossing
#print axioms FK.OrdinaryUpperLeftCrossing.upperLeftCrossing_reflectHeightPrimal_iff
#print axioms FK.OrdinaryUpperLeftCrossing.measure_upperLeftCrossing_eq_lower
#print axioms FK.OrdinaryUpperLeftCrossing.one_sub_sqrt_le_of_fkg_real
#print axioms FK.OrdinaryUpperLeftCrossing.one_sub_sqrt_le_upperLeftCrossing_real
#print axioms FK.OrdinaryUpperLeftCrossing.selfdual_one_sub_sqrt_half_le_upperLeftCrossing_real
#print axioms FK.OrdinaryUpperLeftCrossing.selfdual_one_sub_sqrt_half_le_lowerLeftCrossing_real
#print axioms FK.OrdinaryUpperLeftCrossing.selfdual_one_div_four_le_upperLeftCrossing_real
#print axioms FK.OrdinaryUpperLeftCrossing.selfdual_one_div_four_le_lowerLeftCrossing_real
