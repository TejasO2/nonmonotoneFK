import FK.WideCrossingSymmetry

/-!
# A connected four-wall crossing event in ordinary critical percolation

The self-dual square estimate and FKG separately control a horizontal and a
vertical crossing.  This file uses the actual `CellChain` junction theorem to
strengthen their conjunction: one open component has a centre with open paths
to all four walls.  The resulting critical lower bound is uniform in the box
scale and is transported to every integer translate.

No vertex-disjointness of the four paths, wide-rectangle RSW estimate, infinite
arm, or percolation statement is asserted.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.OrdinaryFourWallContact

open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.PrimalClosedDuality
open FK.PlaneTopology.BoxSeamBridge
open FK.OrdinarySelfDualCrossing
open FK.OrdinaryWideCrossingSymmetry
open FK.Configuration
open FK.BernoulliShift.SquareGrid
open FK.PlaneTopology.HarrisContactCollision

noncomputable section

/-- One open component meets all four walls, with a common vertex `z` from
which there are open paths to the left, right, bottom, and top walls.  The
paths need not be vertex-disjoint away from `z`. -/
def FourWallContact (ω : gridGraph.edgeSet → Bool) (k n : ℕ) : Prop :=
  ∃ z l r b t : BVert k n,
    l ∈ leftWall k n ∧ r ∈ rightWall k n ∧
    b ∈ bottomWall k n ∧ t ∈ topWall k n ∧
    (primalGraph ω k n).Reachable z l ∧
    (primalGraph ω k n).Reachable z r ∧
    (primalGraph ω k n).Reachable z b ∧
    (primalGraph ω k n).Reachable z t

/-- The common-contact event is exactly the conjunction of the public
horizontal and vertical crossing events.  The hard direction is the public
box-crossing junction, not an assumed planar intersection property. -/
theorem fourWallContact_iff {ω : gridGraph.edgeSet → Bool} {k n : ℕ} :
    FourWallContact ω k n ↔
      PrimalOpenCrossing ω k n ∧ PrimalVerticalCrossing ω k n := by
  constructor
  · rintro ⟨z, l, r, b, t, hl, hr, hb, ht, hzl, hzr, hzb, hzt⟩
    constructor
    · exact ⟨l, r, hl, hr, hzl.symm.trans hzr⟩
    · exact ⟨b, t, hb, ht, hzb.symm.trans hzt⟩
  · rintro ⟨hH, hV⟩
    obtain ⟨l, r, hl, hr, ⟨H⟩⟩ := hH
    obtain ⟨b, t, hb, ht, ⟨V⟩⟩ := hV
    obtain ⟨z, hzH, hzV⟩ := exists_common_vertex_of_horizontal_vertical
      hl hr hb ht H V
    refine ⟨z, l, r, b, t, hl, hr, hb, ht, ?_, ?_, ?_, ?_⟩
    · apply SimpleGraph.Reachable.symm
      exact ⟨H.takeUntil z hzH⟩
    · exact ⟨H.dropUntil z hzH⟩
    · apply SimpleGraph.Reachable.symm
      exact ⟨V.takeUntil z hzV⟩
    · exact ⟨V.dropUntil z hzV⟩

/-- Set version of `fourWallContact_iff`. -/
theorem fourWallContact_set_eq (k n : ℕ) :
    {ω | FourWallContact ω k n} =
      {ω | PrimalOpenCrossing ω k n} ∩
        {ω | PrimalVerticalCrossing ω k n} := by
  ext ω
  exact fourWallContact_iff

/-- Four-wall contact is finite-cylinder measurable. -/
theorem measurableSet_fourWallContact (k n : ℕ) :
    MeasurableSet {ω | FourWallContact ω k n} := by
  rw [fourWallContact_set_eq]
  exact (measurableSet_primalOpenCrossing k n).inter
    (measurableSet_primalVerticalCrossing k n)

/-- Adding open bonds preserves common four-wall contact. -/
theorem fourWallContact_mono_config {k n : ℕ}
    {ω η : gridGraph.edgeSet → Bool} (hωη : ω ≤ η)
    (h : FourWallContact ω k n) : FourWallContact η k n := by
  rw [fourWallContact_iff] at h ⊢
  exact ⟨primalOpenCrossing_mono_config hωη h.1,
    primalVerticalCrossing_mono_config hωη h.2⟩

/-- Four-wall contact is an increasing event. -/
theorem isUpperSet_fourWallContact (k n : ℕ) :
    IsUpperSet {ω | FourWallContact ω k n} := by
  intro ω η hωη hω
  exact fourWallContact_mono_config hωη hω

/-- FKG for ordinary bond percolation, expressed for the common-component
four-wall event. -/
theorem measure_horizontal_mul_vertical_le_fourWallContact
    (p : unitInterval) (k n : ℕ) :
    (percolation gridGraph p) {ω | PrimalOpenCrossing ω k n} *
        (percolation gridGraph p) {ω | PrimalVerticalCrossing ω k n} ≤
      (percolation gridGraph p) {ω | FourWallContact ω k n} := by
  rw [fourWallContact_set_eq]
  exact mul_le_inter_primalOpenVerticalCrossing p k n k n

/-- A scale-uniform critical lower bound on connected four-wall contact in
near-square public rectangles.  The two inequalities `k ≤ n` and `n ≤ k + 2`
are exactly the hypotheses of the public horizontal and transposed-vertical
long-orientation estimates. -/
theorem one_div_four_le_fourWallContact_mass_nearSquare {k n : ℕ}
    (hk : 0 < k) (hn : 1 < n) (hkn : k ≤ n) (hnk : n ≤ k + 2) :
    (1 / 4 : ℝ≥0∞) ≤
      (percolation gridGraph halfRate)
        {ω | FourWallContact ω k n} := by
  calc
    (1 / 4 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) := by
      simp only [one_div]
      rw [← ENNReal.mul_inv (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
        (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ∞))]
      norm_num
    _ ≤ (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω k n} *
        (percolation gridGraph halfRate) {ω | PrimalVerticalCrossing ω k n} := by
      gcongr
      · exact FK.OrdinaryRectangleSelfDualCrossing.primalCrossing_mass_ge_half_of_le_height
          hk hkn
      · exact verticalCrossing_mass_ge_half hn (by omega)
    _ ≤ _ := measure_horizontal_mul_vertical_le_fourWallContact halfRate k n

/-- Square specialization of the near-square estimate.  At scale `n` the
horizontal dimensions are `0, ..., n+1` and the vertical dimensions are
`0, ..., n`. -/
theorem one_div_four_le_fourWallContact_mass {n : ℕ} (hn : 2 ≤ n) :
    (1 / 4 : ℝ≥0∞) ≤
      (percolation gridGraph halfRate)
        {ω | FourWallContact ω n n} := by
  exact one_div_four_le_fourWallContact_mass_nearSquare
    (by omega) (by omega) (by omega) (by omega)

/-- In particular, the common four-wall contact event has positive critical
mass at every scale at least two. -/
theorem fourWallContact_mass_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (percolation gridGraph halfRate)
      {ω | FourWallContact ω n n} := by
  exact (by norm_num : (0 : ℝ≥0∞) < 1 / 4).trans_le
    (one_div_four_le_fourWallContact_mass hn)

/-- Four-wall contact in a public rectangle translated by an arbitrary integer
lattice vector. -/
def ShiftedFourWallContact (a : GridV) (k n : ℕ)
    (ω : gridGraph.edgeSet → Bool) : Prop :=
  FourWallContact (backPrimal a ω) k n

/-- Ordinary bond percolation is invariant under every integer translation of
the common four-wall contact event. -/
theorem measure_shiftedFourWallContact (a : GridV) (k n : ℕ)
    (p : unitInterval) :
    (percolation gridGraph p) {ω | ShiftedFourWallContact a k n ω} =
      (percolation gridGraph p) {ω | FourWallContact ω k n} := by
  have hmp : MeasurePreserving (backPrimal a)
      (percolation gridGraph p) (percolation gridGraph p) := by
    rw [backPrimal_eq_permConfig_apply]
    exact measurePreserving_permConfig_gridTranslation p (-a)
  change (percolation gridGraph p)
    (backPrimal a ⁻¹' {ω | FourWallContact ω k n}) = _
  exact hmp.measure_preimage (measurableSet_fourWallContact k n).nullMeasurableSet

/-- The near-square critical four-wall estimate holds at every integer origin,
not only in the public origin box. -/
theorem one_div_four_le_shiftedFourWallContact_mass_nearSquare
    (a : GridV) {k n : ℕ} (hk : 0 < k) (hn : 1 < n)
    (hkn : k ≤ n) (hnk : n ≤ k + 2) :
    (1 / 4 : ℝ≥0∞) ≤
      (percolation gridGraph halfRate)
        {ω | ShiftedFourWallContact a k n ω} := by
  rw [measure_shiftedFourWallContact]
  exact one_div_four_le_fourWallContact_mass_nearSquare hk hn hkn hnk

/-- Square translated specialization. -/
theorem one_div_four_le_shiftedFourWallContact_mass
    (a : GridV) {n : ℕ} (hn : 2 ≤ n) :
    (1 / 4 : ℝ≥0∞) ≤
      (percolation gridGraph halfRate)
        {ω | ShiftedFourWallContact a n n ω} := by
  exact one_div_four_le_shiftedFourWallContact_mass_nearSquare
    a (by omega) (by omega) (by omega) (by omega)

end

end FK.OrdinaryFourWallContact

#print axioms FK.OrdinaryFourWallContact.fourWallContact_iff
#print axioms FK.OrdinaryFourWallContact.measurableSet_fourWallContact
#print axioms FK.OrdinaryFourWallContact.isUpperSet_fourWallContact
#print axioms FK.OrdinaryFourWallContact.measure_horizontal_mul_vertical_le_fourWallContact
#print axioms FK.OrdinaryFourWallContact.one_div_four_le_fourWallContact_mass_nearSquare
#print axioms FK.OrdinaryFourWallContact.one_div_four_le_fourWallContact_mass
#print axioms FK.OrdinaryFourWallContact.measure_shiftedFourWallContact
#print axioms FK.OrdinaryFourWallContact.one_div_four_le_shiftedFourWallContact_mass_nearSquare
#print axioms FK.OrdinaryFourWallContact.one_div_four_le_shiftedFourWallContact_mass
