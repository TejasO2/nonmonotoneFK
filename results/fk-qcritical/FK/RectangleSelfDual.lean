import FK.SelfDualCrossing

/-!
# Quarter-turn duality for arbitrary finite grid rectangles

The public `FK.SelfDualCrossing` theorem transports a closed-cell crossing of
`DualBoxCrossing ω n n` to an open primal crossing of the same square box.
Nothing in the planar construction actually requires the two dimensions to
agree.  This file records the general statement: a closed-cell crossing of the
swapped cell box `DualBoxCrossing ω n k` becomes an open left--right crossing
of `PrimalOpenCrossing (selfDualConfig k ω) k n`.

The resulting mass inequality is
`1 ≤ P_p(Cross_{n,k}) + P_{1-p}(Cross_{k,n})`.  At `p = 1/2` it bounds the
sum of the two rectangle crossing probabilities.  This is not the hard-aspect
RSW estimate: it does not give a positive lower bound for a horizontal crossing
of a wide rectangle.  We separately state the unconditional long-orientation
bound obtained by embedding the square crossing into a taller rectangle.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.OrdinaryRectangleSelfDualCrossing

open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.PrimalClosedDuality
open FK.PlaneTopology.BoxSeamBridge
open FK.PlaneTopology.GridBoxCrossing
open FK.PlaneTopology.GridCofinalCrossing
open FK.PlaneTopology.GridDualConfigBridge
open FK.OrdinarySelfDualCrossing
open FK.Configuration

noncomputable section

/-- The dual cell attached to a vertex of a `k × n` primal rectangle.  Its cell
box has the swapped dimensions `n × k`. -/
noncomputable def rectCellOfBox (k n : ℕ) (v : BVert k n) : DCell n k :=
  ⟨rotateVertex k v.1, by
    have hv := v.2
    simp only [inBox] at hv
    simp only [inCellBox, rotateVertex]
    omega⟩

/-- The primal vertex attached by the inverse quarter-turn to a cell of the
swapped rectangle. -/
noncomputable def rectBoxOfCell (k n : ℕ) (f : DCell n k) : BVert k n :=
  ⟨unrotateVertex k f.1, by
    have hf := f.2
    simp only [inCellBox] at hf
    simp only [inBox, unrotateVertex]
    omega⟩

@[simp] lemma rotateVertex_rectBoxOfCell (k n : ℕ) (f : DCell n k) :
    rotateVertex k (rectBoxOfCell k n f).1 = f.1 := by
  exact (rotationIso k).apply_symm_apply f.1

@[simp] lemma unrotateVertex_rectCellOfBox (k n : ℕ) (v : BVert k n) :
    unrotateVertex k (rectCellOfBox k n v).1 = v.1 := by
  exact (rotationIso k).symm_apply_apply v.1

@[simp] lemma rectBoxOfCell_rectCellOfBox (k n : ℕ) (v : BVert k n) :
    rectBoxOfCell k n (rectCellOfBox k n v) = v := by
  apply Subtype.ext
  exact unrotateVertex_rectCellOfBox k n v

@[simp] lemma rectCellOfBox_rectBoxOfCell (k n : ℕ) (f : DCell n k) :
    rectCellOfBox k n (rectBoxOfCell k n f) = f := by
  apply Subtype.ext
  exact rotateVertex_rectBoxOfCell k n f

/-- An honest closed-cell step in the swapped box becomes an open primal step
after complementation and the inverse quarter-turn. -/
lemma bondOpen_rectBoxOfCell_of_DCellStep {k n : ℕ}
    {ω : gridGraph.edgeSet → Bool} {f g : DCell n k}
    (h : DCellStep ω n k f g) :
    bondOpen (selfDualConfig k ω)
      (rectBoxOfCell k n f).1 (rectBoxOfCell k n g).1 := by
  have hc := DCellStep_cellClosedAdj h
  have hadj : gridAdj (rectBoxOfCell k n f).1 (rectBoxOfCell k n g).1 := by
    apply (rotateVertex_adj k).mp
    simpa only [rotateVertex_rectBoxOfCell] using gridAdj_of_cellClosedAdj hc
  apply (bondOpen_selfDual_iff k hadj).mpr
  simpa only [rotateVertex_rectBoxOfCell] using hc

/-- The inverse quarter-turn as a graph homomorphism from the swapped closed
cell box to the primal open rectangle. -/
noncomputable def rotatedRectCellHom (k n : ℕ) (ω : gridGraph.edgeSet → Bool) :
    dCellGraph ω n k →g primalGraph (selfDualConfig k ω) k n where
  toFun := rectBoxOfCell k n
  map_rel' := fun h => bondOpen_rectBoxOfCell_of_DCellStep h

/-- **General rectangle transport.**  A closed bottom-to-top cell crossing of
the `n × k` cell box maps to an open left-to-right crossing of the `k × n`
primal box. -/
theorem primalOpenCrossing_selfDual_of_dualRectangleCrossing {k n : ℕ}
    {ω : gridGraph.edgeSet → Bool} (h : DualBoxCrossing ω n k) :
    PrimalOpenCrossing (selfDualConfig k ω) k n := by
  obtain ⟨f, g, hf, hg, ⟨w⟩⟩ := h
  refine ⟨rectBoxOfCell k n g, rectBoxOfCell k n f, ?_, ?_, ?_⟩
  · change ((k : ℤ) - g.1.2) = 0
    omega
  · change ((k : ℤ) - f.1.2) = (k : ℤ) + 1
    omega
  · exact ⟨(w.map (rotatedRectCellHom k n ω)).reverse⟩

/-- The swapped dual crossing event is contained in the rotated preimage of
the primal rectangle crossing event. -/
lemma dualRectangleCrossing_subset_preimage_selfDual (k n : ℕ) :
    {ω : gridGraph.edgeSet → Bool | DualBoxCrossing ω n k} ⊆
      (selfDualMeasurableEquiv k) ⁻¹'
        {ω | PrimalOpenCrossing ω k n} := by
  intro ω hω
  change PrimalOpenCrossing (selfDualConfig k ω) k n
  exact primalOpenCrossing_selfDual_of_dualRectangleCrossing hω

/-- Bernoulli transport of the general rectangle comparison. -/
theorem measure_dualRectangleCrossing_le_primal (k n : ℕ) (p : unitInterval) :
    (percolation gridGraph p) {ω | DualBoxCrossing ω n k} ≤
      (percolation gridGraph (σ p)) {ω | PrimalOpenCrossing ω k n} := by
  calc
    (percolation gridGraph p) {ω | DualBoxCrossing ω n k} ≤
        (percolation gridGraph p)
          ((selfDualMeasurableEquiv k) ⁻¹'
            {ω | PrimalOpenCrossing ω k n}) :=
      measure_mono (dualRectangleCrossing_subset_preimage_selfDual k n)
    _ = Measure.map (selfDualMeasurableEquiv k) (percolation gridGraph p)
          {ω | PrimalOpenCrossing ω k n} :=
      (Measure.map_apply (selfDualMeasurableEquiv k).measurable
        (measurableSet_primalOpenCrossing k n)).symm
    _ = (percolation gridGraph (σ p)) {ω | PrimalOpenCrossing ω k n} := by
      change Measure.map (selfDualMeasurableEquiv k)
        (bernoulliProduct (fun _ : gridGraph.edgeSet => p)) _ = _
      rw [map_selfDual_bernoulliProduct]
      rfl

/-- The public planar XOR duality, written for arbitrary rectangle dimensions. -/
lemma dualRectangleCrossing_event_eq_compl {k n : ℕ} (hn : 0 < n) :
    {ω : gridGraph.edgeSet → Bool | DualBoxCrossing ω k n} =
      {ω | PrimalOpenCrossing ω k n}ᶜ := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
  exact (primalOpenCrossing_iff_no_dualBoxCrossing hn).not_left.symm

/-- **General rectangle self-duality inequality.**  The two occurrences of the
primal crossing event have swapped dimensions and complementary Bernoulli
parameters. -/
theorem one_le_swapped_primal_mass_add_dualRate_primal_mass {k n : ℕ}
    (hk : 0 < k) (p : unitInterval) :
    (1 : ℝ≥0∞) ≤
      (percolation gridGraph p) {ω | PrimalOpenCrossing ω n k} +
        (percolation gridGraph (σ p)) {ω | PrimalOpenCrossing ω k n} := by
  have htotal :
      (percolation gridGraph p) {ω | PrimalOpenCrossing ω n k} +
        (percolation gridGraph p) {ω | DualBoxCrossing ω n k} = 1 := by
    rw [dualRectangleCrossing_event_eq_compl hk]
    exact prob_add_prob_compl (measurableSet_primalOpenCrossing n k)
  calc
    (1 : ℝ≥0∞) =
        (percolation gridGraph p) {ω | PrimalOpenCrossing ω n k} +
          (percolation gridGraph p) {ω | DualBoxCrossing ω n k} := htotal.symm
    _ ≤ (percolation gridGraph p) {ω | PrimalOpenCrossing ω n k} +
          (percolation gridGraph (σ p)) {ω | PrimalOpenCrossing ω k n} :=
      add_le_add le_rfl (measure_dualRectangleCrossing_le_primal k n p)

/-- At the self-dual parameter, the crossing probabilities of a rectangle and
of its swapped rectangle have sum at least one. -/
theorem one_le_swapped_primal_mass_add_primal_mass_half {k n : ℕ}
    (hk : 0 < k) :
    (1 : ℝ≥0∞) ≤
      (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω n k} +
        (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω k n} := by
  simpa only [symm_halfRate] using
    (one_le_swapped_primal_mass_add_dualRate_primal_mass hk halfRate)

/-- Every square crossing is also a crossing of any taller rectangle of the
same width. -/
lemma primalCrossing_subset_of_le_height {k n : ℕ} (hkn : k ≤ n) :
    {ω : gridGraph.edgeSet → Bool | PrimalOpenCrossing ω k k} ⊆
      {ω | PrimalOpenCrossing ω k n} := by
  intro ω hω
  exact primalOpenCrossing_mono hkn hω

/-- **Unconditional long-orientation rectangle bound at `p = 1/2`.**  This is
an inclusion bound, not an RSW amplification and not a hard-orientation bound
for a wide rectangle. -/
theorem primalCrossing_mass_ge_half_of_le_height {k n : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) :
    (1 / 2 : ℝ≥0∞) ≤
      (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω k n} := by
  exact (primalCrossing_mass_ge_half hk).trans
    (measure_mono (primalCrossing_subset_of_le_height hkn))

/-- A concrete family of genuinely non-square boxes, with height twice the
square parameter, has uniform critical horizontal crossing probability at
least one half. -/
theorem primalCrossing_mass_ge_half_doubleHeight {k : ℕ} (hk : 0 < k) :
    (1 / 2 : ℝ≥0∞) ≤
      (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω k (2 * k)} := by
  exact primalCrossing_mass_ge_half_of_le_height hk (by omega)

end

end FK.OrdinaryRectangleSelfDualCrossing

#print axioms FK.OrdinaryRectangleSelfDualCrossing.primalOpenCrossing_selfDual_of_dualRectangleCrossing
#print axioms FK.OrdinaryRectangleSelfDualCrossing.measure_dualRectangleCrossing_le_primal
#print axioms FK.OrdinaryRectangleSelfDualCrossing.one_le_swapped_primal_mass_add_dualRate_primal_mass
#print axioms FK.OrdinaryRectangleSelfDualCrossing.one_le_swapped_primal_mass_add_primal_mass_half
#print axioms FK.OrdinaryRectangleSelfDualCrossing.primalCrossing_mass_ge_half_of_le_height
#print axioms FK.OrdinaryRectangleSelfDualCrossing.primalCrossing_mass_ge_half_doubleHeight
