import FK.GridDualConfigBridge
import FK.BernoulliDuality
import FK.SquareLatticeStar
import FK.Proposition42

/-!
# Self-dual finite-box crossings for ordinary bond percolation

The public finite-box theorem gives an XOR between an open primal crossing and
an honest closed-cell dual crossing. This file adds the exact rotated
configuration map, finite-support measurability, and the Bernoulli
self-duality calculation needed for a quantitative crossing bound.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.OrdinarySelfDualCrossing

open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.PrimalClosedDuality
open FK.PlaneTopology.BoxSeamBridge
open FK.PlaneTopology.GridBoxCrossing
open FK.PlaneTopology.GridCofinalCrossing
open FK.PlaneTopology.GridDualConfigBridge
open FK.Configuration

noncomputable section

/-- The self-dual ordinary bond parameter. -/
def halfRate : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

@[simp] lemma coe_halfRate : (halfRate : ℝ) = 1 / 2 := rfl

@[simp] lemma symm_halfRate : σ halfRate = halfRate := by
  apply Subtype.ext
  norm_num [unitInterval.symm, halfRate]

/-- The vertex map taking a primal vertex to its quarter-turned dual cell.
On the self-paired box of parameter `n`, this is `(x,y) ↦ (y,n-x)`. -/
def rotateVertex (n : ℕ) (p : GridV) : GridV := (p.2, (n : ℤ) - p.1)

/-- Inverse of `rotateVertex`. -/
def unrotateVertex (n : ℕ) (f : GridV) : GridV := ((n : ℤ) - f.2, f.1)

lemma rotateVertex_adj (n : ℕ) {p q : GridV} :
    gridAdj (rotateVertex n p) (rotateVertex n q) ↔ gridAdj p q := by
  simp only [gridAdj, rotateVertex]
  constructor <;> intro h <;>
    rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega

/-- The quarter-turn as an actual square-grid graph isomorphism. -/
noncomputable def rotationIso (n : ℕ) : gridGraph ≃g gridDual where
  toFun := rotateVertex n
  invFun := unrotateVertex n
  left_inv p := by
    apply Prod.ext <;> simp [rotateVertex, unrotateVertex]
  right_inv f := by
    apply Prod.ext <;> simp [rotateVertex, unrotateVertex]
  map_rel_iff' := rotateVertex_adj n

/-- The quarter-turned dual cell attached to a vertex of the self-paired box. -/
noncomputable def cellOfBox (n : ℕ) (v : BVert n n) : DCell n n :=
  ⟨rotateVertex n v.1, by
    have hv := v.2
    simp only [inBox] at hv
    simp only [inCellBox, rotateVertex]
    omega⟩

/-- The primal vertex attached to a dual cell by the inverse quarter-turn. -/
noncomputable def boxOfCell (n : ℕ) (f : DCell n n) : BVert n n :=
  ⟨unrotateVertex n f.1, by
    have hf := f.2
    simp only [inCellBox] at hf
    simp only [inBox, unrotateVertex]
    omega⟩

@[simp] lemma rotateVertex_boxOfCell (n : ℕ) (f : DCell n n) :
    rotateVertex n (boxOfCell n f).1 = f.1 := by
  exact (rotationIso n).apply_symm_apply f.1

@[simp] lemma unrotateVertex_cellOfBox (n : ℕ) (v : BVert n n) :
    unrotateVertex n (cellOfBox n v).1 = v.1 := by
  exact (rotationIso n).symm_apply_apply v.1

@[simp] lemma boxOfCell_cellOfBox (n : ℕ) (v : BVert n n) :
    boxOfCell n (cellOfBox n v) = v := by
  apply Subtype.ext
  exact unrotateVertex_cellOfBox n v

@[simp] lemma cellOfBox_boxOfCell (n : ℕ) (f : DCell n n) :
    cellOfBox n (boxOfCell n f) = f := by
  apply Subtype.ext
  exact rotateVertex_boxOfCell n f

/-- Dualization followed by the inverse quarter-turn. -/
noncomputable def selfDualConfig (n : ℕ) (ω : gridGraph.edgeSet → Bool) :
    gridGraph.edgeSet → Bool :=
  fun e => dualConfig gridCrossEquiv ω ((rotationIso n).mapEdgeSet e)

/-- Open quarter-turned primal bonds are exactly closed dual-cell bonds. -/
lemma bondOpen_selfDual_iff (n : ℕ) {ω : gridGraph.edgeSet → Bool}
    {p q : GridV} (h : gridAdj p q) :
    bondOpen (selfDualConfig n ω) p q ↔
      CellClosedAdj ω (rotateVertex n p) (rotateVertex n q) := by
  have hd : gridAdj (rotateVertex n p) (rotateVertex n q) :=
    (rotateVertex_adj n).mpr h
  have he : (rotationIso n).mapEdgeSet
      (⟨s(p, q), h⟩ : gridGraph.edgeSet) =
      (⟨s(rotateVertex n p, rotateVertex n q), hd⟩ : gridDual.edgeSet) := by
    apply Subtype.ext
    rfl
  rw [bondOpen_iff h]
  change dualConfig gridCrossEquiv ω ((rotationIso n).mapEdgeSet
    (⟨s(p, q), h⟩ : gridGraph.edgeSet)) = true ↔ _
  rw [he]
  exact (cellClosedAdj_iff_dualConfig hd).symm

/-- An honest closed-cell step turns into an open primal box step after the
rotated complementary configuration change. -/
lemma bondOpen_boxOfCell_of_DCellStep {n : ℕ} {ω : gridGraph.edgeSet → Bool}
    {f g : DCell n n} (h : DCellStep ω n n f g) :
    bondOpen (selfDualConfig n ω) (boxOfCell n f).1 (boxOfCell n g).1 := by
  have hc := DCellStep_cellClosedAdj h
  have hadj : gridAdj (boxOfCell n f).1 (boxOfCell n g).1 := by
    apply (rotateVertex_adj n).mp
    simpa only [rotateVertex_boxOfCell] using gridAdj_of_cellClosedAdj hc
  apply (bondOpen_selfDual_iff n hadj).mpr
  simpa only [rotateVertex_boxOfCell] using hc

/-- The quarter-turn transports honest closed-cell walks to open primal walks. -/
noncomputable def rotatedCellHom (n : ℕ) (ω : gridGraph.edgeSet → Bool) :
    dCellGraph ω n n →g primalGraph (selfDualConfig n ω) n n where
  toFun := boxOfCell n
  map_rel' := fun h => bondOpen_boxOfCell_of_DCellStep h

/-- A closed bottom-to-top cell crossing becomes an open left-to-right
crossing after dualization and rotation. -/
theorem primalOpenCrossing_selfDual_of_dualBoxCrossing {n : ℕ}
    {ω : gridGraph.edgeSet → Bool} (h : DualBoxCrossing ω n n) :
    PrimalOpenCrossing (selfDualConfig n ω) n n := by
  obtain ⟨f, g, hf, hg, ⟨w⟩⟩ := h
  refine ⟨boxOfCell n g, boxOfCell n f, ?_, ?_, ?_⟩
  · change ((n : ℤ) - g.1.2) = 0
    omega
  · change ((n : ℤ) - f.1.2) = (n : ℤ) + 1
    omega
  · exact ⟨(w.map (rotatedCellHom n ω)).reverse⟩

/-! ## Finite support and measurability -/

/-- The vertices of the public primal box. -/
def boxVertices (k n : ℕ) : Finset GridV :=
  (Finset.Icc (0 : ℤ) ((k : ℤ) + 1)).product (Finset.Icc (0 : ℤ) (n : ℤ))

lemma mem_boxVertices {k n : ℕ} {p : GridV} :
    p ∈ boxVertices k n ↔ inBox k n p := by
  simp only [boxVertices, inBox]
  aesop

/-- Every bond with both endpoints in the public primal box. -/
noncomputable def boxEdges (k n : ℕ) : Finset gridGraph.edgeSet :=
  Finset.filterMap (fun z => if h : z ∈ gridGraph.edgeSet then some ⟨z, h⟩ else none)
    (boxVertices k n).sym2 (by
      intro a a' b hb hb'
      by_cases ha : a ∈ gridGraph.edgeSet
      · by_cases ha' : a' ∈ gridGraph.edgeSet
        · simp [ha, ha'] at hb hb'
          exact congrArg Subtype.val (hb.trans hb'.symm)
        · simp [ha'] at hb'
      · by_cases ha' : a' ∈ gridGraph.edgeSet
        · simp [ha] at hb
        · simp [ha] at hb)

lemma mk_mem_boxEdges {k n : ℕ} {p q : GridV}
    (hp : inBox k n p) (hq : inBox k n q) (h : gridAdj p q) :
    (⟨s(p, q), h⟩ : gridGraph.edgeSet) ∈ boxEdges k n := by
  simp only [boxEdges, Finset.mem_filterMap]
  refine ⟨s(p, q), Finset.mk_mem_sym2_iff.mpr ⟨mem_boxVertices.mpr hp,
    mem_boxVertices.mpr hq⟩, ?_⟩
  have he : s(p, q) ∈ gridGraph.edgeSet := by
    change gridGraph.Adj p q
    exact h
  rw [dif_pos he]

/-- The primal open graph depends only on bonds with endpoints in the box. -/
lemma primalGraph_congr_of_agree {k n : ℕ} {ω η : gridGraph.edgeSet → Bool}
    (h : ∀ e ∈ boxEdges k n, ω e = η e) :
    primalGraph ω k n = primalGraph η k n := by
  ext u v
  constructor <;> intro huv
  · obtain ⟨hadj, hopen⟩ := huv
    refine ⟨hadj, ?_⟩
    have heq := h (⟨s(u.1, v.1), hadj⟩ : gridGraph.edgeSet)
      (mk_mem_boxEdges u.2 v.2 hadj)
    rw [← heq]
    exact hopen
  · obtain ⟨hadj, hopen⟩ := huv
    refine ⟨hadj, ?_⟩
    have heq := h (⟨s(u.1, v.1), hadj⟩ : gridGraph.edgeSet)
      (mk_mem_boxEdges u.2 v.2 hadj)
    rw [heq]
    exact hopen

/-- The public crossing event has the explicit finite support `boxEdges`. -/
lemma primalOpenCrossing_congr_of_agree {k n : ℕ}
    {ω η : gridGraph.edgeSet → Bool} (h : ∀ e ∈ boxEdges k n, ω e = η e) :
    PrimalOpenCrossing ω k n ↔ PrimalOpenCrossing η k n := by
  unfold PrimalOpenCrossing
  rw [primalGraph_congr_of_agree h]

lemma dependsOnCoordinates_primalOpenCrossing (k n : ℕ) :
    FKLimit.DependsOnCoordinates {ω | PrimalOpenCrossing ω k n} (boxEdges k n) := by
  intro ω η h
  exact primalOpenCrossing_congr_of_agree h

lemma measurableSet_primalOpenCrossing (k n : ℕ) :
    MeasurableSet {ω | PrimalOpenCrossing ω k n} :=
  (dependsOnCoordinates_primalOpenCrossing k n).measurableSet

/-- Honest dual crossing is measurable as the complement of primal crossing. -/
lemma measurableSet_dualBoxCrossing {n : ℕ} (hn : 0 < n) :
    MeasurableSet {ω : gridGraph.edgeSet → Bool | DualBoxCrossing ω n n} := by
  have hset : {ω : gridGraph.edgeSet → Bool | DualBoxCrossing ω n n} =
      {ω | PrimalOpenCrossing ω n n}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    exact (primalOpenCrossing_iff_no_dualBoxCrossing hn).not_left.symm
  rw [hset]
  exact (measurableSet_primalOpenCrossing n n).compl

/-! ## Bernoulli pushforward under rotated duality -/

/-- Rotated open/closed duality as a measurable equivalence of the ambient
configuration spaces. -/
noncomputable def selfDualMeasurableEquiv (n : ℕ) :
    (gridGraph.edgeSet → Bool) ≃ᵐ (gridGraph.edgeSet → Bool) :=
  (dualMeasurableEquiv gridCrossEquiv).trans
    (MeasurableEquiv.piCongrLeft (fun _ : gridDual.edgeSet => Bool)
      (rotationIso n).mapEdgeSet).symm

@[simp] lemma selfDualMeasurableEquiv_apply (n : ℕ)
    (ω : gridGraph.edgeSet → Bool) :
    selfDualMeasurableEquiv n ω = selfDualConfig n ω := rfl

/-- Rotated duality sends homogeneous Bernoulli bond percolation at `p` to
homogeneous Bernoulli bond percolation at `1-p`. -/
theorem map_selfDual_bernoulliProduct (n : ℕ) (p : unitInterval) :
    Measure.map (selfDualMeasurableEquiv n)
      (bernoulliProduct (fun _ : gridGraph.edgeSet => p)) =
      bernoulliProduct (fun _ : gridGraph.edgeSet => σ p) := by
  let R : (gridGraph.edgeSet → Bool) ≃ᵐ (gridDual.edgeSet → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ : gridDual.edgeSet => Bool)
      (rotationIso n).mapEdgeSet
  change Measure.map (R.symm ∘ dualMeasurableEquiv gridCrossEquiv)
    (bernoulliProduct (fun _ : gridGraph.edgeSet => p)) = _
  rw [← Measure.map_map R.symm.measurable (dualMeasurableEquiv gridCrossEquiv).measurable]
  rw [map_dual_bernoulliProduct]
  have hR : R.symm = MeasurableEquiv.piCongrLeft (fun _ : gridGraph.edgeSet => Bool)
      (rotationIso n).mapEdgeSet.symm := by
    ext ω e
    simp [R, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
  rw [hR]
  have h := map_reindex_bernoulliProduct (rotationIso n).mapEdgeSet.symm
    (fun _ : gridDual.edgeSet => σ p)
  simpa using h

/-- At the self-dual parameter the rotated complement preserves the exact
ordinary bond law. -/
theorem map_selfDual_percolation_half (n : ℕ) :
    Measure.map (selfDualMeasurableEquiv n) (percolation gridGraph halfRate) =
      percolation gridGraph halfRate := by
  change Measure.map (selfDualMeasurableEquiv n)
    (bernoulliProduct (fun _ : gridGraph.edgeSet => halfRate)) = _
  rw [map_selfDual_bernoulliProduct]
  simp only [symm_halfRate]
  rfl

/-! ## Quantitative self-dual crossing bounds -/

/-- The dual crossing event is contained in the rotated preimage of the primal
crossing event. -/
lemma dualBoxCrossing_subset_preimage_selfDual (n : ℕ) :
    {ω : gridGraph.edgeSet → Bool | DualBoxCrossing ω n n} ⊆
      (selfDualMeasurableEquiv n) ⁻¹' {ω | PrimalOpenCrossing ω n n} := by
  intro ω hω
  change PrimalOpenCrossing (selfDualConfig n ω) n n
  exact primalOpenCrossing_selfDual_of_dualBoxCrossing hω

/-- The mass comparison transported from the deterministic dual-to-primal
crossing map. -/
lemma measure_dualBoxCrossing_le_primal (n : ℕ) (p : unitInterval) :
    (percolation gridGraph p) {ω | DualBoxCrossing ω n n} ≤
      (percolation gridGraph (σ p)) {ω | PrimalOpenCrossing ω n n} := by
  calc
    (percolation gridGraph p) {ω | DualBoxCrossing ω n n} ≤
        (percolation gridGraph p)
          ((selfDualMeasurableEquiv n) ⁻¹' {ω | PrimalOpenCrossing ω n n}) :=
      measure_mono (dualBoxCrossing_subset_preimage_selfDual n)
    _ = Measure.map (selfDualMeasurableEquiv n) (percolation gridGraph p)
          {ω | PrimalOpenCrossing ω n n} :=
      (Measure.map_apply (selfDualMeasurableEquiv n).measurable
        (measurableSet_primalOpenCrossing n n)).symm
    _ = (percolation gridGraph (σ p)) {ω | PrimalOpenCrossing ω n n} := by
      change Measure.map (selfDualMeasurableEquiv n)
        (bernoulliProduct (fun _ : gridGraph.edgeSet => p)) _ = _
      rw [map_selfDual_bernoulliProduct]
      rfl

/-- Public planar XOR duality identifies the dual crossing event with the
complement of the primal crossing event. -/
lemma dualBoxCrossing_event_eq_compl {n : ℕ} (hn : 0 < n) :
    {ω : gridGraph.edgeSet → Bool | DualBoxCrossing ω n n} =
      {ω | PrimalOpenCrossing ω n n}ᶜ := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
  exact (primalOpenCrossing_iff_no_dualBoxCrossing hn).not_left.symm

/-- **Self-dual crossing inequality at every ordinary rate.** -/
theorem one_le_primal_mass_add_dualRate_primal_mass {n : ℕ} (hn : 0 < n)
    (p : unitInterval) :
    (1 : ℝ≥0∞) ≤ (percolation gridGraph p) {ω | PrimalOpenCrossing ω n n} +
      (percolation gridGraph (σ p)) {ω | PrimalOpenCrossing ω n n} := by
  have htotal : (percolation gridGraph p) {ω | PrimalOpenCrossing ω n n} +
      (percolation gridGraph p) {ω | DualBoxCrossing ω n n} = 1 := by
    rw [dualBoxCrossing_event_eq_compl hn]
    exact prob_add_prob_compl (measurableSet_primalOpenCrossing n n)
  calc
    (1 : ℝ≥0∞) = (percolation gridGraph p) {ω | PrimalOpenCrossing ω n n} +
        (percolation gridGraph p) {ω | DualBoxCrossing ω n n} := htotal.symm
    _ ≤ (percolation gridGraph p) {ω | PrimalOpenCrossing ω n n} +
        (percolation gridGraph (σ p)) {ω | PrimalOpenCrossing ω n n} :=
      add_le_add le_rfl (measure_dualBoxCrossing_le_primal n p)

/-- At the self-dual parameter, every positive public primal box crossing has
probability at least one half. -/
theorem primalCrossing_mass_ge_half {n : ℕ} (hn : 0 < n) :
    (1 / 2 : ℝ≥0∞) ≤
      (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω n n} := by
  have hsum := one_le_primal_mass_add_dualRate_primal_mass hn halfRate
  simp only [symm_halfRate] at hsum
  apply (ENNReal.toReal_le_toReal (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ∞)
    (measure_ne_top _ _)).mp
  have hreal := (ENNReal.toReal_le_toReal (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)).mpr hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  simp only [ENNReal.toReal_one] at hreal
  norm_num
  linarith

/-- The complementary honest dual crossing has probability at most one half
at the self-dual parameter. -/
theorem dualCrossing_mass_le_half {n : ℕ} (hn : 0 < n) :
    (percolation gridGraph halfRate) {ω | DualBoxCrossing ω n n} ≤
      (1 / 2 : ℝ≥0∞) := by
  have hle := measure_dualBoxCrossing_le_primal n halfRate
  simp only [symm_halfRate] at hle
  have htotal : (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω n n} +
      (percolation gridGraph halfRate) {ω | DualBoxCrossing ω n n} = 1 := by
    rw [dualBoxCrossing_event_eq_compl hn]
    exact prob_add_prob_compl (measurableSet_primalOpenCrossing n n)
  have hsum : (percolation gridGraph halfRate) {ω | DualBoxCrossing ω n n} +
      (percolation gridGraph halfRate) {ω | DualBoxCrossing ω n n} ≤ 1 := by
    calc
      _ ≤ (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω n n} +
          (percolation gridGraph halfRate) {ω | DualBoxCrossing ω n n} :=
        add_le_add hle le_rfl
      _ = 1 := htotal
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ∞)).mp
  have hreal := (ENNReal.toReal_le_toReal
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).mpr hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  simp only [ENNReal.toReal_one] at hreal
  norm_num
  linarith

end

end FK.OrdinarySelfDualCrossing

/-! Principal trust audits. -/

#print axioms FK.OrdinarySelfDualCrossing.rotationIso
#print axioms FK.OrdinarySelfDualCrossing.primalOpenCrossing_selfDual_of_dualBoxCrossing
#print axioms FK.OrdinarySelfDualCrossing.measurableSet_primalOpenCrossing
#print axioms FK.OrdinarySelfDualCrossing.measurableSet_dualBoxCrossing
#print axioms FK.OrdinarySelfDualCrossing.map_selfDual_bernoulliProduct
#print axioms FK.OrdinarySelfDualCrossing.map_selfDual_percolation_half
#print axioms FK.OrdinarySelfDualCrossing.one_le_primal_mass_add_dualRate_primal_mass
#print axioms FK.OrdinarySelfDualCrossing.primalCrossing_mass_ge_half
#print axioms FK.OrdinarySelfDualCrossing.dualCrossing_mass_le_half
