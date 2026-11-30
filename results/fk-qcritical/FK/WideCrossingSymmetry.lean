import FK.RectangleSelfDual
import FK.HarrisContactCollision
import FK.ArbitraryGridTranslation
import FK.StageDualLimits
import FK.InfiniteVolumeFKG

/-!
# Covariance of ordinary rectangle crossings

Exact lattice-symmetry statements for the public square-grid bond law.
`ShiftedHorizontalCrossing` and `ShiftedVerticalCrossing` use the same
`backPrimal` translation as `HarrisContactCollision`; no FK or enhanced law is
introduced.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.OrdinaryWideCrossingSymmetry

open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.PrimalClosedDuality
open FK.PlaneTopology.BoxSeamBridge
open FK.OrdinarySelfDualCrossing
open FK.Configuration
open FK.BernoulliShift.SquareGrid
open FK.PlaneTopology.HarrisContactCollision
open FK.BurtonKeane.Automorphism

noncomputable section

/-- Adding open bonds preserves the finite-box open graph. -/
def primalGraphMono {k n : ℕ} {ω η : gridGraph.edgeSet → Bool}
    (hωη : ω ≤ η) : primalGraph ω k n →g primalGraph η k n where
  toFun := id
  map_rel' := by
    intro u v huv
    obtain ⟨hadj, hopen⟩ := huv
    refine ⟨hadj, ?_⟩
    let e : gridGraph.edgeSet := ⟨s(u.1, v.1), hadj⟩
    have he : ω e = true → η e = true :=
      Bool.le_iff_imp.mp (hωη e)
    exact he hopen

/-- Horizontal crossing is increasing in the ordinary Boolean bond order. -/
theorem primalOpenCrossing_mono_config {k n : ℕ} {ω η : gridGraph.edgeSet → Bool}
    (hωη : ω ≤ η) (h : PrimalOpenCrossing ω k n) : PrimalOpenCrossing η k n := by
  obtain ⟨u, v, hu, hv, hw⟩ := h
  exact ⟨u, v, hu, hv, hw.map (primalGraphMono hωη)⟩

/-- The literal horizontal crossing event is an upper set. -/
theorem isUpperSet_primalOpenCrossing (k n : ℕ) :
    IsUpperSet {ω | PrimalOpenCrossing ω k n} := by
  intro ω η hωη hω
  exact primalOpenCrossing_mono_config hωη hω

/-- Horizontal left-to-right crossing at an arbitrary integer origin. -/
def ShiftedHorizontalCrossing (a : GridV) (k n : ℕ)
    (ω : gridGraph.edgeSet → Bool) : Prop :=
  PrimalOpenCrossing (backPrimal a ω) k n

/-- Translating `backPrimal` is configuration permutation by the opposite
lattice vector. -/
lemma backPrimal_eq_permConfig (a : GridV) (ω : gridGraph.edgeSet → Bool) :
    backPrimal a ω = permConfig (gridTranslationIso (-a)) ω := by
  funext e
  change ω (edgeTranslation a e) = ω ((gridTranslationIso (-a)).symm.mapEdgeSet e)
  rw [gridTranslationIso_symm, neg_neg]
  rfl

@[simp] lemma backPrimal_eq_permConfig_apply (a : GridV) :
    (backPrimal a : (gridGraph.edgeSet → Bool) → (gridGraph.edgeSet → Bool)) =
      permConfig (gridTranslationIso (-a)) := by
  funext ω
  exact backPrimal_eq_permConfig a ω

/-- Ordinary bond percolation assigns exactly the same mass to a crossing in
any integer translate of a public rectangle. -/
theorem measure_shiftedHorizontalCrossing (a : GridV) (k n : ℕ) (p : unitInterval) :
    (percolation gridGraph p) {ω | ShiftedHorizontalCrossing a k n ω} =
      (percolation gridGraph p) {ω | PrimalOpenCrossing ω k n} := by
  change (percolation gridGraph p) (backPrimal a ⁻¹'
    {ω | PrimalOpenCrossing ω k n}) = _
  rw [backPrimal_eq_permConfig_apply]
  exact (measurePreserving_permConfig_gridTranslation p (-a)).measure_preimage
    (measurableSet_primalOpenCrossing k n).nullMeasurableSet

/-- The long-orientation bound is available at every integer origin, not just
in the public origin box. -/
theorem shiftedHorizontalCrossing_mass_ge_half_of_le_height
    (a : GridV) {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (1 / 2 : ℝ≥0∞) ≤
      (percolation gridGraph halfRate) {ω | ShiftedHorizontalCrossing a k n ω} := by
  rw [measure_shiftedHorizontalCrossing]
  exact FK.OrdinaryRectangleSelfDualCrossing.primalCrossing_mass_ge_half_of_le_height hk hkn

/-- Coordinate transpose as an automorphism of the actual square lattice. -/
def gridTransposeIso : gridGraph ≃g gridGraph where
  toEquiv := Equiv.prodComm ℤ ℤ
  map_rel_iff' := by
    intro p q
    rcases p with ⟨x, y⟩
    rcases q with ⟨u, v⟩
    change gridAdj (y, x) (v, u) ↔ gridAdj (x, y) (u, v)
    unfold gridAdj
    omega

/-- Pull back a bond configuration along coordinate transpose. -/
def transposePrimal (ω : gridGraph.edgeSet → Bool) : gridGraph.edgeSet → Bool :=
  fun e => ω (gridTransposeIso.mapEdgeSet e)

lemma transposePrimal_eq_permConfig (ω : gridGraph.edgeSet → Bool) :
    transposePrimal ω = permConfig gridTransposeIso ω := by
  funext e
  rfl

@[simp] lemma transposePrimal_eq_permConfig_apply :
    (transposePrimal : (gridGraph.edgeSet → Bool) → (gridGraph.edgeSet → Bool)) =
      permConfig gridTransposeIso := by
  funext ω
  exact transposePrimal_eq_permConfig ω

/-- A bottom-to-top open walk in the same public box used for horizontal
crossings. -/
def PrimalVerticalCrossing (ω : gridGraph.edgeSet → Bool) (k n : ℕ) : Prop :=
  ∃ u v : BVert k n, u ∈ bottomWall k n ∧ v ∈ topWall k n ∧
    (primalGraph ω k n).Reachable u v

/-- Vertical crossing is finite-cylinder measurable. -/
lemma measurableSet_primalVerticalCrossing (k n : ℕ) :
    MeasurableSet {ω | PrimalVerticalCrossing ω k n} := by
  exact (show FKLimit.DependsOnCoordinates
      {ω | PrimalVerticalCrossing ω k n} (boxEdges k n) from by
    intro ω η hωη
    change PrimalVerticalCrossing ω k n ↔ PrimalVerticalCrossing η k n
    unfold PrimalVerticalCrossing
    rw [primalGraph_congr_of_agree hωη]).measurableSet

/-- Vertical crossing is also increasing. -/
theorem primalVerticalCrossing_mono_config {k n : ℕ}
    {ω η : gridGraph.edgeSet → Bool} (hωη : ω ≤ η)
    (h : PrimalVerticalCrossing ω k n) : PrimalVerticalCrossing η k n := by
  obtain ⟨u, v, hu, hv, hw⟩ := h
  exact ⟨u, v, hu, hv, hw.map (primalGraphMono hωη)⟩

/-- The literal vertical crossing event is an upper set. -/
theorem isUpperSet_primalVerticalCrossing (k n : ℕ) :
    IsUpperSet {ω | PrimalVerticalCrossing ω k n} := by
  intro ω η hωη hω
  exact primalVerticalCrossing_mono_config hωη hω

/-- Bottom-to-top crossing at an arbitrary integer origin. -/
def ShiftedVerticalCrossing (a : GridV) (k n : ℕ)
    (ω : gridGraph.edgeSet → Bool) : Prop :=
  PrimalVerticalCrossing (backPrimal a ω) k n

/-- Transpose transports a primal bond without complementing any edge. -/
lemma bondOpen_transposePrimal_iff {ω : gridGraph.edgeSet → Bool} {p q : GridV}
    (hadj : gridAdj p q) :
    bondOpen (transposePrimal ω) p q ↔
      bondOpen ω (p.2, p.1) (q.2, q.1) := by
  have hswap : gridAdj (p.2, p.1) (q.2, q.1) :=
    (gridTransposeIso.map_rel_iff).mpr hadj
  have he : gridTransposeIso.mapEdgeSet
      (⟨s(p, q), hadj⟩ : gridGraph.edgeSet) =
      (⟨s((p.2, p.1), (q.2, q.1)), hswap⟩ : gridGraph.edgeSet) := by
    apply Subtype.ext
    rfl
  rw [bondOpen_iff hadj, bondOpen_iff hswap]
  change ω (gridTransposeIso.mapEdgeSet
      (⟨s(p, q), hadj⟩ : gridGraph.edgeSet)) = true ↔ _
  rw [he]

/-- Graph homomorphism transposing a horizontal box into the vertical box. -/
def transposeBoxHom (ω : gridGraph.edgeSet → Bool) (k n : ℕ) (hn : 0 < n) :
    primalGraph ω (n - 1) (k + 1) →g primalGraph (transposePrimal ω) k n where
  toFun u := ⟨(u.1.2, u.1.1), by
    have hu := u.2
    simp only [inBox] at hu ⊢
    omega⟩
  map_rel' := by
    intro u v huv
    change bondOpen (transposePrimal ω) (u.1.2, u.1.1) (v.1.2, v.1.1)
    obtain ⟨hadj, hopen⟩ := huv
    have hswap : gridAdj (u.1.2, u.1.1) (v.1.2, v.1.1) :=
      (gridTransposeIso.map_rel_iff).mpr hadj
    exact (bondOpen_transposePrimal_iff (ω := ω) hswap).mpr
      (show bondOpen ω u.1 v.1 from ⟨hadj, hopen⟩)

/-- The inverse graph homomorphism. -/
def transposeBackHom (ω : gridGraph.edgeSet → Bool) (k n : ℕ) (hn : 0 < n) :
    primalGraph (transposePrimal ω) k n →g primalGraph ω (n - 1) (k + 1) where
  toFun u := ⟨(u.1.2, u.1.1), by
    have hu := u.2
    simp only [inBox] at hu ⊢
    omega⟩
  map_rel' := by
    intro u v huv
    change bondOpen ω (u.1.2, u.1.1) (v.1.2, v.1.1)
    obtain ⟨hadj, hopen⟩ := huv
    have hswap : gridAdj (u.1.2, u.1.1) (v.1.2, v.1.1) :=
      (gridTransposeIso.map_rel_iff).mpr hadj
    exact (bondOpen_transposePrimal_iff (ω := ω) hadj).mp
      (show bondOpen (transposePrimal ω) u.1 v.1 from ⟨hadj, hopen⟩)

/-- Exact transpose transport: no complementation and no extra path input. -/
theorem verticalCrossing_transposePrimal_iff {k n : ℕ} (hn : 0 < n)
    (ω : gridGraph.edgeSet → Bool) :
    PrimalVerticalCrossing (transposePrimal ω) k n ↔
      PrimalOpenCrossing ω (n - 1) (k + 1) := by
  constructor
  · rintro ⟨u, v, hu, hv, hw⟩
    refine ⟨(transposeBackHom ω k n hn) u, (transposeBackHom ω k n hn) v,
      ?_, ?_, hw.map (transposeBackHom ω k n hn)⟩
    · change u.1.2 = 0
      exact hu
    · change v.1.2 = ((n - 1 : ℕ) : ℤ) + 1
      change v.1.2 = (n : ℤ) at hv
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
      omega
  · rintro ⟨u, v, hu, hv, hw⟩
    refine ⟨(transposeBoxHom ω k n hn) u, (transposeBoxHom ω k n hn) v,
      ?_, ?_, hw.map (transposeBoxHom ω k n hn)⟩
    · change u.1.1 = 0
      exact hu
    · change v.1.1 = (n : ℤ)
      change v.1.1 = ((n - 1 : ℕ) : ℤ) + 1 at hv
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hv
      omega

/-- Vertical crossing in a public box has exactly the mass of the transposed
horizontal rectangle. -/
theorem measure_verticalCrossing {k n : ℕ} (hn : 0 < n) (p : unitInterval) :
    (percolation gridGraph p) {ω | PrimalVerticalCrossing ω k n} =
      (percolation gridGraph p) {ω | PrimalOpenCrossing ω (n - 1) (k + 1)} := by
  have hmp : MeasurePreserving transposePrimal (percolation gridGraph p)
      (percolation gridGraph p) := by
    rw [transposePrimal_eq_permConfig_apply]
    exact measurePreserving_permConfig_percolation p gridTransposeIso
  have hpre : transposePrimal ⁻¹' {ω | PrimalVerticalCrossing ω k n} =
      {ω | PrimalOpenCrossing ω (n - 1) (k + 1)} := by
    ext ω
    exact verticalCrossing_transposePrimal_iff hn ω
  rw [← hpre]
  exact (hmp.measure_preimage
    (measurableSet_primalVerticalCrossing k n).nullMeasurableSet).symm

/-- Easy vertical long-orientation bound at the self-dual parameter. -/
theorem verticalCrossing_mass_ge_half {k n : ℕ} (hn : 1 < n)
    (hdim : n - 1 ≤ k + 1) :
    (1 / 2 : ℝ≥0∞) ≤
      (percolation gridGraph halfRate) {ω | PrimalVerticalCrossing ω k n} := by
  rw [measure_verticalCrossing (by omega)]
  exact FK.OrdinaryRectangleSelfDualCrossing.primalCrossing_mass_ge_half_of_le_height
    (n := k + 1) (by omega) hdim

/-- Arbitrary-origin vertical masses agree with the origin-box mass. -/
theorem measure_shiftedVerticalCrossing {k n : ℕ} (hn : 0 < n)
    (a : GridV) (p : unitInterval) :
    (percolation gridGraph p) {ω | ShiftedVerticalCrossing a k n ω} =
      (percolation gridGraph p) {ω | PrimalOpenCrossing ω (n - 1) (k + 1)} := by
  change (percolation gridGraph p) (backPrimal a ⁻¹'
    {ω | PrimalVerticalCrossing ω k n}) = _
  rw [backPrimal_eq_permConfig_apply]
  calc
    (percolation gridGraph p) (permConfig (gridTranslationIso (-a)) ⁻¹'
        {ω | PrimalVerticalCrossing ω k n}) =
        (percolation gridGraph p) {ω | PrimalVerticalCrossing ω k n} :=
      (measurePreserving_permConfig_gridTranslation p (-a)).measure_preimage
        (measurableSet_primalVerticalCrossing k n).nullMeasurableSet
    _ = (percolation gridGraph p) {ω | PrimalOpenCrossing ω (n - 1) (k + 1)} :=
      measure_verticalCrossing hn p

open FK.PlaneTopology.GridRectangleDualLimit

/-- Convert a bounded NNReal rate back to its original unit-interval rate. -/
lemma unitOfNN_toNNReal (p : unitInterval) :
    FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
      (unitInterval.toNNReal p) (by exact_mod_cast p.2.2) = p := by
  apply Subtype.ext
  rfl

/-- **Ordinary-product FKG in the literal public measure.**  This is a
specialization of the repository's q=1 theorem, not a new FK model or an
hypothesis on an unnamed positive-association class. -/
theorem mul_le_inter_percolation (p : unitInterval)
    {A B : Set (gridGraph.edgeSet → Bool)}
    (hA : MeasurableSet A) (hAup : IsUpperSet A)
    (hB : MeasurableSet B) (hBup : IsUpperSet B) :
    (percolation gridGraph p) A * (percolation gridGraph p) B ≤
      (percolation gridGraph p) (A ∩ B) := by
  have hpNN : unitInterval.toNNReal p ≤ 1 := by
    exact_mod_cast p.2.2
  have h := FK.InfiniteVolume.InfiniteVolumeFKG.bernoulliConst_mul_le_inter
    (E := gridGraph.edgeSet) stageExhaustion hpNN (fun _ => ⊥)
    hA hAup hB hBup
  change (FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet =>
      FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN (unitInterval.toNNReal p) hpNN) :
      Measure (gridGraph.edgeSet → Bool)) A *
    (FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet =>
      FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN (unitInterval.toNNReal p) hpNN) :
      Measure (gridGraph.edgeSet → Bool)) B ≤
    (FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet =>
      FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN (unitInterval.toNNReal p) hpNN) :
      Measure (gridGraph.edgeSet → Bool)) (A ∩ B) at h
  simp only [unitOfNN_toNNReal] at h
  change ((FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet => p) :
      Measure (gridGraph.edgeSet → Bool)) A) *
    ((FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet => p) :
      Measure (gridGraph.edgeSet → Bool)) B) ≤
    ((FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet => p) :
      Measure (gridGraph.edgeSet → Bool)) (A ∩ B))
  simpa only [← FK.InfiniteVolume.InfiniteVolumeFKG.coe_apply_probabilityMeasure] using h

/-- FKG for two public horizontal crossings. -/
theorem mul_le_inter_primalOpenCrossing (p : unitInterval) (k₁ n₁ k₂ n₂ : ℕ) :
    (percolation gridGraph p) {ω | PrimalOpenCrossing ω k₁ n₁} *
        (percolation gridGraph p) {ω | PrimalOpenCrossing ω k₂ n₂} ≤
      (percolation gridGraph p)
        ({ω | PrimalOpenCrossing ω k₁ n₁} ∩
          {ω | PrimalOpenCrossing ω k₂ n₂}) := by
  exact mul_le_inter_percolation p
    (measurableSet_primalOpenCrossing k₁ n₁) (isUpperSet_primalOpenCrossing k₁ n₁)
    (measurableSet_primalOpenCrossing k₂ n₂) (isUpperSet_primalOpenCrossing k₂ n₂)

open FK.PlaneTopology.BoxSeam

/-- The public coordinate map is injective on the box subtype. -/
lemma toBox_injective {k n : ℕ} :
    Function.Injective (toBox : BVert k n → Fin (k + 2) × Fin (n + 1)) := by
  intro u v huv
  apply Subtype.ext
  apply Prod.ext
  · rw [← toBox_fst u, ← toBox_fst v, huv]
  · rw [← toBox_snd u, ← toBox_snd v, huv]

lemma toBox_fst_eq {k n : ℕ} {u v : BVert k n} :
    (toBox u).1 = (toBox v).1 ↔ u.1.1 = v.1.1 := by
  constructor
  · intro h
    rw [← toBox_fst u, ← toBox_fst v, h]
  · intro h
    apply Fin.ext
    have hx : (((toBox u).1 : ℕ) : ℤ) = (((toBox v).1 : ℕ) : ℤ) :=
      (toBox_fst u).trans (h.trans (toBox_fst v).symm)
    exact_mod_cast hx

lemma toBox_snd_eq {k n : ℕ} {u v : BVert k n} :
    (toBox u).2 = (toBox v).2 ↔ u.1.2 = v.1.2 := by
  constructor
  · intro h
    rw [← toBox_snd u, ← toBox_snd v, h]
  · intro h
    apply Fin.ext
    have hx : (((toBox u).2 : ℕ) : ℤ) = (((toBox v).2 : ℕ) : ℤ) :=
      (toBox_snd u).trans (h.trans (toBox_snd v).symm)
    exact_mod_cast hx

/-- A simple primal bottom-to-top path is a cell chain in the box enlarged by
one column and one row.  The cell at each chain index is the actual primal
vertex coordinate; no open/closed condition on the vertical path is used by
the chain itself. -/
noncomputable def verticalCellChain {k n : ℕ} {ω : gridGraph.edgeSet → Bool}
    {b t : BVert k n} (p : (primalGraph ω k n).Walk b t)
    (hp : p.IsPath) (hb : b.1.2 = 0) (ht : t.1.2 = (n : ℤ)) :
    CellChain (k + 1) (n + 1) where
  len := p.length
  cell := fun i => toBox (p.getVert i.val)
  adj := by
    intro i
    have hi : i.val < p.length := by
      have := i.isLt
      omega
    have hstep : (primalGraph ω k n).Adj (p.getVert i.castSucc.val)
        (p.getVert i.succ.val) := by
      simpa only [Fin.val_castSucc, Fin.val_succ] using
        (SimpleGraph.Walk.adj_getVert_succ p hi)
    obtain ⟨hadj, _⟩ := hstep
    rcases hadj with ⟨hcol, hrow | hrow⟩ | ⟨hrow, hcol | hcol⟩
    · exact Or.inr ⟨toBox_fst_eq.mpr hcol, Or.inr (by
        have h1 := toBox_snd (p.getVert i.castSucc.val)
        have h2 := toBox_snd (p.getVert i.succ.val)
        omega)⟩
    · exact Or.inr ⟨toBox_fst_eq.mpr hcol, Or.inl (by
        have h1 := toBox_snd (p.getVert i.castSucc.val)
        have h2 := toBox_snd (p.getVert i.succ.val)
        omega)⟩
    · exact Or.inl ⟨toBox_snd_eq.mpr hrow, Or.inr (by
        have h1 := toBox_fst (p.getVert i.castSucc.val)
        have h2 := toBox_fst (p.getVert i.succ.val)
        omega)⟩
    · exact Or.inl ⟨toBox_snd_eq.mpr hrow, Or.inl (by
        have h1 := toBox_fst (p.getVert i.castSucc.val)
        have h2 := toBox_fst (p.getVert i.succ.val)
        omega)⟩
  inj := by
    intro a b hab
    have hv : p.getVert a.val = p.getVert b.val := toBox_injective hab
    have heq := hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hv
    exact Fin.ext heq
  start_row := by
    change (toBox (p.getVert 0)).2.val = 0
    rw [SimpleGraph.Walk.getVert_zero]
    have h := toBox_snd b
    omega
  end_row := by
    change (toBox (p.getVert p.length)).2.val = (n + 1) - 1
    rw [SimpleGraph.Walk.getVert_length]
    have h := toBox_snd t
    omega

/-- A box cell read as an integer lattice point. -/
def boxCellPoint {k n : ℕ} (c : Fin (k + 1) × Fin n) : ℕ × ℕ :=
  ((c.1 : ℕ), (c.2 : ℕ))

/-- Every horizontal chain bond except the final top cap has its left endpoint
at a chain cell.  Requiring that point to avoid every cell, and to avoid the
one-row shift of the last cell, makes the whole horizontal seam vanish. -/
lemma chainSeam_mh_eq_zero_of_ne_cellPoint {k n : ℕ} (C : CellChain k n)
    {i j : ℕ} (hne : ∀ t : Fin (C.len + 1), (i, j) ≠ boxCellPoint (C.cell t))
    (htop : (i, j) ≠ boxCellPoint (C.cell (Fin.last C.len)) + (0, 1)) :
    (chainSeam C).mh i j = 0 := by
  have hb : ind (j = 0 ∧ (C.cell 0).1.val = i) = 0 := by
    apply ind_neg
    rintro ⟨hj, hi⟩
    apply hne 0
    apply Prod.ext <;> simp only [boxCellPoint]
    · exact hi.symm
    · simpa [hj] using C.start_row.symm
  have ht : ind (j = n ∧ (C.cell (Fin.last C.len)).1.val = i) = 0 := by
    apply ind_neg
    rintro ⟨hj, hi⟩
    apply htop
    apply Prod.ext
    · exact hi.symm
    · change j = (C.cell (Fin.last C.len)).2.val + 1
      have hend := C.end_row
      have hn := C.n_pos
      omega
  have hs : ∀ t : Fin C.len, ind (stepUp C t ∧ bondH C t = (i, j)) = 0 := by
    intro t
    apply ind_neg
    rintro ⟨hu, hb⟩
    have hr := rows_of_stepUp C hu
    have hc : (C.cell t.castSucc).1 = (C.cell t.succ).1 := hu
    have hbond := congrArg (fun z : ℕ × ℕ => (z.1, z.2)) hb
    simp only [bondH] at hbond
    have hb1 := congrArg Prod.fst hbond
    have hb2 := congrArg Prod.snd hbond
    simp only at hb1 hb2
    by_cases hrchoice : (C.cell t.castSucc).2.val + 1 = (C.cell t.succ).2.val
    · apply hne t.succ
      apply Prod.ext <;> simp only [boxCellPoint] <;> omega
    · have hrback : (C.cell t.succ).2.val + 1 = (C.cell t.castSucc).2.val := by
        rcases hr with hr | hr
        · exact absurd hr hrchoice
        · exact hr
      apply hne t.castSucc
      apply Prod.ext <;> simp only [boxCellPoint] <;> omega
  simp only [chainSeam, hb, ht, hs, Finset.sum_const_zero, zero_add, add_zero]

/-- Every vertical chain bond has its lower endpoint at a chain cell. -/
lemma chainSeam_mv_eq_zero_of_ne_cellPoint {k n : ℕ} (C : CellChain k n)
    {i j : ℕ} (hne : ∀ t : Fin (C.len + 1), (i, j) ≠ boxCellPoint (C.cell t)) :
    (chainSeam C).mv i j = 0 := by
  have hs : ∀ t : Fin C.len, ind (¬ stepUp C t ∧ bondV C t = (i, j)) = 0 := by
    intro t
    apply ind_neg
    rintro ⟨hu, hb⟩
    have hr : (C.cell t.castSucc).2 = (C.cell t.succ).2 := by
      rcases C.adj t with ⟨hr, -⟩ | ⟨hc, -⟩
      · exact hr
      · exact absurd hc hu
    have hc := cols_of_not_stepUp C hu
    have hbond := congrArg (fun z : ℕ × ℕ => (z.1, z.2)) hb
    simp only [bondV] at hbond
    have hb1 := congrArg Prod.fst hbond
    have hb2 := congrArg Prod.snd hbond
    simp only at hb1 hb2
    by_cases hcchoice : (C.cell t.castSucc).1.val + 1 = (C.cell t.succ).1.val
    · apply hne t.succ
      apply Prod.ext <;> simp only [boxCellPoint] <;> omega
    · have hcback : (C.cell t.succ).1.val + 1 = (C.cell t.castSucc).1.val := by
        rcases hc with hc | hc
        · exact absurd hc hcchoice
        · exact hc
      apply hne t.castSucc
      apply Prod.ext <;> simp only [boxCellPoint] <;> omega
  simp only [chainSeam, hs, Finset.sum_const_zero]

/-- The configuration supported on an explicit list of global lattice bonds. -/
def supportConfig (S : List (Sym2 GridV)) (e : gridGraph.edgeSet) : Bool :=
  if e.1 ∈ S then true else false

/-- Lift a primal walk to the law supported on a list containing its global
edges.  Unlike a graph homomorphism out of `primalGraph` itself, this uses no
information about open bonds outside the given walk. -/
def supportWalk {k n : ℕ} {ω : gridGraph.edgeSet → Bool} {l r : BVert k n}
    (H : (primalGraph ω k n).Walk l r) (S : List (Sym2 GridV))
    (hS : ∀ e ∈ H.edges, e.map (fun v : BVert k n => v.1) ∈ S) :
    (primalGraph (supportConfig S) k n).Walk l r := by
  induction H with
  | nil => exact SimpleGraph.Walk.nil
  | @cons a b c hab w ih =>
      apply SimpleGraph.Walk.cons
      · obtain ⟨hadj, hopen⟩ := hab
        refine ⟨hadj, ?_⟩
        change supportConfig S ⟨s(a.1, b.1), hadj⟩ = true
        apply if_pos
        have hm : s(a, b) ∈ (SimpleGraph.Walk.cons
            (show (primalGraph ω k n).Adj a b from ⟨hadj, hopen⟩) w).edges :=
          List.mem_cons_self
        have hmem := hS s(a, b) hm
        change s(a.1, b.1) ∈ S at hmem
        exact hmem
      · apply ih
        intro e he
        exact hS e (by simp [he])

/-- A rightward extra bond outside the original right wall. -/
def extensionConfig (S : List (Sym2 GridV)) (ee : gridGraph.edgeSet)
    (e : gridGraph.edgeSet) : Bool :=
  if e.1 ∈ S ∨ e = ee then true else false

/-- Embedding the original box into the box with one extra right column and
one extra top row. -/
def enlargePoint {k n : ℕ} (v : BVert k n) : BVert (k + 1) (n + 1) :=
  ⟨v.1, by
    have hv := v.2
    simp only [inBox] at hv ⊢
    omega⟩

/-- One column to the right of the original right wall. -/
def extensionPoint {k n : ℕ} (v : BVert k n) : BVert (k + 1) (n + 1) :=
  ⟨((k : ℤ) + 2, v.1.2), by
    have hv := v.2
    simp only [inBox] at hv ⊢
    omega⟩

lemma extensionPoint_adj {k n : ℕ} {v : BVert k n} (hv : v ∈ rightWall k n) :
    gridAdj v.1 (extensionPoint v).1 := by
  right
  refine ⟨rfl, Or.inr ?_⟩
  change v.1.1 = (k : ℤ) + 1 at hv
  change (k : ℤ) + 2 = v.1.1 + 1
  omega

/-- The support walk remains open after adding the right extension. -/
def enlargedSupportHom {k n : ℕ} (S : List (Sym2 GridV))
    (ee : gridGraph.edgeSet) :
    primalGraph (supportConfig S) k n →g
      primalGraph (extensionConfig S ee) (k + 1) (n + 1) where
  toFun := enlargePoint
  map_rel' := by
    intro u v huv
    obtain ⟨hadj, hopen⟩ := huv
    refine ⟨hadj, ?_⟩
    change supportConfig S ⟨s(u.1, v.1), hadj⟩ = true at hopen
    have he : s(u.1, v.1) ∈ S := by
      by_cases h : s(u.1, v.1) ∈ S
      · exact h
      · simp [supportConfig, h] at hopen
    change extensionConfig S ee ⟨s(u.1, v.1), hadj⟩ = true
    exact if_pos (Or.inl he)

/-- The appended rightward step is open in the extension configuration. -/
lemma extensionStep {k n : ℕ} (S : List (Sym2 GridV))
    {v : BVert k n} (hv : v ∈ rightWall k n) :
    (primalGraph (extensionConfig S
      ⟨s(v.1, (extensionPoint v).1), extensionPoint_adj hv⟩) (k + 1) (n + 1)).Adj
        (enlargePoint v) (extensionPoint v) := by
  have hadj := extensionPoint_adj hv
  refine ⟨hadj, ?_⟩
  change extensionConfig S ⟨s(v.1, (extensionPoint v).1), hadj⟩
    ⟨s(v.1, (extensionPoint v).1), hadj⟩ = true
  exact if_pos (Or.inr rfl)

/-- Forget the membership proof on a box vertex. -/
def forgetPrimalHom (ω : gridGraph.edgeSet → Bool) (k n : ℕ) :
    primalGraph ω k n →g gridGraph where
  toFun := fun v => v.1
  map_rel' := fun h => h.1

/-- Integer-coordinate form of a box cell. -/
def boxCellPointZ {k n : ℕ} (c : Fin (k + 1) × Fin n) : GridV :=
  (((c.1 : ℕ) : ℤ), ((c.2 : ℕ) : ℤ))

/-- Disjointness of two walks is preserved after mapping both supports to the
ordinary global square lattice. -/
lemma disjoint_of_mapped_support {k n : ℕ} {ω : gridGraph.edgeSet → Bool}
    {l r b t : BVert k n} (H : (primalGraph ω k n).Walk l r)
    (V : (primalGraph ω k n).Walk b t)
    (hdisj : ∀ v : BVert k n, v ∈ H.support → v ∈ V.support → False)
    (z : GridV)
    (hzH : z ∈ (H.map (forgetPrimalHom ω k n)).support)
    (hzV : z ∈ (V.map (forgetPrimalHom ω k n)).support) : False := by
  rw [SimpleGraph.Walk.support_map] at hzH hzV
  obtain ⟨u, hu, hz⟩ := List.mem_map.mp hzH
  obtain ⟨v, hv, hzv⟩ := List.mem_map.mp hzV
  have huv : u = v := by
    apply Subtype.ext
    exact hz.trans hzv.symm
  exact hdisj u hu (huv ▸ hv)

/-- Each cell of the vertical cell chain lies in the global support of the
original vertical walk. -/
lemma verticalChainCell_mem_globalSupport {k n : ℕ} {ω : gridGraph.edgeSet → Bool}
    {b t : BVert k n} (V : (primalGraph ω k n).Walk b t)
    (hb : b.1.2 = 0) (ht : t.1.2 = (n : ℤ))
    (i : Fin (((V.toPath : (primalGraph ω k n).Walk b t).length) + 1)) :
    boxCellPointZ ((verticalCellChain (V.toPath : (primalGraph ω k n).Walk b t) V.toPath.property hb ht).cell i) ∈
      (V.map (forgetPrimalHom ω k n)).support := by
  let pv := (V.toPath : (primalGraph ω k n).Walk b t)
  have hmem0 := pv.getVert_mem_support i.val
  have hmem := SimpleGraph.Walk.support_toPath_subset_support V hmem0
  have heq : boxCellPointZ ((verticalCellChain (V.toPath : (primalGraph ω k n).Walk b t) V.toPath.property hb ht).cell i) =
      (pv.getVert i.val).1 := by
    apply Prod.ext
    · exact toBox_fst _
    · exact toBox_snd _
  rw [heq, SimpleGraph.Walk.support_map]
  exact List.mem_map_of_mem hmem

/-- **Box-crossing junction.**  An open left--right walk and an open
bottom--top walk in the same public box share a vertex.  The proof uses the
public seam separation theorem after enlarging the box by one right column and
one top row and extending the horizontal walk by one artificial open bond. -/
theorem exists_common_vertex_of_horizontal_vertical {k n : ℕ}
    {ω : gridGraph.edgeSet → Bool} {l r b t : BVert k n}
    (hl : l ∈ leftWall k n) (hr : r ∈ rightWall k n)
    (hb : b ∈ bottomWall k n) (ht : t ∈ topWall k n)
    (H : (primalGraph ω k n).Walk l r) (V : (primalGraph ω k n).Walk b t) :
    ∃ z : BVert k n, z ∈ H.support ∧ z ∈ V.support := by
  classical
  by_contra hcon
  push_neg at hcon
  let HG := H.map (forgetPrimalHom ω k n)
  let VG := V.map (forgetPrimalHom ω k n)
  let C := verticalCellChain (V.toPath : (primalGraph ω k n).Walk b t)
    V.toPath.property hb ht
  let ee : gridGraph.edgeSet :=
    ⟨s(r.1, (extensionPoint r).1), extensionPoint_adj hr⟩
  let S : List (Sym2 GridV) := HG.edges
  let Γ := extensionConfig S ee
  have hleft : ∀ (P Q : GridV) (hadj : gridAdj P Q),
      Γ ⟨s(P, Q), hadj⟩ = true →
      P ∈ HG.support ∨ P = (extensionPoint r).1 := by
    intro P Q hadj he
    change extensionConfig S ee ⟨s(P, Q), hadj⟩ = true at he
    by_cases hm : s(P, Q) ∈ S
    · left
      exact HG.fst_mem_support_of_mem_edges hm
    · have hee : (⟨s(P, Q), hadj⟩ : gridGraph.edgeSet) = ee := by
        by_cases hq : (⟨s(P, Q), hadj⟩ : gridGraph.edgeSet) = ee
        · exact hq
        · simp [extensionConfig, hm, hq] at he
      have hp : s(P, Q) = s(r.1, (extensionPoint r).1) := by
        simpa only [ee] using congrArg Subtype.val hee
      rcases Sym2.eq_iff.mp hp with ⟨hpq, _⟩ | ⟨hpq, _⟩
      · left
        rw [hpq]
        exact HG.end_mem_support
      · exact Or.inr hpq
  have hH : ∀ i j : ℕ, openH Γ i j = true → (chainSeam C).mh i j = 0 := by
    intro i j hopen
    obtain ⟨hadj, he⟩ := openH_eq_true.mp hopen
    change Γ ⟨s(((i : ℤ), (j : ℤ)), (((i : ℤ)) + 1, (j : ℤ))), hadj⟩ = true at he
    apply chainSeam_mh_eq_zero_of_ne_cellPoint
    · intro u hu
      have hl := hleft _ _ hadj he
      have huZ : (((i : ℕ) : ℤ), ((j : ℕ) : ℤ)) = boxCellPointZ (C.cell u) := by
        apply Prod.ext
        · change ((i : ℕ) : ℤ) = (((C.cell u).1 : ℕ) : ℤ)
          exact_mod_cast congrArg Prod.fst hu
        · change ((j : ℕ) : ℤ) = (((C.cell u).2 : ℕ) : ℤ)
          exact_mod_cast congrArg Prod.snd hu
      have hv : (((i : ℕ) : ℤ), ((j : ℕ) : ℤ)) ∈ VG.support := by
        rw [huZ]
        exact verticalChainCell_mem_globalSupport V hb ht u
      rcases hl with hl | hl
      · exact disjoint_of_mapped_support H V hcon _ hl hv
      · have hx := congrArg Prod.fst hl
        have hxu := congrArg Prod.fst hu
        have hux := (C.cell u).1.isLt
        simp [boxCellPoint, extensionPoint] at hx hxu
        omega
    · intro hu
      have hl := hleft _ _ hadj he
      have hy := congrArg Prod.snd hu
      rcases hl with hl | hl
      · simp only [HG, SimpleGraph.Walk.support_map] at hl
        obtain ⟨v, hv, hvz⟩ := List.mem_map.mp hl
        have hvbox := v.2
        simp only [inBox] at hvbox
        have hvy := congrArg Prod.snd hvz
        have hend := C.end_row
        simp [boxCellPoint] at hy
        simp only at hvy hend
        have hyj : j = n + 1 := by omega
        have hyjZ : ((j : ℕ) : ℤ) = (n : ℤ) + 1 := by exact_mod_cast hyj
        have hvyeq : v.1.2 = (n : ℤ) + 1 := hvy.trans hyjZ
        omega
      · have hx := congrArg Prod.fst hl
        have hxu := congrArg Prod.fst hu
        have hux := (C.cell (Fin.last C.len)).1.isLt
        simp [boxCellPoint, extensionPoint] at hx hxu
        omega
  have hV : ∀ i j : ℕ, openV Γ i j = true → (chainSeam C).mv i j = 0 := by
    intro i j hopen
    obtain ⟨hadj, he⟩ := openV_eq_true.mp hopen
    change Γ ⟨s(((i : ℤ), (j : ℤ)), ((i : ℤ), ((j : ℤ) + 1))), hadj⟩ = true at he
    apply chainSeam_mv_eq_zero_of_ne_cellPoint
    intro u hu
    have hl := hleft _ _ hadj he
    have huZ : (((i : ℕ) : ℤ), ((j : ℕ) : ℤ)) = boxCellPointZ (C.cell u) := by
      apply Prod.ext
      · change ((i : ℕ) : ℤ) = (((C.cell u).1 : ℕ) : ℤ)
        exact_mod_cast congrArg Prod.fst hu
      · change ((j : ℕ) : ℤ) = (((C.cell u).2 : ℕ) : ℤ)
        exact_mod_cast congrArg Prod.snd hu
    have hv : (((i : ℕ) : ℤ), ((j : ℕ) : ℤ)) ∈ VG.support := by
      rw [huZ]
      exact verticalChainCell_mem_globalSupport V hb ht u
    rcases hl with hl | hl
    · exact disjoint_of_mapped_support H V hcon _ hl hv
    · have hx := congrArg Prod.fst hl
      have hxu := congrArg Prod.fst hu
      have hux := (C.cell u).1.isLt
      simp [boxCellPoint, extensionPoint] at hx hxu
      omega
  have hS : ∀ e ∈ H.edges, e.map (fun v : BVert k n => v.1) ∈ S := by
    intro e he
    simp only [S, HG, SimpleGraph.Walk.edges_map]
    exact List.mem_map_of_mem he
  let sw := supportWalk H S hS
  let ew := (sw.map (enlargedSupportHom S ee)).append
    (SimpleGraph.Walk.cons (extensionStep S hr) SimpleGraph.Walk.nil)
  let f : primalGraph Γ (k + 1) (n + 1) →g
      boxGraph (openSeam (openH Γ) (openV Γ)) :=
    { toFun := toBox
      map_rel' := by
        intro u v huv
        exact boxAdj_of_primal_adj huv }
  have hlu : (toBox (enlargePoint (k := k) (n := n) l)).1 = 0 := by
    apply Fin.ext
    change l.1.1 = 0 at hl
    have hx : (((toBox (enlargePoint (k := k) (n := n) l)).1 : ℕ) : ℤ) = 0 := by
      calc
        _ = (enlargePoint (k := k) (n := n) l).1.1 := toBox_fst _
        _ = 0 := hl
    apply Int.ofNat.inj
    exact hx
  have hru : (toBox (extensionPoint (k := k) (n := n) r)).1 =
      Fin.last ((k + 1) + 1) := by
    apply Fin.ext
    have hx : (((toBox (extensionPoint (k := k) (n := n) r)).1 : ℕ) : ℤ) =
        (k : ℤ) + 2 := by
      rw [toBox_fst]
      rfl
    simp only [Fin.val_last]
    apply Int.ofNat.inj
    exact hx
  exact closed_chain_blocks C (openH Γ) (openV Γ) hH hV hlu hru (ew.map f)

/-- FKG for a public horizontal and vertical crossing in the same box. -/
theorem mul_le_inter_primalOpenVerticalCrossing (p : unitInterval) (k₁ n₁ k₂ n₂ : ℕ) :
    (percolation gridGraph p) {ω | PrimalOpenCrossing ω k₁ n₁} *
        (percolation gridGraph p) {ω | PrimalVerticalCrossing ω k₂ n₂} ≤
      (percolation gridGraph p)
        ({ω | PrimalOpenCrossing ω k₁ n₁} ∩
          {ω | PrimalVerticalCrossing ω k₂ n₂}) := by
  exact mul_le_inter_percolation p
    (measurableSet_primalOpenCrossing k₁ n₁) (isUpperSet_primalOpenCrossing k₁ n₁)
    (measurableSet_primalVerticalCrossing k₂ n₂) (isUpperSet_primalVerticalCrossing k₂ n₂)

end

end FK.OrdinaryWideCrossingSymmetry

#print axioms FK.OrdinaryWideCrossingSymmetry.primalOpenCrossing_mono_config
#print axioms FK.OrdinaryWideCrossingSymmetry.measure_shiftedHorizontalCrossing
#print axioms FK.OrdinaryWideCrossingSymmetry.shiftedHorizontalCrossing_mass_ge_half_of_le_height
#print axioms FK.OrdinaryWideCrossingSymmetry.verticalCrossing_transposePrimal_iff
#print axioms FK.OrdinaryWideCrossingSymmetry.measure_verticalCrossing
#print axioms FK.OrdinaryWideCrossingSymmetry.verticalCrossing_mass_ge_half
#print axioms FK.OrdinaryWideCrossingSymmetry.measure_shiftedVerticalCrossing
#print axioms FK.OrdinaryWideCrossingSymmetry.mul_le_inter_percolation
#print axioms FK.OrdinaryWideCrossingSymmetry.mul_le_inter_primalOpenCrossing
#print axioms FK.OrdinaryWideCrossingSymmetry.mul_le_inter_primalOpenVerticalCrossing
#print axioms FK.OrdinaryWideCrossingSymmetry.verticalCellChain
#print axioms FK.OrdinaryWideCrossingSymmetry.chainSeam_mh_eq_zero_of_ne_cellPoint
#print axioms FK.OrdinaryWideCrossingSymmetry.chainSeam_mv_eq_zero_of_ne_cellPoint
#print axioms FK.OrdinaryWideCrossingSymmetry.supportWalk
#print axioms FK.OrdinaryWideCrossingSymmetry.disjoint_of_mapped_support
#print axioms FK.OrdinaryWideCrossingSymmetry.verticalChainCell_mem_globalSupport
#print axioms FK.OrdinaryWideCrossingSymmetry.exists_common_vertex_of_horizontal_vertical
