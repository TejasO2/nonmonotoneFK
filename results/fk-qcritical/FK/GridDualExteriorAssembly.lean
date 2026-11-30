import FK.ExteriorForcedCellularSealed
import FK.GridRectangleCofinal
import FK.SealedSeparation
import FK.SquareLatticeStar

/-!
# Cofinal exterior assembly for square-grid dual regions

This file develops the exhaustion-side part of the exterior-forced sealed
window argument. A split representation of a full rectangle can be restricted
to any smaller global dual region. Every nonempty finite set of grid cells has
an enclosing translated rectangle whose right side meets the region at an
extreme cell and whose next cell to the right is outside. These are the two
geometric steps needed to obtain an exterior-incident cut from the genuine
metric dual closed-boundary exhaustion; no all-open boundary is assumed.
-/

namespace FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.SplitDualRegionWindow

open Set
open scoped Classical
open FK.Configuration
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid
open FK.Finite.PlaneMatroid.Cellular.Rotation
open FK.PlaneTopology

variable {V F : Type*} {P : LabelledDualPair} {G : SimpleGraph V}
variable {GD : SimpleGraph F} {edge : G.edgeSet ≃ GD.edgeSet}
variable {B : LabelledSimpleGraphEmbedding P.primal G} {D : Set P.Face} {U : Set F}

/-- Local faces representing a prescribed subset of the global region. -/
def representedLocalRegion (W : SplitDualRegionWindow (GD := GD) (edge := edge) B D U)
    (U' : Set F) : Set P.Face :=
  {x | x ∈ D ∧ W.face x ∈ U'}

/-- Restrict a split representation to a smaller global region. The global
endpoints are unchanged. -/
def restrictRegion (W : SplitDualRegionWindow (GD := GD) (edge := edge) B D U)
    (U' : Set F) (hU' : U' ⊆ U) :
    SplitDualRegionWindow (GD := GD) (edge := edge) B
      (W.representedLocalRegion U') U' where
  face := W.face
  globalSource := W.globalSource
  globalTarget := W.globalTarget
  face_mem _ hx := hx.2
  mem_face y hy := by
    obtain ⟨x, hxD, hx⟩ := W.mem_face y (hU' hy)
    exact ⟨x, ⟨hxD, hx.symm ▸ hy⟩, hx⟩
  face_injOn _ hx _ hy := W.face_injOn hx.1 hy.1
  globalSource_eq e he := W.globalSource_eq e he.1
  globalTarget_eq e he := W.globalTarget_eq e he.1
  globalSource_notMem e he := by
    by_cases hs : P.faceDual.source e ∈ D
    · have hs' : W.face (P.faceDual.source e) ∉ U' := fun h => he ⟨hs, h⟩
      rw [W.globalSource_eq e hs]
      exact hs'
    · exact fun h => W.globalSource_notMem e hs (hU' h)
  globalTarget_notMem e he := by
    by_cases ht : P.faceDual.target e ∈ D
    · have ht' : W.face (P.faceDual.target e) ∉ U' := fun h => he ⟨ht, h⟩
      rw [W.globalTarget_eq e ht]
      exact ht'
    · exact fun h => W.globalTarget_notMem e ht (hU' h)
  endpoint := W.endpoint
  internal ha hb h := W.internal ha.1 hb.1 h

@[simp] lemma restrictRegion_face (W : SplitDualRegionWindow (GD := GD) (edge := edge) B D U)
    (U' : Set F) (hU' : U' ⊆ U) (x : P.Face) :
    (W.restrictRegion U' hU').face x = W.face x := rfl

@[simp] lemma restrictRegion_globalSource
    (W : SplitDualRegionWindow (GD := GD) (edge := edge) B D U)
    (U' : Set F) (hU' : U' ⊆ U) (e : P.Edge) :
    (W.restrictRegion U' hU').globalSource e = W.globalSource e := rfl

@[simp] lemma restrictRegion_globalTarget
    (W : SplitDualRegionWindow (GD := GD) (edge := edge) B D U)
    (U' : Set F) (hU' : U' ⊆ U) (e : P.Edge) :
    (W.restrictRegion U' hU').globalTarget e = W.globalTarget e := rfl

end FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.SplitDualRegionWindow

namespace FK.PlaneTopology.GridDualExteriorAssembly

open Set Metric
open scoped Classical
open FK.Configuration
open CurvatureVariance.Infra.Percolation
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid.Cellular.Rotation
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair

/-- Bounding data for a nonempty finite cell set, with a distinguished cell of
maximum first coordinate. -/
structure RightExitBounds (U : Set GridV) where
  radius : ℕ
  right : GridV
  right_mem : right ∈ U
  right_max : ∀ z ∈ U, z.1 ≤ right.1
  coordinate_bound : ∀ z ∈ U, z.1.natAbs ≤ radius ∧ z.2.natAbs ≤ radius

/-- Every nonempty finite cell set has explicit square-coordinate bounds and a
rightmost cell. -/
theorem exists_rightExitBounds {U : Set GridV} (hU : U.Finite) (hUne : U.Nonempty) :
    Nonempty (RightExitBounds U) := by
  classical
  obtain ⟨b, hbU, hb⟩ := Set.exists_max_image U
    (fun z : GridV => max z.1.natAbs z.2.natAbs) hU hUne
  obtain ⟨r, hrU, hr⟩ := Set.exists_max_image U (fun z : GridV => z.1) hU hUne
  let K := max b.1.natAbs b.2.natAbs
  refine ⟨{
    radius := K
    right := r
    right_mem := hrU
    right_max := hr
    coordinate_bound := ?_ }⟩
  intro z hz
  have h := hb z hz
  exact ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩

namespace RightExitBounds

variable {U : Set GridV} (Q : RightExitBounds U)

/-- The lower-left corner of the enclosing rectangle. -/
def lowerLeft : GridV := (-(Q.radius : ℤ), -(Q.radius : ℤ))

/-- Its number of cells in the vertical direction is `2*radius+1`. -/
def height : ℕ := 2 * Q.radius

/-- Its right side is immediately to the right of the distinguished rightmost
cell. -/
def width : ℕ := (Q.right.1 + (Q.radius : ℤ)).toNat

lemma right_add_radius_nonneg : 0 ≤ Q.right.1 + (Q.radius : ℤ) := by
  have h := (Q.coordinate_bound Q.right Q.right_mem).1
  have h' := (natAbs_le_iff Q.right.1 Q.radius).mp h
  omega

lemma width_cast : (Q.width : ℤ) = Q.right.1 + (Q.radius : ℤ) := by
  exact Int.toNat_of_nonneg Q.right_add_radius_nonneg

lemma fst_mem_intro (z : GridV) (hz : z ∈ U) :
    0 ≤ z.1 + (Q.radius : ℤ) ∧ z.1 + (Q.radius : ℤ) ≤ (Q.width : ℤ) := by
  have hb := (natAbs_le_iff z.1 Q.radius).mp (Q.coordinate_bound z hz).1
  rw [Q.width_cast]
  have hr := Q.right_max z hz
  omega

lemma snd_mem_intro (z : GridV) (hz : z ∈ U) :
    0 ≤ z.2 + (Q.radius : ℤ) ∧ z.2 + (Q.radius : ℤ) ≤ (Q.height : ℤ) := by
  have hb := (natAbs_le_iff z.2 Q.radius).mp (Q.coordinate_bound z hz).2
  have hh : (Q.height : ℤ) = 2 * (Q.radius : ℤ) := by simp [height]
  rw [hh]
  omega

/-- Local coordinates of any represented cell. -/
def cell (z : GridV) (hz : z ∈ U) : Cell Q.width Q.height where
  fst := ⟨(z.1 + (Q.radius : ℤ)).toNat, by
    have h := Q.fst_mem_intro z hz
    have hlt : (z.1 + (Q.radius : ℤ)).toNat ≤ Q.width := by
      have hc := Int.toNat_of_nonneg h.1
      have hw := Q.width_cast
      omega
    omega⟩
  snd := ⟨(z.2 + (Q.radius : ℤ)).toNat, by
    have h := Q.snd_mem_intro z hz
    have hlt : (z.2 + (Q.radius : ℤ)).toNat ≤ Q.height := by
      have hc := Int.toNat_of_nonneg h.1
      omega
    omega⟩

lemma cell_fst_cast (z : GridV) (hz : z ∈ U) :
    (((Q.cell z hz).1.val : ℕ) : ℤ) = z.1 + (Q.radius : ℤ) := by
  exact Int.toNat_of_nonneg (Q.fst_mem_intro z hz).1

lemma cell_snd_cast (z : GridV) (hz : z ∈ U) :
    (((Q.cell z hz).2.val : ℕ) : ℤ) = z.2 + (Q.radius : ℤ) := by
  exact Int.toNat_of_nonneg (Q.snd_mem_intro z hz).1

/-- The local cell coordinates recover the original global cell. -/
theorem lowerLeft_add_interiorCentre_cell (z : GridV) (hz : z ∈ U) :
    Q.lowerLeft + interiorCentre (Q.cell z hz) = z := by
  apply Prod.ext
  · change -(Q.radius : ℤ) + (((Q.cell z hz).1.val : ℕ) : ℤ) = z.1
    rw [Q.cell_fst_cast z hz]
    ring
  · change -(Q.radius : ℤ) + (((Q.cell z hz).2.val : ℕ) : ℤ) = z.2
    rw [Q.cell_snd_cast z hz]
    ring

/-- The distinguished rightmost cell lies in the last local cell column. -/
theorem right_cell_fst : (Q.cell Q.right Q.right_mem).1.val = Q.width := by
  apply Int.ofNat_inj.mp
  rw [Q.cell_fst_cast, Q.width_cast]

/-- The cell immediately across the right side is outside `U`. -/
theorem right_external_notMem :
    Q.lowerLeft + interiorCentre (Q.cell Q.right Q.right_mem) + ((1, 0) : GridV) ∉ U := by
  rw [Q.lowerLeft_add_interiorCentre_cell]
  intro h
  have hm := Q.right_max _ h
  change Q.right.1 + 1 ≤ Q.right.1 at hm
  omega

/-- The distinguished cell, as an interior face of the concrete rectangular
cell pair. -/
def rightCell : Cell Q.width Q.height := Q.cell Q.right Q.right_mem

/-- The actual vertical bond on the right side of the distinguished cell. -/
def rightExitEdge : Edge Q.width Q.height := rightSide Q.rightCell

/-- All global cell centres represented by the enclosing rectangle. -/
def fullCellRange : Set GridV :=
  Set.range (fun c : Cell Q.width Q.height => Q.lowerLeft + interiorCentre c)

/-- Every cell of the original finite region is represented in the rectangle. -/
theorem subset_fullCellRange : U ⊆ Q.fullCellRange := by
  intro z hz
  exact ⟨Q.cell z hz, Q.lowerLeft_add_interiorCentre_cell z hz⟩

/-- The local spherical-cell region corresponding to `U`. -/
def localCellRegion : Set (Face Q.width Q.height) :=
  Set.range (fun z : U => some (Q.cell z.1 z.2))

lemma rightCell_mem_localCellRegion : some Q.rightCell ∈ Q.localCellRegion := by
  exact ⟨⟨Q.right, Q.right_mem⟩, rfl⟩

lemma none_notMem_localCellRegion : none ∉ Q.localCellRegion := by
  rintro ⟨z, hz⟩
  simp at hz

/-- The distinguished right side has exactly the extreme cell on its left and
the single spherical exterior on its right. -/
theorem dualSource_rightExitEdge :
    (rectanglePair Q.width Q.height).faceDual.source Q.rightExitEdge = some Q.rightCell := by
  change verticalLeft Q.rightCell.1.succ Q.rightCell.2 = some Q.rightCell
  apply verticalLeft_eq_some_iff.mpr
  exact ⟨by simp [rightExitEdge, rightSide], rfl⟩

theorem dualTarget_rightExitEdge :
    (rectanglePair Q.width Q.height).faceDual.target Q.rightExitEdge = none := by
  change verticalRight Q.rightCell.1.succ Q.rightCell.2 = none
  unfold verticalRight
  rw [dif_pos]
  change Q.rightCell.1.val + 1 = Q.width + 1
  rw [show Q.rightCell.1.val = Q.width from Q.right_cell_fst]

/-- Consequently the right side is an exterior-incident edge of the actual
local vertex cut. -/
theorem rightExitEdge_mem_vertexCut :
    Q.rightExitEdge ∈ (rectanglePair Q.width Q.height).faceDual.vertexCut
      Q.localCellRegion := by
  apply Or.inl
  rw [Q.dualSource_rightExitEdge, Q.dualTarget_rightExitEdge]
  exact ⟨Q.rightCell_mem_localCellRegion, Q.none_notMem_localCellRegion⟩

/-- The lower/left global endpoint of the selected crossing is the rightmost
cell itself. -/
theorem translatedGlobalLo_rightExitEdge :
    GridRectangleCofinal.translatedGlobalLo Q.lowerLeft Q.rightExitEdge = Q.right := by
  have hlo : globalLo Q.rightExitEdge = interiorCentre Q.rightCell := by
    apply Prod.ext <;> simp [rightExitEdge, rightSide, globalLo, interiorCentre]
  change Q.lowerLeft + globalLo Q.rightExitEdge = Q.right
  rw [hlo]
  exact Q.lowerLeft_add_interiorCentre_cell Q.right Q.right_mem

/-- The upper/right global endpoint is the external cell immediately across
the rectangle's right side. -/
theorem translatedGlobalHi_rightExitEdge :
    GridRectangleCofinal.translatedGlobalHi Q.lowerLeft Q.rightExitEdge =
      Q.right + ((1, 0) : GridV) := by
  have hhi : globalHi Q.rightExitEdge = interiorCentre Q.rightCell + ((1, 0) : GridV) := by
    apply Prod.ext <;>
      simp [rightExitEdge, rightSide, globalHi, interiorCentre, Prod.add_def]
  change Q.lowerLeft + globalHi Q.rightExitEdge = Q.right + ((1, 0) : GridV)
  rw [hhi, ← add_assoc]
  change Q.lowerLeft + interiorCentre (Q.cell Q.right Q.right_mem) + ((1, 0) : GridV) = _
  rw [Q.lowerLeft_add_interiorCentre_cell]

/-- In particular, the prescribed global target of the selected crossing lies
outside the original finite region. -/
theorem translatedGlobalHi_rightExitEdge_notMem :
    GridRectangleCofinal.translatedGlobalHi Q.lowerLeft Q.rightExitEdge ∉ U := by
  rw [Q.translatedGlobalHi_rightExitEdge]
  have h := Q.right_external_notMem
  rw [Q.lowerLeft_add_interiorCentre_cell] at h
  exact h

end RightExitBounds

namespace RectangleCellFacts

open GridRectangleCofinal

/-- Interior cell centres are injective. -/
theorem interiorCentre_injective {m n : ℕ} :
    Function.Injective (@interiorCentre m n) := by
  intro c d h
  apply Sum.inl.inj (α := Cell m n) (β := ExteriorCell m n)
  apply cellCentre_injective
  exact h

/-- Translation does not change square-grid adjacency. -/
theorem gridAdj_add_left_iff (a p q : GridV) :
    gridAdj (a + p) (a + q) ↔ gridAdj p q := by
  rcases a with ⟨a, b⟩
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [gridAdj, Prod.add_def, Prod.fst, Prod.snd]
  omega

/-- The lower/left endpoint formula agrees with an interior source face. -/
theorem globalLo_eq_interiorCentre_of_dualSource {m n : ℕ}
    {e : Edge m n} {c : Cell m n}
    (h : (rectanglePair m n).faceDual.source e = some c) :
    globalLo e = interiorCentre c := by
  cases e with
  | inl e =>
      rcases e with ⟨i, j⟩
      change horizontalLower i j = some c at h
      by_cases hj : j.val = 0
      · simp [horizontalLower, hj] at h
      · simp only [horizontalLower, hj, dite_false, Option.some.injEq] at h
        subst c
        simp only [globalLo, interiorCentre]
        congr 1 <;> omega
  | inr e =>
      rcases e with ⟨i, j⟩
      change verticalLeft i j = some c at h
      by_cases hi : i.val = 0
      · simp [verticalLeft, hi] at h
      · simp only [verticalLeft, hi, dite_false, Option.some.injEq] at h
        subst c
        simp only [globalLo, interiorCentre]
        congr 1 <;> omega

/-- The upper/right endpoint formula agrees with an interior target face. -/
theorem globalHi_eq_interiorCentre_of_dualTarget {m n : ℕ}
    {e : Edge m n} {c : Cell m n}
    (h : (rectanglePair m n).faceDual.target e = some c) :
    globalHi e = interiorCentre c := by
  cases e with
  | inl e =>
      rcases e with ⟨i, j⟩
      change horizontalUpper i j = some c at h
      by_cases hj : j.val = n + 1
      · simp [horizontalUpper, hj] at h
      · simp only [horizontalUpper, hj, dite_false, Option.some.injEq] at h
        subst c
        rfl
  | inr e =>
      rcases e with ⟨i, j⟩
      change verticalRight i j = some c at h
      by_cases hi : i.val = m + 1
      · simp [verticalRight, hi] at h
      · simp only [verticalRight, hi, dite_false, Option.some.injEq] at h
        subst c
        rfl

/-- If the lower/left global endpoint is an interior centre, the concrete dual
source is also an interior face. -/
theorem dualSource_isSome_of_globalLo_eq {m n : ℕ}
    {e : Edge m n} {c : Cell m n} (h : globalLo e = interiorCentre c) :
    ∃ d : Cell m n, (rectanglePair m n).faceDual.source e = some d := by
  cases e with
  | inl e =>
      rcases e with ⟨i, j⟩
      by_cases hj : j.val = 0
      · exfalso
        have hy := congrArg Prod.snd h
        simp only [globalLo, interiorCentre] at hy
        change (j.val : ℤ) - 1 = (c.2.val : ℤ) at hy
        omega
      · refine ⟨(i, ⟨j.val - 1, by omega⟩), ?_⟩
        change horizontalLower i j = some (i, ⟨j.val - 1, by omega⟩)
        simp [horizontalLower, hj]
  | inr e =>
      rcases e with ⟨i, j⟩
      by_cases hi : i.val = 0
      · exfalso
        have hx := congrArg Prod.fst h
        simp only [globalLo, interiorCentre] at hx
        change (i.val : ℤ) - 1 = (c.1.val : ℤ) at hx
        omega
      · refine ⟨(⟨i.val - 1, by omega⟩, j), ?_⟩
        change verticalLeft i j = some (⟨i.val - 1, by omega⟩, j)
        simp [verticalLeft, hi]

/-- If the upper/right global endpoint is an interior centre, the concrete dual
target is also an interior face. -/
theorem dualTarget_isSome_of_globalHi_eq {m n : ℕ}
    {e : Edge m n} {c : Cell m n} (h : globalHi e = interiorCentre c) :
    ∃ d : Cell m n, (rectanglePair m n).faceDual.target e = some d := by
  cases e with
  | inl e =>
      rcases e with ⟨i, j⟩
      by_cases hj : j.val = n + 1
      · exfalso
        have hy := congrArg Prod.snd h
        simp only [globalHi, interiorCentre] at hy
        change (j.val : ℤ) = (c.2.val : ℤ) at hy
        have hc := c.2.isLt
        omega
      · refine ⟨(i, ⟨j.val, by omega⟩), ?_⟩
        change horizontalUpper i j = some (i, ⟨j.val, by omega⟩)
        simp [horizontalUpper, hj]
  | inr e =>
      rcases e with ⟨i, j⟩
      by_cases hi : i.val = m + 1
      · exfalso
        have hx := congrArg Prod.fst h
        simp only [globalHi, interiorCentre] at hx
        change (i.val : ℤ) = (c.1.val : ℤ) at hx
        have hc := c.1.isLt
        omega
      · refine ⟨(⟨i.val, by omega⟩, j), ?_⟩
        change verticalRight i j = some (⟨i.val, by omega⟩, j)
        simp [verticalRight, hi]

/-- Extract an actual labelled incidence from a connection-graph adjacency. -/
theorem exists_joins_of_connectionAdj {m n : ℕ} {a b : Face m n}
    (h : ((rectanglePair m n).faceDual.connectionGraph
      (rectanglePair m n).faceDual.freeBoundary
      (rectanglePair m n).faceDual.allOpen).Adj a b) :
    ∃ e : Edge m n, (rectanglePair m n).faceDual.Joins e a b := by
  rcases h.2 with hf | ⟨e, _, hjoin⟩
  · exact (h.1 hf).elim
  · exact ⟨e, hjoin⟩

/-- Every square-grid adjacency between represented interior cells lifts to a
concrete label of the rectangular face dual. -/
theorem exists_joins_of_interiorCentre_adj {m n : ℕ} {c d : Cell m n}
    (h : gridAdj (interiorCentre c) (interiorCentre d)) :
    ∃ e : Edge m n, (rectanglePair m n).faceDual.Joins e (some c) (some d) := by
  rcases h with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
  · -- `c` is immediately above `d`; use the lower cell `d` as index.
    change (c.2.val : ℤ) = (d.2.val : ℤ) + 1 at hy
    have hd : d.2.val < n := by
      have hc := c.2.isLt
      omega
    let j : Fin n := ⟨d.2.val, hd⟩
    have hdj : j.castSucc = d.2 := Fin.ext rfl
    have hcj : j.succ = c.2 := by
      apply Fin.ext
      simp only [Fin.val_succ]
      dsimp [j]
      omega
    have hcd : c.1 = d.1 := by
      apply Fin.ext
      change (c.1.val : ℤ) = (d.1.val : ℤ) at hx
      exact_mod_cast hx
    obtain ⟨e, he⟩ := exists_joins_of_connectionAdj
      (dual_adj_vertical_cells (m := m) (n := n) c.1 j)
    have hc : c = (c.1, j.succ) := Prod.ext rfl hcj.symm
    have hd : d = (d.1, j.castSucc) := Prod.ext rfl hdj.symm
    refine ⟨e, ?_⟩
    rw [hc, hd, hcd.symm]
    exact he.symm
  · -- `d` is immediately above `c`; use the lower cell `c` as index.
    change (d.2.val : ℤ) = (c.2.val : ℤ) + 1 at hy
    have hc : c.2.val < n := by
      have hd := d.2.isLt
      omega
    let j : Fin n := ⟨c.2.val, hc⟩
    have hcj : j.castSucc = c.2 := Fin.ext rfl
    have hdj : j.succ = d.2 := by
      apply Fin.ext
      simp only [Fin.val_succ]
      dsimp [j]
      omega
    have hcd : c.1 = d.1 := by
      apply Fin.ext
      change (c.1.val : ℤ) = (d.1.val : ℤ) at hx
      exact_mod_cast hx
    obtain ⟨e, he⟩ := exists_joins_of_connectionAdj
      (dual_adj_vertical_cells (m := m) (n := n) c.1 j)
    have hc : c = (c.1, j.castSucc) := Prod.ext rfl hcj.symm
    have hd : d = (d.1, j.succ) := Prod.ext rfl hdj.symm
    refine ⟨e, ?_⟩
    rw [hc, hd, hcd.symm]
    exact he
  · -- `c` is immediately to the right of `d`; use the left cell `d`.
    change (c.1.val : ℤ) = (d.1.val : ℤ) + 1 at hx
    have hd : d.1.val < m := by
      have hc := c.1.isLt
      omega
    let i : Fin m := ⟨d.1.val, hd⟩
    have hdi : i.castSucc = d.1 := Fin.ext rfl
    have hci : i.succ = c.1 := by
      apply Fin.ext
      simp only [Fin.val_succ]
      dsimp [i]
      omega
    have hcd : c.2 = d.2 := by
      apply Fin.ext
      change (c.2.val : ℤ) = (d.2.val : ℤ) at hy
      exact_mod_cast hy
    obtain ⟨e, he⟩ := exists_joins_of_connectionAdj
      (dual_adj_horizontal_cells (m := m) (n := n) i c.2)
    have hc : c = (i.succ, c.2) := Prod.ext hci.symm rfl
    have hd : d = (i.castSucc, d.2) := Prod.ext hdi.symm rfl
    refine ⟨e, ?_⟩
    rw [hc, hd, hcd.symm]
    exact he.symm
  · -- `d` is immediately to the right of `c`; use the left cell `c`.
    change (d.1.val : ℤ) = (c.1.val : ℤ) + 1 at hx
    have hc : c.1.val < m := by
      have hd := d.1.isLt
      omega
    let i : Fin m := ⟨c.1.val, hc⟩
    have hci : i.castSucc = c.1 := Fin.ext rfl
    have hdi : i.succ = d.1 := by
      apply Fin.ext
      simp only [Fin.val_succ]
      dsimp [i]
      omega
    have hcd : c.2 = d.2 := by
      apply Fin.ext
      change (c.2.val : ℤ) = (d.2.val : ℤ) at hy
      exact_mod_cast hy
    obtain ⟨e, he⟩ := exists_joins_of_connectionAdj
      (dual_adj_horizontal_cells (m := m) (n := n) i c.2)
    have hc : c = (i.castSucc, c.2) := Prod.ext hci.symm rfl
    have hd : d = (i.succ, d.2) := Prod.ext hdi.symm rfl
    refine ⟨e, ?_⟩
    rw [hc, hd, hcd.symm]
    exact he

end RectangleCellFacts

namespace RectangleSplitAssembly

open RectangleCellFacts
open FK.PlaneTopology.CellularSealed
open FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding

/-- All interior cell centres of a translated rectangle. -/
def rectangleCellRange (a : GridV) (m n : ℕ) : Set GridV :=
  Set.range (fun c : Cell m n => a + interiorCentre c)

/-- The rotation faces corresponding to bounded rectangular cells. -/
def boundedRotationFaces {m n : ℕ} (R : RotationSphere (rectanglePrimal m n))
    (faceEquiv : R.toRotationSystem.Face ≃ Face m n) : Set R.toRotationSystem.Face :=
  {f | ∃ c : Cell m n, faceEquiv f = some c}

/-- Global centre assigned to a bounded rotation face. The value at the
exterior is unused and deliberately has no global coherence role. -/
def representedFaceCentre {m n : ℕ} (R : RotationSphere (rectanglePrimal m n))
    (faceEquiv : R.toRotationSystem.Face ≃ Face m n) (a : GridV)
    (f : R.toRotationSystem.Face) : GridV :=
  match faceEquiv f with
  | none => a
  | some c => a + interiorCentre c

/-- Split global representation of the full bounded part of a rectangular
rotation window. The inputs are the exact face identification and its two
endpoint formulas; no global spherical dual vertex is assigned to the
exterior. -/
def fullSplitWindow {m n : ℕ} (R : RotationSphere (rectanglePrimal m n))
    (faceEquiv : R.toRotationSystem.Face ≃ Face m n)
    (hsource : ∀ e, faceEquiv (R.toRotationSystem.dualPair.faceDual.source e) =
      (rectanglePair m n).faceDual.source e)
    (htarget : ∀ e, faceEquiv (R.toRotationSystem.dualPair.faceDual.target e) =
      (rectanglePair m n).faceDual.target e)
    (a : GridV) :
    SplitDualRegionWindow (P := R.toRotationSystem.dualPair)
      (GD := gridDual) (edge := gridCrossEquiv)
      (GridRectangleCofinal.translatedGridPrimalEmbedding a)
      (boundedRotationFaces R faceEquiv) (rectangleCellRange a m n) where
  face := representedFaceCentre R faceEquiv a
  globalSource := GridRectangleCofinal.translatedGlobalLo a
  globalTarget := GridRectangleCofinal.translatedGlobalHi a
  face_mem f hf := by
    obtain ⟨c, hc⟩ := hf
    exact ⟨c, by simp [representedFaceCentre, hc]⟩
  mem_face y hy := by
    obtain ⟨c, rfl⟩ := hy
    let f : R.toRotationSystem.Face := faceEquiv.symm (some c)
    refine ⟨f, ⟨c, Equiv.apply_symm_apply _ _⟩, ?_⟩
    simp [representedFaceCentre, f]
  face_injOn f hf g hg hfg := by
    obtain ⟨c, hc⟩ := hf
    obtain ⟨d, hd⟩ := hg
    have hadd : a + interiorCentre c = a + interiorCentre d := by
      simpa only [representedFaceCentre, hc, hd] using hfg
    have hcd : c = d := interiorCentre_injective (add_left_cancel hadd)
    apply faceEquiv.injective
    rw [hc, hd, hcd]
  globalSource_eq e he := by
    obtain ⟨c, hc⟩ := he
    have hc' : (rectanglePair m n).faceDual.source e = some c :=
      (hsource e).symm.trans hc
    have hlo := globalLo_eq_interiorCentre_of_dualSource hc'
    change a + globalLo e = representedFaceCentre R faceEquiv a
      (R.toRotationSystem.dualPair.faceDual.source e)
    simp only [representedFaceCentre, hc]
    rw [hlo]
  globalTarget_eq e he := by
    obtain ⟨c, hc⟩ := he
    have hc' : (rectanglePair m n).faceDual.target e = some c :=
      (htarget e).symm.trans hc
    have hhi := globalHi_eq_interiorCentre_of_dualTarget hc'
    change a + globalHi e = representedFaceCentre R faceEquiv a
      (R.toRotationSystem.dualPair.faceDual.target e)
    simp only [representedFaceCentre, hc]
    rw [hhi]
  globalSource_notMem e he := by
    rintro ⟨c, hc⟩
    apply he
    have hlo : globalLo e = interiorCentre c := add_left_cancel hc.symm
    obtain ⟨d, hd⟩ := dualSource_isSome_of_globalLo_eq hlo
    exact ⟨d, (hsource e).trans hd⟩
  globalTarget_notMem e he := by
    rintro ⟨c, hc⟩
    apply he
    have hhi : globalHi e = interiorCentre c := add_left_cancel hc.symm
    obtain ⟨d, hd⟩ := dualTarget_isSome_of_globalHi_eq hhi
    exact ⟨d, (htarget e).trans hd⟩
  endpoint e := by
    change s(a + globalLo e, a + globalHi e) =
      ((gridCrossEquiv (GridRectangleCofinal.translatedGridPrimalLabel a e) :
        gridDual.edgeSet) : Sym2 GridV)
    cases e with
    | inl e =>
        rcases e with ⟨i, j⟩
        simpa [GridRectangleCofinal.translatedGridPrimalLabel,
          GridRectangleCofinal.translatedGlobalLo,
          GridRectangleCofinal.translatedGlobalHi, globalLo, globalHi,
          Prod.add_def, sub_eq_add_neg, add_assoc] using
          (GridCellularRectangles.gridCrossEquiv_bottom_val
            (a.1 + i.val) (a.2 + j.val)).symm
    | inr e =>
        rcases e with ⟨i, j⟩
        simpa [GridRectangleCofinal.translatedGridPrimalLabel,
          GridRectangleCofinal.translatedGlobalLo,
          GridRectangleCofinal.translatedGlobalHi, globalLo, globalHi,
          Prod.add_def, sub_eq_add_neg, add_assoc] using
          (GridCellularRectangles.gridCrossEquiv_left_val
            (a.1 + i.val) (a.2 + j.val)).symm
  internal {f g} hf hg hfg := by
    obtain ⟨c, hc⟩ := hf
    obtain ⟨d, hd⟩ := hg
    have hAdj : gridAdj
        (representedFaceCentre R faceEquiv a f)
        (representedFaceCentre R faceEquiv a g) := hfg
    simp only [representedFaceCentre, hc, hd] at hAdj
    have hAdj' : gridAdj (interiorCentre c) (interiorCentre d) :=
      (gridAdj_add_left_iff a _ _).mp hAdj
    obtain ⟨e, he⟩ := exists_joins_of_interiorCentre_adj hAdj'
    refine ⟨e, ?_⟩
    rcases he with ⟨hs, ht⟩ | ⟨ht, hs⟩
    · apply Or.inl
      constructor
      · apply faceEquiv.injective
        exact (hsource e).trans (hs.trans hc.symm)
      · apply faceEquiv.injective
        exact (htarget e).trans (ht.trans hd.symm)
    · apply Or.inr
      constructor
      · apply faceEquiv.injective
        exact (hsource e).trans (ht.trans hd.symm)
      · apply faceEquiv.injective
        exact (htarget e).trans (hs.trans hc.symm)

/-- The spherical exterior identified by the concrete rectangular face map. -/
def rotationExterior {m n : ℕ} (R : RotationSphere (rectanglePrimal m n))
    (faceEquiv : R.toRotationSystem.Face ≃ Face m n) : R.toRotationSystem.Face :=
  faceEquiv.symm none

end RectangleSplitAssembly

namespace RightExitBounds

open RectangleCellFacts
open RectangleSplitAssembly
open FK.PlaneTopology.CellularSealed
open FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding
open FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.SplitDualRegionWindow

variable {U : Set GridV} (Q : RightExitBounds U)

/-- The split representation of the original finite region inside its
extremal enclosing rectangle. -/
noncomputable def regionWindow (R : RotationSphere (rectanglePrimal Q.width Q.height))
    (faceEquiv : R.toRotationSystem.Face ≃ Face Q.width Q.height)
    (hsource : ∀ e, faceEquiv (R.toRotationSystem.dualPair.faceDual.source e) =
      (rectanglePair Q.width Q.height).faceDual.source e)
    (htarget : ∀ e, faceEquiv (R.toRotationSystem.dualPair.faceDual.target e) =
      (rectanglePair Q.width Q.height).faceDual.target e) :=
  (fullSplitWindow R faceEquiv hsource htarget Q.lowerLeft).restrictRegion U
    (by exact Q.subset_fullCellRange)

section
variable (R : RotationSphere (rectanglePrimal Q.width Q.height))
    (faceEquiv : R.toRotationSystem.Face ≃ Face Q.width Q.height)
    (hsource : ∀ e, faceEquiv (R.toRotationSystem.dualPair.faceDual.source e) =
      (rectanglePair Q.width Q.height).faceDual.source e)
    (htarget : ∀ e, faceEquiv (R.toRotationSystem.dualPair.faceDual.target e) =
      (rectanglePair Q.width Q.height).faceDual.target e)

/-- The source of the selected right edge represents the distinguished
rightmost global cell. -/
theorem rightExitEdge_source_mem :
    R.toRotationSystem.dualPair.faceDual.source
        Q.rightExitEdge ∈
      (fullSplitWindow R faceEquiv hsource htarget Q.lowerLeft).representedLocalRegion U := by
  let W := fullSplitWindow R faceEquiv hsource htarget Q.lowerLeft
  have hs : R.toRotationSystem.dualPair.faceDual.source Q.rightExitEdge ∈
      boundedRotationFaces R faceEquiv := by
    refine ⟨Q.rightCell, ?_⟩
    exact (hsource Q.rightExitEdge).trans Q.dualSource_rightExitEdge
  refine ⟨hs, ?_⟩
  have hface := W.globalSource_eq Q.rightExitEdge hs
  change W.face (R.toRotationSystem.dualPair.faceDual.source Q.rightExitEdge) ∈ U
  rw [← hface]
  change GridRectangleCofinal.translatedGlobalLo Q.lowerLeft Q.rightExitEdge ∈ U
  rw [Q.translatedGlobalLo_rightExitEdge]
  exact Q.right_mem

/-- The target is not even a bounded face of the full rectangle. -/
theorem rightExitEdge_target_notMem :
    R.toRotationSystem.dualPair.faceDual.target
        Q.rightExitEdge ∉
      (fullSplitWindow R faceEquiv hsource htarget Q.lowerLeft).representedLocalRegion U := by
  intro ht
  apply (show R.toRotationSystem.dualPair.faceDual.target Q.rightExitEdge ∉
    boundedRotationFaces R faceEquiv from ?_) ht.1
  rintro ⟨c, hc⟩
  have hc' : (rectanglePair Q.width Q.height).faceDual.target Q.rightExitEdge = some c :=
    (htarget Q.rightExitEdge).symm.trans hc
  rw [Q.dualTarget_rightExitEdge] at hc'
  simp at hc'

/-- The selected actual label is an exterior cut of the represented metric
region. -/
theorem rightExitEdge_mem_regionWindow_cut :
    Q.rightExitEdge ∈
      R.toRotationSystem.dualPair.faceDual.vertexCut
        ((fullSplitWindow R faceEquiv hsource htarget Q.lowerLeft).representedLocalRegion U) := by
  apply Or.inl
  exact ⟨Q.rightExitEdge_source_mem R faceEquiv hsource htarget,
    Q.rightExitEdge_target_notMem R faceEquiv hsource htarget⟩

include htarget
/-- The target of the selected label is precisely the nominated spherical
exterior. -/
theorem rightExitEdge_target_exterior :
    R.toRotationSystem.dualPair.faceDual.target Q.rightExitEdge =
      rotationExterior R faceEquiv := by
  apply faceEquiv.injective
  change faceEquiv (R.toRotationSystem.dualPair.faceDual.target Q.rightExitEdge) =
    faceEquiv (faceEquiv.symm none)
  exact (htarget Q.rightExitEdge).trans (Q.dualTarget_rightExitEdge.trans
    (Equiv.apply_symm_apply faceEquiv none).symm)

/-- The nominated exterior lies outside the represented finite region. -/
theorem rotationExterior_notMem :
    rotationExterior R faceEquiv ∉
      (fullSplitWindow R faceEquiv hsource htarget Q.lowerLeft).representedLocalRegion U := by
  intro h
  have hb : rotationExterior R faceEquiv ∉ boundedRotationFaces R faceEquiv := by
    rintro ⟨c, hc⟩
    have hnone : (none : Face Q.width Q.height) = some c := by
      calc
        (none : Face Q.width Q.height) = faceEquiv (rotationExterior R faceEquiv) :=
          (Equiv.apply_symm_apply _ _).symm
        _ = some c := hc
    simp at hnone
  exact hb h.1

end

/-- The northeast cell representing a vertex and the two cell labels which can
occur on darts based at that vertex in the concrete rectangular orientation. -/
def strictCells (x : GridV) : Set GridV :=
  {x, x + ((-1, 0) : GridV), x + ((0, -1) : GridV)}

lemma strictCells_finite (x : GridV) : (strictCells x).Finite := by
  simp [strictCells]

/-- Local primal vertex at the lower-left corner of its northeast cell. -/
def strictVertex (x : GridV) (hx : x ∈ U) : Vertex Q.width Q.height :=
  ((Q.cell x hx).1.castSucc, (Q.cell x hx).2.castSucc)

lemma strictVertex_global (x : GridV) (hx : x ∈ U) :
    GridRectangleCofinal.translatedGridVertex Q.lowerLeft (Q.strictVertex x hx) = x := by
  change Q.lowerLeft + interiorCentre (Q.cell x hx) = x
  exact Q.lowerLeft_add_interiorCentre_cell x hx

/-- Every source incident at the strict vertex has its lower/left global dual
endpoint in the nominated three cells. -/
theorem translatedGlobalLo_mem_strictCells_of_source (x : GridV) (hx : x ∈ U)
    (e : Edge Q.width Q.height)
    (he : (rectanglePrimal Q.width Q.height).source e = Q.strictVertex x hx) :
    GridRectangleCofinal.translatedGlobalLo Q.lowerLeft e ∈ strictCells x := by
  have hxcell : Q.lowerLeft + interiorCentre (Q.cell x hx) = x :=
    Q.lowerLeft_add_interiorCentre_cell x hx
  cases e with
  | inl e =>
      rcases e with ⟨i, j⟩
      change (i.castSucc, j) =
        ((Q.cell x hx).1.castSucc, (Q.cell x hx).2.castSucc) at he
      have hi : i = (Q.cell x hx).1 := by
        apply Fin.ext
        exact congrArg (fun v : Vertex Q.width Q.height => v.1.val) he
      have hj : j = (Q.cell x hx).2.castSucc := congrArg Prod.snd he
      subst i
      subst j
      have heq : Q.lowerLeft + globalLo
            (Sum.inl ((Q.cell x hx).1, (Q.cell x hx).2.castSucc)) =
          (Q.lowerLeft + interiorCentre (Q.cell x hx)) + ((0, -1) : GridV) := by
        apply Prod.ext <;>
          simp [globalLo, interiorCentre, Prod.add_def, sub_eq_add_neg] <;> ring
      change Q.lowerLeft + globalLo _ ∈ strictCells x
      rw [heq, hxcell]
      simp [strictCells]
  | inr e =>
      rcases e with ⟨i, j⟩
      change (i, j.castSucc) =
        ((Q.cell x hx).1.castSucc, (Q.cell x hx).2.castSucc) at he
      have hi : i = (Q.cell x hx).1.castSucc := congrArg Prod.fst he
      have hj : j = (Q.cell x hx).2 := by
        apply Fin.ext
        exact congrArg (fun v : Vertex Q.width Q.height => v.2.val) he
      subst i
      subst j
      have heq : Q.lowerLeft + globalLo
            (Sum.inr ((Q.cell x hx).1.castSucc, (Q.cell x hx).2)) =
          (Q.lowerLeft + interiorCentre (Q.cell x hx)) + ((-1, 0) : GridV) := by
        apply Prod.ext <;>
          simp [globalLo, interiorCentre, Prod.add_def, sub_eq_add_neg] <;> ring
      change Q.lowerLeft + globalLo _ ∈ strictCells x
      rw [heq, hxcell]
      simp [strictCells]

/-- Every target incident at the strict vertex has its upper/right global dual
endpoint in the same three cells. -/
theorem translatedGlobalHi_mem_strictCells_of_target (x : GridV) (hx : x ∈ U)
    (e : Edge Q.width Q.height)
    (he : (rectanglePrimal Q.width Q.height).target e = Q.strictVertex x hx) :
    GridRectangleCofinal.translatedGlobalHi Q.lowerLeft e ∈ strictCells x := by
  have hxcell : Q.lowerLeft + interiorCentre (Q.cell x hx) = x :=
    Q.lowerLeft_add_interiorCentre_cell x hx
  cases e with
  | inl e =>
      rcases e with ⟨i, j⟩
      change (i.succ, j) =
        ((Q.cell x hx).1.castSucc, (Q.cell x hx).2.castSucc) at he
      have hi := congrArg (fun v : Vertex Q.width Q.height => v.1.val) he
      have hj : j = (Q.cell x hx).2.castSucc := congrArg Prod.snd he
      subst j
      have heq : Q.lowerLeft + globalHi
            (Sum.inl (i, (Q.cell x hx).2.castSucc)) =
          (Q.lowerLeft + interiorCentre (Q.cell x hx)) + ((-1, 0) : GridV) := by
        apply Prod.ext <;>
          simp [globalHi, interiorCentre, Prod.add_def, sub_eq_add_neg] at * <;> omega
      change Q.lowerLeft + globalHi _ ∈ strictCells x
      rw [heq, hxcell]
      simp [strictCells]
  | inr e =>
      rcases e with ⟨i, j⟩
      change (i, j.succ) =
        ((Q.cell x hx).1.castSucc, (Q.cell x hx).2.castSucc) at he
      have hi : i = (Q.cell x hx).1.castSucc := congrArg Prod.fst he
      have hj := congrArg (fun v : Vertex Q.width Q.height => v.2.val) he
      subst i
      have heq : Q.lowerLeft + globalHi
            (Sum.inr ((Q.cell x hx).1.castSucc, j)) =
          (Q.lowerLeft + interiorCentre (Q.cell x hx)) + ((0, -1) : GridV) := by
        apply Prod.ext <;>
          simp [globalHi, interiorCentre, Prod.add_def, sub_eq_add_neg] at * <;> omega
      change Q.lowerLeft + globalHi _ ∈ strictCells x
      rw [heq, hxcell]
      simp [strictCells]

/-- If the three incident global cells belong to the represented finite
region, the represented primal vertex is strict for its local dual region. -/
theorem strictVertex_mem_facesInside (x : GridV) (hx : x ∈ U)
    (hcells : strictCells x ⊆ U)
    (R : RotationSphere (rectanglePrimal Q.width Q.height))
    (faceEquiv : R.toRotationSystem.Face ≃ Face Q.width Q.height)
    (hsource : ∀ e, faceEquiv (R.toRotationSystem.dualPair.faceDual.source e) =
      (rectanglePair Q.width Q.height).faceDual.source e)
    (htarget : ∀ e, faceEquiv (R.toRotationSystem.dualPair.faceDual.target e) =
      (rectanglePair Q.width Q.height).faceDual.target e) :
    Q.strictVertex x hx ∈ FacesInside R.toRotationSystem
      ((fullSplitWindow R faceEquiv hsource htarget Q.lowerLeft).representedLocalRegion U) := by
  let W := fullSplitWindow R faceEquiv hsource htarget Q.lowerLeft
  intro d hd
  rcases d with ⟨e, b⟩
  cases b
  · change R.toRotationSystem.dualPair.faceDual.source e ∈ W.representedLocalRegion U
    have hv : (rectanglePrimal Q.width Q.height).source e = Q.strictVertex x hx := hd
    have hm := hcells (Q.translatedGlobalLo_mem_strictCells_of_source x hx e hv)
    have hb : R.toRotationSystem.dualPair.faceDual.source e ∈
        boundedRotationFaces R faceEquiv := by
      by_contra hb
      have hn := W.globalSource_notMem e hb
      exact hn (Q.subset_fullCellRange hm)
    refine ⟨hb, ?_⟩
    have heq := W.globalSource_eq e hb
    change W.face (R.toRotationSystem.dualPair.faceDual.source e) ∈ U
    rw [← heq]
    exact hm
  · change R.toRotationSystem.dualPair.faceDual.target e ∈ W.representedLocalRegion U
    have hv : (rectanglePrimal Q.width Q.height).target e = Q.strictVertex x hx := hd
    have hm := hcells (Q.translatedGlobalHi_mem_strictCells_of_target x hx e hv)
    have hb : R.toRotationSystem.dualPair.faceDual.target e ∈
        boundedRotationFaces R faceEquiv := by
      by_contra hb
      have hn := W.globalTarget_notMem e hb
      exact hn (Q.subset_fullCellRange hm)
    refine ⟨hb, ?_⟩
    have heq := W.globalTarget_eq e hb
    change W.face (R.toRotationSystem.dualPair.faceDual.target e) ∈ U
    rw [← heq]
    exact hm

end RightExitBounds

namespace MetricAssembly

open RightExitBounds
open RectangleSplitAssembly
open FK.PlaneTopology.CellularSealed
open FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding

/-- **Cofinal square-grid exterior assembly.**  Dual nonpercolation constructs
its own metric closed-boundary exhaustion.  For each region, the extremal
rectangle construction supplies the split representation and exterior cut.
Two primal vertices are placed strictly inside one such region by finite-set
eventual containment.  The only finite-window inputs left explicit are an
actual rectangular rotation family, its concrete face identifications, and its
exterior-avoiding incidence coverage. -/
theorem globalAtMostOne_of_dualNonpercolation_of_rectangularRotations
    {ω : gridGraph.edgeSet → Bool}
    (hdual : FK.Planar.NoInfiniteOpenCluster gridDual (dualConfig gridCrossEquiv ω))
    (c : ℝ × ℝ)
    (R : ∀ m n : ℕ, RotationSphere (rectanglePrimal m n))
    (faceEquiv : ∀ (m n : ℕ), (R m n).toRotationSystem.Face ≃ Face m n)
    (hsource : ∀ (m n : ℕ) (e : Edge m n),
      faceEquiv m n ((R m n).toRotationSystem.dualPair.faceDual.source e) =
        (rectanglePair m n).faceDual.source e)
    (htarget : ∀ (m n : ℕ) (e : Edge m n),
      faceEquiv m n ((R m n).toRotationSystem.dualPair.faceDual.target e) =
        (rectanglePair m n).faceDual.target e)
    (hcover : ∀ (m n : ℕ) (a : GridV),
      ExteriorAvoidingCoverage (GridRectangleCofinal.translatedGridPrimalEmbedding a)
        (R m n).toRotationSystem (rotationExterior (R m n) (faceEquiv m n))) :
    FK.InfiniteVolume.ConventionTransport.GlobalAtMostOne gridGraph ω := by
  let hGD : gridDual.Preconnected := FK.SquareLatticeStar.grid_connected.preconnected
  let hproper : ∀ r : ℝ, (GridFrontier.gridVertex ⁻¹' Metric.ball c r).Finite :=
    FK.PlaneTopology.SealedSeparation.finite_gridVertex_preimage_ball c
  let E := DualExhaustion.planarDualMetricExhaustion hGD gridCrossEquiv ω hdual
    GridFrontier.gridVertex c hproper
  let Q : ∀ n : ℕ, RightExitBounds (E.region n) := fun n => Classical.choice <|
    exists_rightExitBounds (E.finite n) (by
      obtain ⟨z⟩ := (E.connected n).nonempty
      exact ⟨z.1, z.2⟩)
  refine globalAtMostOne_of_dualNonpercolation_of_cofinalSplitDualWindows
    hGD ω hdual GridFrontier.gridVertex c hproper
    (fun n => rectanglePrimal (Q n).width (Q n).height)
    (fun n => R (Q n).width (Q n).height)
    (fun n => GridRectangleCofinal.translatedGridPrimalEmbedding (Q n).lowerLeft)
    (fun n => (fullSplitWindow (R (Q n).width (Q n).height)
      (faceEquiv (Q n).width (Q n).height)
      (hsource (Q n).width (Q n).height) (htarget (Q n).width (Q n).height)
      (Q n).lowerLeft).representedLocalRegion (E.region n))
    (fun n => (Q n).regionWindow (R (Q n).width (Q n).height)
      (faceEquiv (Q n).width (Q n).height)
      (hsource (Q n).width (Q n).height) (htarget (Q n).width (Q n).height))
    (fun n => rotationExterior (R (Q n).width (Q n).height)
      (faceEquiv (Q n).width (Q n).height))
    (fun n => (Q n).rotationExterior_notMem (R (Q n).width (Q n).height)
      (faceEquiv (Q n).width (Q n).height)
      (hsource (Q n).width (Q n).height) (htarget (Q n).width (Q n).height))
    (fun n => (Q n).rightExitEdge)
    (fun n => (Q n).rightExitEdge_mem_regionWindow_cut
      (R (Q n).width (Q n).height) (faceEquiv (Q n).width (Q n).height)
      (hsource (Q n).width (Q n).height) (htarget (Q n).width (Q n).height))
    (fun n => Or.inr ((Q n).rightExitEdge_target_exterior
      (R (Q n).width (Q n).height) (faceEquiv (Q n).width (Q n).height)
      (htarget (Q n).width (Q n).height)))
    (fun n => hcover (Q n).width (Q n).height (Q n).lowerLeft)
    ?_
  intro x y
  obtain ⟨n, hn⟩ := (E.eventually_subset
    ((strictCells_finite x).union (strictCells_finite y))).exists
  have hxcells : strictCells x ⊆ E.region n := by
    intro z hz
    exact hn (Set.mem_union_left _ hz)
  have hycells : strictCells y ⊆ E.region n := by
    intro z hz
    exact hn (Set.mem_union_right _ hz)
  have hx : x ∈ E.region n := hxcells (by simp [strictCells])
  have hy : y ∈ E.region n := hycells (by simp [strictCells])
  exact ⟨n, (Q n).strictVertex x hx, (Q n).strictVertex y hy,
    (Q n).strictVertex_global x hx, (Q n).strictVertex_global y hy,
    (Q n).strictVertex_mem_facesInside x hx hxcells
      (R (Q n).width (Q n).height) (faceEquiv (Q n).width (Q n).height)
      (hsource (Q n).width (Q n).height) (htarget (Q n).width (Q n).height),
    (Q n).strictVertex_mem_facesInside y hy hycells
      (R (Q n).width (Q n).height) (faceEquiv (Q n).width (Q n).height)
      (hsource (Q n).width (Q n).height) (htarget (Q n).width (Q n).height)⟩

end MetricAssembly

end FK.PlaneTopology.GridDualExteriorAssembly

/-! ## Principal declaration checks and axiom audit -/

#check @FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.SplitDualRegionWindow.restrictRegion
#check @FK.PlaneTopology.GridDualExteriorAssembly.exists_rightExitBounds
#check @FK.PlaneTopology.GridDualExteriorAssembly.RightExitBounds.lowerLeft_add_interiorCentre_cell
#check @FK.PlaneTopology.GridDualExteriorAssembly.RightExitBounds.rightExitEdge_mem_vertexCut
#check @FK.PlaneTopology.GridDualExteriorAssembly.RightExitBounds.translatedGlobalHi_rightExitEdge_notMem
#check @FK.PlaneTopology.GridDualExteriorAssembly.RectangleCellFacts.exists_joins_of_interiorCentre_adj
#check @FK.PlaneTopology.GridDualExteriorAssembly.RectangleSplitAssembly.fullSplitWindow
#check @FK.PlaneTopology.GridDualExteriorAssembly.RightExitBounds.regionWindow
#check @FK.PlaneTopology.GridDualExteriorAssembly.RightExitBounds.rightExitEdge_mem_regionWindow_cut
#check @FK.PlaneTopology.GridDualExteriorAssembly.RightExitBounds.rightExitEdge_target_exterior
#check @FK.PlaneTopology.GridDualExteriorAssembly.RightExitBounds.rotationExterior_notMem
#check @FK.PlaneTopology.GridDualExteriorAssembly.RightExitBounds.strictVertex_global
#check @FK.PlaneTopology.GridDualExteriorAssembly.RightExitBounds.strictVertex_mem_facesInside
#check @FK.PlaneTopology.GridDualExteriorAssembly.MetricAssembly.globalAtMostOne_of_dualNonpercolation_of_rectangularRotations

#print axioms FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.SplitDualRegionWindow.restrictRegion
#print axioms FK.PlaneTopology.GridDualExteriorAssembly.exists_rightExitBounds
#print axioms FK.PlaneTopology.GridDualExteriorAssembly.RightExitBounds.lowerLeft_add_interiorCentre_cell
#print axioms FK.PlaneTopology.GridDualExteriorAssembly.RightExitBounds.rightExitEdge_mem_vertexCut
#print axioms FK.PlaneTopology.GridDualExteriorAssembly.RightExitBounds.translatedGlobalHi_rightExitEdge_notMem
#print axioms FK.PlaneTopology.GridDualExteriorAssembly.RectangleCellFacts.exists_joins_of_interiorCentre_adj
#print axioms FK.PlaneTopology.GridDualExteriorAssembly.RectangleSplitAssembly.fullSplitWindow
#print axioms FK.PlaneTopology.GridDualExteriorAssembly.RightExitBounds.regionWindow
#print axioms FK.PlaneTopology.GridDualExteriorAssembly.RightExitBounds.rightExitEdge_mem_regionWindow_cut
#print axioms FK.PlaneTopology.GridDualExteriorAssembly.RightExitBounds.rightExitEdge_target_exterior
#print axioms FK.PlaneTopology.GridDualExteriorAssembly.RightExitBounds.rotationExterior_notMem
#print axioms FK.PlaneTopology.GridDualExteriorAssembly.RightExitBounds.strictVertex_global
#print axioms FK.PlaneTopology.GridDualExteriorAssembly.RightExitBounds.strictVertex_mem_facesInside
#print axioms FK.PlaneTopology.GridDualExteriorAssembly.MetricAssembly.globalAtMostOne_of_dualNonpercolation_of_rectangularRotations
