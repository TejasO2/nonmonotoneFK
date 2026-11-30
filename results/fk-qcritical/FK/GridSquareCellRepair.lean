import FK.GridCellularRectangleObstruction

/-!
# Global cell-dual repair for the unit square

The two-face spherical square cannot embed in the whole-grid cell dual.  This
module keeps the four primal sides but replaces the single exterior vertex by
four explicit exterior cells.  The resulting five-cell labelled pair embeds
in the whole-grid cell dual with the prescribed crossing labels.  An exterior
boundary setoid wires precisely the four exterior cells; the interior cell is
left free.
-/

namespace FK.PlaneTopology.GridSquareCellRepair

open Set
open scoped Classical
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid
open FK.Finite.PlaneMatroid.Cellular.Rotation
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridCellularRectangles
open FK.PlaneTopology.Continuous.Polygonal.Square

/-- The five cells incident to the unit-square sides: `none` is the bounded
interior cell and `some e` is the exterior cell across side `e`. -/
abbrev Cell := Option (Fin 4)

/-- Actual global square-lattice cell centre, with lower-left integer corner
as coordinates. -/
def cellCentre : Cell → GridV
  | none => (0, 0)
  | some 0 => (0, -1)
  | some 1 => (1, 0)
  | some 2 => (0, 1)
  | some 3 => (-1, 0)

/-- The restricted five-cell pair.  Its dual graph is the inward star on the
five actual cells; no exterior cells are identified in the vertex type. -/
def cellPair : LabelledDualPair where
  Vertex := Fin 4
  Face := Cell
  Edge := Fin 4
  source := vertexSource
  target := vertexTarget
  dualSource := fun _ => none
  dualTarget := some

/-- This boundary setoid has exactly two blocks: the singleton interior cell
and the four-cell exterior block. -/
@[instance_reducible] def exteriorBoundary : BoundaryPartition cellPair.faceDual where
  r u v := u.isSome = v.isSome
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

@[simp] lemma cellPair_primal : cellPair.primal = graph := rfl

/-- The original global primal embedding, with its type changed only by the
definitional identification `cellPair.primal = graph`. -/
def primalEmbedding : LabelledSimpleGraphEmbedding cellPair.primal gridGraph :=
  GridCellularRectangles.Square.gridPrimalEmbedding

/-- Every local side label is sent to its actual global crossing edge. -/
noncomputable def dualEmbedding : LabelledSimpleGraphEmbedding cellPair.faceDual gridDual where
  vertex := cellCentre
  label e := gridCrossEquiv (primalEmbedding.label e)
  endpoint e := by
    change s(cellCentre none, cellCentre (some e)) =
      ((gridCrossEquiv (primalEmbedding.label e) : gridDual.edgeSet) : Sym2 GridV)
    fin_cases e
    · change s(((0, 0) : GridV), ((0, -1) : GridV)) =
        ((gridCrossEquiv (bottomEdge 0 0) : gridDual.edgeSet) : Sym2 GridV)
      rw [GridCellularRectangles.gridCrossEquiv_bottom_val]
      exact Sym2.eq_swap
    · change s(((0, 0) : GridV), ((1, 0) : GridV)) =
        crossVal s(((1, 0) : GridV), ((1, 1) : GridV))
      rw [crossVal_mk]
      unfold crossPair
      rw [dualLo_vert (p := (1, 0)) (q := (1, 1)) rfl (Or.inr (by omega)),
        dualHi_vert (p := (1, 0)) (q := (1, 1)) rfl (Or.inr (by omega))]
      norm_num
    · change s(((0, 0) : GridV), ((0, 1) : GridV)) =
        crossVal s(((1, 1) : GridV), ((0, 1) : GridV))
      rw [crossVal_mk]
      unfold crossPair
      rw [dualLo_horiz (p := (1, 1)) (q := (0, 1)) rfl (Or.inl (by omega)),
        dualHi_horiz (p := (1, 1)) (q := (0, 1)) rfl (Or.inl (by omega))]
      norm_num [min_eq_right (show (0 : ℤ) ≤ 1 by omega)]
    · change s(((0, 0) : GridV), ((-1, 0) : GridV)) =
        ((gridCrossEquiv (leftEdge 0 0) : gridDual.edgeSet) : Sym2 GridV)
      rw [GridCellularRectangles.gridCrossEquiv_left_val]
      exact Sym2.eq_swap

/-- **Compatible global conversion for the unit square.**  Unlike the old
spherical two-face pair, this five-cell pair has an endpoint-preserving
embedding into the actual whole-grid cell dual. -/
noncomputable def globalEmbedding : LabelledDualPairEmbedding cellPair gridGraph gridDual
    gridCrossEquiv where
  primal := primalEmbedding
  dual := dualEmbedding
  label_comm _ := rfl

/-- The five represented global cells are pairwise distinct. -/
theorem cellCentre_injective : Function.Injective cellCentre := by
  intro u v h
  cases u with
  | none =>
      cases v with
      | none => rfl
      | some j => fin_cases j <;> simp [cellCentre] at h
  | some i =>
      cases v with
      | none => fin_cases i <;> simp [cellCentre] at h
      | some j => fin_cases i <;> fin_cases j <;> simp_all [cellCentre]

/-- The dual vertex map of the compatible global embedding is injective. -/
theorem dual_vertex_injective : Function.Injective globalEmbedding.dual.vertex :=
  cellCentre_injective

end FK.PlaneTopology.GridSquareCellRepair


namespace FK.PlaneTopology.GridSquareCellRepair

open Set
open scoped Classical
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid
open FK.Finite.PlaneMatroid.Cellular.Rotation
open FK.PlaneTopology.Continuous.Polygonal.Square

/-- Any two exterior cells are connected by boundary wiring. -/
lemma reachable_outer (η : cellPair.faceDual.Configuration) (i j : Fin 4) :
    (cellPair.faceDual.connectionGraph exteriorBoundary η).Reachable
      (some i) (some j) := by
  by_cases hij : i = j
  · subst j
    exact SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    refine ⟨?_, Or.inl rfl⟩
    intro h
    exact hij (Option.some.inj h)

/-- One open dual edge joins the interior cell to the exterior block. -/
lemma reachable_inner_outer {η : cellPair.faceDual.Configuration}
    {e : Fin 4} (he : η e = true) (j : Fin 4) :
    (cellPair.faceDual.connectionGraph exteriorBoundary η).Reachable
      none (some j) := by
  have hne : (none : Cell) ≠ some e := by simp
  have hadj : (cellPair.faceDual.connectionGraph exteriorBoundary η).Adj
      none (some e) := by
    exact ⟨hne, Or.inr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩⟩
  exact hadj.reachable.trans (reachable_outer η e j)

/-- If there is an open edge, exterior wiring makes the five-cell dual
connection graph preconnected. -/
lemma cell_preconnected_of_exists_open {η : cellPair.faceDual.Configuration}
    (h : ∃ e, η e = true) :
    (cellPair.faceDual.connectionGraph exteriorBoundary η).Preconnected := by
  obtain ⟨e, he⟩ := h
  intro u v
  cases u with
  | none =>
      cases v with
      | none => exact SimpleGraph.Reachable.refl _
      | some j => exact reachable_inner_outer he j
  | some i =>
      cases v with
      | none => exact (reachable_inner_outer he i).symm
      | some j => exact reachable_outer η i j

/-- With every edge closed, reachability preserves membership in the exterior
block. -/
lemma isSome_eq_of_reachable_of_all_closed {η : cellPair.faceDual.Configuration}
    (hclosed : ∀ e, η e = false) {u v : Cell}
    (huv : (cellPair.faceDual.connectionGraph exteriorBoundary η).Reachable u v) :
    u.isSome = v.isSome := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => rfl
  | @cons a b c hab p ih =>
      have habSome : a.isSome = b.isSome := by
        rcases hab.2 with hwire | ⟨e, he, -⟩
        · exact hwire
        · rw [hclosed e] at he
          contradiction
      exact habSome.trans ih

/-- With every edge closed there are exactly two components: the interior
cell and the wired exterior block. -/
lemma cell_componentCount_eq_two_of_all_closed {η : cellPair.faceDual.Configuration}
    (hclosed : ∀ e, η e = false) :
    cellPair.faceDual.componentCount exteriorBoundary η = 2 := by
  change Nat.card (cellPair.faceDual.connectionGraph exteriorBoundary η).ConnectedComponent = 2
  rw [Nat.card_eq_two_iff]
  let G := cellPair.faceDual.connectionGraph exteriorBoundary η
  refine ⟨G.connectedComponentMk none, G.connectedComponentMk (some 0), ?_, ?_⟩
  · intro heq
    have hreach : G.Reachable none (some 0) := SimpleGraph.ConnectedComponent.exact heq
    have hs := isSome_eq_of_reachable_of_all_closed hclosed hreach
    contradiction
  · apply Set.eq_univ_of_forall
    intro C
    refine SimpleGraph.ConnectedComponent.ind
      (β := fun C : G.ConnectedComponent => C ∈ {G.connectedComponentMk none,
        G.connectedComponentMk (some 0)}) ?_ C
    intro u
    cases u with
    | none => simp
    | some i =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        exact Or.inr (SimpleGraph.ConnectedComponent.sound (reachable_outer η i 0))

/-- The exact two-case component formula for the globally embedded cell dual.
The `1` case uses boundary wiring; the `2` case includes the singleton interior
component and one exterior component. -/
theorem cell_componentCount (η : cellPair.faceDual.Configuration) :
    cellPair.faceDual.componentCount exteriorBoundary η =
      if (∃ e, η e = true) then 1 else 2 := by
  by_cases h : ∃ e, η e = true
  · rw [ite_eq_left h]
    exact componentCount_eq_one_of_preconnected cellPair.faceDual exteriorBoundary η
      none (cell_preconnected_of_exists_open h)
  · rw [ite_eq_right h]
    apply cell_componentCount_eq_two_of_all_closed
    intro e
    exact Bool.eq_false_of_not_eq_true (fun he => h ⟨e, he⟩)

/-- Every spherical square face is represented by the zero side with its
corresponding orientation. -/
lemma face_eq_faceOf_zero_bool (f : rotationSystem.Face) :
    f = rotationSystem.faceOf (dt 0 (combFaceEquivBool f)) := by
  apply combFaceEquivBool.injective
  change combFaceEquivBool f =
    combFaceEquivBool (combFaceEquivBool.symm (combFaceEquivBool f))
  rw [Equiv.apply_symm_apply]

/-- The same two-case formula on the original two-face spherical dual. -/
theorem spherical_componentCount (η : rotationSystem.dualPair.faceDual.Configuration) :
    rotationSystem.dualPair.faceDual.componentCount
      rotationSystem.dualPair.faceDual.freeBoundary η =
        if (∃ e, η e = true) then 1 else 2 := by
  by_cases h : ∃ e, η e = true
  · rw [ite_eq_left h]
    obtain ⟨e, he⟩ := h
    change Fin 4 at e
    have hadj : (rotationSystem.dualPair.faceDual.connectionGraph
        rotationSystem.dualPair.faceDual.freeBoundary η).Adj
        (rotationSystem.faceOf (dt 0 false)) (rotationSystem.faceOf (dt 0 true)) := by
      rw [← faceOf_base e false, ← faceOf_base e true]
      have hne : rotationSystem.faceOf (e, false) ≠ rotationSystem.faceOf (e, true) := by
        intro heq
        have hb := faceOf_eq_iff_snd.mp heq
        contradiction
      exact ⟨hne, Or.inr ⟨e, he, rotationSystem.faceDual_joins e⟩⟩
    apply componentCount_eq_one_of_preconnected rotationSystem.dualPair.faceDual
      rotationSystem.dualPair.faceDual.freeBoundary η (rotationSystem.faceOf (dt 0 false))
    intro u v
    rw [face_eq_faceOf_zero_bool u, face_eq_faceOf_zero_bool v]
    cases hb : combFaceEquivBool u <;> cases hc : combFaceEquivBool v
    · exact SimpleGraph.Reachable.refl _
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  · rw [ite_eq_right h]
    have hη : η = rotationSystem.dualPair.faceDual.allClosed := by
      funext e
      exact Bool.eq_false_of_not_eq_true (fun he => h ⟨e, he⟩)
    rw [hη, componentCount_free_allClosed]
    change Nat.card rotationSystem.Face = 2
    rw [Nat.card_eq_fintype_card, card_face]

/-- **Boundary-controlled spherical/cell conversion.**  Splitting the exterior
face into four actual global cells and then applying `exteriorBoundary` does
not change any dual FK component count. -/
theorem spherical_componentCount_eq_cell (η : Fin 4 → Bool) :
    rotationSystem.dualPair.faceDual.componentCount
        rotationSystem.dualPair.faceDual.freeBoundary
          (show rotationSystem.dualPair.faceDual.Configuration from η) =
      cellPair.faceDual.componentCount exteriorBoundary
        (show cellPair.faceDual.Configuration from η) := by
  by_cases h : ∃ e, η e = true
  · have hs := spherical_componentCount
      (show rotationSystem.dualPair.faceDual.Configuration from η)
    have hc := cell_componentCount (show cellPair.faceDual.Configuration from η)
    simp at hs hc
    exact hs.trans hc.symm
  · have hs := spherical_componentCount
      (show rotationSystem.dualPair.faceDual.Configuration from η)
    have hc := cell_componentCount (show cellPair.faceDual.Configuration from η)
    simp at hs hc
    exact hs.trans hc.symm

end FK.PlaneTopology.GridSquareCellRepair


namespace FK.PlaneTopology.GridSquareCellRepair

open Set
open scoped Classical BigOperators
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid
open FK.PlaneTopology.Continuous.Polygonal.Square

/-- Exterior-wired cell weights are exactly the original spherical weights. -/
theorem fkWeight_exteriorBoundary_eq_spherical (q p : NNReal) (η : Fin 4 → Bool) :
    cellPair.faceDual.fkWeight q p exteriorBoundary
        (show cellPair.faceDual.Configuration from η) =
      rotationSystem.dualPair.faceDual.fkWeight q p
        rotationSystem.dualPair.faceDual.freeBoundary
          (show rotationSystem.dualPair.faceDual.Configuration from η) := by
  unfold LabelledMultigraph.fkWeight
  rw [← spherical_componentCount_eq_cell η]
  congr 1

/-- Consequently the normalizing partition functions agree. -/
theorem partitionFunction_exteriorBoundary_eq_spherical (q p : NNReal) :
    cellPair.faceDual.partitionFunction q p exteriorBoundary =
      rotationSystem.dualPair.faceDual.partitionFunction q p
        rotationSystem.dualPair.faceDual.freeBoundary := by
  unfold LabelledMultigraph.partitionFunction
  apply Finset.sum_congr rfl
  intro η _
  exact fkWeight_exteriorBoundary_eq_spherical q p η

/-- The normalized finite FK mass at every common Boolean configuration agrees
between the actual five-cell model with `exteriorBoundary` and the original
spherical dual. -/
theorem fkPMF_exteriorBoundary_eq_spherical_apply {q p : NNReal}
    (hq : 0 < q) (hp : p ≤ 1) (η : Fin 4 → Bool) :
    cellPair.faceDual.fkPMF hq hp exteriorBoundary
        (show cellPair.faceDual.Configuration from η) =
      rotationSystem.dualPair.faceDual.fkPMF hq hp
        rotationSystem.dualPair.faceDual.freeBoundary
          (show rotationSystem.dualPair.faceDual.Configuration from η) := by
  rw [LabelledMultigraph.fkPMF_apply, LabelledMultigraph.fkPMF_apply,
    fkWeight_exteriorBoundary_eq_spherical, partitionFunction_exteriorBoundary_eq_spherical]

/-- The repair necessarily changes the *free-boundary* graphic/cellular
interface.  At primal all-open, the established component-form Euler identity
would give `5 + 4 = 1 + 1 + 4`. -/
theorem no_free_graphicDualCertificate : ¬ cellPair.GraphicDualCertificate := by
  intro hP
  have hpre : (cellPair.primal.connectionGraph cellPair.primal.freeBoundary
      cellPair.primal.allOpen).Preconnected := graph_preconnected
  have hcomp : cellPair.primal.componentCount cellPair.primal.freeBoundary
      cellPair.primal.allOpen = 1 :=
    componentCount_eq_one_of_preconnected cellPair.primal cellPair.primal.freeBoundary
      cellPair.primal.allOpen (show cellPair.primal.Vertex from (0 : Fin 4)) hpre
  have hdual : FK.Configuration.dualConfig (Equiv.refl cellPair.Edge)
      cellPair.primal.allOpen = cellPair.faceDual.allClosed := by
    funext e
    rfl
  have hdcount : cellPair.faceDual.componentCount cellPair.faceDual.freeBoundary
      (FK.Configuration.dualConfig (Equiv.refl cellPair.Edge) cellPair.primal.allOpen) =
        Nat.card Cell := by
    calc
      _ = cellPair.faceDual.componentCount cellPair.faceDual.freeBoundary
          cellPair.faceDual.allClosed := congrArg
        (fun η : cellPair.faceDual.Configuration =>
          cellPair.faceDual.componentCount cellPair.faceDual.freeBoundary η) hdual
      _ = Nat.card Cell := by
        rw [componentCount_free_allClosed]
        change Nat.card Cell = Nat.card Cell
        rfl
  have hopen : FK.FinitePlane.openCard (E := cellPair.Edge)
      cellPair.primal.allOpen = 4 := by
    exact openCard_allOpen cellPair.primal
  have h := cellPair.componentCount_dual_add_card_vertices hP cellPair.primal.allOpen
  rw [hdcount, hcomp, hopen] at h
  have hcard : Fintype.card cellPair.Vertex = 4 := by
    change Fintype.card (Fin 4) = 4
    simp
  rw [hcard] at h
  norm_num [Nat.card_eq_fintype_card, Cell] at h

end FK.PlaneTopology.GridSquareCellRepair


namespace FK.PlaneTopology.GridSquareCellRepair

open scoped Classical
open FK.Finite.LabelledMultigraph
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.Continuous.Polygonal.Square

/-- Ambient form of the component-count conversion.  A global primal
configuration is restricted through the actual square labels and complemented;
the new exterior-wired cell count agrees with the original spherical count. -/
theorem global_dualRestriction_componentCount_eq_cell
    (ω : gridGraph.edgeSet → Bool) :
    cellPair.faceDual.componentCount exteriorBoundary
        (globalEmbedding.dualRestriction ω) =
      rotationSystem.dualPair.faceDual.componentCount
        rotationSystem.dualPair.faceDual.freeBoundary
          (FK.Configuration.dualConfig (Equiv.refl rotationSystem.dualPair.Edge)
            (GridCellularRectangles.Square.gridPrimalEmbedding.restriction ω)) := by
  exact (spherical_componentCount_eq_cell
    (fun e => !ω (GridCellularRectangles.Square.gridPrimalEmbedding.label e))).symm

end FK.PlaneTopology.GridSquareCellRepair
