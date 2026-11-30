import FK.GridSquareCellRepair
import FK.DominoAssembly
import FK.ExteriorForcedCellularSealed

/-!
# Split dual regions for translated square-grid windows

The spherical four-edge window represents one bounded cell; the seven-edge
spherical domino window represents two bounded cells and their actual shared
side, also in the whole-grid cell dual.  Outside endpoints remain split at the
individual boundary edges.  These are `SplitDualRegionWindow`s, not global
`LabelledDualPairEmbedding`s: exterior endpoints of adjacent boundary sides are
deliberately not identified.

Both constructions are carried out at every integer translation.  The domino
construction also proves two-cell connectedness through its shared side.
Exterior-avoiding coverage is vacuous at the primal vertices in these one-row
examples, because every vertex has an exterior dart.  Their strict primal
interiors are proved empty.  Accordingly, this file makes no strict-vertex
cofinality or global-uniqueness claim.
-/

namespace FK.PlaneTopology.GridSquareSplitWindow

open Set
open scoped Classical
open FK.Configuration
open CurvatureVariance.Infra.Percolation
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid.Cellular.Rotation
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridCellularRectangles
open FK.PlaneTopology.CellularSealed
open FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding
open FK.PlaneTopology.Continuous.Polygonal.Square

/-- The face represented by the incoming orientation is the exterior. -/
def exteriorFace : rotationSystem.Face :=
  rotationSystem.faceOf (dt 0 false)

/-- The face represented by the outgoing orientation is the bounded cell. -/
def interiorFace : rotationSystem.Face :=
  rotationSystem.faceOf (dt 0 true)

/-- The single bounded face represented inside the global cell region. -/
def interiorRegion : Set rotationSystem.Face := {interiorFace}

/-- Translation of the actual square vertices by an integer lattice vector. -/
def translatedGridVertex (a : GridV) (v : Fin 4) : GridV :=
  a + GridCellularRectangles.Square.gridVertex v

/-- The four sides of the unit square with lower-left corner `a`, embedded
with their exact labels in the whole square grid. -/
def translatedPrimalEmbedding (a : GridV) :
    LabelledSimpleGraphEmbedding graph gridGraph where
  vertex := translatedGridVertex a
  label e := ⟨s(translatedGridVertex a (graph.source e),
      translatedGridVertex a (graph.target e)), by
    fin_cases e <;>
      simp [translatedGridVertex, GridCellularRectangles.Square.gridVertex,
        graph, vertexSource, vertexTarget, gridGraph, gridAdj, Prod.add_def]⟩
  endpoint _ := rfl

/-- The outside cell across side `e`; adjacent sides intentionally have
 different outside cells. -/
def outsideCentre (a : GridV) (e : Fin 4) : GridV :=
  a + GridSquareCellRepair.cellCentre (some e)

/-- A map on all local faces, used only on `interiorRegion`. Its value on the
exterior is an arbitrary outside cell and plays no coherence role. -/
noncomputable def representedFaceCentre (a : GridV) (f : rotationSystem.Face) : GridV :=
  if f = interiorFace then a else a + ((0, -1) : GridV)

lemma dualSource_eq_exterior (e : Fin 4) :
    sphere.toRotationSystem.dualPair.faceDual.source e = exteriorFace := by
  change rotationSystem.faceOf (dt e false) = exteriorFace
  exact faceOf_base e false

lemma dualTarget_eq_interior (e : Fin 4) :
    sphere.toRotationSystem.dualPair.faceDual.target e = interiorFace := by
  change rotationSystem.faceOf (dt e true) = interiorFace
  exact faceOf_base e true

lemma exterior_ne_interior : exteriorFace ≠ interiorFace := by
  intro h
  have hb := faceOf_eq_iff_snd.mp h
  exact Bool.false_ne_true hb

lemma source_notMem_interior (e : Fin 4) :
    sphere.toRotationSystem.dualPair.faceDual.source e ∉ interiorRegion := by
  rw [dualSource_eq_exterior]
  exact exterior_ne_interior

lemma target_mem_interior (e : Fin 4) :
    sphere.toRotationSystem.dualPair.faceDual.target e ∈ interiorRegion := by
  rw [dualTarget_eq_interior]
  exact Set.mem_singleton interiorFace

lemma outsideCentre_ne (a : GridV) (e : Fin 4) : outsideCentre a e ≠ a := by
  intro h
  have hx := congrArg (fun z : GridV => z.1) h
  have hy := congrArg (fun z : GridV => z.2) h
  fin_cases e <;>
    simp [outsideCentre, GridSquareCellRepair.cellCentre, Prod.add_def] at hx hy

/-- **Split global incidence for every translated unit square.** The bounded
rotation face is represented by `{a}`. Every local side has its exact global
crossed label and its own ordered global dual endpoints. -/
noncomputable def splitDualWindow (a : GridV) :
    SplitDualRegionWindow
      (P := sphere.toRotationSystem.dualPair) (GD := gridDual)
      (edge := gridCrossEquiv) (translatedPrimalEmbedding a)
      interiorRegion {a} where
  face := representedFaceCentre a
  globalSource := outsideCentre a
  globalTarget _ := a
  face_mem x hx := by
    have hx' : x = interiorFace := hx
    simp [representedFaceCentre, hx']
  mem_face y hy := by
    have hy' : y = a := hy
    subst y
    exact ⟨interiorFace, Set.mem_singleton interiorFace, by
      simp [representedFaceCentre]⟩
  face_injOn x hx y hy _ := by
    have hx' : x = interiorFace := hx
    have hy' : y = interiorFace := hy
    exact hx'.trans hy'.symm
  globalSource_eq e he := (source_notMem_interior e he).elim
  globalTarget_eq e _ := by
    change Fin 4 at e
    change a = representedFaceCentre a (rotationSystem.faceOf (dt e true))
    rw [faceOf_base]
    simp [representedFaceCentre, interiorFace]
  globalSource_notMem e _ := by
    exact outsideCentre_ne a e
  globalTarget_notMem e he := (he (target_mem_interior e)).elim
  endpoint e := by
    change Fin 4 at e
    fin_cases e
    · change s(a + ((0, -1) : GridV), a) =
        ((gridCrossEquiv ((translatedPrimalEmbedding a).label (0 : Fin 4)) : gridDual.edgeSet) :
          Sym2 GridV)
      have hlabel : (translatedPrimalEmbedding a).label (0 : Fin 4) = bottomEdge a.1 a.2 := by
        apply Subtype.ext
        simp [translatedPrimalEmbedding, translatedGridVertex,
          GridCellularRectangles.Square.gridVertex, graph, vertexSource,
          vertexTarget, bottomEdge, Prod.add_def]
      rw [hlabel, gridCrossEquiv_bottom_val]
      simp [Prod.ext_iff, sub_eq_add_neg]
    · change s(a + ((1, 0) : GridV), a) =
        ((gridCrossEquiv ((translatedPrimalEmbedding a).label (1 : Fin 4)) : gridDual.edgeSet) :
          Sym2 GridV)
      have hlabel : (translatedPrimalEmbedding a).label (1 : Fin 4) = leftEdge (a.1 + 1) a.2 := by
        apply Subtype.ext
        simp [translatedPrimalEmbedding, translatedGridVertex,
          GridCellularRectangles.Square.gridVertex, graph, vertexSource,
          vertexTarget, leftEdge, Prod.add_def]
      rw [hlabel, gridCrossEquiv_left_val]
      simp [Prod.ext_iff]
    · change s(a + ((0, 1) : GridV), a) =
        ((gridCrossEquiv ((translatedPrimalEmbedding a).label (2 : Fin 4)) : gridDual.edgeSet) :
          Sym2 GridV)
      have hlabel : (translatedPrimalEmbedding a).label (2 : Fin 4) = bottomEdge a.1 (a.2 + 1) := by
        apply Subtype.ext
        simp [translatedPrimalEmbedding, translatedGridVertex,
          GridCellularRectangles.Square.gridVertex, graph, vertexSource,
          vertexTarget, bottomEdge, Prod.add_def]
      rw [hlabel, gridCrossEquiv_bottom_val]
      simp [Prod.ext_iff]
    · change s(a + ((-1, 0) : GridV), a) =
        ((gridCrossEquiv ((translatedPrimalEmbedding a).label (3 : Fin 4)) : gridDual.edgeSet) :
          Sym2 GridV)
      have hlabel : (translatedPrimalEmbedding a).label (3 : Fin 4) = leftEdge a.1 a.2 := by
        apply Subtype.ext
        simp [translatedPrimalEmbedding, translatedGridVertex,
          GridCellularRectangles.Square.gridVertex, graph, vertexSource,
          vertexTarget, leftEdge, Prod.add_def]
      rw [hlabel, gridCrossEquiv_left_val]
      simp [Prod.ext_iff, sub_eq_add_neg]
  internal {x y} hx hy hxy := by
    have hx' : x = interiorFace := hx
    have hy' : y = interiorFace := hy
    have hface : representedFaceCentre a x = representedFaceCentre a y := by
      rw [hx', hy']
    exact (hxy.ne hface).elim

/-- The bottom side is an exterior-incident edge of the represented cell cut. -/
theorem bottom_mem_interior_vertexCut :
    (0 : Fin 4) ∈ sphere.toRotationSystem.dualPair.faceDual.vertexCut interiorRegion := by
  exact Or.inr ⟨source_notMem_interior 0, target_mem_interior 0⟩

/-- Its source endpoint is the nominated spherical exterior face. -/
theorem bottom_source_exterior :
    sphere.toRotationSystem.dualPair.faceDual.source (0 : Fin 4) = exteriorFace :=
  dualSource_eq_exterior 0

/-- Exterior-avoiding coverage for the actual whole-grid embedding. There are
no strict primal vertices in this one-cell window, so the implication is proved
by exhibiting an exterior dart at every local vertex. -/
theorem exteriorAvoidingCoverage (a : GridV) :
    ExteriorAvoidingCoverage (translatedPrimalEmbedding a)
      sphere.toRotationSystem exteriorFace := by
  intro u hu z _hz
  have hfalse := hu (u, false) (by fin_cases u <;> rfl)
  have hface : rotationSystem.faceOf (u, false) = exteriorFace :=
    faceOf_base u false
  exact (hfalse hface).elim

/-- In particular, the strict interior of the represented face is empty. -/
theorem facesInside_interior_eq_empty :
    FacesInside sphere.toRotationSystem interiorRegion = (∅ : Set graph.Vertex) := by
  ext u
  constructor
  · intro hu
    have h := hu (u, false) (by fin_cases u <;> rfl)
    change rotationSystem.faceOf (dt u false) ∈ interiorRegion at h
    rw [faceOf_base u false] at h
    exact (exterior_ne_interior h).elim
  · intro hu
    exact hu.elim

/-- The represented local cell is connected. -/
theorem interior_preconnected :
    (sphere.toRotationSystem.dualPair.faceDual.simpleGraph.induce
      interiorRegion).Preconnected := by
  intro x y
  have hx : x.1 = interiorFace := x.2
  have hy : y.1 = interiorFace := y.2
  have hxy : x = y := Subtype.ext (hx.trans hy.symm)
  subst y
  exact SimpleGraph.Reachable.refl _

/-- The existing closed-frontier transport applies to the constructed window.
This is deliberately conditional on the genuine global closed-boundary input;
a singleton in the infinite cell dual is not asserted to be closed in general. -/
theorem interior_openComponentSaturated_of_closedBoundary
    (a : GridV) (ω : gridGraph.edgeSet → Bool)
    (hclosed : ClosedBoundary gridDual
      (openGraph gridDual (openSet (dualConfig gridCrossEquiv ω))) {a}) :
    sphere.toRotationSystem.dualPair.faceDual.OpenComponentSaturated
      (dualConfig (Equiv.refl (Fin 4))
        ((translatedPrimalEmbedding a).restriction ω)) interiorRegion :=
  SplitDualRegionWindow.openComponentSaturated_of_closedBoundary
    (P := sphere.toRotationSystem.dualPair) (GD := gridDual)
    (edge := gridCrossEquiv) (translatedPrimalEmbedding a)
    (splitDualWindow a) ω hclosed

end FK.PlaneTopology.GridSquareSplitWindow


namespace FK.PlaneTopology.GridDominoSplitWindow

open Set
open scoped Classical
open FK.Configuration
open CurvatureVariance.Infra.Percolation
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid.Cellular.Rotation
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridCellularRectangles
open FK.PlaneTopology.CellularSealed
open FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding

/-- Vertices of the horizontal two-cell rectangle, in the same order as
`Domino.point`. -/
def gridVertex : Fin 6 → GridV :=
  ![(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)]

/-- Translation of that literal square-grid rectangle. -/
def translatedGridVertex (a : GridV) (v : Fin 6) : GridV :=
  a + gridVertex v

/-- The seven sides, including the shared side, with exact whole-grid labels. -/
def translatedPrimalEmbedding (a : GridV) :
    LabelledSimpleGraphEmbedding FK.PlaneTopology.Continuous.Polygonal.Domino.graph gridGraph where
  vertex := translatedGridVertex a
  label e := ⟨s(translatedGridVertex a
      (FK.PlaneTopology.Continuous.Polygonal.Domino.graph.source e),
      translatedGridVertex a
      (FK.PlaneTopology.Continuous.Polygonal.Domino.graph.target e)), by
    fin_cases e <;>
      simp [translatedGridVertex, gridVertex,
        FK.PlaneTopology.Continuous.Polygonal.Domino.graph,
        FK.PlaneTopology.Continuous.Polygonal.Domino.vertexSource,
        FK.PlaneTopology.Continuous.Polygonal.Domino.vertexTarget,
        gridGraph, gridAdj, Prod.add_def] <;> ring⟩
  endpoint _ := rfl

/-- The left bounded face. -/
def leftFace : FK.PlaneTopology.Continuous.Polygonal.Domino.rotationSystem.Face :=
  FK.PlaneTopology.Continuous.Polygonal.Domino.rotationSystem.faceOf
    (FK.PlaneTopology.Continuous.Polygonal.Domino.dt 0 false)

/-- The right bounded face. -/
def rightFace : FK.PlaneTopology.Continuous.Polygonal.Domino.rotationSystem.Face :=
  FK.PlaneTopology.Continuous.Polygonal.Domino.rotationSystem.faceOf
    (FK.PlaneTopology.Continuous.Polygonal.Domino.dt 1 false)

/-- The common exterior face. -/
def exteriorFace : FK.PlaneTopology.Continuous.Polygonal.Domino.rotationSystem.Face :=
  FK.PlaneTopology.Continuous.Polygonal.Domino.rotationSystem.faceOf
    (FK.PlaneTopology.Continuous.Polygonal.Domino.dt 0 true)

/-- Both bounded faces, distinguished by the proved face-traversal equivalence. -/
def interiorRegion :
    Set FK.PlaneTopology.Continuous.Polygonal.Domino.rotationSystem.Face :=
  {f | FK.PlaneTopology.Continuous.Polygonal.Domino.combFaceEquivFin f ≠ 2}

/-- The two actual global cell centres. -/
def globalInteriorRegion (a : GridV) : Set GridV := {a, a + ((1, 0) : GridV)}

/-- Coherent cell assignment on the two bounded faces.  Its arbitrary value on
 the exterior is used nowhere in the split-incidence axioms. -/
noncomputable def representedFaceCentre (a : GridV)
    (f : FK.PlaneTopology.Continuous.Polygonal.Domino.rotationSystem.Face) : GridV :=
  match FK.PlaneTopology.Continuous.Polygonal.Domino.combFaceEquivFin f with
  | 0 => a
  | 1 => a + ((1, 0) : GridV)
  | _ => a + ((0, -1) : GridV)

@[simp] lemma combFaceEquivFin_faceOf (e : Fin 7) (b : Bool) :
    FK.PlaneTopology.Continuous.Polygonal.Domino.combFaceEquivFin
      (FK.PlaneTopology.Continuous.Polygonal.Domino.rotationSystem.faceOf
        (FK.PlaneTopology.Continuous.Polygonal.Domino.dt e b)) =
      FK.PlaneTopology.Continuous.Polygonal.Domino.faceLabel
        (FK.PlaneTopology.Continuous.Polygonal.Domino.dt e b) := rfl

lemma comb_left : FK.PlaneTopology.Continuous.Polygonal.Domino.combFaceEquivFin leftFace = 0 := rfl
lemma comb_right : FK.PlaneTopology.Continuous.Polygonal.Domino.combFaceEquivFin rightFace = 1 := rfl
lemma comb_exterior : FK.PlaneTopology.Continuous.Polygonal.Domino.combFaceEquivFin exteriorFace = 2 := rfl

@[simp] lemma represented_left (a : GridV) : representedFaceCentre a leftFace = a := by
  simp [representedFaceCentre, comb_left]

@[simp] lemma represented_right (a : GridV) :
    representedFaceCentre a rightFace = a + ((1, 0) : GridV) := by
  simp [representedFaceCentre, comb_right]

/-- Ordered false-dart endpoint of each crossed side. -/
def globalSource (a : GridV) : Fin 7 → GridV
  | 0 => a
  | 1 => a + ((1, 0) : GridV)
  | 2 => a + ((1, 0) : GridV)
  | 3 => a + ((1, 0) : GridV)
  | 4 => a
  | 5 => a
  | 6 => a

/-- Ordered true-dart endpoint of each crossed side.  The first six values are
 outside cells; side `6` is the actual shared side and ends in the right cell. -/
def globalTarget (a : GridV) : Fin 7 → GridV
  | 0 => a + ((0, -1) : GridV)
  | 1 => a + ((1, -1) : GridV)
  | 2 => a + ((2, 0) : GridV)
  | 3 => a + ((1, 1) : GridV)
  | 4 => a + ((0, 1) : GridV)
  | 5 => a + ((-1, 0) : GridV)
  | 6 => a + ((1, 0) : GridV)

lemma source_eq_left_or_right (e : Fin 7) :
    FK.PlaneTopology.Continuous.Polygonal.Domino.sphere.toRotationSystem.dualPair.faceDual.source e
      ∈ interiorRegion := by
  change FK.PlaneTopology.Continuous.Polygonal.Domino.combFaceEquivFin
    (FK.PlaneTopology.Continuous.Polygonal.Domino.rotationSystem.faceOf
      (FK.PlaneTopology.Continuous.Polygonal.Domino.dt e false)) ≠ 2
  fin_cases e <;> rw [combFaceEquivFin_faceOf] <;> decide

lemma target_mem_iff (e : Fin 7) :
    FK.PlaneTopology.Continuous.Polygonal.Domino.sphere.toRotationSystem.dualPair.faceDual.target e
      ∈ interiorRegion ↔ e = 6 := by
  change FK.PlaneTopology.Continuous.Polygonal.Domino.combFaceEquivFin
    (FK.PlaneTopology.Continuous.Polygonal.Domino.rotationSystem.faceOf
      (FK.PlaneTopology.Continuous.Polygonal.Domino.dt e true)) ≠ 2 ↔ e = 6
  fin_cases e <;> rw [combFaceEquivFin_faceOf] <;> decide

lemma shared_source :
    FK.PlaneTopology.Continuous.Polygonal.Domino.sphere.toRotationSystem.dualPair.faceDual.source
      (6 : Fin 7) = leftFace := by
  change FK.PlaneTopology.Continuous.Polygonal.Domino.rotationSystem.faceOf
    (FK.PlaneTopology.Continuous.Polygonal.Domino.dt 6 false) = leftFace
  exact FK.PlaneTopology.Continuous.Polygonal.Domino.faceOf_base 6 false

lemma shared_target :
    FK.PlaneTopology.Continuous.Polygonal.Domino.sphere.toRotationSystem.dualPair.faceDual.target
      (6 : Fin 7) = rightFace := by
  change FK.PlaneTopology.Continuous.Polygonal.Domino.rotationSystem.faceOf
    (FK.PlaneTopology.Continuous.Polygonal.Domino.dt 6 true) = rightFace
  exact FK.PlaneTopology.Continuous.Polygonal.Domino.faceOf_base 6 true

lemma left_mem_interior : leftFace ∈ interiorRegion := by
  change FK.PlaneTopology.Continuous.Polygonal.Domino.combFaceEquivFin leftFace ≠ 2
  rw [comb_left]
  decide

lemma right_mem_interior : rightFace ∈ interiorRegion := by
  change FK.PlaneTopology.Continuous.Polygonal.Domino.combFaceEquivFin rightFace ≠ 2
  rw [comb_right]
  decide

lemma eq_left_or_right_of_mem {x : FK.PlaneTopology.Continuous.Polygonal.Domino.rotationSystem.Face}
    (hx : x ∈ interiorRegion) : x = leftFace ∨ x = rightFace := by
  generalize hl : FK.PlaneTopology.Continuous.Polygonal.Domino.combFaceEquivFin x = l at hx ⊢
  fin_cases l
  · left
    apply FK.PlaneTopology.Continuous.Polygonal.Domino.combFaceEquivFin.injective
    exact hl.trans comb_left.symm
  · right
    apply FK.PlaneTopology.Continuous.Polygonal.Domino.combFaceEquivFin.injective
    exact hl.trans comb_right.symm
  · simp [interiorRegion, hl] at hx

/-- **Two-cell split dual window.**  In particular the shared side has both
 endpoints in the represented region, and the `internal` field lifts the
 left/right global dual adjacency to that actual labelled side. -/
noncomputable def splitDualWindow (a : GridV) :
    SplitDualRegionWindow
      (P := FK.PlaneTopology.Continuous.Polygonal.Domino.sphere.toRotationSystem.dualPair)
      (GD := gridDual) (edge := gridCrossEquiv)
      (translatedPrimalEmbedding a) interiorRegion (globalInteriorRegion a) where
  face := representedFaceCentre a
  globalSource := globalSource a
  globalTarget := globalTarget a
  face_mem x hx := by
    rcases eq_left_or_right_of_mem hx with rfl | rfl <;>
      simp [globalInteriorRegion]
  mem_face y hy := by
    rcases hy with (rfl | hy)
    · exact ⟨leftFace, left_mem_interior, by rfl⟩
    · have hy' : y = a + ((1, 0) : GridV) := hy
      subst y
      exact ⟨rightFace, right_mem_interior, by rfl⟩
  face_injOn x hx y hy hxy := by
    rcases eq_left_or_right_of_mem hx with rfl | rfl <;>
      rcases eq_left_or_right_of_mem hy with rfl | rfl
    · rfl
    · rw [represented_left, represented_right] at hxy
      simp [Prod.ext_iff] at hxy
    · rw [represented_left, represented_right] at hxy
      simp [Prod.ext_iff] at hxy
    · rfl
  globalSource_eq e _ := by
    change Fin 7 at e
    change globalSource a e = representedFaceCentre a
      (FK.PlaneTopology.Continuous.Polygonal.Domino.rotationSystem.faceOf
        (FK.PlaneTopology.Continuous.Polygonal.Domino.dt e false))
    fin_cases e <;> rfl
  globalTarget_eq e he := by
    change Fin 7 at e
    have he6 : e = 6 := (target_mem_iff e).mp he
    subst e
    rfl
  globalSource_notMem e he := (he (source_eq_left_or_right e)).elim
  globalTarget_notMem e he := by
    change Fin 7 at e
    have he6 : e ≠ 6 := by
      intro h
      exact he ((target_mem_iff e).2 h)
    fin_cases e <;>
      simp_all [globalTarget, globalInteriorRegion, Prod.ext_iff]
  endpoint e := by
    change Fin 7 at e
    fin_cases e
    · have hlabel : (translatedPrimalEmbedding a).label (0 : Fin 7) = bottomEdge a.1 a.2 := by
        apply Subtype.ext
        simp [translatedPrimalEmbedding, translatedGridVertex, gridVertex,
          FK.PlaneTopology.Continuous.Polygonal.Domino.graph,
          FK.PlaneTopology.Continuous.Polygonal.Domino.vertexSource,
          FK.PlaneTopology.Continuous.Polygonal.Domino.vertexTarget,
          bottomEdge, Prod.add_def]
      change s(a, a + ((0, -1) : GridV)) =
        ((gridCrossEquiv ((translatedPrimalEmbedding a).label (0 : Fin 7)) :
          gridDual.edgeSet) : Sym2 GridV)
      rw [hlabel, gridCrossEquiv_bottom_val]
      simp [Prod.ext_iff, sub_eq_add_neg]
    · have hlabel : (translatedPrimalEmbedding a).label (1 : Fin 7) =
          bottomEdge (a.1 + 1) a.2 := by
        apply Subtype.ext
        simp [translatedPrimalEmbedding, translatedGridVertex, gridVertex,
          FK.PlaneTopology.Continuous.Polygonal.Domino.graph,
          FK.PlaneTopology.Continuous.Polygonal.Domino.vertexSource,
          FK.PlaneTopology.Continuous.Polygonal.Domino.vertexTarget,
          bottomEdge, Prod.add_def] ; ring
      change s(a + ((1, 0) : GridV), a + ((1, -1) : GridV)) =
        ((gridCrossEquiv ((translatedPrimalEmbedding a).label (1 : Fin 7)) :
          gridDual.edgeSet) : Sym2 GridV)
      rw [hlabel, gridCrossEquiv_bottom_val]
      simp [Prod.ext_iff, sub_eq_add_neg]
    · have hlabel : (translatedPrimalEmbedding a).label (2 : Fin 7) =
          leftEdge (a.1 + 2) a.2 := by
        apply Subtype.ext
        simp [translatedPrimalEmbedding, translatedGridVertex, gridVertex,
          FK.PlaneTopology.Continuous.Polygonal.Domino.graph,
          FK.PlaneTopology.Continuous.Polygonal.Domino.vertexSource,
          FK.PlaneTopology.Continuous.Polygonal.Domino.vertexTarget,
          leftEdge, Prod.add_def]
      change s(a + ((1, 0) : GridV), a + ((2, 0) : GridV)) =
        ((gridCrossEquiv ((translatedPrimalEmbedding a).label (2 : Fin 7)) :
          gridDual.edgeSet) : Sym2 GridV)
      rw [hlabel, gridCrossEquiv_left_val]
      simp [Prod.ext_iff, sub_eq_add_neg] ; ring
    · have hlabel : (translatedPrimalEmbedding a).label (3 : Fin 7) =
          bottomEdge (a.1 + 1) (a.2 + 1) := by
        apply Subtype.ext
        simp [translatedPrimalEmbedding, translatedGridVertex, gridVertex,
          FK.PlaneTopology.Continuous.Polygonal.Domino.graph,
          FK.PlaneTopology.Continuous.Polygonal.Domino.vertexSource,
          FK.PlaneTopology.Continuous.Polygonal.Domino.vertexTarget,
          bottomEdge, Prod.add_def] ; ring
      change s(a + ((1, 0) : GridV), a + ((1, 1) : GridV)) =
        ((gridCrossEquiv ((translatedPrimalEmbedding a).label (3 : Fin 7)) :
          gridDual.edgeSet) : Sym2 GridV)
      rw [hlabel, gridCrossEquiv_bottom_val]
      simp [Prod.ext_iff, sub_eq_add_neg]
    · have hlabel : (translatedPrimalEmbedding a).label (4 : Fin 7) =
          bottomEdge a.1 (a.2 + 1) := by
        apply Subtype.ext
        simp [translatedPrimalEmbedding, translatedGridVertex, gridVertex,
          FK.PlaneTopology.Continuous.Polygonal.Domino.graph,
          FK.PlaneTopology.Continuous.Polygonal.Domino.vertexSource,
          FK.PlaneTopology.Continuous.Polygonal.Domino.vertexTarget,
          bottomEdge, Prod.add_def]
      change s(a, a + ((0, 1) : GridV)) =
        ((gridCrossEquiv ((translatedPrimalEmbedding a).label (4 : Fin 7)) :
          gridDual.edgeSet) : Sym2 GridV)
      rw [hlabel, gridCrossEquiv_bottom_val]
      simp [Prod.ext_iff, sub_eq_add_neg]
    · have hlabel : (translatedPrimalEmbedding a).label (5 : Fin 7) = leftEdge a.1 a.2 := by
        apply Subtype.ext
        simp [translatedPrimalEmbedding, translatedGridVertex, gridVertex,
          FK.PlaneTopology.Continuous.Polygonal.Domino.graph,
          FK.PlaneTopology.Continuous.Polygonal.Domino.vertexSource,
          FK.PlaneTopology.Continuous.Polygonal.Domino.vertexTarget,
          leftEdge, Prod.add_def]
      change s(a, a + ((-1, 0) : GridV)) =
        ((gridCrossEquiv ((translatedPrimalEmbedding a).label (5 : Fin 7)) :
          gridDual.edgeSet) : Sym2 GridV)
      rw [hlabel, gridCrossEquiv_left_val]
      simp [Prod.ext_iff, sub_eq_add_neg]
    · have hlabel : (translatedPrimalEmbedding a).label (6 : Fin 7) =
          leftEdge (a.1 + 1) a.2 := by
        apply Subtype.ext
        simp [translatedPrimalEmbedding, translatedGridVertex, gridVertex,
          FK.PlaneTopology.Continuous.Polygonal.Domino.graph,
          FK.PlaneTopology.Continuous.Polygonal.Domino.vertexSource,
          FK.PlaneTopology.Continuous.Polygonal.Domino.vertexTarget,
          leftEdge, Prod.add_def]
      change s(a, a + ((1, 0) : GridV)) =
        ((gridCrossEquiv ((translatedPrimalEmbedding a).label (6 : Fin 7)) :
          gridDual.edgeSet) : Sym2 GridV)
      rw [hlabel, gridCrossEquiv_left_val]
      simp [Prod.ext_iff]
  internal {x y} hx hy hxy := by
    rcases eq_left_or_right_of_mem hx with rfl | rfl <;>
      rcases eq_left_or_right_of_mem hy with rfl | rfl
    · exact (hxy.ne (by rw [represented_left])).elim
    · exact ⟨(6 : Fin 7), Or.inl ⟨shared_source, shared_target⟩⟩
    · exact ⟨(6 : Fin 7), Or.inr ⟨shared_source, shared_target⟩⟩
    · exact (hxy.ne (by rw [represented_right])).elim


lemma exterior_notMem_interior : exteriorFace ∉ interiorRegion := by
  intro h
  exact h comb_exterior

/-- The actual shared label joins the two represented bounded faces. -/
theorem shared_joins :
    FK.PlaneTopology.Continuous.Polygonal.Domino.sphere.toRotationSystem.dualPair.faceDual.Joins
      (6 : Fin 7) leftFace rightFace :=
  Or.inl ⟨shared_source, shared_target⟩

/-- The represented two-cell region is connected, using the actual global
 adjacency across the shared side and the split-window internal lift. -/
theorem interior_preconnected (a : GridV) :
    (FK.PlaneTopology.Continuous.Polygonal.Domino.sphere.toRotationSystem.dualPair.faceDual.simpleGraph.induce
      interiorRegion).Preconnected := by
  have hAdj : gridDual.Adj a (a + ((1, 0) : GridV)) := by
    exact SplitDualRegionWindow.globalAdj
      (P := FK.PlaneTopology.Continuous.Polygonal.Domino.sphere.toRotationSystem.dualPair)
      (GD := gridDual) (edge := gridCrossEquiv)
      (translatedPrimalEmbedding a) (splitDualWindow a) (6 : Fin 7)
  apply SplitDualRegionWindow.preconnected_induce
    (P := FK.PlaneTopology.Continuous.Polygonal.Domino.sphere.toRotationSystem.dualPair)
    (translatedPrimalEmbedding a) (splitDualWindow a)
  intro x y
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  simp only [globalInteriorRegion, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    exact hAdj
  · apply SimpleGraph.Adj.reachable
    exact hAdj.symm
  · exact SimpleGraph.Reachable.refl _

/-- Every side on the outer boundary gives an exterior cut incidence; the
 bottom-left side is nominated explicitly. -/
theorem bottom_mem_interior_vertexCut :
    (0 : Fin 7) ∈ FK.PlaneTopology.Continuous.Polygonal.Domino.sphere.toRotationSystem.dualPair.faceDual.vertexCut
      interiorRegion := by
  refine Or.inl ⟨source_eq_left_or_right 0, ?_⟩
  intro ht
  have h06 : (0 : Fin 7) = 6 := (target_mem_iff 0).1 ht
  exact (by decide : (0 : Fin 7) ≠ 6) h06

/-- The bottom-left target is the exterior face. -/
theorem bottom_target_exterior :
    FK.PlaneTopology.Continuous.Polygonal.Domino.sphere.toRotationSystem.dualPair.faceDual.target
      (0 : Fin 7) = exteriorFace := by
  change FK.PlaneTopology.Continuous.Polygonal.Domino.rotationSystem.faceOf
    (FK.PlaneTopology.Continuous.Polygonal.Domino.dt 0 true) = exteriorFace
  rfl

/-- A nominated exterior dart at each of the six primal boundary vertices. -/
def exteriorDart : Fin 6 → Dart FK.PlaneTopology.Continuous.Polygonal.Domino.graph :=
  ![FK.PlaneTopology.Continuous.Polygonal.Domino.dt 5 true,
    FK.PlaneTopology.Continuous.Polygonal.Domino.dt 0 true,
    FK.PlaneTopology.Continuous.Polygonal.Domino.dt 1 true,
    FK.PlaneTopology.Continuous.Polygonal.Domino.dt 4 true,
    FK.PlaneTopology.Continuous.Polygonal.Domino.dt 3 true,
    FK.PlaneTopology.Continuous.Polygonal.Domino.dt 2 true]

lemma vertex_exteriorDart (u : Fin 6) :
    vertex FK.PlaneTopology.Continuous.Polygonal.Domino.graph (exteriorDart u) = u := by
  fin_cases u <;> rfl

lemma faceOf_exteriorDart (u : Fin 6) :
    FK.PlaneTopology.Continuous.Polygonal.Domino.rotationSystem.faceOf
      (exteriorDart u) = exteriorFace := by
  fin_cases u <;>
    exact FK.PlaneTopology.Continuous.Polygonal.Domino.faceOf_base _ _

/-- Whole-grid exterior-avoiding coverage for the horizontal domino.  Again
 every primal vertex is on the exterior, but now the represented dual region
 really has two cells and one internal side. -/
theorem exteriorAvoidingCoverage (a : GridV) :
    ExteriorAvoidingCoverage (translatedPrimalEmbedding a)
      FK.PlaneTopology.Continuous.Polygonal.Domino.sphere.toRotationSystem exteriorFace := by
  intro u hu z _hz
  exact (hu (exteriorDart u) (vertex_exteriorDart u) (faceOf_exteriorDart u)).elim

/-- Both-cell strict primal interior is empty for this one-row rectangle. -/
theorem facesInside_interior_eq_empty :
    FacesInside FK.PlaneTopology.Continuous.Polygonal.Domino.sphere.toRotationSystem
      interiorRegion = (∅ : Set FK.PlaneTopology.Continuous.Polygonal.Domino.graph.Vertex) := by
  ext u
  constructor
  · intro hu
    change Fin 6 at u
    have h := hu (exteriorDart u) (vertex_exteriorDart u)
    change FK.PlaneTopology.Continuous.Polygonal.Domino.rotationSystem.faceOf
      (exteriorDart u) ∈ interiorRegion at h
    rw [faceOf_exteriorDart] at h
    exact (h (by rfl : FK.PlaneTopology.Continuous.Polygonal.Domino.combFaceEquivFin exteriorFace = 2)).elim
  · intro hu
    exact hu.elim

/-- The actual global closed-frontier rule restricts to this two-cell window. -/
theorem interior_openComponentSaturated_of_closedBoundary
    (a : GridV) (ω : gridGraph.edgeSet → Bool)
    (hclosed : ClosedBoundary gridDual
      (openGraph gridDual (openSet (dualConfig gridCrossEquiv ω)))
      (globalInteriorRegion a)) :
    FK.PlaneTopology.Continuous.Polygonal.Domino.sphere.toRotationSystem.dualPair.faceDual.OpenComponentSaturated
      (dualConfig (Equiv.refl (Fin 7))
        ((translatedPrimalEmbedding a).restriction ω)) interiorRegion :=
  SplitDualRegionWindow.openComponentSaturated_of_closedBoundary
    (P := FK.PlaneTopology.Continuous.Polygonal.Domino.sphere.toRotationSystem.dualPair)
    (GD := gridDual) (edge := gridCrossEquiv) (translatedPrimalEmbedding a)
    (splitDualWindow a) ω hclosed

end FK.PlaneTopology.GridDominoSplitWindow

#check @FK.PlaneTopology.GridSquareSplitWindow.translatedPrimalEmbedding
#check @FK.PlaneTopology.GridSquareSplitWindow.splitDualWindow
#check @FK.PlaneTopology.GridSquareSplitWindow.bottom_mem_interior_vertexCut
#check @FK.PlaneTopology.GridSquareSplitWindow.bottom_source_exterior
#check @FK.PlaneTopology.GridSquareSplitWindow.exteriorAvoidingCoverage
#check @FK.PlaneTopology.GridSquareSplitWindow.facesInside_interior_eq_empty
#check @FK.PlaneTopology.GridSquareSplitWindow.interior_preconnected
#check @FK.PlaneTopology.GridSquareSplitWindow.interior_openComponentSaturated_of_closedBoundary

#print axioms FK.PlaneTopology.GridSquareSplitWindow.translatedPrimalEmbedding
#print axioms FK.PlaneTopology.GridSquareSplitWindow.splitDualWindow
#print axioms FK.PlaneTopology.GridSquareSplitWindow.bottom_mem_interior_vertexCut
#print axioms FK.PlaneTopology.GridSquareSplitWindow.bottom_source_exterior
#print axioms FK.PlaneTopology.GridSquareSplitWindow.exteriorAvoidingCoverage
#print axioms FK.PlaneTopology.GridSquareSplitWindow.facesInside_interior_eq_empty
#print axioms FK.PlaneTopology.GridSquareSplitWindow.interior_preconnected
#print axioms FK.PlaneTopology.GridSquareSplitWindow.interior_openComponentSaturated_of_closedBoundary


#check @FK.PlaneTopology.GridDominoSplitWindow.translatedPrimalEmbedding
#check @FK.PlaneTopology.GridDominoSplitWindow.splitDualWindow
#check @FK.PlaneTopology.GridDominoSplitWindow.bottom_mem_interior_vertexCut
#check @FK.PlaneTopology.GridDominoSplitWindow.bottom_target_exterior
#check @FK.PlaneTopology.GridDominoSplitWindow.exteriorAvoidingCoverage
#check @FK.PlaneTopology.GridDominoSplitWindow.facesInside_interior_eq_empty
#check @FK.PlaneTopology.GridDominoSplitWindow.interior_openComponentSaturated_of_closedBoundary

#print axioms FK.PlaneTopology.GridDominoSplitWindow.translatedPrimalEmbedding
#print axioms FK.PlaneTopology.GridDominoSplitWindow.splitDualWindow
#print axioms FK.PlaneTopology.GridDominoSplitWindow.bottom_mem_interior_vertexCut
#print axioms FK.PlaneTopology.GridDominoSplitWindow.bottom_target_exterior
#print axioms FK.PlaneTopology.GridDominoSplitWindow.exteriorAvoidingCoverage
#print axioms FK.PlaneTopology.GridDominoSplitWindow.facesInside_interior_eq_empty
#print axioms FK.PlaneTopology.GridDominoSplitWindow.interior_openComponentSaturated_of_closedBoundary


#check @FK.PlaneTopology.GridDominoSplitWindow.shared_joins
#check @FK.PlaneTopology.GridDominoSplitWindow.interior_preconnected
#print axioms FK.PlaneTopology.GridDominoSplitWindow.shared_joins
#print axioms FK.PlaneTopology.GridDominoSplitWindow.interior_preconnected
