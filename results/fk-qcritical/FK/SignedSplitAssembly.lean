import FK.SignedRectangleCoverage

/-!
# Signed split/sealed rectangular assembly

The old unsigned rectangular constructor identified the structural source and
source-side geometric cell on every edge.  For a rotation system this is false
on vertical edges.  This module carries an explicit orientation bit, swaps the
structural endpoints exactly where required, and then uses the existing general
`SplitDualRegionWindow` sealing theorem.  It also enlarges strict incidence from
three cells to the four cells around a vertex, including the southwest cell.

The remaining input is an actual `RotationSphere` and its signed face
identification.  No such family is constructed here.
-/

namespace FK.PlaneTopology.SignedSplitAssembly

open Set Metric
open scoped Classical
open FK.Configuration
open CurvatureVariance.Infra.Percolation
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid.Cellular.Rotation
open FK.InfiniteVolume.ConventionTransport
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridDualExteriorAssembly
open FK.PlaneTopology.CellularSealed
open FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding
open FK.PlaneTopology.SignedRectangleCoverage

/-- The first (geometric lower/left) side of an oriented edge. -/
def orientedDualSource {L : LabelledMultigraph} (R : RotationSystem L)
    (side : L.Edge → Bool) (e : L.Edge) : R.Face := R.faceOf (e, side e)

/-- The second (geometric upper/right) side of an oriented edge. -/
def orientedDualTarget {L : LabelledMultigraph} (R : RotationSystem L)
    (side : L.Edge → Bool) (e : L.Edge) : R.Face := R.faceOf (e, !side e)

/-- A split global representation which remembers which dart represents the
geometric source and target.  Unlike the unsigned interface, its two global
endpoint maps are indexed by oriented faces, not by `e`'s structural ends. -/
structure SignedSplitDualRegionWindow {V F : Type*} {L : LabelledMultigraph}
    {G : SimpleGraph V} {GD : SimpleGraph F} {edge : G.edgeSet ≃ GD.edgeSet}
    (R : RotationSystem L) (B : LabelledSimpleGraphEmbedding L G)
    (side : L.Edge → Bool) (D : Set R.Face) (U : Set F) where
  face : R.Face → F
  globalSource : L.Edge → F
  globalTarget : L.Edge → F
  face_mem : ∀ x, x ∈ D → face x ∈ U
  mem_face : ∀ y, y ∈ U → ∃ x, x ∈ D ∧ face x = y
  face_injOn : Set.InjOn face D
  globalSource_eq : ∀ e, orientedDualSource R side e ∈ D →
    globalSource e = face (orientedDualSource R side e)
  globalTarget_eq : ∀ e, orientedDualTarget R side e ∈ D →
    globalTarget e = face (orientedDualTarget R side e)
  globalSource_notMem : ∀ e, orientedDualSource R side e ∉ D → globalSource e ∉ U
  globalTarget_notMem : ∀ e, orientedDualTarget R side e ∉ D → globalTarget e ∉ U
  endpoint : ∀ e, s(globalSource e, globalTarget e) =
    ((edge (B.label e) : GD.edgeSet) : Sym2 F)
  internal : ∀ {a b : R.Face}, a ∈ D → b ∈ D → GD.Adj (face a) (face b) →
    ∃ e : L.Edge, R.dualPair.faceDual.Joins e a b

namespace SignedSplitDualRegionWindow

variable {V F : Type*} {L : LabelledMultigraph}
variable {G : SimpleGraph V} {GD : SimpleGraph F} {edge : G.edgeSet ≃ GD.edgeSet}
variable {R : RotationSystem L} {B : LabelledSimpleGraphEmbedding L G}
variable {side : L.Edge → Bool} {D : Set R.Face} {U : Set F}

/-- Forget the geometric orientation while retaining the correct structural
incidence.  On edges with `side e = true`, source and target are exchanged. -/
def toSplit (W : SignedSplitDualRegionWindow (edge := edge) R B side D U) :
    SplitDualRegionWindow (P := R.dualPair) (GD := GD) (edge := edge) B D U where
  face := W.face
  globalSource := fun e => if side e then W.globalTarget e else W.globalSource e
  globalTarget := fun e => if side e then W.globalSource e else W.globalTarget e
  face_mem := W.face_mem
  mem_face := W.mem_face
  face_injOn := W.face_injOn
  globalSource_eq e he := by
    change R.faceOf (e, false) ∈ D at he
    cases h : side e with
    | false =>
        change W.globalSource e = W.face (R.faceOf (e, false))
        have he' : orientedDualSource R side e ∈ D := by
          simpa [orientedDualSource, h] using he
        simpa [orientedDualSource, h] using W.globalSource_eq e he'
    | true =>
        change W.globalTarget e = W.face (R.faceOf (e, false))
        have he' : orientedDualTarget R side e ∈ D := by
          simpa [orientedDualTarget, h] using he
        simpa [orientedDualTarget, h] using W.globalTarget_eq e he'
  globalTarget_eq e he := by
    change R.faceOf (e, true) ∈ D at he
    cases h : side e with
    | false =>
        change W.globalTarget e = W.face (R.faceOf (e, true))
        have he' : orientedDualTarget R side e ∈ D := by
          simpa [orientedDualTarget, h] using he
        simpa [orientedDualTarget, h] using W.globalTarget_eq e he'
    | true =>
        change W.globalSource e = W.face (R.faceOf (e, true))
        have he' : orientedDualSource R side e ∈ D := by
          simpa [orientedDualSource, h] using he
        simpa [orientedDualSource, h] using W.globalSource_eq e he'
  globalSource_notMem e he := by
    change R.faceOf (e, false) ∉ D at he
    cases h : side e with
    | false =>
        change W.globalSource e ∉ U
        have he' : orientedDualSource R side e ∉ D := by
          simpa [orientedDualSource, h] using he
        exact W.globalSource_notMem e he'
    | true =>
        change W.globalTarget e ∉ U
        have he' : orientedDualTarget R side e ∉ D := by
          simpa [orientedDualTarget, h] using he
        exact W.globalTarget_notMem e he'
  globalTarget_notMem e he := by
    change R.faceOf (e, true) ∉ D at he
    cases h : side e with
    | false =>
        change W.globalTarget e ∉ U
        have he' : orientedDualTarget R side e ∉ D := by
          simpa [orientedDualTarget, h] using he
        exact W.globalTarget_notMem e he'
    | true =>
        change W.globalSource e ∉ U
        have he' : orientedDualSource R side e ∉ D := by
          simpa [orientedDualSource, h] using he
        exact W.globalSource_notMem e he'
  endpoint e := by
    cases h : side e with
    | false =>
        change s(W.globalSource e, W.globalTarget e) = _
        exact W.endpoint e
    | true =>
        change s(W.globalTarget e, W.globalSource e) = _
        exact Sym2.eq_swap.trans (W.endpoint e)
  internal ha hb h := W.internal ha hb h

/-- The represented local faces in a smaller global region. -/
def representedLocalRegion
    (W : SignedSplitDualRegionWindow (edge := edge) R B side D U) (U' : Set F) :
    Set R.Face := {x | x ∈ D ∧ W.face x ∈ U'}

/-- Restriction preserves the oriented global endpoints. -/
def restrictRegion (W : SignedSplitDualRegionWindow (edge := edge) R B side D U)
    (U' : Set F) (hU' : U' ⊆ U) :
    SignedSplitDualRegionWindow (edge := edge) R B side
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
    by_cases hs : orientedDualSource R side e ∈ D
    · have hs' : W.face (orientedDualSource R side e) ∉ U' :=
        fun h => he ⟨hs, h⟩
      rw [W.globalSource_eq e hs]
      exact hs'
    · exact fun h => W.globalSource_notMem e hs (hU' h)
  globalTarget_notMem e he := by
    by_cases ht : orientedDualTarget R side e ∈ D
    · have ht' : W.face (orientedDualTarget R side e) ∉ U' :=
        fun h => he ⟨ht, h⟩
      rw [W.globalTarget_eq e ht]
      exact ht'
    · exact fun h => W.globalTarget_notMem e ht (hU' h)
  endpoint := W.endpoint
  internal ha hb h := W.internal ha.1 hb.1 h

/-- Connectedness is transported by the converted split representation. -/
theorem preconnected_induce
    (W : SignedSplitDualRegionWindow (edge := edge) R B side D U)
    (hconn : (GD.induce U).Preconnected) :
    (R.dualPair.faceDual.simpleGraph.induce D).Preconnected :=
  SplitDualRegionWindow.preconnected_induce (P := R.dualPair) B W.toSplit hconn

/-- The closed-frontier rule is transported by the converted split
representation. -/
theorem openComponentSaturated_of_closedBoundary
    (W : SignedSplitDualRegionWindow (edge := edge) R B side D U)
    (ω : G.edgeSet → Bool)
    (hclosed : ClosedBoundary GD (openGraph GD (openSet (dualConfig edge ω))) U) :
    R.dualPair.faceDual.OpenComponentSaturated
      (dualConfig (Equiv.refl L.Edge) (B.restriction ω)) D :=
  SplitDualRegionWindow.openComponentSaturated_of_closedBoundary
    (P := R.dualPair) B W.toSplit ω hclosed

end SignedSplitDualRegionWindow

namespace Rectangle

open GridDualExteriorAssembly.RectangleCellFacts
open GridDualExteriorAssembly.RectangleSplitAssembly
open GridDualExteriorAssembly.RightExitBounds
open SignedSplitDualRegionWindow

/-- The two signed faces really are joined by their underlying rotation edge;
its structural orientation is allowed to be either way round. -/
lemma rotation_joins_signed_faces {m n : ℕ}
    (R : RotationSystem (rectanglePrimal m n)) (e : Edge m n) :
    R.dualPair.faceDual.Joins e (signedDualSource R e) (signedDualTarget R e) := by
  cases e with
  | inl e => exact Or.inl ⟨rfl, rfl⟩
  | inr e => exact Or.inr ⟨rfl, rfl⟩

/-- Concrete rectangular incidence transports to rotation incidence using only
signed source and target formulas. -/
lemma rotation_joins_of_concrete_joins {m n : ℕ}
    (R : RotationSystem (rectanglePrimal m n)) (faceEquiv : R.Face ≃ Face m n)
    (hsource : ∀ e, faceEquiv (signedDualSource R e) =
      (rectanglePair m n).faceDual.source e)
    (htarget : ∀ e, faceEquiv (signedDualTarget R e) =
      (rectanglePair m n).faceDual.target e)
    {e : Edge m n} {a b : Face m n} {f g : R.Face}
    (he : (rectanglePair m n).faceDual.Joins e a b)
    (hf : faceEquiv f = a) (hg : faceEquiv g = b) :
    R.dualPair.faceDual.Joins e f g := by
  have hsigned := rotation_joins_signed_faces R e
  rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · have hsf : signedDualSource R e = f := faceEquiv.injective <|
      (hsource e).trans (hs.trans hf.symm)
    have htg : signedDualTarget R e = g := faceEquiv.injective <|
      (htarget e).trans (ht.trans hg.symm)
    rw [← hsf, ← htg]
    exact hsigned
  · have hsg : signedDualSource R e = g := faceEquiv.injective <|
      (hsource e).trans (hs.trans hg.symm)
    have htf : signedDualTarget R e = f := faceEquiv.injective <|
      (htarget e).trans (ht.trans hf.symm)
    rw [← htf, ← hsg]
    rcases hsigned with h | h
    · exact Or.inr h
    · exact Or.inl h

/-- Full signed split representation of a rectangular rotation sphere.  The
geometric source and target remain lower/left and upper/right for every edge;
only their relationship to structural darts changes with `dualSide`. -/
def fullWindow {m n : ℕ} (R : RotationSphere (rectanglePrimal m n))
    (faceEquiv : R.toRotationSystem.Face ≃ Face m n)
    (hsource : ∀ e, faceEquiv (signedDualSource R.toRotationSystem e) =
      (rectanglePair m n).faceDual.source e)
    (htarget : ∀ e, faceEquiv (signedDualTarget R.toRotationSystem e) =
      (rectanglePair m n).faceDual.target e)
    (a : GridV) :
    SignedSplitDualRegionWindow (edge := gridCrossEquiv) R.toRotationSystem
      (GridRectangleCofinal.translatedGridPrimalEmbedding a) dualSide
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
    change signedDualSource R.toRotationSystem e ∈ boundedRotationFaces R faceEquiv at he
    obtain ⟨c, hc⟩ := he
    have hc' : (rectanglePair m n).faceDual.source e = some c :=
      (hsource e).symm.trans hc
    have hlo := globalLo_eq_interiorCentre_of_dualSource hc'
    change a + globalLo e = representedFaceCentre R faceEquiv a
      (signedDualSource R.toRotationSystem e)
    simp only [representedFaceCentre, hc]
    rw [hlo]
  globalTarget_eq e he := by
    change signedDualTarget R.toRotationSystem e ∈ boundedRotationFaces R faceEquiv at he
    obtain ⟨c, hc⟩ := he
    have hc' : (rectanglePair m n).faceDual.target e = some c :=
      (htarget e).symm.trans hc
    have hhi := globalHi_eq_interiorCentre_of_dualTarget hc'
    change a + globalHi e = representedFaceCentre R faceEquiv a
      (signedDualTarget R.toRotationSystem e)
    simp only [representedFaceCentre, hc]
    rw [hhi]
  globalSource_notMem e he := by
    change signedDualSource R.toRotationSystem e ∉ boundedRotationFaces R faceEquiv at he
    rintro ⟨c, hc⟩
    apply he
    have hlo : globalLo e = interiorCentre c := add_left_cancel hc.symm
    obtain ⟨d, hd⟩ := dualSource_isSome_of_globalLo_eq hlo
    exact ⟨d, (hsource e).trans hd⟩
  globalTarget_notMem e he := by
    change signedDualTarget R.toRotationSystem e ∉ boundedRotationFaces R faceEquiv at he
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
    exact ⟨e, rotation_joins_of_concrete_joins R.toRotationSystem faceEquiv
      hsource htarget he hc hd⟩

/-- Signed source membership in a represented region follows just from its
actual lower/left global cell being present. -/
lemma signedSource_mem_representedRegion {m n : ℕ} {U : Set GridV}
    (R : RotationSphere (rectanglePrimal m n))
    (faceEquiv : R.toRotationSystem.Face ≃ Face m n)
    (hsource : ∀ e, faceEquiv (signedDualSource R.toRotationSystem e) =
      (rectanglePair m n).faceDual.source e)
    (htarget : ∀ e, faceEquiv (signedDualTarget R.toRotationSystem e) =
      (rectanglePair m n).faceDual.target e)
    (a : GridV) (ha : U ⊆ rectangleCellRange a m n) (e : Edge m n)
    (he : GridRectangleCofinal.translatedGlobalLo a e ∈ U) :
    signedDualSource R.toRotationSystem e ∈
      (fullWindow R faceEquiv hsource htarget a).representedLocalRegion U := by
  let W := fullWindow R faceEquiv hsource htarget a
  have hb : signedDualSource R.toRotationSystem e ∈ boundedRotationFaces R faceEquiv := by
    by_contra hb
    exact W.globalSource_notMem e hb (ha he)
  refine ⟨hb, ?_⟩
  have hface := W.globalSource_eq e hb
  change W.face (orientedDualSource R.toRotationSystem dualSide e) ∈ U
  rw [← hface]
  exact he

/-- Signed target membership in a represented region follows just from its
actual upper/right global cell being present. -/
lemma signedTarget_mem_representedRegion {m n : ℕ} {U : Set GridV}
    (R : RotationSphere (rectanglePrimal m n))
    (faceEquiv : R.toRotationSystem.Face ≃ Face m n)
    (hsource : ∀ e, faceEquiv (signedDualSource R.toRotationSystem e) =
      (rectanglePair m n).faceDual.source e)
    (htarget : ∀ e, faceEquiv (signedDualTarget R.toRotationSystem e) =
      (rectanglePair m n).faceDual.target e)
    (a : GridV) (ha : U ⊆ rectangleCellRange a m n) (e : Edge m n)
    (he : GridRectangleCofinal.translatedGlobalHi a e ∈ U) :
    signedDualTarget R.toRotationSystem e ∈
      (fullWindow R faceEquiv hsource htarget a).representedLocalRegion U := by
  let W := fullWindow R faceEquiv hsource htarget a
  have hb : signedDualTarget R.toRotationSystem e ∈ boundedRotationFaces R faceEquiv := by
    by_contra hb
    exact W.globalTarget_notMem e hb (ha he)
  refine ⟨hb, ?_⟩
  have hface := W.globalTarget_eq e hb
  change W.face (orientedDualTarget R.toRotationSystem dualSide e) ∈ U
  rw [← hface]
  exact he

namespace RightExit

open GridDualExteriorAssembly.RectangleCellFacts
open GridDualExteriorAssembly.RectangleSplitAssembly
open GridDualExteriorAssembly.RightExitBounds
open SignedSplitDualRegionWindow
open Rectangle

variable {U : Set GridV} (Q : RightExitBounds U)

/-- The signed representation of the metric region inside its extremal
rectangle. -/
noncomputable def regionWindow
    (R : RotationSphere (rectanglePrimal Q.width Q.height))
    (faceEquiv : R.toRotationSystem.Face ≃ Face Q.width Q.height)
    (hsource : ∀ e, faceEquiv (signedDualSource R.toRotationSystem e) =
      (rectanglePair Q.width Q.height).faceDual.source e)
    (htarget : ∀ e, faceEquiv (signedDualTarget R.toRotationSystem e) =
      (rectanglePair Q.width Q.height).faceDual.target e) :=
  (fullWindow R faceEquiv hsource htarget Q.lowerLeft).restrictRegion U
    (by exact Q.subset_fullCellRange)

section
variable (R : RotationSphere (rectanglePrimal Q.width Q.height))
    (faceEquiv : R.toRotationSystem.Face ≃ Face Q.width Q.height)
    (hsource : ∀ e, faceEquiv (signedDualSource R.toRotationSystem e) =
      (rectanglePair Q.width Q.height).faceDual.source e)
    (htarget : ∀ e, faceEquiv (signedDualTarget R.toRotationSystem e) =
      (rectanglePair Q.width Q.height).faceDual.target e)

/-- The signed source of the selected right edge represents the distinguished
rightmost cell. -/
theorem rightExitEdge_signedSource_mem :
    signedDualSource R.toRotationSystem Q.rightExitEdge ∈
      (fullWindow R faceEquiv hsource htarget Q.lowerLeft).representedLocalRegion U := by
  apply signedSource_mem_representedRegion R faceEquiv hsource htarget
    Q.lowerLeft Q.subset_fullCellRange
  rw [Q.translatedGlobalLo_rightExitEdge]
  exact Q.right_mem

/-- The signed target of the selected right edge is not a bounded face. -/
theorem rightExitEdge_signedTarget_notMem :
    signedDualTarget R.toRotationSystem Q.rightExitEdge ∉
      (fullWindow R faceEquiv hsource htarget Q.lowerLeft).representedLocalRegion U := by
  intro ht
  apply (show signedDualTarget R.toRotationSystem Q.rightExitEdge ∉
    boundedRotationFaces R faceEquiv from ?_) ht.1
  rintro ⟨c, hc⟩
  have hc' : (rectanglePair Q.width Q.height).faceDual.target Q.rightExitEdge = some c :=
    (htarget Q.rightExitEdge).symm.trans hc
  rw [Q.dualTarget_rightExitEdge] at hc'
  simp at hc'

/-- The selected label is a cut of the represented region.  On this vertical
edge the signed target is the structural source, so this is the second branch
of `vertexCut`. -/
theorem rightExitEdge_mem_regionWindow_cut :
    Q.rightExitEdge ∈ R.toRotationSystem.dualPair.faceDual.vertexCut
      ((fullWindow R faceEquiv hsource htarget Q.lowerLeft).representedLocalRegion U) := by
  apply Or.inr
  exact ⟨rightExitEdge_signedTarget_notMem Q R faceEquiv hsource htarget,
    rightExitEdge_signedSource_mem Q R faceEquiv hsource htarget⟩

include htarget
/-- The structural source of this vertical edge is precisely its signed upper
/right face, namely the nominated spherical exterior. -/
theorem rightExitEdge_source_exterior :
    R.toRotationSystem.dualPair.faceDual.source Q.rightExitEdge =
      nominatedExterior R.toRotationSystem faceEquiv := by
  change signedDualTarget R.toRotationSystem Q.rightExitEdge =
    nominatedExterior R.toRotationSystem faceEquiv
  exact signedTarget_eq_exterior R.toRotationSystem faceEquiv htarget
    Q.dualTarget_rightExitEdge

/-- The exterior is outside the represented region. -/
theorem nominatedExterior_notMem :
    nominatedExterior R.toRotationSystem faceEquiv ∉
      (fullWindow R faceEquiv hsource htarget Q.lowerLeft).representedLocalRegion U := by
  intro h
  have hb : nominatedExterior R.toRotationSystem faceEquiv ∉
      boundedRotationFaces R faceEquiv := by
    rintro ⟨c, hc⟩
    have hnone : (none : Face Q.width Q.height) = some c := by
      calc
        (none : Face Q.width Q.height) =
            faceEquiv (nominatedExterior R.toRotationSystem faceEquiv) :=
          (Equiv.apply_symm_apply _ _).symm
        _ = some c := hc
    simp at hnone
  exact hb h.1

end

/-- All four cells incident at a primal vertex.  The southwest diagonal cell,
absent from the unsigned three-cell condition, is essential for the signed
source face of a vertical target dart. -/
def signedStrictCells (x : GridV) : Set GridV :=
  RightExitBounds.strictCells x ∪ {x + ((-1, -1) : GridV)}

lemma signedStrictCells_finite (x : GridV) : (signedStrictCells x).Finite :=
  (RightExitBounds.strictCells_finite x).union (Set.finite_singleton _)

lemma strictCells_subset_signedStrictCells (x : GridV) :
    RightExitBounds.strictCells x ⊆ signedStrictCells x := Set.subset_union_left

/-- The upper/right cell at a source incident with the strict vertex is the
northeast cell itself. -/
theorem translatedGlobalHi_mem_signedStrictCells_of_source (x : GridV) (hx : x ∈ U)
    (e : Edge Q.width Q.height)
    (he : (rectanglePrimal Q.width Q.height).source e = Q.strictVertex x hx) :
    GridRectangleCofinal.translatedGlobalHi Q.lowerLeft e ∈ signedStrictCells x := by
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
      have heq : Q.lowerLeft + globalHi
            (Sum.inl ((Q.cell x hx).1, (Q.cell x hx).2.castSucc)) =
          Q.lowerLeft + interiorCentre (Q.cell x hx) := by
        apply Prod.ext <;>
          simp [globalHi, interiorCentre, Prod.add_def] at *
      change Q.lowerLeft + globalHi _ ∈ signedStrictCells x
      rw [heq, hxcell]
      apply Set.mem_union_left
      simp [RightExitBounds.strictCells]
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
      have heq : Q.lowerLeft + globalHi
            (Sum.inr ((Q.cell x hx).1.castSucc, (Q.cell x hx).2)) =
          Q.lowerLeft + interiorCentre (Q.cell x hx) := by
        apply Prod.ext <;>
          simp [globalHi, interiorCentre, Prod.add_def] at *
      change Q.lowerLeft + globalHi _ ∈ signedStrictCells x
      rw [heq, hxcell]
      apply Set.mem_union_left
      simp [RightExitBounds.strictCells]

/-- The lower/left cell at a target incident with the strict vertex is precisely
its southwest cell. -/
theorem translatedGlobalLo_mem_signedStrictCells_of_target (x : GridV) (hx : x ∈ U)
    (e : Edge Q.width Q.height)
    (he : (rectanglePrimal Q.width Q.height).target e = Q.strictVertex x hx) :
    GridRectangleCofinal.translatedGlobalLo Q.lowerLeft e ∈ signedStrictCells x := by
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
      have heq : Q.lowerLeft + globalLo
            (Sum.inl (i, (Q.cell x hx).2.castSucc)) =
          (Q.lowerLeft + interiorCentre (Q.cell x hx)) + ((-1, -1) : GridV) := by
        apply Prod.ext <;>
          simp [globalLo, interiorCentre, Prod.add_def, sub_eq_add_neg] at * <;> omega
      change Q.lowerLeft + globalLo _ ∈ signedStrictCells x
      rw [heq, hxcell]
      exact Set.mem_union_right _ rfl
  | inr e =>
      rcases e with ⟨i, j⟩
      change (i, j.succ) =
        ((Q.cell x hx).1.castSucc, (Q.cell x hx).2.castSucc) at he
      have hi : i = (Q.cell x hx).1.castSucc := congrArg Prod.fst he
      have hj := congrArg (fun v : Vertex Q.width Q.height => v.2.val) he
      subst i
      have heq : Q.lowerLeft + globalLo
            (Sum.inr ((Q.cell x hx).1.castSucc, j)) =
          (Q.lowerLeft + interiorCentre (Q.cell x hx)) + ((-1, -1) : GridV) := by
        apply Prod.ext <;>
          simp [globalLo, interiorCentre, Prod.add_def, sub_eq_add_neg] at * <;> omega
      change Q.lowerLeft + globalLo _ ∈ signedStrictCells x
      rw [heq, hxcell]
      exact Set.mem_union_right _ rfl

/-- Four-cell containment makes the strict vertex interior to the represented
signed dual region. -/
theorem strictVertex_mem_signedFacesInside (x : GridV) (hx : x ∈ U)
    (hcells : signedStrictCells x ⊆ U)
    (R : RotationSphere (rectanglePrimal Q.width Q.height))
    (faceEquiv : R.toRotationSystem.Face ≃ Face Q.width Q.height)
    (hsource : ∀ e, faceEquiv (signedDualSource R.toRotationSystem e) =
      (rectanglePair Q.width Q.height).faceDual.source e)
    (htarget : ∀ e, faceEquiv (signedDualTarget R.toRotationSystem e) =
      (rectanglePair Q.width Q.height).faceDual.target e) :
    Q.strictVertex x hx ∈ FacesInside R.toRotationSystem
      ((fullWindow R faceEquiv hsource htarget Q.lowerLeft).representedLocalRegion U) := by
  intro d hd
  rcases d with ⟨e, b⟩
  cases e with
  | inl e =>
      cases b
      · apply signedSource_mem_representedRegion R faceEquiv hsource htarget
          Q.lowerLeft Q.subset_fullCellRange
        apply hcells
        apply strictCells_subset_signedStrictCells x
        exact Q.translatedGlobalLo_mem_strictCells_of_source x hx (Sum.inl e) hd
      · apply signedTarget_mem_representedRegion R faceEquiv hsource htarget
          Q.lowerLeft Q.subset_fullCellRange
        apply hcells
        apply strictCells_subset_signedStrictCells x
        exact Q.translatedGlobalHi_mem_strictCells_of_target x hx (Sum.inl e) hd
  | inr e =>
      cases b
      · apply signedTarget_mem_representedRegion R faceEquiv hsource htarget
          Q.lowerLeft Q.subset_fullCellRange
        apply hcells
        exact translatedGlobalHi_mem_signedStrictCells_of_source Q x hx (Sum.inr e) hd
      · apply signedSource_mem_representedRegion R faceEquiv hsource htarget
          Q.lowerLeft Q.subset_fullCellRange
        apply hcells
        exact translatedGlobalLo_mem_signedStrictCells_of_target Q x hx (Sum.inr e) hd

end RightExit

end Rectangle

namespace MetricAssembly

open GridDualExteriorAssembly.RightExitBounds
open Rectangle
open Rectangle.RightExit
open SignedSplitDualRegionWindow

/-- **Cofinal signed rectangular assembly.**  Dual nonpercolation produces the
actual metric closed-boundary exhaustion.  The only remaining local input is a
family of genuine rectangular rotation spheres with signed face formulas;
coverage is proved from those formulas, not assumed separately. -/
theorem globalAtMostOne_of_dualNonpercolation_of_signedRectangularRotations
    {ω : gridGraph.edgeSet → Bool}
    (hdual : FK.Planar.NoInfiniteOpenCluster gridDual (dualConfig gridCrossEquiv ω))
    (c : ℝ × ℝ)
    (R : ∀ m n : ℕ, RotationSphere (rectanglePrimal m n))
    (faceEquiv : ∀ (m n : ℕ), (R m n).toRotationSystem.Face ≃ Face m n)
    (hsource : ∀ (m n : ℕ) (e : Edge m n),
      faceEquiv m n (signedDualSource (R m n).toRotationSystem e) =
        (rectanglePair m n).faceDual.source e)
    (htarget : ∀ (m n : ℕ) (e : Edge m n),
      faceEquiv m n (signedDualTarget (R m n).toRotationSystem e) =
        (rectanglePair m n).faceDual.target e) :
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
    (fun n => (Rectangle.fullWindow (R (Q n).width (Q n).height)
      (faceEquiv (Q n).width (Q n).height)
      (hsource (Q n).width (Q n).height) (htarget (Q n).width (Q n).height)
      (Q n).lowerLeft).representedLocalRegion (E.region n))
    (fun n => (Rectangle.RightExit.regionWindow (Q n) (R (Q n).width (Q n).height)
      (faceEquiv (Q n).width (Q n).height)
      (hsource (Q n).width (Q n).height) (htarget (Q n).width (Q n).height)).toSplit)
    (fun n => nominatedExterior (R (Q n).width (Q n).height).toRotationSystem
      (faceEquiv (Q n).width (Q n).height))
    (fun n => Rectangle.RightExit.nominatedExterior_notMem (Q n)
      (R (Q n).width (Q n).height) (faceEquiv (Q n).width (Q n).height)
      (hsource (Q n).width (Q n).height) (htarget (Q n).width (Q n).height))
    (fun n => (Q n).rightExitEdge)
    (fun n => Rectangle.RightExit.rightExitEdge_mem_regionWindow_cut (Q n)
      (R (Q n).width (Q n).height) (faceEquiv (Q n).width (Q n).height)
      (hsource (Q n).width (Q n).height) (htarget (Q n).width (Q n).height))
    (fun n => Or.inl (Rectangle.RightExit.rightExitEdge_source_exterior (Q n)
      (R (Q n).width (Q n).height) (faceEquiv (Q n).width (Q n).height)
      (htarget (Q n).width (Q n).height)))
    (fun n => exteriorAvoidingCoverage_of_signed_faces (Q n).lowerLeft
      (R (Q n).width (Q n).height).toRotationSystem
      (faceEquiv (Q n).width (Q n).height)
      (hsource (Q n).width (Q n).height) (htarget (Q n).width (Q n).height))
    ?_
  intro x y
  obtain ⟨n, hn⟩ := (E.eventually_subset
    ((signedStrictCells_finite x).union (signedStrictCells_finite y))).exists
  have hxcells : signedStrictCells x ⊆ E.region n := by
    intro z hz
    exact hn (Set.mem_union_left _ hz)
  have hycells : signedStrictCells y ⊆ E.region n := by
    intro z hz
    exact hn (Set.mem_union_right _ hz)
  have hx : x ∈ E.region n := hxcells (by
    apply Set.mem_union_left
    simp [GridDualExteriorAssembly.RightExitBounds.strictCells])
  have hy : y ∈ E.region n := hycells (by
    apply Set.mem_union_left
    simp [GridDualExteriorAssembly.RightExitBounds.strictCells])
  exact ⟨n, (Q n).strictVertex x hx, (Q n).strictVertex y hy,
    (Q n).strictVertex_global x hx, (Q n).strictVertex_global y hy,
    Rectangle.RightExit.strictVertex_mem_signedFacesInside (Q n) x hx hxcells
      (R (Q n).width (Q n).height) (faceEquiv (Q n).width (Q n).height)
      (hsource (Q n).width (Q n).height) (htarget (Q n).width (Q n).height),
    Rectangle.RightExit.strictVertex_mem_signedFacesInside (Q n) y hy hycells
      (R (Q n).width (Q n).height) (faceEquiv (Q n).width (Q n).height)
      (hsource (Q n).width (Q n).height) (htarget (Q n).width (Q n).height)⟩

end MetricAssembly

end FK.PlaneTopology.SignedSplitAssembly

/-! ## Declaration and dependency audit -/

#check @FK.PlaneTopology.SignedSplitAssembly.orientedDualSource
#check @FK.PlaneTopology.SignedSplitAssembly.orientedDualTarget
#check @FK.PlaneTopology.SignedSplitAssembly.SignedSplitDualRegionWindow
#check @FK.PlaneTopology.SignedSplitAssembly.SignedSplitDualRegionWindow.toSplit
#check @FK.PlaneTopology.SignedSplitAssembly.SignedSplitDualRegionWindow.restrictRegion
#check @FK.PlaneTopology.SignedSplitAssembly.SignedSplitDualRegionWindow.preconnected_induce
#check @FK.PlaneTopology.SignedSplitAssembly.SignedSplitDualRegionWindow.openComponentSaturated_of_closedBoundary
#check @FK.PlaneTopology.SignedSplitAssembly.Rectangle.rotation_joins_signed_faces
#check @FK.PlaneTopology.SignedSplitAssembly.Rectangle.rotation_joins_of_concrete_joins
#check @FK.PlaneTopology.SignedSplitAssembly.Rectangle.fullWindow
#check @FK.PlaneTopology.SignedSplitAssembly.Rectangle.signedSource_mem_representedRegion
#check @FK.PlaneTopology.SignedSplitAssembly.Rectangle.signedTarget_mem_representedRegion
#check @FK.PlaneTopology.SignedSplitAssembly.Rectangle.RightExit.regionWindow
#check @FK.PlaneTopology.SignedSplitAssembly.Rectangle.RightExit.rightExitEdge_mem_regionWindow_cut
#check @FK.PlaneTopology.SignedSplitAssembly.Rectangle.RightExit.rightExitEdge_source_exterior
#check @FK.PlaneTopology.SignedSplitAssembly.Rectangle.RightExit.nominatedExterior_notMem
#check @FK.PlaneTopology.SignedSplitAssembly.Rectangle.RightExit.signedStrictCells
#check @FK.PlaneTopology.SignedSplitAssembly.Rectangle.RightExit.translatedGlobalHi_mem_signedStrictCells_of_source
#check @FK.PlaneTopology.SignedSplitAssembly.Rectangle.RightExit.translatedGlobalLo_mem_signedStrictCells_of_target
#check @FK.PlaneTopology.SignedSplitAssembly.Rectangle.RightExit.strictVertex_mem_signedFacesInside
#check @FK.PlaneTopology.SignedSplitAssembly.MetricAssembly.globalAtMostOne_of_dualNonpercolation_of_signedRectangularRotations

#print axioms FK.PlaneTopology.SignedSplitAssembly.orientedDualSource
#print axioms FK.PlaneTopology.SignedSplitAssembly.orientedDualTarget
#print axioms FK.PlaneTopology.SignedSplitAssembly.SignedSplitDualRegionWindow.toSplit
#print axioms FK.PlaneTopology.SignedSplitAssembly.SignedSplitDualRegionWindow.restrictRegion
#print axioms FK.PlaneTopology.SignedSplitAssembly.SignedSplitDualRegionWindow.preconnected_induce
#print axioms FK.PlaneTopology.SignedSplitAssembly.SignedSplitDualRegionWindow.openComponentSaturated_of_closedBoundary
#print axioms FK.PlaneTopology.SignedSplitAssembly.Rectangle.rotation_joins_signed_faces
#print axioms FK.PlaneTopology.SignedSplitAssembly.Rectangle.rotation_joins_of_concrete_joins
#print axioms FK.PlaneTopology.SignedSplitAssembly.Rectangle.fullWindow
#print axioms FK.PlaneTopology.SignedSplitAssembly.Rectangle.signedSource_mem_representedRegion
#print axioms FK.PlaneTopology.SignedSplitAssembly.Rectangle.signedTarget_mem_representedRegion
#print axioms FK.PlaneTopology.SignedSplitAssembly.Rectangle.RightExit.regionWindow
#print axioms FK.PlaneTopology.SignedSplitAssembly.Rectangle.RightExit.rightExitEdge_mem_regionWindow_cut
#print axioms FK.PlaneTopology.SignedSplitAssembly.Rectangle.RightExit.rightExitEdge_source_exterior
#print axioms FK.PlaneTopology.SignedSplitAssembly.Rectangle.RightExit.nominatedExterior_notMem
#print axioms FK.PlaneTopology.SignedSplitAssembly.Rectangle.RightExit.signedStrictCells
#print axioms FK.PlaneTopology.SignedSplitAssembly.Rectangle.RightExit.translatedGlobalHi_mem_signedStrictCells_of_source
#print axioms FK.PlaneTopology.SignedSplitAssembly.Rectangle.RightExit.translatedGlobalLo_mem_signedStrictCells_of_target
#print axioms FK.PlaneTopology.SignedSplitAssembly.Rectangle.RightExit.strictVertex_mem_signedFacesInside
#print axioms FK.PlaneTopology.SignedSplitAssembly.MetricAssembly.globalAtMostOne_of_dualNonpercolation_of_signedRectangularRotations
