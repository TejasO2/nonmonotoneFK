import FK.CellularSealedCuts

/-!
# Exterior-forced cellular sealed regions

`FK.CellularSealedCuts` asks for edge coverage at every strict vertex of every
potential class. At a finite window boundary this can fail even though the
window is adequate for outermost circuits.

This file proves the sharper exterior-forced version. A boundary edge in the
cut of the dual box, incident to a nominated exterior face outside that box,
forces the exterior into the complementary face-potential class. Consequently
strict vertices of the class containing the box have no dart on the exterior
face. Thus only coverage at such vertices is needed. No global dual-pair
embedding is used: the global input is just the primal labelled embedding.

The final theorem is a genuine global uniqueness criterion for a simple graph
with a cofinal family of these finite windows. It does not assert that square
rectangle windows have already been constructed; their local dual-box
certificates are explicit hypotheses.
-/

namespace FK.PlaneTopology.CellularSealed

open Set
open scoped Classical
open CurvatureVariance.Infra.Percolation
open FK.Configuration
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid
open FK.Finite.PlaneMatroid.Cellular
open FK.Finite.PlaneMatroid.Cellular.Rotation
open FK.InfiniteVolume.ConventionTransport
open FK.PlaneTopology

/-- Exterior incidence and the selected cut force the exterior into the
complementary region. The other endpoint of the edge is in `D`, hence in the
region containing `D`. -/
lemma exterior_notMem_region_of_boundary {L : LabelledMultigraph}
    {D T : Set L.Vertex} {exterior : L.Vertex} {e : L.Edge}
    (hDT : D ⊆ T)
    (heD : e ∈ L.vertexCut D) (heT : e ∈ L.vertexCut T)
    (hext : L.source e = exterior ∨ L.target e = exterior)
    (hextD : exterior ∉ D) : exterior ∉ T := by
  intro hextT
  rcases hext with rfl | rfl <;>
    rcases heD with hd | hd <;>
      rcases heT with ht | ht
  · exact hextD hd.1
  · exact hextD hd.1
  · exact ht.2 (hDT hd.2)
  · exact ht.1 hextT
  · exact ht.2 hextT
  · exact ht.1 (hDT hd.1)
  · exact ht.2 hextT
  · exact hextD hd.2

namespace LabelledSimpleGraphEmbedding

variable {V : Type*} {L : LabelledMultigraph} {G : SimpleGraph V}
variable (B : LabelledSimpleGraphEmbedding L G)

/-- Edge coverage only at vertices having no dart on the nominated exterior
face. Unlike `InteriorEdgeCoverage`, this is indexed by a fixed exterior face,
not by every possible face region. -/
def ExteriorAvoidingCoverage (R : RotationSystem L) (exterior : R.Face) : Prop :=
  ∀ {u : L.Vertex},
    (∀ d : Dart L, vertex L d = u → R.faceOf d ≠ exterior) →
    ∀ {z : V} (h : G.Adj (B.vertex u) z),
      ∃ (e : L.Edge) (v : L.Vertex), L.Joins e u v ∧
        B.label e = (⟨s(B.vertex u, z), h⟩ : G.edgeSet) ∧ B.vertex v = z

/-- If the exterior is outside `T`, every strict vertex of `T` avoids the
exterior. Exterior-avoiding coverage therefore implies ordinary coverage for
this particular region. -/
theorem interiorEdgeCoverage_of_exterior_notMem
    (R : RotationSystem L) {T : Set R.Face} {exterior : R.Face}
    (hext : exterior ∉ T) (hcover : ExteriorAvoidingCoverage B R exterior) :
    InteriorEdgeCoverage B R T := by
  intro u hu z hz
  apply hcover (z := z) _ hz
  intro d hd hface
  apply hext
  rw [← hface]
  exact hu d hd

/-- **Exterior-forced sealed enclosure.** The dual box is represented only
inside a spherical rotation window. A boundary edge incident to the nominated
exterior forces that exterior outside the face region containing the box. All
incidence coverage is consequently reduced to vertices avoiding the exterior.

The conclusion includes the complete two-sided cellular circuit data as well
as a finite global `SealedRegion`. -/
theorem exists_sealedRegion_enclosing_dualBox_exterior
    (R : RotationSphere L) (ω : G.edgeSet → Bool)
    {D : Set R.Face} (hDne : D.Nonempty)
    (hDconn : (R.dualPair.faceDual.simpleGraph.induce D).Preconnected)
    (hDsat : R.dualPair.faceDual.OpenComponentSaturated
      (dualConfig (Equiv.refl L.Edge) (B.restriction ω)) D)
    {exterior : R.Face} (hextD : exterior ∉ D)
    {e : L.Edge} (he : e ∈ R.dualPair.faceDual.vertexCut D)
    (hext : R.dualPair.faceDual.source e = exterior ∨
      R.dualPair.faceDual.target e = exterior)
    (hcover : ExteriorAvoidingCoverage B R.toRotationSystem exterior) :
    ∃ (S : SealedRegion G ω) (C : Set L.Edge) (T : Set R.Face),
      S.inside = B.vertex '' FacesInside R.toRotationSystem T ∧
      S.carrier = B.globalLabels C ∧
      C ⊆ R.dualPair.faceDual.vertexCut D ∧ e ∈ C ∧
      L.cycleMatroid.IsCircuit C ∧ D ⊆ T ∧ T.Finite ∧ Tᶜ.Nonempty ∧
      exterior ∉ T ∧ C = R.dualPair.faceDual.vertexCut T ∧
      (R.dualPair.faceDual.simpleGraph.induce T).Preconnected ∧
      (R.dualPair.faceDual.simpleGraph.induce Tᶜ).Preconnected ∧
      B.vertex '' FacesInside R.toRotationSystem D ⊆ S.inside := by
  obtain ⟨C, _T₀, hCcut, heC, hC, _hDT₀, _hT₀fin, _hT₀proper, _hCeq₀⟩ :=
    Cellular.exists_primalCircuit_enclosing_dualBox R.dualPair R.cellularSphere
      hDne hDconn he
  obtain ⟨q, hpot⟩ := Cellular.exists_facePotential_of_primalCircuit
    R.dualPair R.cellularSphere hC
  obtain ⟨x, hxD⟩ := hDne
  have hqconst : ∀ y ∈ D, q y = q x := by
    intro y hy
    obtain ⟨w⟩ := hDconn ⟨x, hxD⟩ ⟨y, hy⟩
    exact (Cellular.potential_eq_of_induced_walk R.dualPair q hpot hCcut w).symm
  let _ : Fintype R.Face := R.dualPair.fintypeFace
  let T : Set R.Face := {z | q z = q x}
  have hDT : D ⊆ T := by
    intro y hy
    exact hqconst y hy
  have hCeq : C = R.dualPair.faceDual.vertexCut T := by
    change C = R.dualPair.faceDual.vertexCut {z | q z = q x}
    rw [Cellular.vertexCut_potentialClass R.dualPair q (q x)]
    ext f
    exact (hpot f).symm
  have hTfin : T.Finite := Set.toFinite T
  have hTproper : Tᶜ.Nonempty := by
    have heT : e ∈ R.dualPair.faceDual.vertexCut T := by rwa [← hCeq]
    rcases heT with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact ⟨R.dualPair.faceDual.target e, ht⟩
    · exact ⟨R.dualPair.faceDual.source e, hs⟩
  have hextT : exterior ∉ T := by
    apply exterior_notMem_region_of_boundary hDT he _ hext hextD
    rw [← hCeq]
    exact heC
  have hTconn : (R.dualPair.faceDual.simpleGraph.induce T).Preconnected :=
    Cellular.preconnected_region_of_primalCircuit_vertexCut
      R.dualPair R.cellularSphere hC hCeq
  have hCeqCompl : C = R.dualPair.faceDual.vertexCut Tᶜ := by
    rw [hCeq]
    exact (Cellular.vertexCut_compl R.dualPair.faceDual T).symm
  have hTcconn : (R.dualPair.faceDual.simpleGraph.induce Tᶜ).Preconnected :=
    Cellular.preconnected_region_of_primalCircuit_vertexCut
      R.dualPair R.cellularSphere hC hCeqCompl
  have hCopen : C ⊆ L.openEdgeSet (B.restriction ω) := by
    intro f hf
    have hd := R.dualPair.faceDual.closed_of_mem_vertexCut_of_openComponentSaturated
      hDsat (hCcut hf)
    change (!B.restriction ω f) = false at hd
    change B.restriction ω f = true
    cases h : B.restriction ω f <;> simp [h] at hd ⊢
  have hTdef : T = {z | q z = q x} := rfl
  have hcoverage : InteriorEdgeCoverage B R.toRotationSystem T :=
    interiorEdgeCoverage_of_exterior_notMem B R.toRotationSystem hextT hcover
  obtain ⟨S, hSin, hScarrier⟩ := exists_sealedRegion_of_facePotential B
    R.toRotationSystem hpot hTdef hC hCopen hcoverage
  refine ⟨S, C, T, hSin, hScarrier, hCcut, heC, hC, hDT, hTfin, hTproper,
    hextT, hCeq, hTconn, hTcconn, ?_⟩
  rw [hSin]
  exact Set.image_mono (facesInside_mono R.toRotationSystem hDT)

end LabelledSimpleGraphEmbedding
end FK.PlaneTopology.CellularSealed

namespace FK.PlaneTopology.CellularSealed

open Set
open scoped Classical
open CurvatureVariance.Infra.Percolation
open FK.Configuration
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid
open FK.Finite.PlaneMatroid.Cellular.Rotation
open FK.InfiniteVolume.ConventionTransport
open FK.PlaneTopology

/-- **Global uniqueness from exterior-forced spherical windows.**  Every local
region is connected and saturated by its actual restricted dual-open
components.  The nominated exterior is outside the region and incident to the
selected boundary edge.  Any two global primal vertices occur as strict
vertices inside some common region.  Under these explicit finite-window
certificates, the actual global configuration has at most one infinite open
cluster.

This theorem deliberately keeps construction of the local regions separate.
In a planar application they are the regions supplied by a finite dual-open
cluster exhaustion; dual nonpercolation is what must construct that exhaustion,
not an additional hypothesis hidden in `SealedRegion`. -/
theorem globalAtMostOne_of_cofinal_exteriorForcedWindows
    {ι V : Type*} {G : SimpleGraph V} (ω : G.edgeSet → Bool)
    (L : ι → LabelledMultigraph) (R : ∀ i, RotationSphere (L i))
    (B : ∀ i, LabelledSimpleGraphEmbedding (L i) G)
    (D : ∀ i, Set (R i).Face) (exterior : ∀ i, (R i).Face)
    (hDne : ∀ i, (D i).Nonempty)
    (hDconn : ∀ i, ((R i).dualPair.faceDual.simpleGraph.induce (D i)).Preconnected)
    (hDsat : ∀ i, (R i).dualPair.faceDual.OpenComponentSaturated
      (dualConfig (Equiv.refl (L i).Edge) ((B i).restriction ω)) (D i))
    (hextD : ∀ i, exterior i ∉ D i)
    (e : ∀ i, (L i).Edge)
    (he : ∀ i, e i ∈ (R i).dualPair.faceDual.vertexCut (D i))
    (hext : ∀ i, (R i).dualPair.faceDual.source (e i) = exterior i ∨
      (R i).dualPair.faceDual.target (e i) = exterior i)
    (hcover : ∀ i, LabelledSimpleGraphEmbedding.ExteriorAvoidingCoverage
      (B i) (R i).toRotationSystem (exterior i))
    (hcofinal : ∀ x y : V, ∃ (i : ι) (u v : (L i).Vertex),
      (B i).vertex u = x ∧ (B i).vertex v = y ∧
      u ∈ FacesInside (R i).toRotationSystem (D i) ∧
      v ∈ FacesInside (R i).toRotationSystem (D i)) :
    GlobalAtMostOne G ω := by
  apply globalAtMostOne_of_cofinal_sealedRegions
  intro x y
  obtain ⟨i, u, v, hux, hvy, huD, hvD⟩ := hcofinal x y
  obtain ⟨S, C, T, hSin, hScarrier, hCcut, heC, hC, hDT, hTfin, hTproper,
    hextT, hCeq, hTconn, hTcconn, hDinside⟩ :=
    LabelledSimpleGraphEmbedding.exists_sealedRegion_enclosing_dualBox_exterior
      (B i) (R i) ω (hDne i) (hDconn i) (hDsat i) (hextD i) (he i) (hext i)
        (hcover i)
  exact ⟨S, hDinside ⟨u, huD, hux⟩, hDinside ⟨v, hvD, hvy⟩⟩

end FK.PlaneTopology.CellularSealed

namespace FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding

open Set Metric
open scoped Classical
open CurvatureVariance.Infra.Percolation
open FK.Configuration
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid
open FK.Finite.PlaneMatroid.Cellular.Rotation
open FK.InfiniteVolume.NonlocalInterior
open FK.PlaneTopology

variable {V F : Type*} {P : LabelledDualPair} {G : SimpleGraph V}
variable {GD : SimpleGraph F} {edge : G.edgeSet ≃ GD.edgeSet}

/-- Exact representation of a global dual region in a finite window, with
exterior identifications split at individual edge endpoints.

Inside `D`, the global cell map is coherent through `face`. Every local edge
has prescribed global dual endpoints and the prescribed crossing label. At an
edge leaving `D`, its global outside endpoint is outside `U`; unlike a full
`LabelledDualPairEmbedding`, no single global vertex is assigned to a local
exterior face shared by several sides. Internal global adjacencies lift to
labelled local edges. These are exactly the facts used to transport ambient
connectedness and the closed-frontier rule. -/
structure SplitDualRegionWindow (B : LabelledSimpleGraphEmbedding P.primal G)
    (D : Set P.Face) (U : Set F) where
  face : P.Face → F
  globalSource : P.Edge → F
  globalTarget : P.Edge → F
  face_mem : ∀ x, x ∈ D → face x ∈ U
  mem_face : ∀ y, y ∈ U → ∃ x, x ∈ D ∧ face x = y
  face_injOn : Set.InjOn face D
  globalSource_eq : ∀ e, P.faceDual.source e ∈ D →
    globalSource e = face (P.faceDual.source e)
  globalTarget_eq : ∀ e, P.faceDual.target e ∈ D →
    globalTarget e = face (P.faceDual.target e)
  globalSource_notMem : ∀ e, P.faceDual.source e ∉ D → globalSource e ∉ U
  globalTarget_notMem : ∀ e, P.faceDual.target e ∉ D → globalTarget e ∉ U
  endpoint : ∀ e, s(globalSource e, globalTarget e) =
    ((edge (B.label e) : GD.edgeSet) : Sym2 F)
  internal : ∀ {a b : P.Face}, a ∈ D → b ∈ D → GD.Adj (face a) (face b) →
    ∃ e : P.Edge, P.faceDual.Joins e a b

namespace SplitDualRegionWindow

variable {D : Set P.Face} {U : Set F}
variable (B : LabelledSimpleGraphEmbedding P.primal G)
variable (W : SplitDualRegionWindow (GD := GD) (edge := edge) B D U)

/-- The two prescribed global endpoints of every local label are adjacent. -/
lemma globalAdj (e : P.Edge) : GD.Adj (W.globalSource e) (W.globalTarget e) := by
  change s(W.globalSource e, W.globalTarget e) ∈ GD.edgeSet
  rw [W.endpoint e]
  exact (edge (B.label e)).2

/-- Lift a walk in the exactly represented global region to the local induced
face-dual graph. Only internal incidence and coherence on `D` are used. -/
theorem exists_induced_reachable_of_walk
    {a z : U} (p : (GD.induce U).Walk a z)
    (u : D) (ha : W.face u.1 = a.1) :
    ∃ v : D, W.face v.1 = z.1 ∧
      (P.faceDual.simpleGraph.induce D).Reachable u v := by
  induction p generalizing u with
  | nil => exact ⟨u, ha, SimpleGraph.Reachable.refl _⟩
  | @cons a b c hab p ih =>
      obtain ⟨v, hvD, hvface⟩ := W.mem_face b.1 b.2
      let v' : D := ⟨v, hvD⟩
      have huvAdj : GD.Adj (W.face u.1) (W.face v'.1) := by
        change GD.Adj (W.face u.1) (W.face v)
        rw [ha, hvface]
        exact hab
      obtain ⟨e, hjoin⟩ := W.internal u.2 hvD huvAdj
      have hne : u.1 ≠ v'.1 := by
        intro huv
        exact huvAdj.ne (congrArg W.face huv)
      have hadj : (P.faceDual.simpleGraph.induce D).Adj u v' := by
        exact (P.faceDual.simpleGraph_adj_iff).2 ⟨hne, e, hjoin⟩
      obtain ⟨w, hw, hreach⟩ := ih v' hvface
      exact ⟨w, hw, (SimpleGraph.Adj.reachable hadj).trans hreach⟩

/-- Ambient connectedness of the represented global region transports to the
local induced face-dual graph. -/
theorem preconnected_induce
    (W : SplitDualRegionWindow (GD := GD) (edge := edge) B D U)
    (hconn : (GD.induce U).Preconnected) :
    (P.faceDual.simpleGraph.induce D).Preconnected := by
  intro a b
  let a' : U := ⟨W.face a.1, W.face_mem a.1 a.2⟩
  let b' : U := ⟨W.face b.1, W.face_mem b.1 b.2⟩
  obtain ⟨p⟩ := hconn a' b'
  obtain ⟨v, hv, hpass⟩ := exists_induced_reachable_of_walk B W p a rfl
  have hvb : v = b := Subtype.ext (W.face_injOn v.2 b.2 hv)
  simpa only [hvb] using hpass

/-- The global open dual state at a represented local label agrees with the
local complementary configuration. -/
lemma dualConfig_global_label (ω : G.edgeSet → Bool) (e : P.Edge) :
    dualConfig edge ω (edge (B.label e)) =
      dualConfig (Equiv.refl P.Edge) (B.restriction ω) e := by
  change (!ω (edge.symm (edge (B.label e)))) = (!ω (B.label e))
  simp

/-- The global closed-frontier rule restricts to the split-incidence window.
At a boundary edge, the outside global endpoint is allowed to depend on that
edge; this is precisely what a spherical exterior face cannot supply. -/
theorem openComponentSaturated_of_closedBoundary
    (W : SplitDualRegionWindow (GD := GD) (edge := edge) B D U)
    (ω : G.edgeSet → Bool)
    (hclosed : ClosedBoundary GD (openGraph GD (openSet (dualConfig edge ω))) U) :
    P.faceDual.OpenComponentSaturated
      (dualConfig (Equiv.refl P.Edge) (B.restriction ω)) D := by
  intro e he
  have heGlobal : dualConfig edge ω (edge (B.label e)) = true := by
    rw [dualConfig_global_label B ω e]
    exact he
  have hAdj : GD.Adj (W.globalSource e) (W.globalTarget e) := W.globalAdj B e
  let f : GD.edgeSet := ⟨s(W.globalSource e, W.globalTarget e), hAdj⟩
  have hf : f = edge (B.label e) := by
    apply Subtype.ext
    exact W.endpoint e
  have hopen : (openGraph GD (openSet (dualConfig edge ω))).Adj
      (W.globalSource e) (W.globalTarget e) := by
    rw [openGraph, SimpleGraph.fromEdgeSet_adj]
    refine ⟨⟨f, ?_, rfl⟩, hAdj.ne⟩
    rw [hf]
    exact heGlobal
  constructor
  · intro hsD
    by_contra htD
    apply hclosed (x := W.globalSource e) (y := W.globalTarget e) _ _ hAdj hopen
    · rw [W.globalSource_eq e hsD]
      exact W.face_mem _ hsD
    · exact W.globalTarget_notMem e htD
  · intro htD
    by_contra hsD
    apply hclosed (x := W.globalTarget e) (y := W.globalSource e) _ _ hAdj.symm hopen.symm
    · rw [W.globalTarget_eq e htD]
      exact W.face_mem _ htD
    · exact W.globalSource_notMem e hsD

end SplitDualRegionWindow
end FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding

namespace FK.PlaneTopology.CellularSealed

open Set Metric
open scoped Classical
open CurvatureVariance.Infra.Percolation
open FK.Configuration
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Finite.PlaneMatroid
open FK.Finite.PlaneMatroid.Cellular.Rotation
open FK.InfiniteVolume.ConventionTransport
open FK.PlaneTopology

/-- **Dual nonpercolation to global primal uniqueness through split spherical
windows.** The finite dual regions are the actual metric closed-boundary
exhaustion constructed from `hdual`. Each split window represents the
corresponding region with coherent interior cells and edge-dependent outside
endpoints. The exterior-forced circuit lemma and strict-vertex cofinality then
prove `GlobalAtMostOne` for the prescribed global simple graph.

This does not claim a construction of such windows for the square grid. It
removes the previously fatal requirement of one global vertex for the spherical
exterior and identifies the exact finite split-incidence/cofinality input still
needed there. -/
theorem globalAtMostOne_of_dualNonpercolation_of_cofinalSplitDualWindows
    {V F X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph V} {GD : SimpleGraph F} [Nonempty F] [GD.LocallyFinite]
    {edge : G.edgeSet ≃ GD.edgeSet}
    (hGD : GD.Preconnected) (ω : G.edgeSet → Bool)
    (hdual : FK.Planar.NoInfiniteOpenCluster GD (dualConfig edge ω))
    (dualVertex : F → X) (c : X)
    (hproper : ∀ r : ℝ, (dualVertex ⁻¹' ball c r).Finite)
    (L : ℕ → LabelledMultigraph) (R : ∀ n, RotationSphere (L n))
    (B : ∀ n, LabelledSimpleGraphEmbedding (L n) G)
    (D : ∀ n, Set (R n).Face)
    (W : ∀ n, LabelledSimpleGraphEmbedding.SplitDualRegionWindow
      (P := (R n).dualPair) (GD := GD) (edge := edge) (B n) (D n)
      ((DualExhaustion.planarDualMetricExhaustion hGD edge ω hdual
        dualVertex c hproper).region n))
    (exterior : ∀ n, (R n).Face)
    (hextD : ∀ n, exterior n ∉ D n)
    (e : ∀ n, (L n).Edge)
    (he : ∀ n, e n ∈ (R n).dualPair.faceDual.vertexCut (D n))
    (hext : ∀ n, (R n).dualPair.faceDual.source (e n) = exterior n ∨
      (R n).dualPair.faceDual.target (e n) = exterior n)
    (hcover : ∀ n, LabelledSimpleGraphEmbedding.ExteriorAvoidingCoverage
      (B n) (R n).toRotationSystem (exterior n))
    (hcofinal : ∀ x y : V, ∃ (n : ℕ) (u v : (L n).Vertex),
      (B n).vertex u = x ∧ (B n).vertex v = y ∧
      u ∈ FacesInside (R n).toRotationSystem (D n) ∧
      v ∈ FacesInside (R n).toRotationSystem (D n)) :
    GlobalAtMostOne G ω := by
  let E := DualExhaustion.planarDualMetricExhaustion hGD edge ω hdual
    dualVertex c hproper
  apply globalAtMostOne_of_cofinal_sealedRegions
  intro x y
  obtain ⟨n, u, v, hux, hvy, huD, hvD⟩ := hcofinal x y
  have hUne : (E.region n).Nonempty := by
    obtain ⟨z⟩ := (E.connected n).nonempty
    exact ⟨z.1, z.2⟩
  obtain ⟨z, hzU⟩ := hUne
  obtain ⟨f, hfD, hfz⟩ := (W n).mem_face z hzU
  have hDne : (D n).Nonempty := ⟨f, hfD⟩
  have hDconn : ((R n).dualPair.faceDual.simpleGraph.induce (D n)).Preconnected :=
    LabelledSimpleGraphEmbedding.SplitDualRegionWindow.preconnected_induce
      (P := (R n).dualPair) (B n) (W n) (E.connected n).preconnected
  have hDsat : (R n).dualPair.faceDual.OpenComponentSaturated
      (dualConfig (Equiv.refl (L n).Edge) ((B n).restriction ω)) (D n) :=
    LabelledSimpleGraphEmbedding.SplitDualRegionWindow.openComponentSaturated_of_closedBoundary
      (P := (R n).dualPair) (B n) (W n) ω (E.closed n)
  obtain ⟨S, C, T, hSin, hScarrier, hCcut, heC, hC, hDT, hTfin, hTproper,
    hextT, hCeq, hTconn, hTcconn, hDinside⟩ :=
    LabelledSimpleGraphEmbedding.exists_sealedRegion_enclosing_dualBox_exterior
      (B n) (R n) ω hDne hDconn hDsat (hextD n) (he n) (hext n) (hcover n)
  exact ⟨S, hDinside ⟨u, huD, hux⟩, hDinside ⟨v, hvD, hvy⟩⟩

end FK.PlaneTopology.CellularSealed

#check @FK.PlaneTopology.CellularSealed.exterior_notMem_region_of_boundary
#check @FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.ExteriorAvoidingCoverage
#check @FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.interiorEdgeCoverage_of_exterior_notMem
#check @FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.exists_sealedRegion_enclosing_dualBox_exterior
#check @FK.PlaneTopology.CellularSealed.globalAtMostOne_of_cofinal_exteriorForcedWindows
#check @FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.SplitDualRegionWindow
#check @FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.SplitDualRegionWindow.globalAdj
#check @FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.SplitDualRegionWindow.exists_induced_reachable_of_walk
#check @FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.SplitDualRegionWindow.preconnected_induce
#check @FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.SplitDualRegionWindow.dualConfig_global_label
#check @FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.SplitDualRegionWindow.openComponentSaturated_of_closedBoundary
#check @FK.PlaneTopology.CellularSealed.globalAtMostOne_of_dualNonpercolation_of_cofinalSplitDualWindows

#print axioms FK.PlaneTopology.CellularSealed.exterior_notMem_region_of_boundary
#print axioms FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.interiorEdgeCoverage_of_exterior_notMem
#print axioms FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.exists_sealedRegion_enclosing_dualBox_exterior
#print axioms FK.PlaneTopology.CellularSealed.globalAtMostOne_of_cofinal_exteriorForcedWindows
#print axioms FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.SplitDualRegionWindow.globalAdj
#print axioms FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.SplitDualRegionWindow.exists_induced_reachable_of_walk
#print axioms FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.SplitDualRegionWindow.preconnected_induce
#print axioms FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.SplitDualRegionWindow.dualConfig_global_label
#print axioms FK.PlaneTopology.CellularSealed.LabelledSimpleGraphEmbedding.SplitDualRegionWindow.openComponentSaturated_of_closedBoundary
#print axioms FK.PlaneTopology.CellularSealed.globalAtMostOne_of_dualNonpercolation_of_cofinalSplitDualWindows
