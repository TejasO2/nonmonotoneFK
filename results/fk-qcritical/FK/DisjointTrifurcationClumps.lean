import FK.ConnectedTrifurcationCore
import FK.BoxComponentContraction
import FK.TerminalForest

/-!
# Fixed open-connected trifurcation clumps

A genuine trifurcation box has a finite, internally open-connected enlargement
which is again a genuine trifurcation box.  The enlargement is formed only
from vertices in the ambient open cluster of its arms.  Restricting the box to
that cluster does not change any of the relevant arm separations.
-/

open scoped Classical
open Set MeasureTheory ProbabilityTheory
open CurvatureVariance.Infra.Percolation

namespace FK.BurtonKeane.DisjointTrifurcationClumps

open FK.BurtonKeane.BoxTrifurcation
open FK.BurtonKeane.BoxComponentContraction
open FK.BurtonKeane.Automorphism

universe u
variable {V : Type u} {G : SimpleGraph V} {ω : G.edgeSet → Bool}

/-- The ambient open cluster of a root. -/
def OpenCluster (G : SimpleGraph V) (ω : G.edgeSet → Bool) (r : V) : Set V :=
  {z | OpenConnected G ω Set.univ r z}

/-- Every vertex of an open walk between two vertices of an open cluster also
belongs to that cluster. -/
lemma mem_openCluster_of_mem_support {r x y : V} {p : G.Walk x y}
    (hp : IsOpenIn ω Set.univ p) (hx : x ∈ OpenCluster G ω r) {z : V}
    (hz : z ∈ p.support) : z ∈ OpenCluster G ω r := by
  have hz' : OpenConnected G ω Set.univ x z :=
    ⟨p.takeUntil z hz, isOpenIn_takeUntil p hp hz⟩
  exact hx.trans hz'

/-- An incidence-avoiding walk between vertices of the ambient open cluster `K`
cannot use an edge incident to the part of a box outside `K`. -/
lemma isOpenIn_avoid_incidence_of_cluster {r x y : V} {U : Set V}
    {p : G.Walk x y} (hp : IsOpenIn ω (Set.univ \ incidence G (U ∩ OpenCluster G ω r)) p)
    (hx : x ∈ OpenCluster G ω r) :
    IsOpenIn ω (Set.univ \ incidence G U) p := by
  intro d hd
  have hd' := hp d hd
  refine ⟨⟨Set.mem_univ _, ?_⟩, hd'.2⟩
  intro hU
  rcases hU with ⟨-, u, huU, hue⟩
  have huK : u ∈ OpenCluster G ω r := by
    rcases Sym2.mem_iff.mp hue with rfl | rfl
    · exact mem_openCluster_of_mem_support (hp.mono_edges (Set.subset_univ _)) hx
        (p.dart_fst_mem_support_of_mem_darts hd)
    · exact mem_openCluster_of_mem_support (hp.mono_edges (Set.subset_univ _)) hx
        (p.dart_snd_mem_support_of_mem_darts hd)
  exact hd'.1.2 ⟨d.edge_mem, u, ⟨huU, huK⟩, hue⟩

/-- Restricting a genuine trifurcation box to the ambient open cluster of its
first arm preserves all three infinite separated arms and their joins. -/
theorem rootedTrifurcationBoxAt_restrict_openCluster {U : Set V} {r₀ r₁ r₂ : V}
    (h : RootedTrifurcationBoxAt G ω U r₀ r₁ r₂) :
    RootedTrifurcationBoxAt G ω (U ∩ OpenCluster G ω r₀) r₀ r₁ r₂ := by
  obtain ⟨hi₀, hi₁, hi₂, h₀₁, h₀₂, h₁₂, hc₀₁, hc₀₂⟩ := h
  have hsub : Set.univ \ incidence G U ⊆
      Set.univ \ incidence G (U ∩ OpenCluster G ω r₀) := by
    intro e he
    exact ⟨he.1, fun hi => he.2 (incidence_mono Set.inter_subset_left hi)⟩
  have hinf₀ : {z | OpenConnected G ω (Set.univ \
      incidence G (U ∩ OpenCluster G ω r₀)) r₀ z}.Infinite :=
    hi₀.mono fun _ hz => hz.mono_edges hsub
  have hinf₁ : {z | OpenConnected G ω (Set.univ \
      incidence G (U ∩ OpenCluster G ω r₀)) r₁ z}.Infinite :=
    hi₁.mono fun _ hz => hz.mono_edges hsub
  have hinf₂ : {z | OpenConnected G ω (Set.univ \
      incidence G (U ∩ OpenCluster G ω r₀)) r₂ z}.Infinite :=
    hi₂.mono fun _ hz => hz.mono_edges hsub
  refine ⟨hinf₀, hinf₁, hinf₂, ?_, ?_, ?_, hc₀₁, hc₀₂⟩
  · intro hc
    apply h₀₁
    obtain ⟨p, hp⟩ := hc
    exact ⟨p, isOpenIn_avoid_incidence_of_cluster hp (OpenConnected.refl _ _ _)⟩
  · intro hc
    apply h₀₂
    obtain ⟨p, hp⟩ := hc
    exact ⟨p, isOpenIn_avoid_incidence_of_cluster hp (OpenConnected.refl _ _ _)⟩
  · intro hc
    apply h₁₂
    obtain ⟨p, hp⟩ := hc
    exact ⟨p, isOpenIn_avoid_incidence_of_cluster hp hc₀₁⟩


/-- A finite set in one ambient open cluster has a finite internally
open-connected hull containing it.  All walks in the construction start at
one fixed vertex of that cluster. -/
theorem exists_finite_openConnectedHull {S : Set V} (hS : S.Finite) (r : V)
    (hr : ∀ x ∈ S, OpenConnected G ω Set.univ r x) :
    ∃ D : Set V, S ⊆ D ∧ r ∈ D ∧ D.Finite ∧ PairwiseOpenConnectedOn G ω D := by
  classical
  let W : V → Set V := fun x =>
    if hx : OpenConnected G ω Set.univ r x then walkVertexSet hx.choose else {r}
  let D : Set V := {r} ∪ ⋃ x ∈ S, W x
  have hWfin : ∀ x, (W x).Finite := by
    intro x
    by_cases hx : OpenConnected G ω Set.univ r x
    · simpa only [W, dif_pos hx] using finite_walkVertexSet hx.choose
    · simp [W, hx]
  have hDfin : D.Finite := by
    apply Set.Finite.union (Set.finite_singleton r)
    exact hS.biUnion fun x _ => hWfin x
  have hSD : S ⊆ D := by
    intro x hx
    apply Set.mem_union_right
    apply Set.mem_iUnion₂.mpr
    refine ⟨x, hx, ?_⟩
    have hrx := hr x hx
    simp only [W, dif_pos hrx]
    exact hrx.choose.end_mem_support
  have hrD : r ∈ D := Set.mem_union_left _ (Set.mem_singleton r)
  have htoRoot : ∀ z ∈ D, OpenConnected G ω (internal G D) r z := by
    intro z hz
    rcases hz with hz | hz
    · rw [Set.mem_singleton_iff] at hz
      subst z
      exact OpenConnected.refl _ _ _
    · obtain ⟨x, hxS, hzx⟩ := Set.mem_iUnion₂.mp hz
      have hrx := hr x hxS
      simp only [W, dif_pos hrx] at hzx
      exact (openConnected_of_mem_walkVertexSet hrx.choose hrx.choose_spec hzx).mono_edges
        (internal_mono_core (by
          intro y hy
          exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨x, hxS,
            by simpa only [W, dif_pos hrx] using hy⟩)))
  refine ⟨D, hSD, hrD, hDfin, ?_⟩
  intro x hx y hy
  exact (openConnected_symm (htoRoot x hx)).trans (htoRoot y hy)


/-- Every vertex of a walk using only edges internal to `D` lies in `D`. -/
lemma mem_of_mem_support_of_isOpenIn_internal {D : Set V} {x y : V}
    (p : G.Walk x y) (hp : IsOpenIn ω (internal G D) p) (hx : x ∈ D) {z : V}
    (hz : z ∈ p.support) : z ∈ D := by
  induction p with
  | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst z
      exact hx
  | @cons a b c hab p ih =>
      rw [isOpenIn_cons] at hp
      have habD := Sym2.forall_mem_pair.mp hp.1.1.2
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact habD.1
      · exact ih hp.2 habD.2 hz

/-- Internal open-connectedness is precisely the preconnectedness premise of
`MultiClump.classConnected_of_preconnected_induce`. -/
theorem preconnected_induce_openGraph_of_pairwiseOpenConnectedOn {D : Set V}
    (hD : PairwiseOpenConnectedOn G ω D) :
    ((openGraph G (openSet ω)).induce D).Preconnected := by
  intro x y
  obtain ⟨p, hp⟩ := hD x.1 x.2 y.1 y.2
  let H := openGraph G (openSet ω)
  have hedges : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
    intro e he
    rw [SimpleGraph.Walk.edges_eq_map_darts, List.mem_map] at he
    obtain ⟨d, hd, rfl⟩ := he
    have hpd := hp d hd
    change (openGraph G (openSet ω)).Adj d.fst d.snd
    rw [openGraph, SimpleGraph.fromEdgeSet_adj]
    exact ⟨⟨⟨d.edge, d.edge_mem⟩, hpd.2, rfl⟩, d.adj.ne⟩
  let q : H.Walk x.1 y.1 := p.transfer H hedges
  have hs : ∀ z ∈ q.support, z ∈ D := by
    intro z hz
    have hqs : q.support = p.support := by
      dsimp [q]
      exact SimpleGraph.Walk.support_transfer p hedges
    rw [hqs] at hz
    exact mem_of_mem_support_of_isOpenIn_internal p hp x.2 hz
  exact ⟨q.induce D hs⟩

/-- Every genuine finite trifurcation box has a finite internally
open-connected trifurcation enlargement with explicit rooted arms. -/
theorem exists_preconnected_rootedTrifurcationBoxAt [G.LocallyFinite] {U : Set V}
    (h : TrifurcationBoxAt G ω U) :
    ∃ D : Set V, ∃ z₀ z₁ z₂ : V, D.Finite ∧ PairwiseOpenConnectedOn G ω D ∧
      RootedTrifurcationBoxAt G ω D z₀ z₁ z₂ := by
  obtain ⟨hU, r₀, r₁, r₂, hr⟩ := h
  have hr' := rootedTrifurcationBoxAt_restrict_openCluster (G := G) hr
  let S := U ∩ OpenCluster G ω r₀
  have hS : S.Finite := hU.subset Set.inter_subset_left
  have hrS : ∀ x ∈ S, OpenConnected G ω Set.univ r₀ x := fun _ hx => hx.2
  obtain ⟨D, hSD, -, hD, hconn⟩ := exists_finite_openConnectedHull hS r₀ hrS
  obtain ⟨z₀, z₁, z₂, hz, -⟩ := rootedTrifurcationBoxAt_mono hSD hD hr'
  exact ⟨D, z₀, z₁, z₂, hD, hconn, hz⟩

/-- The some-finite-box event is exactly the some finite internally
open-connected trifurcation-clump event. -/
theorem trifurcationBoxEvent_eq_exists_preconnected [G.LocallyFinite] :
    TrifurcationBoxEvent G = {ω | ∃ D : Set V, D.Finite ∧
      PairwiseOpenConnectedOn G ω D ∧ TrifurcationBoxAt G ω D} := by
  ext ω
  constructor
  · rintro ⟨U, hU⟩
    obtain ⟨D, z₀, z₁, z₂, hD, hconn, hz⟩ :=
      exists_preconnected_rootedTrifurcationBoxAt hU
    exact ⟨D, hD, hconn, hz.trifurcationBoxAt hD⟩
  · rintro ⟨D, hD, -, htri⟩
    exact ⟨D, htri⟩


/-- Forget the permitted-edge set in an open connection, retaining an actual
walk in the open graph. -/
lemma reachable_openGraph_of_openConnected {A : Set (Sym2 V)} {x y : V}
    (h : OpenConnected G ω A x y) :
    (openGraph G (openSet ω)).Reachable x y := by
  obtain ⟨p, hp⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons a b c hab p ih =>
      rw [isOpenIn_cons] at hp
      apply SimpleGraph.Reachable.trans _ (ih hp.2)
      apply SimpleGraph.Adj.reachable
      rw [openGraph, SimpleGraph.fromEdgeSet_adj]
      exact ⟨⟨⟨s(a, b), hab⟩, hp.1.2, rfl⟩, hab.ne⟩

/-- Three finite-window terminals in pairwise distinct components after all
edges incident to the clump are removed. -/
def ThreeClumpBoundaryTerminals (G : SimpleGraph V) (D : Set V) (B : Finset V)
    (x : V) : Prop :=
  ∃ a b c : V, a ∈ B ∧ b ∈ B ∧ c ∈ B ∧
    a ∉ D ∧ b ∉ D ∧ c ∉ D ∧
    G.Reachable x a ∧ G.Reachable x b ∧ G.Reachable x c ∧
    ¬ IncidenceAvoids G D a b ∧
    ¬ IncidenceAvoids G D a c ∧
    ¬ IncidenceAvoids G D b c

/-- An infinite incidence-avoiding arm starting in a finite window reaches the
inner boundary nominated by the actual graph cut. -/
theorem exists_boundary_terminal_of_infinite_avoid {D S : Set V} {B : Finset V}
    (hS : S.Finite)
    (hboundary : ∀ {u v : V}, G.Adj u v → u ∈ S → v ∉ S → u ∈ B)
    {a : V} (haS : a ∈ S)
    (hinf : {z | OpenConnected G ω (Set.univ \ incidence G D) a z}.Infinite) :
    ∃ b : V, b ∈ B ∧ b ∉ D ∧
      OpenConnected G ω (Set.univ \ incidence G D) a b := by
  have hns : ¬ {z | OpenConnected G ω (Set.univ \ incidence G D) a z} ⊆ S := by
    intro hsub
    exact hinf (hS.subset hsub)
  obtain ⟨z, hz, hzS⟩ := Set.not_subset.mp hns
  obtain ⟨p, hp⟩ := hz
  obtain ⟨d, hd, hdS, hdtS⟩ := p.exists_boundary_dart S haS hzS
  have hdD : d.fst ∉ D := by
    intro hdD
    exact (hp d hd).1.2 ⟨d.adj, d.fst, hdD, by simp [SimpleGraph.Dart.edge]⟩
  refine ⟨d.fst, hboundary d.adj hdS hdtS, hdD, ?_⟩
  exact ⟨p.takeUntil d.fst (p.dart_fst_mem_support_of_mem_darts hd),
    isOpenIn_takeUntil p hp (p.dart_fst_mem_support_of_mem_darts hd)⟩

/-- The open attachment of a rooted infinite arm still has an infinite
incidence-avoiding cluster. -/
lemma infinite_avoid_openAttachment {D : Set V} {r : V}
    (A : OpenAttachment G ω D r)
    (hr : {z | OpenConnected G ω (Set.univ \ incidence G D) r z}.Infinite) :
    {z | OpenConnected G ω (Set.univ \ incidence G D) A.stem.1 z}.Infinite := by
  apply hr.mono
  intro y hy
  exact A.conn.trans hy

/-- A fixed open-preconnected rooted trifurcation clump has three terminals on
any nominated graph-cut inner boundary.  The window is assumed to contain all
neighbours of the clump, so each last-exit attachment starts in the window. -/
theorem exists_threeClumpBoundaryTerminals_of_rooted {D S : Set V} {B : Finset V}
    (hD : D.Finite) (hconn : PairwiseOpenConnectedOn G ω D)
    {r₀ r₁ r₂ : V} (hr : RootedTrifurcationBoxAt G ω D r₀ r₁ r₂)
    (hS : S.Finite)
    (hboundary : ∀ {u v : V}, G.Adj u v → u ∈ S → v ∉ S → u ∈ B)
    (hinside : ∀ {u v : V}, G.Adj u v → u ∈ D → v ∈ S)
    {x : V} (hx : x ∈ D) :
    ThreeClumpBoundaryTerminals (openGraph G (openSet ω)) D B x := by
  obtain ⟨hi₀, hi₁, hi₂, h₀₁, h₀₂, h₁₂, hc₀₁, hc₀₂⟩ := hr
  have hr₀ : r₀ ∉ D := not_mem_of_infinite_clusterAvoid_incidence hD hi₀
  have hr₁ : r₁ ∉ D := not_mem_of_infinite_clusterAvoid_incidence hD hi₁
  have hr₂ : r₂ ∉ D := not_mem_of_infinite_clusterAvoid_incidence hD hi₂
  let A₀ : OpenAttachment G ω D r₀ :=
    (exists_openAttachment_of_separated_connection hr₀ h₀₁ hc₀₁).some
  let A₁ : OpenAttachment G ω D r₁ :=
    (exists_openAttachment_of_separated_connection hr₁
      (fun h => h₀₁ (openConnected_reverse h)) (openConnected_reverse hc₀₁)).some
  let A₂ : OpenAttachment G ω D r₂ :=
    (exists_openAttachment_of_separated_connection hr₂
      (fun h => h₀₂ (openConnected_reverse h)) (openConnected_reverse hc₀₂)).some
  have hs₀ : A₀.stem.1 ∈ S := hinside A₀.adj A₀.parent_mem
  have hs₁ : A₁.stem.1 ∈ S := hinside A₁.adj A₁.parent_mem
  have hs₂ : A₂.stem.1 ∈ S := hinside A₂.adj A₂.parent_mem
  obtain ⟨a, haB, haD, hpa⟩ := exists_boundary_terminal_of_infinite_avoid
    hS hboundary hs₀ (infinite_avoid_openAttachment A₀ hi₀)
  obtain ⟨b, hbB, hbD, hpb⟩ := exists_boundary_terminal_of_infinite_avoid
    hS hboundary hs₁ (infinite_avoid_openAttachment A₁ hi₁)
  obtain ⟨c, hcB, hcD, hpc⟩ := exists_boundary_terminal_of_infinite_avoid
    hS hboundary hs₂ (infinite_avoid_openAttachment A₂ hi₂)
  have hxparent : ∀ {r : V} (A : OpenAttachment G ω D r),
      (openGraph G (openSet ω)).Reachable x A.parent := by
    intro r A
    exact reachable_openGraph_of_openConnected (hconn x hx A.parent A.parent_mem)
  refine ⟨a, b, c, haB, hbB, hcB, haD, hbD, hcD, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hxparent A₀).trans (A₀.openGraph_adj.reachable.trans
      (reachable_openGraph_of_openConnected hpa))
  · exact (hxparent A₁).trans (A₁.openGraph_adj.reachable.trans
      (reachable_openGraph_of_openConnected hpb))
  · exact (hxparent A₂).trans (A₂.openGraph_adj.reachable.trans
      (reachable_openGraph_of_openConnected hpc))
  · intro hav
    apply h₀₁
    have hst : OpenConnected G ω (Set.univ \ incidence G D) a b :=
      (incidenceAvoids_openGraph_iff ω).mp hav
    exact (openConnected_reverse A₀.conn).trans (hpa.trans
      (hst.trans ((openConnected_reverse hpb).trans A₁.conn)))
  · intro hav
    apply h₀₂
    have hst : OpenConnected G ω (Set.univ \ incidence G D) a c :=
      (incidenceAvoids_openGraph_iff ω).mp hav
    exact (openConnected_reverse A₀.conn).trans (hpa.trans
      (hst.trans ((openConnected_reverse hpc).trans A₂.conn)))
  · intro hav
    apply h₁₂
    have hst : OpenConnected G ω (Set.univ \ incidence G D) b c :=
      (incidenceAvoids_openGraph_iff ω).mp hav
    exact (openConnected_reverse A₁.conn).trans (hpb.trans
      (hst.trans ((openConnected_reverse hpc).trans A₂.conn)))




/-- A first-exit prefix in an arbitrary allowed open edge set. -/
lemma exists_boundary_prefix_in {A : Set (Sym2 V)} {S : Set V} {B : Finset V}
    (hboundary : ∀ {u v : V}, G.Adj u v → u ∈ S → v ∉ S → u ∈ B)
    {a z : V} (haS : a ∈ S) (p : G.Walk a z) (hp : IsOpenIn ω A p)
    (hzS : z ∉ S) :
    ∃ b : V, b ∈ B ∧ ∃ q : G.Walk a b, IsOpenIn ω A q ∧
      ∀ y ∈ q.support, y ∈ S := by
  induction p with
  | nil => exact (hzS haS).elim
  | @cons a b c hab q ih =>
      rw [isOpenIn_cons] at hp
      by_cases hbS : b ∈ S
      · obtain ⟨w, hwB, r, hr, hrS⟩ := ih hbS hp.2 hzS
        refine ⟨w, hwB, SimpleGraph.Walk.cons hab r,
          isOpenIn_cons.mpr ⟨hp.1, hr⟩, ?_⟩
        intro y hy
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact haS
        · exact hrS y hy
      · refine ⟨a, hboundary hab haS hbS, SimpleGraph.Walk.nil, isOpenIn_nil, ?_⟩
        intro y hy
        rw [SimpleGraph.Walk.mem_support_nil_iff] at hy
        exact hy ▸ haS

/-- Support-retaining transfer of an open walk to the actual open graph. -/
lemma exists_openGraph_walk_of_isOpenIn {A : Set (Sym2 V)} {x y : V}
    (p : G.Walk x y) (hp : IsOpenIn ω A p) :
    ∃ q : (openGraph G (openSet ω)).Walk x y, q.support = p.support := by
  let H := openGraph G (openSet ω)
  have hedges : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
    intro e he
    rw [SimpleGraph.Walk.edges_eq_map_darts, List.mem_map] at he
    obtain ⟨d, hd, rfl⟩ := he
    have hpd := hp d hd
    change (openGraph G (openSet ω)).Adj d.fst d.snd
    rw [openGraph, SimpleGraph.fromEdgeSet_adj]
    exact ⟨⟨⟨d.edge, d.edge_mem⟩, hpd.2, rfl⟩, d.adj.ne⟩
  exact ⟨p.transfer H hedges, SimpleGraph.Walk.support_transfer p hedges⟩

/-- A first-exit terminal on an infinite arm, with its entire avoiding prefix
kept inside the finite window. -/
theorem exists_boundary_walk_of_infinite_avoid {D S : Set V} {B : Finset V}
    (hD : D.Finite) (hS : S.Finite)
    (hboundary : ∀ {u v : V}, G.Adj u v → u ∈ S → v ∉ S → u ∈ B)
    {a : V} (haS : a ∈ S)
    (hinf : {z | OpenConnected G ω (Set.univ \ incidence G D) a z}.Infinite) :
    ∃ b : V, b ∈ B ∧ b ∈ S ∧ b ∉ D ∧ ∃ p : G.Walk a b,
      IsOpenIn ω (Set.univ \ incidence G D) p ∧ ∀ z ∈ p.support, z ∈ S := by
  have hns : ¬ {z | OpenConnected G ω (Set.univ \ incidence G D) a z} ⊆ S := by
    intro hsub
    exact hinf (hS.subset hsub)
  obtain ⟨z, hz, hzS⟩ := Set.not_subset.mp hns
  obtain ⟨p, hp⟩ := hz
  obtain ⟨b, hbB, q, hq, hqS⟩ := exists_boundary_prefix_in hboundary haS p hp hzS
  have hbS : b ∈ S := hqS b q.end_mem_support
  have haD : a ∉ D := not_mem_of_infinite_clusterAvoid_incidence hD hinf
  have hbD : b ∉ D :=
    not_mem_of_mem_support_of_avoidIncidence haD q hq b q.end_mem_support
  exact ⟨b, hbB, hbS, hbD, q, hq, hqS⟩

/-- Incidence-avoidance in an induced graph lifts to incidence-avoidance in
its ambient graph when the cut set is pulled back along the subtype. -/
lemma incidenceAvoids_of_induce {H : SimpleGraph V} {S D : Set V} {a b : S}
    (h : IncidenceAvoids (H.induce S) {u : S | u.1 ∈ D} a b) :
    IncidenceAvoids H D a.1 b.1 := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.map (SimpleGraph.Embedding.induce S).toHom, ?_⟩
  intro d hd
  let p' : H.Walk a.1 b.1 := p.map (SimpleGraph.Embedding.induce S).toHom
  have hd' : d ∈ p'.darts := hd
  have hdmap : p'.darts = p.darts.map (SimpleGraph.Embedding.induce S).toHom.mapDart := by
    dsimp [p']
    exact SimpleGraph.Walk.darts_map (SimpleGraph.Embedding.induce S).toHom p
  rw [hdmap, List.mem_map] at hd'
  obtain ⟨d₀, hd₀, rfl⟩ := hd'
  intro hi
  apply hp d₀ hd₀
  rcases hi.2 with ⟨x, hxD, hxe⟩
  change x ∈ s(d₀.fst.1, d₀.snd.1) at hxe
  rcases (by simpa using hxe : x = d₀.fst.1 ∨ x = d₀.snd.1) with rfl | rfl
  · exact ⟨d₀.edge_mem, d₀.fst, hxD, by simp [SimpleGraph.Dart.edge]⟩
  · exact ⟨d₀.edge_mem, d₀.snd, hxD, by simp [SimpleGraph.Dart.edge]⟩


/-- Finite-induced-graph form of the rooted clump terminal theorem.  Every
reachability walk is supported in `S`, and incidence separation is transported
back to the original infinite open graph before being contradicted. -/
theorem threeClumpBoundaryTerminals_induce_of_rooted {D S : Set V} {B : Finset V}
    (hD : D.Finite) (hconn : PairwiseOpenConnectedOn G ω D)
    {r₀ r₁ r₂ : V} (hr : RootedTrifurcationBoxAt G ω D r₀ r₁ r₂)
    (hDS : D ⊆ S) (hS : S.Finite)
    (hboundary : ∀ {u v : V}, G.Adj u v → u ∈ S → v ∉ S → u ∈ B)
    (hinside : ∀ {u v : V}, G.Adj u v → u ∈ D → v ∈ S)
    {x : V} (hx : x ∈ D) :
    ThreeClumpBoundaryTerminals ((openGraph G (openSet ω)).induce S)
      {u : S | u.1 ∈ D} (B.subtype (fun b => b ∈ S)) ⟨x, hDS hx⟩ := by
  obtain ⟨hi₀, hi₁, hi₂, h₀₁, h₀₂, h₁₂, hc₀₁, hc₀₂⟩ := hr
  have hr₀ : r₀ ∉ D := not_mem_of_infinite_clusterAvoid_incidence hD hi₀
  have hr₁ : r₁ ∉ D := not_mem_of_infinite_clusterAvoid_incidence hD hi₁
  have hr₂ : r₂ ∉ D := not_mem_of_infinite_clusterAvoid_incidence hD hi₂
  let A₀ : OpenAttachment G ω D r₀ :=
    (exists_openAttachment_of_separated_connection hr₀ h₀₁ hc₀₁).some
  let A₁ : OpenAttachment G ω D r₁ :=
    (exists_openAttachment_of_separated_connection hr₁
      (fun h => h₀₁ (openConnected_reverse h)) (openConnected_reverse hc₀₁)).some
  let A₂ : OpenAttachment G ω D r₂ :=
    (exists_openAttachment_of_separated_connection hr₂
      (fun h => h₀₂ (openConnected_reverse h)) (openConnected_reverse hc₀₂)).some
  have hs₀ : A₀.stem.1 ∈ S := hinside A₀.adj A₀.parent_mem
  have hs₁ : A₁.stem.1 ∈ S := hinside A₁.adj A₁.parent_mem
  have hs₂ : A₂.stem.1 ∈ S := hinside A₂.adj A₂.parent_mem
  obtain ⟨a, haB, haS, haD, pa, hpa, hpaS⟩ := exists_boundary_walk_of_infinite_avoid
    hD hS hboundary hs₀ (infinite_avoid_openAttachment A₀ hi₀)
  obtain ⟨b, hbB, hbS, hbD, pb, hpb, hpbS⟩ := exists_boundary_walk_of_infinite_avoid
    hD hS hboundary hs₁ (infinite_avoid_openAttachment A₁ hi₁)
  obtain ⟨c, hcB, hcS, hcD, pc, hpc, hpcS⟩ := exists_boundary_walk_of_infinite_avoid
    hD hS hboundary hs₂ (infinite_avoid_openAttachment A₂ hi₂)
  have hpa' : OpenConnected G ω (Set.univ \ incidence G D) A₀.stem.1 a := ⟨pa, hpa⟩
  have hpb' : OpenConnected G ω (Set.univ \ incidence G D) A₁.stem.1 b := ⟨pb, hpb⟩
  have hpc' : OpenConnected G ω (Set.univ \ incidence G D) A₂.stem.1 c := ⟨pc, hpc⟩
  have hreach : ∀ {r : V} (A : OpenAttachment G ω D r) {z : V} (hzS : z ∈ S)
      (p : G.Walk A.stem.1 z) (hp : IsOpenIn ω (Set.univ \ incidence G D) p)
      (hpS : ∀ y ∈ p.support, y ∈ S) (hs : A.stem.1 ∈ S),
      ((openGraph G (openSet ω)).induce S).Reachable ⟨x, hDS hx⟩ ⟨z, hzS⟩ := by
    intro r A z hzS p hp hpS hs
    obtain ⟨px, hpx⟩ := hconn x hx A.parent A.parent_mem
    obtain ⟨qx, hqx⟩ := exists_openGraph_walk_of_isOpenIn px hpx
    have hqxS : ∀ y ∈ qx.support, y ∈ S := by
      intro y hy
      rw [hqx] at hy
      exact hDS (mem_of_mem_support_of_isOpenIn_internal px hpx hx hy)
    have hxp : ((openGraph G (openSet ω)).induce S).Reachable
        ⟨x, hDS hx⟩ ⟨A.parent, hDS A.parent_mem⟩ := ⟨qx.induce S hqxS⟩
    have hps : ((openGraph G (openSet ω)).induce S).Adj
        ⟨A.parent, hDS A.parent_mem⟩ ⟨A.stem.1, hs⟩ := A.openGraph_adj
    obtain ⟨q, hq⟩ := exists_openGraph_walk_of_isOpenIn p hp
    have hqS : ∀ y ∈ q.support, y ∈ S := by
      intro y hy
      rw [hq] at hy
      exact hpS y hy
    exact hxp.trans (hps.reachable.trans ⟨q.induce S hqS⟩)
  refine ⟨⟨a, haS⟩, ⟨b, hbS⟩, ⟨c, hcS⟩,
    Finset.mem_subtype.mpr haB, Finset.mem_subtype.mpr hbB, Finset.mem_subtype.mpr hcB,
    haD, hbD, hcD,
    hreach A₀ haS pa hpa hpaS hs₀, hreach A₁ hbS pb hpb hpbS hs₁,
    hreach A₂ hcS pc hpc hpcS hs₂, ?_, ?_, ?_⟩
  · intro hav
    apply h₀₁
    have hst : OpenConnected G ω (Set.univ \ incidence G D) a b :=
      (incidenceAvoids_openGraph_iff ω).mp (incidenceAvoids_of_induce hav)
    exact (openConnected_reverse A₀.conn).trans (hpa'.trans
      (hst.trans ((openConnected_reverse hpb').trans A₁.conn)))
  · intro hav
    apply h₀₂
    have hst : OpenConnected G ω (Set.univ \ incidence G D) a c :=
      (incidenceAvoids_openGraph_iff ω).mp (incidenceAvoids_of_induce hav)
    exact (openConnected_reverse A₀.conn).trans (hpa'.trans
      (hst.trans ((openConnected_reverse hpc').trans A₂.conn)))
  · intro hav
    apply h₁₂
    have hst : OpenConnected G ω (Set.univ \ incidence G D) b c :=
      (incidenceAvoids_openGraph_iff ω).mp (incidenceAvoids_of_induce hav)
    exact (openConnected_reverse A₁.conn).trans (hpb'.trans
      (hst.trans ((openConnected_reverse hpc').trans A₂.conn)))


/-- Nested finite induction preserves the actual open-preconnectedness of a
clump contained in the finite window. -/
theorem preconnected_induce_induce_of_pairwiseOpenConnectedOn {D S : Set V}
    (hDS : D ⊆ S) (hconn : PairwiseOpenConnectedOn G ω D) :
    (((openGraph G (openSet ω)).induce S).induce {u : S | u.1 ∈ D}).Preconnected := by
  let H := openGraph G (openSet ω)
  let f : (H.induce D) →g ((H.induce S).induce {u : S | u.1 ∈ D}) :=
    { toFun := fun z => ⟨⟨z.1, hDS z.2⟩, z.2⟩
      map_rel' := fun h => h }
  have hGD := preconnected_induce_openGraph_of_pairwiseOpenConnectedOn hconn
  intro x y
  obtain ⟨p⟩ := hGD (⟨x.1.1, x.2⟩ : D) (⟨y.1.1, y.2⟩ : D)
  exact ⟨p.map f⟩

/-- Simultaneous contraction of an arbitrary disjoint family: one rooted
clump has genuine terminal-forest branching, while paths through every other
clump are lifted by their actual induced open-connectedness. -/
theorem threeBoundaryTerminals_contract_of_rooted [Fintype V] [DecidableEq V]
    {ι : Type*} {U : ι → Set V}
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hconn : ∀ i, PairwiseOpenConnectedOn G ω (U i))
    {S : Set V} {B : Finset V} (hS : S.Finite)
    (hboundary : ∀ {u v : V}, G.Adj u v → u ∈ S → v ∉ S → u ∈ B)
    {i : ι} (hD : (U i).Finite) {r₀ r₁ r₂ : V}
    (hr : RootedTrifurcationBoxAt G ω (U i) r₀ r₁ r₂)
    (hinside : ∀ {u v : V}, G.Adj u v → u ∈ U i → v ∈ S)
    {x : V} (hx : x ∈ U i) :
    TerminalForest.ThreeBoundaryTerminals
      (TerminalForest.MultiClump.contract (openGraph G (openSet ω)) U hdisj)
      (B.image (TerminalForest.MultiClump.collapse U hdisj))
      (TerminalForest.MultiClump.collapse U hdisj x) := by
  let H := openGraph G (openSet ω)
  let hClass : TerminalForest.MultiClump.ClassConnected H U hdisj :=
    TerminalForest.MultiClump.classConnected_of_preconnected_induce fun j =>
      preconnected_induce_openGraph_of_pairwiseOpenConnectedOn (hconn j)
  obtain ⟨a, b, c, haB, hbB, hcB, haD, hbD, hcD, hxa, hxb, hxc, hab, hac, hbc⟩ :=
    exists_threeClumpBoundaryTerminals_of_rooted hD (hconn i) hr hS hboundary hinside hx
  exact TerminalForest.MultiClump.threeBoundaryTerminals_contract hClass hx
    haD hbD hcD
    (Finset.mem_image.mpr ⟨a, haB, rfl⟩)
    (Finset.mem_image.mpr ⟨b, hbB, rfl⟩)
    (Finset.mem_image.mpr ⟨c, hcB, rfl⟩)
    hxa hxb hxc hab hac hbc

/-- A finite internally open-connected genuine trifurcation clump. -/
def PreconnectedTrifurcationAt (G : SimpleGraph V) (ω : G.edgeSet → Bool)
    (D : Set V) : Prop :=
  D.Finite ∧ PairwiseOpenConnectedOn G ω D ∧ TrifurcationBoxAt G ω D

lemma preconnectedTrifurcationAt_map_permConfig (φ : G ≃g G)
    (ω : G.edgeSet → Bool) {D : Set V} (h : PreconnectedTrifurcationAt G ω D) :
    PreconnectedTrifurcationAt G (permConfig φ ω) (φ '' D) :=
  ⟨h.1.image φ, pairwiseOpenConnectedOn_image_permConfig φ ω h.2.1,
    trifurcationBoxAt_map_permConfig φ ω h.2.2⟩

lemma preconnectedTrifurcationAt_permConfig_iff (φ : G ≃g G)
    (ω : G.edgeSet → Bool) (D : Set V) :
    PreconnectedTrifurcationAt G (permConfig φ ω) (φ '' D) ↔
      PreconnectedTrifurcationAt G ω D := by
  constructor
  · intro h
    have h' := preconnectedTrifurcationAt_map_permConfig φ.symm (permConfig φ ω) h
    simpa [Set.image_image, Function.comp_def] using h'
  · exact preconnectedTrifurcationAt_map_permConfig φ ω

lemma trifurcationBoxEvent_eq_exists_preconnectedTrifurcationAt [G.LocallyFinite] :
    TrifurcationBoxEvent G = {ω | ∃ D : Set V, PreconnectedTrifurcationAt G ω D} := by
  ext ω
  constructor
  · intro h
    rw [trifurcationBoxEvent_eq_exists_preconnected] at h
    obtain ⟨D, hD, hconn, htri⟩ := h
    exact ⟨D, hD, hconn, htri⟩
  · rintro ⟨D, hD, -, htri⟩
    exact ⟨D, htri⟩

/-- Positive mass of the some-box event selects one fixed finite connected
trifurcation-clump witness. -/
theorem exists_fixed_pos_preconnectedTrifurcationAt [Countable V] [G.LocallyFinite]
    (μ : Measure (G.edgeSet → Bool))
    (hpos : 0 < μ (TrifurcationBoxEvent G)) :
    ∃ D : Set V, D.Finite ∧ 0 < μ {ω | PreconnectedTrifurcationAt G ω D} := by
  let F := {D : Set V // D.Finite}
  letI : Countable F := Set.Countable.ofPred_finite.to_subtype
  have heq : (⋃ D : F, {ω | PreconnectedTrifurcationAt G ω D.1}) =
      TrifurcationBoxEvent G := by
    rw [trifurcationBoxEvent_eq_exists_preconnectedTrifurcationAt]
    ext ω
    constructor
    · intro h
      obtain ⟨D, hD⟩ := Set.mem_iUnion.mp h
      exact ⟨D.1, hD⟩
    · rintro ⟨D, hD⟩
      exact Set.mem_iUnion.mpr ⟨⟨D, hD.1⟩, hD⟩
  have hunion : μ (⋃ D : F, {ω | PreconnectedTrifurcationAt G ω D.1}) ≠ 0 := by
    rw [heq]
    exact ne_of_gt hpos
  obtain ⟨D, hD⟩ := exists_measure_pos_of_not_measure_iUnion_null hunion
  exact ⟨D.1, D.2, hD⟩

lemma measurableSet_pairwiseOpenConnectedOn [Countable V] (D : Set V) :
    MeasurableSet {ω : G.edgeSet → Bool | PairwiseOpenConnectedOn G ω D} := by
  have heq : {ω : G.edgeSet → Bool | PairwiseOpenConnectedOn G ω D} =
      ⋂ x ∈ D, ⋂ y ∈ D, {ω | OpenConnected G ω (internal G D) x y} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rfl
  rw [heq]
  exact MeasurableSet.biInter (Set.to_countable D) fun x _ =>
    MeasurableSet.biInter (Set.to_countable D) fun y _ =>
      measurableSet_openConnected (G := G) (internal G D) x y

lemma measurableSet_preconnectedTrifurcationAt [Countable V] {D : Set V}
    (hD : D.Finite) : MeasurableSet {ω | PreconnectedTrifurcationAt G ω D} := by
  have hp := measurableSet_pairwiseOpenConnectedOn (G := G) D
  have ht := measurableSet_trifurcationBoxAt (G := G) D hD
  simpa only [PreconnectedTrifurcationAt, hD, true_and, Set.setOf_and] using hp.inter ht

lemma measure_preconnectedTrifurcationAt_image_eq [Countable V]
    (μ : Measure (G.edgeSet → Bool)) (φ : G ≃g G)
    (hinv : MeasurePreserving (permConfig φ) μ μ)
    (D : Set V) (hD : D.Finite) :
    μ {ω | PreconnectedTrifurcationAt G ω (φ '' D)} =
      μ {ω | PreconnectedTrifurcationAt G ω D} := by
  have hpre : permConfig φ ⁻¹' {ω | PreconnectedTrifurcationAt G ω (φ '' D)} =
      {ω | PreconnectedTrifurcationAt G ω D} := by
    ext ω
    exact preconnectedTrifurcationAt_permConfig_iff φ ω D
  calc
    μ {ω | PreconnectedTrifurcationAt G ω (φ '' D)} =
        μ (permConfig φ ⁻¹' {ω | PreconnectedTrifurcationAt G ω (φ '' D)}) :=
      (hinv.measure_preimage
        (measurableSet_preconnectedTrifurcationAt (hD.image φ)).nullMeasurableSet).symm
    _ = μ {ω | PreconnectedTrifurcationAt G ω D} := congrArg μ hpre


section SquareGridClumps

open FK.PlaneTopology.GridFrontier
open FK.BernoulliShift.SquareGrid
open FK.BurtonKeane.Folner.SquareGrid

/-- An integer translate of a fixed finite clump. -/
def translateClump (D : Set GridV) (v : GridV) : Set GridV :=
  (fun x => v + x) '' D

lemma translateClump_eq_gridTranslationIso_image (D : Set GridV) (v : GridV) :
    translateClump D v = gridTranslationIso v '' D := rfl

@[simp] lemma translateClump_zero (D : Set GridV) : translateClump D 0 = D := by
  ext x
  simp [translateClump]

lemma finite_translateClump {D : Set GridV} (hD : D.Finite) (v : GridV) :
    (translateClump D v).Finite := hD.image _

/-- The translated fixed-clump trifurcation event. -/
def clumpTileEvent (D : Set GridV) (v : GridV) : Set (gridGraph.edgeSet → Bool) :=
  {ω | PreconnectedTrifurcationAt gridGraph ω (translateClump D v)}

lemma measurableSet_clumpTileEvent {D : Set GridV} (hD : D.Finite) (v : GridV) :
    MeasurableSet (clumpTileEvent D v) :=
  measurableSet_preconnectedTrifurcationAt (finite_translateClump hD v)

lemma measure_clumpTileEvent (μ : Measure (gridGraph.edgeSet → Bool))
    (hinv : ∀ φ : gridGraph ≃g gridGraph, MeasurePreserving (permConfig φ) μ μ)
    {D : Set GridV} (hD : D.Finite) (v : GridV) :
    μ (clumpTileEvent D v) = μ {ω | PreconnectedTrifurcationAt gridGraph ω D} := by
  unfold clumpTileEvent
  rw [translateClump_eq_gridTranslationIso_image]
  exact measure_preconnectedTrifurcationAt_image_eq μ (gridTranslationIso v)
    (hinv _) D hD

/-- Fixed clumps inside the existing sparse squares remain pairwise disjoint. -/
theorem disjoint_translateClump_tileCenter {D : Set GridV} {N : ℕ}
    (hDN : D ⊆ (squareWindow N : Set GridV)) {a b : GridV} (hab : a ≠ b) :
    Disjoint (translateClump D (tileCenter N a)) (translateClump D (tileCenter N b)) := by
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  have hxa' : x ∈ translatedSquare N (tileCenter N a) := by
    obtain ⟨y, hy, rfl⟩ := hxa
    exact ⟨y, hDN hy, rfl⟩
  have hxb' : x ∈ translatedSquare N (tileCenter N b) := by
    obtain ⟨y, hy, rfl⟩ := hxb
    exact ⟨y, hDN hy, rfl⟩
  exact Set.disjoint_left.mp (disjoint_translatedSquare_tileCenter hab) hxa' hxb'

/-- Positive mass selects a fixed clump type whose sparse translates are
pairwise disjoint and have the same positive mass. -/
theorem exists_positive_disjoint_preconnected_clump_tiles
    (μ : Measure (gridGraph.edgeSet → Bool))
    (hinv : ∀ φ : gridGraph ≃g gridGraph, MeasurePreserving (permConfig φ) μ μ)
    (hpos : 0 < μ (TrifurcationBoxEvent gridGraph)) :
    ∃ D : Set GridV, ∃ N : ℕ, D.Finite ∧ D.Nonempty ∧
      D ⊆ (squareWindow N : Set GridV) ∧
      0 < μ {ω | PreconnectedTrifurcationAt gridGraph ω D} ∧
      (∀ a : GridV, μ (clumpTileEvent D (tileCenter N a)) =
        μ {ω | PreconnectedTrifurcationAt gridGraph ω D}) ∧
      (∀ {a b : GridV}, a ≠ b →
        Disjoint (translateClump D (tileCenter N a)) (translateClump D (tileCenter N b))) := by
  obtain ⟨D, hD, hposD⟩ := exists_fixed_pos_preconnectedTrifurcationAt μ hpos
  obtain ⟨N, hDN⟩ := exists_squareWindow_superset hD
  have hDne : D.Nonempty := by
    obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero (ne_of_gt hposD)
    exact nonempty_of_trifurcationBoxAt hω.2.2
  exact ⟨D, N, hD, hDne, hDN, hposD,
    fun a => measure_clumpTileEvent μ hinv hD _,
    fun {_ _} h => disjoint_translateClump_tileCenter hDN h⟩

/-- One grid step from a square of side parameter `L` stays in the square of
side parameter `L+1`. -/
lemma mem_squareWindow_succ_of_grid_adj {L : ℕ} {D : Set GridV}
    (hD : D ⊆ (squareWindow L : Set GridV)) {u v : GridV}
    (huv : gridGraph.Adj u v) (hu : u ∈ D) :
    v ∈ (squareWindow (L + 1) : Set GridV) := by
  have hu' := hD hu
  change gridAdj u v at huv
  change u ∈ squareWindow L at hu'
  change v ∈ squareWindow (L + 1)
  simp only [squareWindow, Finset.mem_product, coordWindow, Finset.mem_Icc,
    Nat.cast_add, Nat.cast_one] at *
  rcases huv with ⟨h₁, h₂ | h₂⟩ | ⟨h₁, h₂ | h₂⟩ <;> omega

/-- The four topological sides are an inner vertex boundary for the actual
square-grid adjacency. -/
lemma mem_squareBoundary_of_grid_adj {M : ℕ} {u v : GridV}
    (huv : gridGraph.Adj u v) (hu : u ∈ (squareWindow M : Set GridV))
    (hv : v ∉ (squareWindow M : Set GridV)) : u ∈ squareBoundary M := by
  change gridAdj u v at huv
  change u ∈ squareWindow M at hu
  change v ∉ squareWindow M at hv
  change u ∈ squareBoundary M
  simp only [squareWindow, squareBoundary, Finset.mem_union, Finset.mem_product,
    coordWindow, sideCoordinates, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_Icc] at *
  rcases huv with ⟨h₁, h₂ | h₂⟩ | ⟨h₁, h₂ | h₂⟩ <;> omega


lemma squareWindow_subset_succ (L : ℕ) :
    (squareWindow L : Set GridV) ⊆ (squareWindow (L + 1) : Set GridV) := by
  intro x hx
  change x ∈ squareWindow L at hx
  change x ∈ squareWindow (L + 1)
  simp only [squareWindow, Finset.mem_product, coordWindow, Finset.mem_Icc,
    Nat.cast_add, Nat.cast_one] at *
  omega


/-- Every marked sparse translate has three incidence-separated arms on the
inner boundary of the next-layer square. -/
theorem threeClumpBoundaryTerminals_sparseTile {D : Set GridV} {N n : ℕ}
    (hDN : D ⊆ (squareWindow N : Set GridV)) {a : GridV}
    (ha : a ∈ squareWindow n) {ω : gridGraph.edgeSet → Bool}
    (hω : ω ∈ clumpTileEvent D (tileCenter N a))
    {x : GridV} (hx : x ∈ translateClump D (tileCenter N a)) :
    ThreeClumpBoundaryTerminals (openGraph gridGraph (openSet ω))
      (translateClump D (tileCenter N a)) (squareBoundary (tileBound N n + 1)) x := by
  have hsub : translateClump D (tileCenter N a) ⊆
      (squareWindow (tileBound N n) : Set GridV) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact translatedSquare_tileCenter_subset_squareWindow ha ⟨z, hDN hz, rfl⟩
  obtain ⟨hfin, r₀, r₁, r₂, hr⟩ := hω.2.2
  exact exists_threeClumpBoundaryTerminals_of_rooted hω.1 hω.2.1 hr
    (squareWindow (tileBound N n + 1)).finite_toSet
    (fun huv hu hv => mem_squareBoundary_of_grid_adj huv hu hv)
    (fun huv hu => mem_squareWindow_succ_of_grid_adj hsub huv hu) hx



lemma translated_mem_countWindow {D : Set GridV} {d₀ : GridV} {N n : ℕ}
    (hDN : D ⊆ (squareWindow N : Set GridV)) (hd₀ : d₀ ∈ D)
    {a : GridV} (ha : a ∈ squareWindow n) :
    tileCenter N a + d₀ ∈ (squareWindow (tileBound N n + 1) : Set GridV) := by
  apply squareWindow_subset_succ _
  apply translatedSquare_tileCenter_subset_squareWindow ha
  exact ⟨d₀, hDN hd₀, rfl⟩

/-- Finite-window form of the sparse-tile terminal construction. -/
theorem threeClumpBoundaryTerminals_induce_sparseTile {D : Set GridV} {N n : ℕ}
    (hDN : D ⊆ (squareWindow N : Set GridV)) {a : GridV}
    (ha : a ∈ squareWindow n) {ω : gridGraph.edgeSet → Bool}
    (hω : ω ∈ clumpTileEvent D (tileCenter N a))
    {x : GridV} (hx : x ∈ translateClump D (tileCenter N a)) :
    ThreeClumpBoundaryTerminals
      ((openGraph gridGraph (openSet ω)).induce
        (squareWindow (tileBound N n + 1) : Set GridV))
      {u : (squareWindow (tileBound N n + 1) : Set GridV) |
        u.1 ∈ translateClump D (tileCenter N a)}
      (@Finset.subtype GridV
        (fun b => b ∈ (squareWindow (tileBound N n + 1) : Set GridV))
        (fun b => Classical.propDecidable _) (squareBoundary (tileBound N n + 1)))
      ⟨x, by
        apply squareWindow_subset_succ _
        apply translatedSquare_tileCenter_subset_squareWindow ha
        obtain ⟨z, hz, rfl⟩ := hx
        exact ⟨z, hDN hz, rfl⟩⟩ := by
  have hsub : translateClump D (tileCenter N a) ⊆
      (squareWindow (tileBound N n) : Set GridV) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact translatedSquare_tileCenter_subset_squareWindow ha ⟨z, hDN hz, rfl⟩
  obtain ⟨hfin, r₀, r₁, r₂, hr⟩ := hω.2.2
  exact threeClumpBoundaryTerminals_induce_of_rooted hω.1 hω.2.1 hr
    (hsub.trans (squareWindow_subset_succ _))
    (squareWindow (tileBound N n + 1)).finite_toSet
    (fun huv hu hv => mem_squareBoundary_of_grid_adj huv hu hv)
    (fun huv hu => mem_squareWindow_succ_of_grid_adj hsub huv hu) hx


/-- Complete finite data for simultaneous contraction of the fixed-clump
sparse tiles.  This is constructed below, not assumed as a geometric input. -/
structure FixedClumpTileData (D : Set GridV) (N n : ℕ)
    (ω : gridGraph.edgeSet → Bool) where
  clump : ↥(squareWindow n) → Set (squareWindow (tileBound N n + 1) : Set GridV)
  representative : ↥(squareWindow n) → (squareWindow (tileBound N n + 1) : Set GridV)
  representative_mem : ∀ a, ω ∈ clumpTileEvent D (tileCenter N a.1) →
    representative a ∈ clump a
  disjoint : Pairwise (fun a b => Disjoint (clump a) (clump b))
  preconnected : ∀ a,
    (((openGraph gridGraph (openSet ω)).induce
      (squareWindow (tileBound N n + 1) : Set GridV)).induce (clump a)).Preconnected
  arms : ∀ a, ω ∈ clumpTileEvent D (tileCenter N a.1) →
    ThreeClumpBoundaryTerminals
      ((openGraph gridGraph (openSet ω)).induce
        (squareWindow (tileBound N n + 1) : Set GridV)) (clump a)
      (@Finset.subtype GridV
        (fun b => b ∈ (squareWindow (tileBound N n + 1) : Set GridV))
        (fun b => Classical.propDecidable _) (squareBoundary (tileBound N n + 1)))
      (representative a)

/-- Construct all finite clump data from one nonempty fixed clump type. -/
theorem nonempty_fixedClumpTileData {D : Set GridV} (N n : ℕ)
    (ω : gridGraph.edgeSet → Bool) (hDN : D ⊆ (squareWindow N : Set GridV))
    (hD : D.Nonempty) : Nonempty (FixedClumpTileData D N n ω) := by
  classical
  obtain ⟨d₀, hd₀⟩ := hD
  let clump : ↥(squareWindow n) → Set (squareWindow (tileBound N n + 1) : Set GridV) :=
    fun a => if ω ∈ clumpTileEvent D (tileCenter N a.1) then
      {u | u.1 ∈ translateClump D (tileCenter N a.1)} else ∅
  let representative : ↥(squareWindow n) →
      (squareWindow (tileBound N n + 1) : Set GridV) := fun a =>
    if ω ∈ clumpTileEvent D (tileCenter N a.1) then
      ⟨tileCenter N a.1 + d₀,
        translated_mem_countWindow hDN hd₀ a.2⟩
    else ⟨(squareWindow_nonempty (tileBound N n + 1)).choose,
      (squareWindow_nonempty (tileBound N n + 1)).choose_spec⟩
  have hsub (a : ↥(squareWindow n)) : translateClump D (tileCenter N a.1) ⊆
      (squareWindow (tileBound N n) : Set GridV) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact translatedSquare_tileCenter_subset_squareWindow a.2 ⟨z, hDN hz, rfl⟩
  have hsubM (a : ↥(squareWindow n)) : translateClump D (tileCenter N a.1) ⊆
      (squareWindow (tileBound N n + 1) : Set GridV) :=
    (hsub a).trans (squareWindow_subset_succ _)
  refine ⟨{
    clump := clump
    representative := representative
    representative_mem := ?_
    disjoint := ?_
    preconnected := ?_
    arms := ?_ }⟩
  · intro a ha
    simp only [clump, representative, if_pos ha, Set.mem_setOf_eq]
    exact ⟨d₀, hd₀, rfl⟩
  · intro a b hab
    have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    by_cases ha : ω ∈ clumpTileEvent D (tileCenter N a.1)
    · by_cases hb : ω ∈ clumpTileEvent D (tileCenter N b.1)
      · apply Set.disjoint_left.mpr
        intro x hxa hxb
        simp only [clump, if_pos ha, if_pos hb, Set.mem_setOf_eq] at hxa hxb
        exact Set.disjoint_left.mp (disjoint_translateClump_tileCenter hDN hab') hxa hxb
      · simp [clump, hb]
    · simp [clump, ha]
  · intro a
    by_cases ha : ω ∈ clumpTileEvent D (tileCenter N a.1)
    · have hc : clump a = {u | u.1 ∈ translateClump D (tileCenter N a.1)} := by
        unfold clump
        exact if_pos ha
      rw [hc]
      exact preconnected_induce_induce_of_pairwiseOpenConnectedOn (hsubM a) ha.2.1
    · have hc : clump a = ∅ := by
        unfold clump
        exact if_neg ha
      rw [hc]
      intro x y
      exact isEmptyElim x
  · intro a ha
    have hx : tileCenter N a.1 + d₀ ∈ translateClump D (tileCenter N a.1) :=
      ⟨d₀, hd₀, rfl⟩
    have h := threeClumpBoundaryTerminals_induce_sparseTile hDN a.2 ha hx
    simpa only [clump, representative, if_pos ha] using h


/-- A marked representative in the constructed finite data is a genuine
three-boundary-terminal vertex after simultaneous contraction of all clumps. -/
theorem threeBoundaryTerminals_contract_fixedClumpTileData {D : Set GridV} {N n : ℕ}
    {ω : gridGraph.edgeSet → Bool} (c : FixedClumpTileData D N n ω)
    {a : ↥(squareWindow n)} (ha : ω ∈ clumpTileEvent D (tileCenter N a.1)) :
    TerminalForest.ThreeBoundaryTerminals
      (TerminalForest.MultiClump.contract
        ((openGraph gridGraph (openSet ω)).induce
          (squareWindow (tileBound N n + 1) : Set GridV)) c.clump c.disjoint)
      ((@Finset.subtype GridV
        (fun b => b ∈ (squareWindow (tileBound N n + 1) : Set GridV))
        (fun b => Classical.propDecidable _) (squareBoundary (tileBound N n + 1))).image
        (TerminalForest.MultiClump.collapse c.clump c.disjoint))
      (TerminalForest.MultiClump.collapse c.clump c.disjoint (c.representative a)) := by
  let hClass := TerminalForest.MultiClump.classConnected_of_preconnected_induce
    c.preconnected (hdisj := c.disjoint)
  obtain ⟨u, v, w, huB, hvB, hwB, huD, hvD, hwD,
    hxu, hxv, hxw, huv, huw, hvw⟩ := c.arms a ha
  exact TerminalForest.MultiClump.threeBoundaryTerminals_contract hClass
    (c.representative_mem a ha) huD hvD hwD
    (Finset.mem_image.mpr ⟨u, huB, rfl⟩)
    (Finset.mem_image.mpr ⟨v, hvB, rfl⟩)
    (Finset.mem_image.mpr ⟨w, hwB, rfl⟩)
    hxu hxv hxw huv huw hvw

end SquareGridClumps

end FK.BurtonKeane.DisjointTrifurcationClumps

/-! ## Fully qualified declaration and axiom audit -/

#check @FK.BurtonKeane.DisjointTrifurcationClumps.OpenCluster
#check @FK.BurtonKeane.DisjointTrifurcationClumps.mem_openCluster_of_mem_support
#check @FK.BurtonKeane.DisjointTrifurcationClumps.isOpenIn_avoid_incidence_of_cluster
#check @FK.BurtonKeane.DisjointTrifurcationClumps.rootedTrifurcationBoxAt_restrict_openCluster
#check @FK.BurtonKeane.DisjointTrifurcationClumps.exists_finite_openConnectedHull
#check @FK.BurtonKeane.DisjointTrifurcationClumps.mem_of_mem_support_of_isOpenIn_internal
#check @FK.BurtonKeane.DisjointTrifurcationClumps.preconnected_induce_openGraph_of_pairwiseOpenConnectedOn
#check @FK.BurtonKeane.DisjointTrifurcationClumps.exists_preconnected_rootedTrifurcationBoxAt
#check @FK.BurtonKeane.DisjointTrifurcationClumps.trifurcationBoxEvent_eq_exists_preconnected
#check @FK.BurtonKeane.DisjointTrifurcationClumps.reachable_openGraph_of_openConnected
#check @FK.BurtonKeane.DisjointTrifurcationClumps.ThreeClumpBoundaryTerminals
#check @FK.BurtonKeane.DisjointTrifurcationClumps.exists_boundary_terminal_of_infinite_avoid
#check @FK.BurtonKeane.DisjointTrifurcationClumps.infinite_avoid_openAttachment
#check @FK.BurtonKeane.DisjointTrifurcationClumps.exists_threeClumpBoundaryTerminals_of_rooted
#check @FK.BurtonKeane.DisjointTrifurcationClumps.exists_boundary_prefix_in
#check @FK.BurtonKeane.DisjointTrifurcationClumps.exists_openGraph_walk_of_isOpenIn
#check @FK.BurtonKeane.DisjointTrifurcationClumps.exists_boundary_walk_of_infinite_avoid
#check @FK.BurtonKeane.DisjointTrifurcationClumps.incidenceAvoids_of_induce
#check @FK.BurtonKeane.DisjointTrifurcationClumps.threeClumpBoundaryTerminals_induce_of_rooted
#check @FK.BurtonKeane.DisjointTrifurcationClumps.preconnected_induce_induce_of_pairwiseOpenConnectedOn
#check @FK.BurtonKeane.DisjointTrifurcationClumps.threeBoundaryTerminals_contract_of_rooted
#check @FK.BurtonKeane.DisjointTrifurcationClumps.PreconnectedTrifurcationAt
#check @FK.BurtonKeane.DisjointTrifurcationClumps.preconnectedTrifurcationAt_map_permConfig
#check @FK.BurtonKeane.DisjointTrifurcationClumps.preconnectedTrifurcationAt_permConfig_iff
#check @FK.BurtonKeane.DisjointTrifurcationClumps.trifurcationBoxEvent_eq_exists_preconnectedTrifurcationAt
#check @FK.BurtonKeane.DisjointTrifurcationClumps.exists_fixed_pos_preconnectedTrifurcationAt
#check @FK.BurtonKeane.DisjointTrifurcationClumps.measurableSet_pairwiseOpenConnectedOn
#check @FK.BurtonKeane.DisjointTrifurcationClumps.measurableSet_preconnectedTrifurcationAt
#check @FK.BurtonKeane.DisjointTrifurcationClumps.measure_preconnectedTrifurcationAt_image_eq
#check @FK.BurtonKeane.DisjointTrifurcationClumps.translateClump
#check @FK.BurtonKeane.DisjointTrifurcationClumps.translateClump_eq_gridTranslationIso_image
#check @FK.BurtonKeane.DisjointTrifurcationClumps.translateClump_zero
#check @FK.BurtonKeane.DisjointTrifurcationClumps.finite_translateClump
#check @FK.BurtonKeane.DisjointTrifurcationClumps.clumpTileEvent
#check @FK.BurtonKeane.DisjointTrifurcationClumps.measurableSet_clumpTileEvent
#check @FK.BurtonKeane.DisjointTrifurcationClumps.measure_clumpTileEvent
#check @FK.BurtonKeane.DisjointTrifurcationClumps.disjoint_translateClump_tileCenter
#check @FK.BurtonKeane.DisjointTrifurcationClumps.exists_positive_disjoint_preconnected_clump_tiles
#check @FK.BurtonKeane.DisjointTrifurcationClumps.mem_squareWindow_succ_of_grid_adj
#check @FK.BurtonKeane.DisjointTrifurcationClumps.mem_squareBoundary_of_grid_adj
#check @FK.BurtonKeane.DisjointTrifurcationClumps.squareWindow_subset_succ
#check @FK.BurtonKeane.DisjointTrifurcationClumps.threeClumpBoundaryTerminals_sparseTile
#check @FK.BurtonKeane.DisjointTrifurcationClumps.translated_mem_countWindow
#check @FK.BurtonKeane.DisjointTrifurcationClumps.threeClumpBoundaryTerminals_induce_sparseTile
#check @FK.BurtonKeane.DisjointTrifurcationClumps.FixedClumpTileData
#check @FK.BurtonKeane.DisjointTrifurcationClumps.nonempty_fixedClumpTileData
#check @FK.BurtonKeane.DisjointTrifurcationClumps.threeBoundaryTerminals_contract_fixedClumpTileData

#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.OpenCluster
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.mem_openCluster_of_mem_support
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.isOpenIn_avoid_incidence_of_cluster
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.rootedTrifurcationBoxAt_restrict_openCluster
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.exists_finite_openConnectedHull
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.mem_of_mem_support_of_isOpenIn_internal
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.preconnected_induce_openGraph_of_pairwiseOpenConnectedOn
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.exists_preconnected_rootedTrifurcationBoxAt
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.trifurcationBoxEvent_eq_exists_preconnected
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.reachable_openGraph_of_openConnected
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.ThreeClumpBoundaryTerminals
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.exists_boundary_terminal_of_infinite_avoid
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.infinite_avoid_openAttachment
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.exists_threeClumpBoundaryTerminals_of_rooted
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.exists_boundary_prefix_in
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.exists_openGraph_walk_of_isOpenIn
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.exists_boundary_walk_of_infinite_avoid
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.incidenceAvoids_of_induce
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.threeClumpBoundaryTerminals_induce_of_rooted
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.preconnected_induce_induce_of_pairwiseOpenConnectedOn
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.threeBoundaryTerminals_contract_of_rooted
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.PreconnectedTrifurcationAt
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.preconnectedTrifurcationAt_map_permConfig
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.preconnectedTrifurcationAt_permConfig_iff
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.trifurcationBoxEvent_eq_exists_preconnectedTrifurcationAt
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.exists_fixed_pos_preconnectedTrifurcationAt
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.measurableSet_pairwiseOpenConnectedOn
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.measurableSet_preconnectedTrifurcationAt
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.measure_preconnectedTrifurcationAt_image_eq
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.translateClump
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.translateClump_eq_gridTranslationIso_image
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.translateClump_zero
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.finite_translateClump
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.clumpTileEvent
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.measurableSet_clumpTileEvent
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.measure_clumpTileEvent
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.disjoint_translateClump_tileCenter
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.exists_positive_disjoint_preconnected_clump_tiles
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.mem_squareWindow_succ_of_grid_adj
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.mem_squareBoundary_of_grid_adj
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.squareWindow_subset_succ
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.threeClumpBoundaryTerminals_sparseTile
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.translated_mem_countWindow
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.threeClumpBoundaryTerminals_induce_sparseTile
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.FixedClumpTileData
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.nonempty_fixedClumpTileData
#print axioms FK.BurtonKeane.DisjointTrifurcationClumps.threeBoundaryTerminals_contract_fixedClumpTileData
