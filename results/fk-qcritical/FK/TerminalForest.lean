import FK.BoxComponentContraction

/-!
# Minimum-edge terminal forests

This module isolates the finite terminal-pruning operation used in
Burton--Keane counting.  A minimum-edge subgraph preserving reachability
between nominated terminals is acyclic and has no nonterminal leaves.
-/

open scoped Classical BigOperators
open Finset

namespace FK.BurtonKeane.TerminalForest

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Reachability is required only between nominated terminals; all other
vertices and edges are disposable. -/
def TerminalPreserving (G K : SimpleGraph V) (T : Finset V) : Prop :=
  K ≤ G ∧ ∀ u ∈ T, ∀ v ∈ T, G.Reachable u v → K.Reachable u v

lemma terminalPreserving_self (G : SimpleGraph V) (T : Finset V) :
    TerminalPreserving G G T :=
  ⟨le_rfl, fun _ _ _ _ h => h⟩

/-- A finite edge-minimal subgraph preserving terminal reachability. -/
theorem exists_minimal_terminalPreserving (G : SimpleGraph V) (T : Finset V) :
    ∃ K : SimpleGraph V, TerminalPreserving G K T ∧
      ∀ L : SimpleGraph V, TerminalPreserving G L T →
        K.edgeSet.ncard ≤ L.edgeSet.ncard := by
  classical
  let C : Finset (SimpleGraph V) :=
    Finset.univ.filter fun K => TerminalPreserving G K T
  have hGC : G ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    exact terminalPreserving_self G T
  obtain ⟨K, hKC, hKmin⟩ := Finset.exists_min_image C
    (fun L : SimpleGraph V => L.edgeSet.ncard) ⟨G, hGC⟩
  refine ⟨K, (Finset.mem_filter.mp hKC).2, ?_⟩
  intro L hL
  exact hKmin L (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩)

/-- A non-bridge edge can be bypassed after its deletion.  Consequently all
original reachability is retained, not merely reachability of its endpoints. -/
lemma reachable_deleteEdges_of_edge_reachable {K : SimpleGraph V} {u v : V}
    (huv : (K.deleteEdges {s(u, v)}).Reachable u v) {a b : V}
    (hab : K.Reachable a b) : (K.deleteEdges {s(u, v)}).Reachable a b := by
  have hedge : ∀ {x y : V}, K.Adj x y →
      (K.deleteEdges {s(u, v)}).Reachable x y := by
    intro x y hxy
    by_cases he : s(x, y) = s(u, v)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact huv.symm
    · exact (SimpleGraph.deleteEdges_adj.mpr
        ⟨hxy, by simpa only [Set.mem_singleton_iff] using he⟩).reachable
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons hxy _ ih => exact (hedge hxy).trans ih

/-- An avoiding path in a subgraph remains avoiding in every ambient graph. -/
lemma avoids_mono {H K : SimpleGraph V} (hKH : K ≤ H) {x a b : V}
    (h : SeparatingSpanningTree.Avoids K x a b) :
    SeparatingSpanningTree.Avoids H x a b := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.map (SimpleGraph.Hom.ofLE hKH), ?_⟩
  simpa only [SimpleGraph.Walk.support_map, List.mem_map,
    SimpleGraph.Hom.ofLE_apply, exists_eq_right] using hp

/-- Edge minimality forces acyclicity, even when only terminal reachability is
being preserved. -/
theorem isAcyclic_of_minimal_terminalPreserving {G K : SimpleGraph V} {T : Finset V}
    (hK : TerminalPreserving G K T)
    (hmin : ∀ L : SimpleGraph V, TerminalPreserving G L T →
      K.edgeSet.ncard ≤ L.edgeSet.ncard) : K.IsAcyclic := by
  classical
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro u v huv
  by_contra hbridge
  have hreach : (K.deleteEdges {s(u, v)}).Reachable u v := by
    by_contra hn
    exact hbridge hn
  let L := K.deleteEdges {s(u, v)}
  have hL : TerminalPreserving G L T := by
    refine ⟨(SimpleGraph.deleteEdges_le _).trans hK.1, ?_⟩
    intro a ha b hb hab
    exact reachable_deleteEdges_of_edge_reachable hreach (hK.2 a ha b hb hab)
  have hle := hmin L hL
  have hlt : L < K := by
    apply (SimpleGraph.deleteEdges_le _).lt_of_ne
    intro heq
    have hbad : L.Adj u v := by
      rw [show L = K from heq]
      exact huv
    have hne := (SimpleGraph.deleteEdges_adj.mp hbad).2
    exact hne rfl
  have hcard : L.edgeSet.ncard < K.edgeSet.ncard :=
    Set.ncard_lt_ncard (SimpleGraph.edgeSet_ssubset_edgeSet.mpr hlt)
  exact (Nat.not_le_of_lt hcard) hle

/-- A nonterminal leaf's unique edge can be deleted without changing any
terminal-to-terminal path. -/
theorem mem_of_degree_eq_one_of_minimal_terminalPreserving
    {G K : SimpleGraph V} {T : Finset V} {v : V}
    (hK : TerminalPreserving G K T)
    (hmin : ∀ L : SimpleGraph V, TerminalPreserving G L T →
      K.edgeSet.ncard ≤ L.edgeSet.ncard)
    (hv : K.degree v = 1) : v ∈ T := by
  classical
  by_contra hvT
  obtain ⟨u, huv , hunique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  let L := K.deleteEdges {s(v, u)}
  have hsub : (K.neighborSet v).Subsingleton := by
    intro a ha b hb
    exact (hunique a ha).trans (hunique b hb).symm
  have hL : TerminalPreserving G L T := by
    refine ⟨(SimpleGraph.deleteEdges_le _).trans hK.1, ?_⟩
    intro a ha b hb hab
    obtain ⟨p, hp⟩ := (hK.2 a ha b hb hab).exists_isPath
    have hva : v ≠ a := by
      intro h
      subst a
      exact hvT ha
    have hvb : v ≠ b := by
      intro h
      subst b
      exact hvT hb
    have hvnot : v ∉ p.support :=
      hp.isTrail.notMem_support_of_subsingleton_neighborSet hva hvb hsub
    apply SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr
    refine ⟨p, ?_⟩
    intro he
    exact hvnot (p.fst_mem_support_of_mem_edges he)
  have hle := hmin L hL
  have hlt : L < K := by
    apply (SimpleGraph.deleteEdges_le _).lt_of_ne
    intro heq
    have hbad : L.Adj v u := by
      rw [show L = K from heq]
      exact huv
    have hne := (SimpleGraph.deleteEdges_adj.mp hbad).2
    exact hne rfl
  have hcard : L.edgeSet.ncard < K.edgeSet.ncard :=
    Set.ncard_lt_ncard (SimpleGraph.edgeSet_ssubset_edgeSet.mpr hlt)
  exact (Nat.not_le_of_lt hcard) hle

/-- Three boundary terminals in pairwise distinct arm components of the
marked vertex.  The terminals need not themselves be neighbours of the mark. -/
def ThreeBoundaryTerminals (G : SimpleGraph V) (B : Finset V) (x : V) : Prop :=
  ∃ a b c : V, a ∈ B ∧ b ∈ B ∧ c ∈ B ∧
    G.Reachable x a ∧ G.Reachable x b ∧ G.Reachable x c ∧
    x ≠ a ∧ x ≠ b ∧ x ≠ c ∧
    ¬ SeparatingSpanningTree.Avoids G x a b ∧
    ¬ SeparatingSpanningTree.Avoids G x a c ∧
    ¬ SeparatingSpanningTree.Avoids G x b c

/-- The first edge of a nonconstant path gives an avoiding connection to its
terminal endpoint. -/
lemma exists_adj_avoids_of_reachable_of_ne {K : SimpleGraph V} {x a : V}
    (hxa : x ≠ a) (hreach : K.Reachable x a) :
    ∃ u : V, K.Adj x u ∧ SeparatingSpanningTree.Avoids K x u a := by
  obtain ⟨p⟩ := hreach
  let q := p.toPath
  obtain ⟨u, hu, t, ht⟩ := q.1.exists_eq_cons_of_ne hxa
  have hxq : x ∉ t.support := by
    have hn := q.2.support_nodup
    rw [ht, SimpleGraph.Walk.support_cons, List.nodup_cons] at hn
    exact hn.1
  exact ⟨u, hu, t, hxq⟩

/-- Every vertex with three boundary arm components has degree at least three
in every terminal-preserving subgraph. -/
theorem three_le_degree_of_terminalPreserving {G K : SimpleGraph V}
    {B M : Finset V} {x : V} (hK : TerminalPreserving G K (B ∪ M))
    (hxM : x ∈ M) (hx : ThreeBoundaryTerminals G B x) : 3 ≤ K.degree x := by
  classical
  obtain ⟨a, b, c, haB, hbB, hcB, hxa, hxb, hxc, hxane, hxbne, hxcne,
    hab, hac, hbc⟩ := hx
  have hxaK : K.Reachable x a := hK.2 x (Finset.mem_union_right _ hxM)
    a (Finset.mem_union_left _ haB) hxa
  have hxbK : K.Reachable x b := hK.2 x (Finset.mem_union_right _ hxM)
    b (Finset.mem_union_left _ hbB) hxb
  have hxcK : K.Reachable x c := hK.2 x (Finset.mem_union_right _ hxM)
    c (Finset.mem_union_left _ hcB) hxc
  obtain ⟨a', ha', ha'a⟩ := exists_adj_avoids_of_reachable_of_ne hxane hxaK
  obtain ⟨b', hb', hb'b⟩ := exists_adj_avoids_of_reachable_of_ne hxbne hxbK
  obtain ⟨c', hc', hc'c⟩ := exists_adj_avoids_of_reachable_of_ne hxcne hxcK
  have ha'b' : a' ≠ b' := by
    intro h
    subst b'
    exact hab (avoids_mono hK.1 (ha'a.symm.trans hb'b))
  have ha'c' : a' ≠ c' := by
    intro h
    subst c'
    exact hac (avoids_mono hK.1 (ha'a.symm.trans hc'c))
  have hb'c' : b' ≠ c' := by
    intro h
    subst c'
    exact hbc (avoids_mono hK.1 (hb'b.symm.trans hc'c))
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : ({a', b', c'} : Finset V) ⊆ K.neighborFinset x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;>
      simp only [SimpleGraph.mem_neighborFinset]
    · exact ha'
    · exact hb'
    · exact hc'
  have hcard := Finset.card_le_card hsub
  simpa [ha'b', ha'c', hb'c'] using hcard

/-- **Finite multi-marked terminal-forest count.**  No connectedness,
acyclicity, or disjointness assumption is imposed on the input graph.  The
three-arm certificates are simultaneous and can share arbitrary paths away
from their respective cut vertices. -/
theorem card_le_card_of_threeBoundaryTerminals {G : SimpleGraph V}
    (B M : Finset V) (harms : ∀ x ∈ M, ThreeBoundaryTerminals G B x) :
    M.card ≤ B.card := by
  classical
  by_cases hM : M.Nonempty
  · obtain ⟨K, hK, hmin⟩ := exists_minimal_terminalPreserving G (B ∪ M)
    have hacyc : K.IsAcyclic := isAcyclic_of_minimal_terminalPreserving hK hmin
    have hleaf : ∀ v : V, K.degree v = 1 → v ∈ B ∪ M := by
      intro v hv
      exact mem_of_degree_eq_one_of_minimal_terminalPreserving hK hmin hv
    have hdeg : ∀ x ∈ M, 3 ≤ K.degree x := by
      intro x hx
      exact three_le_degree_of_terminalPreserving hK hx (harms x hx)
    have hMsupp : ∀ x ∈ M, x ∈ K.support := by
      intro x hx
      apply (K.degree_pos_iff_mem_support x).mp
      have := hdeg x hx
      omega
    let Ks := K.induce K.support
    let Bs : Finset K.support := B.subtype (fun x => x ∈ K.support)
    let Ms : Finset K.support := M.subtype (fun x => x ∈ K.support)
    obtain ⟨x, hxM⟩ := hM
    let _ : Nonempty K.support := ⟨⟨x, hMsupp x hxM⟩⟩
    have hpos : ∀ v : K.support, 0 < Ks.degree v := by
      intro v
      simpa only [Ks, K.degree_induce_support] using
        (K.degree_pos_iff_mem_support v.1).mpr v.2
    have hleaves : ∀ v : K.support, Ks.degree v = 1 → v ∈ Bs := by
      intro v hv
      have hv1 : K.degree v.1 = 1 := by
        simpa only [Ks, K.degree_induce_support] using hv
      rcases Finset.mem_union.mp (hleaf v.1 hv1) with hvB | hvM
      · exact Finset.mem_subtype.mpr hvB
      · have hd := hdeg v.1 hvM
        omega
    have hmarked : Ms ⊆ TreeCounting.branchFinset Ks := by
      intro v hv
      rw [TreeCounting.branchFinset, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hd := hdeg v.1 (Finset.mem_subtype.mp hv)
      simpa only [Ks, K.degree_induce_support] using hd
    have hb := TreeCounting.card_branch_le_card_boundary_of_isAcyclic_of_degree_pos
      Ks (by simpa only [Ks] using hacyc.induce K.support) hpos Bs hleaves
    have hMcard : Ms.card = M.card := by
      simp only [Ms, Finset.card_subtype, Finset.filter_eq_self.mpr hMsupp]
    have hBcard : Bs.card ≤ B.card := by
      simp only [Bs, Finset.card_subtype]
      exact Finset.card_filter_le _ _
    calc
      M.card = Ms.card := hMcard.symm
      _ ≤ (TreeCounting.branchFinset Ks).card := Finset.card_le_card hmarked
      _ ≤ Bs.card := hb
      _ ≤ B.card := hBcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hM]
    exact Nat.zero_le _

/-- The configurationwise form consumed directly by the Følner first-moment
interface. -/
theorem markedCount_le_card_of_threeBoundaryTerminals {Ω : Type*}
    (A : V → Set Ω) (G : Ω → SimpleGraph V) (F B : Finset V)
    (harms : ∀ (ω : Ω) (x : V), x ∈ F → ω ∈ A x →
      ThreeBoundaryTerminals (G ω) B x) (ω : Ω) :
    Folner.markedCount A F ω ≤ B.card := by
  unfold Folner.markedCount
  apply card_le_card_of_threeBoundaryTerminals
  intro x hx
  exact harms ω x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2

/-- Reindexed marked-count form: the tile index type may be infinite and
different from the finite graph vertex type.  Only injectivity on the finite
index window is required. -/
theorem markedCount_le_card_of_reindexed_threeBoundaryTerminals
    {α Ω : Type*} [DecidableEq α] (f : α → V) (A : α → Set Ω) (G : SimpleGraph V)
    (F : Finset α) (B : Finset V) (ω : Ω) (hf : Set.InjOn f (F : Set α))
    (harms : ∀ x ∈ F, ω ∈ A x → ThreeBoundaryTerminals G B (f x)) :
    Folner.markedCount A F ω ≤ B.card := by
  classical
  let X := F.filter fun x => ω ∈ A x
  have hXF : X ⊆ F := Finset.filter_subset _ _
  have hfX : Set.InjOn f (X : Set α) := hf.mono (by exact_mod_cast hXF)
  have hcard : (X.image f).card = X.card := Finset.card_image_of_injOn hfX
  change X.card ≤ B.card
  rw [← hcard]
  apply card_le_card_of_threeBoundaryTerminals
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact harms x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2

/-! ## Simultaneous contraction of disjoint connected clumps -/

namespace MultiClump

open SeparatingSpanningTree
open BoxComponentContraction

variable {ι : Type*} {U : ι → Set V}

/-- Equality, or membership in one common clump. -/
def SameClump (U : ι → Set V) (v w : V) : Prop :=
  v = w ∨ ∃ i, v ∈ U i ∧ w ∈ U i

lemma sameClump_refl (v : V) : SameClump U v v := Or.inl rfl

lemma sameClump_symm {v w : V} (h : SameClump U v w) : SameClump U w v := by
  rcases h with rfl | ⟨i, hv, hw⟩
  · exact sameClump_refl v
  · exact Or.inr ⟨i, hw, hv⟩

lemma sameClump_trans
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    {v w z : V} (hvw : SameClump U v w) (hwz : SameClump U w z) :
    SameClump U v z := by
  rcases hvw with rfl | ⟨i, hv, hiw⟩
  · exact hwz
  rcases hwz with rfl | ⟨j, hjw, hz⟩
  · exact Or.inr ⟨i, hv, hiw⟩
  have hij : i = j := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hiw hjw
  subst j
  exact Or.inr ⟨i, hv, hz⟩

/-- The setoid which identifies each clump to a point and leaves all other
vertices singleton. -/
def clumpSetoid (U : ι → Set V)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j))) : Setoid V where
  r := SameClump U
  iseqv := ⟨sameClump_refl, sameClump_symm, sameClump_trans hdisj⟩

/-- Vertices after simultaneous contraction. -/
abbrev Vertex (U : ι → Set V)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j))) :=
  Quotient (clumpSetoid U hdisj)

/-- Collapse an original vertex to its clump class. -/
def collapse (U : ι → Set V)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j))) (v : V) :
    Vertex U hdisj := Quotient.mk _ v

lemma collapse_eq_iff {v w : V} :
    collapse U hdisj v = collapse U hdisj w ↔ SameClump U v w := by
  exact Quotient.eq'

/-- Simultaneous component contraction.  Internal clump edges are discarded;
all edges between distinct classes are retained by existential lifting. -/
def contract (G : SimpleGraph V) (U : ι → Set V)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j))) :
    SimpleGraph (Vertex U hdisj) where
  Adj a b := a ≠ b ∧ ∃ v w, G.Adj v w ∧
    collapse U hdisj v = a ∧ collapse U hdisj w = b
  symm := ⟨by
    rintro a b ⟨hab, v, w, hvw, rfl, rfl⟩
    exact ⟨hab.symm, w, v, hvw.symm, rfl, rfl⟩⟩
  loopless := ⟨by
    intro a h
    exact h.1 rfl⟩

@[simp] lemma collapse_eq_of_mem {i : ι} {v w : V}
    (hv : v ∈ U i) (hw : w ∈ U i) : collapse U hdisj v = collapse U hdisj w :=
  collapse_eq_iff.mpr (Or.inr ⟨i, hv, hw⟩)

lemma ne_collapse_of_not_mem {i : ι} {v w : V}
    (hv : v ∈ U i) (hw : w ∉ U i) : collapse U hdisj v ≠ collapse U hdisj w := by
  intro heq
  rcases collapse_eq_iff.mp heq with heq | ⟨j, hvj, hwj⟩
  · exact hw (heq ▸ hv)
  have hij : i = j := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hv hvj
  exact hw (hij ▸ hwj)

lemma reachable_collapse_of_adj {G : SimpleGraph V} {v w : V} (hvw : G.Adj v w) :
    (contract G U hdisj).Reachable (collapse U hdisj v) (collapse U hdisj w) := by
  by_cases heq : collapse U hdisj v = collapse U hdisj w
  · rw [heq]
  · exact (show (contract G U hdisj).Adj (collapse U hdisj v)
      (collapse U hdisj w) from ⟨heq, v, w, hvw, rfl, rfl⟩).reachable

lemma reachable_collapse {G : SimpleGraph V} {v w : V} (hvw : G.Reachable v w) :
    (contract G U hdisj).Reachable (collapse U hdisj v) (collapse U hdisj w) := by
  obtain ⟨p⟩ := hvw
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons h p ih => exact (reachable_collapse_of_adj h).trans ih

/-- Every collapsed class has an internal walk between any two of its
representatives, with the walk never leaving that class. -/
def ClassConnected (G : SimpleGraph V) (U : ι → Set V)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j))) : Prop :=
  ∀ v w, collapse U hdisj v = collapse U hdisj w →
    ∃ p : G.Walk v w, ∀ z ∈ p.support, collapse U hdisj z = collapse U hdisj v

/-- Original walks which avoid an entire collapsed class, not merely one
chosen representative. -/
def ClassAvoids (G : SimpleGraph V) (U : ι → Set V)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (center : Vertex U hdisj) (a b : V) : Prop :=
  ∃ p : G.Walk a b, ∀ z ∈ p.support, collapse U hdisj z ≠ center

lemma classAvoids_nil {G : SimpleGraph V} {center : Vertex U hdisj} {a : V}
    (ha : collapse U hdisj a ≠ center) : ClassAvoids G U hdisj center a a :=
  ⟨SimpleGraph.Walk.nil, by simpa using ha⟩

lemma classAvoids_trans {G : SimpleGraph V} {center : Vertex U hdisj} {a b c : V}
    (hab : ClassAvoids G U hdisj center a b)
    (hbc : ClassAvoids G U hdisj center b c) :
    ClassAvoids G U hdisj center a c := by
  obtain ⟨p, hp⟩ := hab
  obtain ⟨q, hq⟩ := hbc
  refine ⟨p.append q, ?_⟩
  intro z hz
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
  rcases hz with hz | hz
  · exact hp z hz
  · exact hq z (List.mem_of_mem_tail hz)

lemma classAvoids_of_classConnected {G : SimpleGraph V}
    (hconn : ClassConnected G U hdisj) {center : Vertex U hdisj} {a b : V}
    (hab : collapse U hdisj a = collapse U hdisj b)
    (ha : collapse U hdisj a ≠ center) : ClassAvoids G U hdisj center a b := by
  obtain ⟨p, hp⟩ := hconn a b hab
  exact ⟨p, fun z hz => (hp z hz).trans_ne ha⟩

lemma classAvoids_adj {G : SimpleGraph V} {center : Vertex U hdisj} {a b : V}
    (hab : G.Adj a b) (ha : collapse U hdisj a ≠ center)
    (hb : collapse U hdisj b ≠ center) : ClassAvoids G U hdisj center a b := by
  refine ⟨hab.toWalk, ?_⟩
  intro z hz
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ha
  · exact hb

/-- Lift a contracted walk which avoids a class to an original walk avoiding
that whole class.  The only internal connectivity used is at consecutive
representatives of the same class, including paths through other clumps. -/
theorem exists_classAvoids_of_contract_walk {G : SimpleGraph V}
    (hconn : ClassConnected G U hdisj) {a b : Vertex U hdisj}
    (p : (contract G U hdisj).Walk a b) :
    ∀ {center : Vertex U hdisj}, center ∉ p.support →
      ∀ v : V, collapse U hdisj v = a →
        ∃ w : V, collapse U hdisj w = b ∧ ClassAvoids G U hdisj center v w := by
  induction p with
  | nil =>
      intro center hp v hv
      have hva : collapse U hdisj v ≠ center := by
        rw [hv]
        exact Ne.symm (by simpa using hp)
      exact ⟨v, hv, classAvoids_nil hva⟩
  | @cons a c b hac p ih =>
      intro center hp v hv
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hp
      rcases hac with ⟨hacne, x, y, hxy, hxa, hyc⟩
      have hvne : collapse U hdisj v ≠ center := by
        rw [hv]
        exact Ne.symm hp.1
      have hyne : collapse U hdisj y ≠ center := by
        rw [hyc]
        intro h
        apply hp.2
        rw [← h]
        exact p.start_mem_support
      obtain ⟨w, hw, q⟩ := ih hp.2 y hyc
      have hxne : collapse U hdisj x ≠ center :=
        (hxa.trans hv.symm).trans_ne hvne
      refine ⟨w, hw, ?_⟩
      exact classAvoids_trans (classAvoids_of_classConnected hconn
        (hv.trans hxa.symm) hvne)
        (classAvoids_trans (classAvoids_adj hxy hxne hyne) q)

/-- Representative-independent form of the preceding lift. -/
theorem classAvoids_of_avoids_contract {G : SimpleGraph V}
    (hconn : ClassConnected G U hdisj) {center : Vertex U hdisj} {a b : V}
    (h : Avoids (contract G U hdisj) center (collapse U hdisj a) (collapse U hdisj b)) :
    ClassAvoids G U hdisj center a b := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨w, hw, q⟩ := exists_classAvoids_of_contract_walk hconn p hp a rfl
  have hb : collapse U hdisj b ≠ center := by
    intro heq
    subst center
    exact hp p.end_mem_support
  exact classAvoids_trans q
    (classAvoids_of_classConnected hconn hw (hw.trans_ne hb))

/-- Pairwise internal preconnectedness of all clumps is exactly sufficient for
class connectivity.  Vertices outside every clump form singleton classes. -/
theorem classConnected_of_preconnected_induce {G : SimpleGraph V}
    (hconn : ∀ i, (G.induce (U i)).Preconnected) : ClassConnected G U hdisj := by
  intro v w hvw
  rcases collapse_eq_iff.mp hvw with rfl | ⟨i, hv, hw⟩
  · exact ⟨SimpleGraph.Walk.nil, by simp⟩
  · obtain ⟨p⟩ := hconn i ⟨v, hv⟩ ⟨w, hw⟩
    let q := p.map (SimpleGraph.Embedding.induce (U i)).toHom
    refine ⟨q, ?_⟩
    intro z hz
    change z ∈ (p.map (SimpleGraph.Embedding.induce (U i)).toHom).support at hz
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact collapse_eq_of_mem u.property hv

/-- A class-avoiding walk avoids the whole incidence set of a nominated
clump, not just its vertex set. -/
theorem incidenceAvoids_of_classAvoids {G : SimpleGraph V} {i : ι} {x a b : V}
    (hx : x ∈ U i) (h : ClassAvoids G U hdisj (collapse U hdisj x) a b) :
    IncidenceAvoids G (U i) a b := by
  obtain ⟨p, hp⟩ := h
  have outside {z : V} (hz : z ∈ p.support) : z ∉ U i := by
    intro hzi
    exact hp z hz (collapse_eq_of_mem hzi hx)
  refine ⟨p, ?_⟩
  intro d hd
  exact not_mem_incidence
    (outside (p.dart_fst_mem_support_of_mem_darts hd))
    (outside (p.dart_snd_mem_support_of_mem_darts hd))

/-- Contracted avoidance implies exact original incidence avoidance. -/
theorem incidenceAvoids_of_avoids_contract {G : SimpleGraph V}
    (hconn : ClassConnected G U hdisj) {i : ι} {x a b : V}
    (hx : x ∈ U i)
    (h : Avoids (contract G U hdisj) (collapse U hdisj x)
      (collapse U hdisj a) (collapse U hdisj b)) :
    IncidenceAvoids G (U i) a b :=
  incidenceAvoids_of_classAvoids hx (classAvoids_of_avoids_contract hconn h)

/-- Transfer three original incidence-separated boundary arms to the
simultaneously contracted graph.  Other clumps may occur on the paths; their
internal preconnectedness is handled by `hconn`. -/
theorem threeBoundaryTerminals_contract {G : SimpleGraph V}
    (hconn : ClassConnected G U hdisj) {B : Finset (Vertex U hdisj)}
    {i : ι} {x a b c : V} (hx : x ∈ U i)
    (ha : a ∉ U i) (hb : b ∉ U i) (hc : c ∉ U i)
    (haB : collapse U hdisj a ∈ B) (hbB : collapse U hdisj b ∈ B)
    (hcB : collapse U hdisj c ∈ B)
    (hxa : G.Reachable x a) (hxb : G.Reachable x b) (hxc : G.Reachable x c)
    (hab : ¬ IncidenceAvoids G (U i) a b)
    (hac : ¬ IncidenceAvoids G (U i) a c)
    (hbc : ¬ IncidenceAvoids G (U i) b c) :
    ThreeBoundaryTerminals (contract G U hdisj) B (collapse U hdisj x) := by
  refine ⟨collapse U hdisj a, collapse U hdisj b, collapse U hdisj c,
    haB, hbB, hcB, reachable_collapse hxa, reachable_collapse hxb,
    reachable_collapse hxc, ne_collapse_of_not_mem hx ha,
    ne_collapse_of_not_mem hx hb, ne_collapse_of_not_mem hx hc, ?_, ?_, ?_⟩
  · exact fun h => hab (incidenceAvoids_of_avoids_contract hconn hx h)
  · exact fun h => hac (incidenceAvoids_of_avoids_contract hconn hx h)
  · exact fun h => hbc (incidenceAvoids_of_avoids_contract hconn hx h)

end MultiClump

end FK.BurtonKeane.TerminalForest


/-! ## Principal type and axiom audit -/

#check @FK.BurtonKeane.TerminalForest.exists_minimal_terminalPreserving
#check @FK.BurtonKeane.TerminalForest.isAcyclic_of_minimal_terminalPreserving
#check @FK.BurtonKeane.TerminalForest.mem_of_degree_eq_one_of_minimal_terminalPreserving
#check @FK.BurtonKeane.TerminalForest.three_le_degree_of_terminalPreserving
#check @FK.BurtonKeane.TerminalForest.card_le_card_of_threeBoundaryTerminals
#check @FK.BurtonKeane.TerminalForest.markedCount_le_card_of_threeBoundaryTerminals
#check @FK.BurtonKeane.TerminalForest.markedCount_le_card_of_reindexed_threeBoundaryTerminals
#check @FK.BurtonKeane.TerminalForest.MultiClump.contract
#check @FK.BurtonKeane.TerminalForest.MultiClump.classConnected_of_preconnected_induce
#check @FK.BurtonKeane.TerminalForest.MultiClump.incidenceAvoids_of_avoids_contract
#check @FK.BurtonKeane.TerminalForest.MultiClump.threeBoundaryTerminals_contract

#print axioms FK.BurtonKeane.TerminalForest.exists_minimal_terminalPreserving
#print axioms FK.BurtonKeane.TerminalForest.isAcyclic_of_minimal_terminalPreserving
#print axioms FK.BurtonKeane.TerminalForest.mem_of_degree_eq_one_of_minimal_terminalPreserving
#print axioms FK.BurtonKeane.TerminalForest.three_le_degree_of_terminalPreserving
#print axioms FK.BurtonKeane.TerminalForest.card_le_card_of_threeBoundaryTerminals
#print axioms FK.BurtonKeane.TerminalForest.markedCount_le_card_of_threeBoundaryTerminals
#print axioms FK.BurtonKeane.TerminalForest.markedCount_le_card_of_reindexed_threeBoundaryTerminals
#print axioms FK.BurtonKeane.TerminalForest.MultiClump.contract
#print axioms FK.BurtonKeane.TerminalForest.MultiClump.classConnected_of_preconnected_induce
#print axioms FK.BurtonKeane.TerminalForest.MultiClump.incidenceAvoids_of_avoids_contract
#print axioms FK.BurtonKeane.TerminalForest.MultiClump.threeBoundaryTerminals_contract
