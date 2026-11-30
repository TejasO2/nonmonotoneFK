import FK.SeparatingSpanningTree
import FK.BoxTrifurcation

/-!
# Contracting a finite trifurcation box to one vertex

This is a finite-window graph component for Burton--Keane counting.  All of
`U`, connected or not, is replaced by one vertex.  Exterior vertices and edges
are unchanged, and each original adjacency from `U` to the exterior becomes an
incident edge at the contracted vertex.  No edge is required to be a bridge.
-/

open scoped Classical
open Set
open CurvatureVariance.Infra.Percolation

namespace FK.BurtonKeane.BoxComponentContraction

open FK.BurtonKeane
open FK.BurtonKeane.SeparatingSpanningTree

universe u
variable {V : Type u} {G : SimpleGraph V} {U : Set V}

/-- Vertices strictly outside a box. -/
abbrev Exterior (U : Set V) := {v : V // v ∉ U}

/-- Collapse a vertex to the distinguished vertex iff it belongs to `U`. -/
noncomputable def collapse (U : Set V) (v : V) : Option (Exterior U) :=
  if hv : v ∈ U then none else some ⟨v, hv⟩

/-- Contract all of `U` to `none`, preserving the exterior graph and all
box-to-exterior adjacencies.  Internal adjacencies become irrelevant. -/
def contractBox (G : SimpleGraph V) (U : Set V) :
    SimpleGraph (Option (Exterior U)) where
  Adj x y := match x, y with
    | none, none => False
    | none, some y => ∃ u ∈ U, G.Adj u y.1
    | some x, none => ∃ u ∈ U, G.Adj x.1 u
    | some x, some y => G.Adj x.1 y.1
  symm := ⟨by
    rintro (_ | x) (_ | y) h
    · exact h.elim
    · obtain ⟨u, hu, hadj⟩ := h
      exact ⟨u, hu, hadj.symm⟩
    · obtain ⟨u, hu, hadj⟩ := h
      exact ⟨u, hu, hadj.symm⟩
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | x) h
    · exact h.elim
    · exact G.loopless.irrefl x.1 h⟩

@[simp] lemma contractBox_adj_none_none :
    ¬ (contractBox G U).Adj none none := id

@[simp] lemma contractBox_adj_none_some {y : Exterior U} :
    (contractBox G U).Adj none (some y) ↔ ∃ u ∈ U, G.Adj u y.1 := Iff.rfl

@[simp] lemma contractBox_adj_some_none {x : Exterior U} :
    (contractBox G U).Adj (some x) none ↔ ∃ u ∈ U, G.Adj x.1 u := Iff.rfl

@[simp] lemma contractBox_adj_some_some {x y : Exterior U} :
    (contractBox G U).Adj (some x) (some y) ↔ G.Adj x.1 y.1 := Iff.rfl

@[simp] lemma collapse_of_mem {v : V} (hv : v ∈ U) :
    collapse U v = none := by simp [collapse, hv]

@[simp] lemma collapse_of_not_mem {v : V} (hv : v ∉ U) :
    collapse U v = some ⟨v, hv⟩ := by simp [collapse, hv]

/-- One original adjacency joins the two collapsed images in the reachability
relation.  If both endpoints lie in `U`, their images are already equal. -/
lemma reachable_collapse_of_adj {u v : V} (huv : G.Adj u v) :
    (contractBox G U).Reachable (collapse U u) (collapse U v) := by
  by_cases hu : u ∈ U
  · by_cases hv : v ∈ U
    · simp [collapse_of_mem hu, collapse_of_mem hv]
    · rw [collapse_of_mem hu, collapse_of_not_mem hv]
      exact (show (contractBox G U).Adj none (some ⟨v, hv⟩) from
        ⟨u, hu, huv⟩).reachable
  · by_cases hv : v ∈ U
    · rw [collapse_of_not_mem hu, collapse_of_mem hv]
      exact (show (contractBox G U).Adj (some ⟨u, hu⟩) none from
        ⟨v, hv, huv⟩).reachable
    · rw [collapse_of_not_mem hu, collapse_of_not_mem hv]
      exact (show (contractBox G U).Adj (some ⟨u, hu⟩) (some ⟨v, hv⟩) from
        huv).reachable

/-- Original reachability implies reachability after arbitrary box
contraction, including when the box is disconnected. -/
lemma reachable_collapse {u v : V} (huv : G.Reachable u v) :
    (contractBox G U).Reachable (collapse U u) (collapse U v) := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons a b c hab q ih =>
      exact (reachable_collapse_of_adj (G := G) (U := U) hab).trans ih

/-- Contraction of a preconnected graph with a nonempty box is preconnected.
The disconnectedness of `U` is immaterial because all its vertices have the
same image. -/
theorem preconnected_contractBox (hG : G.Preconnected) (hU : U.Nonempty) :
    (contractBox G U).Preconnected := by
  obtain ⟨u₀, hu₀⟩ := hU
  let repr : Option (Exterior U) → V
    | none => u₀
    | some v => v.1
  have hrepr (x : Option (Exterior U)) : collapse U (repr x) = x := by
    cases x with
    | none => exact collapse_of_mem hu₀
    | some v => exact collapse_of_not_mem v.2
  intro x y
  rw [← hrepr x, ← hrepr y]
  exact reachable_collapse (G := G) (U := U) (hG _ _)

/-- The same contraction on a connected graph is connected. -/
theorem connected_contractBox (hG : G.Connected) (hU : U.Nonempty) :
    (contractBox G U).Connected := by
  haveI : Nonempty (Option (Exterior U)) := ⟨none⟩
  exact ⟨preconnected_contractBox hG.preconnected hU⟩

/-- Existence of an original walk whose darts avoid every edge incident to
`U`.  The start and end are normally exterior vertices. -/
def IncidenceAvoids (G : SimpleGraph V) (U : Set V) (a b : V) : Prop :=
  ∃ p : G.Walk a b, ∀ d ∈ p.darts, d.edge ∉ incidence G U

/-- Lift a contracted walk avoiding the contracted vertex to an original walk
avoiding the whole incidence set.  This is the key exterior-component step. -/
lemma exists_incidenceAvoids_of_contract_walk :
    ∀ {x y : Option (Exterior U)} (p : (contractBox G U).Walk x y),
      none ∉ p.support → ∀ a : Exterior U, x = some a →
      ∃ b : Exterior U, y = some b ∧ IncidenceAvoids G U a.1 b.1 := by
  intro x y p
  induction p with
  | nil =>
      intro _ a ha
      exact ⟨a, ha, SimpleGraph.Walk.nil, by simp⟩
  | @cons x z y hxz q ih =>
      intro hp a ha
      subst x
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hp
      have hz : z ≠ none := by
        intro hz
        apply hp.2
        rw [← hz]
        exact q.start_mem_support
      cases z with
      | none => exact (hz rfl).elim
      | some c =>
          obtain ⟨b, hy, q', hq'⟩ := ih hp.2 c rfl
          have hxz' : G.Adj a.1 c.1 := hxz
          refine ⟨b, hy, SimpleGraph.Walk.cons hxz' q', ?_⟩
          intro d hd
          rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
          rcases hd with rfl | hd
          · exact not_mem_incidence a.2 c.2
          · exact hq' d hd

/-- An original incidence-avoiding walk from an exterior vertex maps to a
contracted walk avoiding `none`. -/
lemma contract_walk_of_original :
    ∀ {a b : V} (p : G.Walk a b),
      (∀ d ∈ p.darts, d.edge ∉ incidence G U) → ∀ ha : a ∉ U,
      ∃ b' : Exterior U, b = b'.1 ∧
        ∃ p' : (contractBox G U).Walk (some ⟨a, ha⟩) (some b'),
          none ∉ p'.support := by
  intro a b p
  induction p with
  | nil =>
      intro _ ha
      exact ⟨⟨_, ha⟩, rfl, SimpleGraph.Walk.nil, by simp⟩
  | @cons a b c hab q ih =>
      intro hp ha
      have hhead : s(a, b) ∉ incidence G U := hp ⟨(a, b), hab⟩ (by simp)
      have hq : ∀ d ∈ q.darts, d.edge ∉ incidence G U := by
        intro d hd
        exact hp d (by simp [hd])
      have hb : b ∉ U := by
        intro hb
        exact hhead ⟨hab, b, hb, by simp⟩
      obtain ⟨c', hc, q', hq'⟩ := ih hq hb
      have hab' : (contractBox G U).Adj (some ⟨a, ha⟩) (some ⟨b, hb⟩) := hab
      refine ⟨c', hc, SimpleGraph.Walk.cons hab' q', ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
      exact ⟨by simp, hq'⟩

/-- Center-avoiding connection after contraction is exactly as strong as
incidence-avoiding exterior connection before contraction. -/
theorem incidenceAvoids_iff_avoids_contractBox {a b : Exterior U} :
    IncidenceAvoids G U a.1 b.1 ↔
      Avoids (contractBox G U) none (some a) (some b) := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨b', hb, p', hp'⟩ := contract_walk_of_original p hp a.2
    have hab : b' = b := Subtype.ext hb.symm
    subst b'
    exact ⟨p', hp'⟩
  · rintro ⟨p, hp⟩
    obtain ⟨b', hb, q, hq⟩ := exists_incidenceAvoids_of_contract_walk p hp a rfl
    cases hb
    exact ⟨q, hq⟩

/-- Incidence avoidance in the actual open-edge graph is the project's actual
open connection outside the box incidence set. -/
theorem incidenceAvoids_openGraph_iff (ω : G.edgeSet → Bool) {a b : V} :
    IncidenceAvoids (openGraph G (openSet ω)) U a b ↔
      OpenConnected G ω (Set.univ \ incidence G U) a b := by
  constructor
  · rintro ⟨p, hp⟩
    induction p with
    | nil => exact OpenConnected.refl _ _ _
    | @cons a b c hab q ih =>
        have hhead : s(a, b) ∉ incidence (openGraph G (openSet ω)) U :=
          hp ⟨(a, b), hab⟩ (by simp)
        have hq : ∀ d ∈ q.darts,
            d.edge ∉ incidence (openGraph G (openSet ω)) U := by
          intro d hd
          exact hp d (by simp [hd])
        have hadjOpen : (openGraph G (openSet ω)).Adj a b := hab
        rw [openGraph, SimpleGraph.fromEdgeSet_adj] at hab
        obtain ⟨⟨e, he, hee⟩, -⟩ := hab
        have hG : G.Adj a b := by
          have h := e.2
          rw [hee] at h
          exact h
        have hω : ω ⟨s(a, b), hG⟩ = true := by
          have heq : e = ⟨s(a, b), hG⟩ := Subtype.ext hee
          subst e
          exact he
        have hnotG : s(a, b) ∉ incidence G U := by
          intro hi
          exact hhead ⟨hadjOpen, hi.2⟩
        have hmem : s(a, b) ∈ Set.univ \ incidence G U :=
          ⟨Set.mem_univ _, hnotG⟩
        exact (OpenConnected.of_adj hG hmem hω).trans (ih hq)
  · rintro ⟨p, hp⟩
    induction p with
    | nil => exact ⟨SimpleGraph.Walk.nil, by simp⟩
    | @cons a b c hab q ih =>
        rw [isOpenIn_cons] at hp
        have hadjOpen : (openGraph G (openSet ω)).Adj a b := by
          rw [openGraph, SimpleGraph.fromEdgeSet_adj]
          exact ⟨⟨⟨s(a, b), hab⟩, hp.1.2, rfl⟩, hab.ne⟩
        refine ⟨SimpleGraph.Walk.cons hadjOpen (ih hp.2).choose, ?_⟩
        intro d hd
        rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
        rcases hd with rfl | hd
        · intro hi
          exact hp.1.1.2 ⟨hab, hi.2⟩
        · exact (ih hp.2).choose_spec d hd

/-- Reverse an open connection without changing its permitted edge set. -/
lemma openConnected_reverse {ω : G.edgeSet → Bool} {A : Set (Sym2 V)} {a b : V}
    (h : OpenConnected G ω A a b) : OpenConnected G ω A b a := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, isOpenIn_reverse p hp⟩

/-- An open last-exit attachment from a box to a designated exterior root. -/
structure OpenAttachment (G : SimpleGraph V) (ω : G.edgeSet → Bool)
    (U : Set V) (r : V) where
  stem : Exterior U
  parent : V
  parent_mem : parent ∈ U
  adj : G.Adj parent stem.1
  adj_open : ω ⟨s(parent, stem.1), adj⟩ = true
  conn : OpenConnected G ω (Set.univ \ incidence G U) stem.1 r

namespace OpenAttachment

variable {ω : G.edgeSet → Bool} {r : V}

/-- The attachment edge belongs to the actual open-edge graph. -/
lemma openGraph_adj (B : OpenAttachment G ω U r) :
    (openGraph G (openSet ω)).Adj B.parent B.stem.1 := by
  rw [openGraph, SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨⟨s(B.parent, B.stem.1), B.adj⟩, B.adj_open, rfl⟩, B.adj.ne⟩

end OpenAttachment

/-- If two exterior roots are connected openly but not after deleting the box
incidence set, an original path must visit the box.  Its last exit gives an
open attachment with an incidence-avoiding suffix to the first root. -/
theorem exists_openAttachment_of_separated_connection
    {ω : G.edgeSet → Bool} {r s : V} (hr : r ∉ U)
    (hsep : ¬ OpenConnected G ω (Set.univ \ incidence G U) r s)
    (hconn : OpenConnected G ω Set.univ r s) :
    Nonempty (OpenAttachment G ω U r) := by
  obtain ⟨p, hp⟩ := hconn
  have hvisit : ∃ u ∈ U, u ∈ p.support := by
    by_contra hn
    push Not at hn
    apply hsep
    refine ⟨p, ?_⟩
    intro d hd
    have hd' := hp d hd
    have hfst : d.fst ∉ U := by
      intro hU
      exact hn _ hU (p.dart_fst_mem_support_of_mem_darts hd)
    have hsnd : d.snd ∉ U := by
      intro hU
      exact hn _ hU (p.dart_snd_mem_support_of_mem_darts hd)
    exact ⟨⟨Set.mem_univ _, not_mem_incidence hfst hsnd⟩, hd'.2⟩
  obtain ⟨u, huU, hup⟩ := hvisit
  let q := (p.takeUntil u hup).reverse
  have hq : IsOpenIn ω Set.univ q :=
    isOpenIn_reverse _ (isOpenIn_takeUntil p hp hup)
  obtain ⟨a, haU, q₀, hq₀, htail⟩ :=
    exists_lastIncidenceSuffix q hq huU hr
  have hne : a ≠ r := by
    intro har
    exact hr (har ▸ haU)
  obtain ⟨b, hab, tail, rfl⟩ := q₀.exists_eq_cons_of_ne hne
  have hb : b ∉ U := by
    apply htail b
    simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
    exact tail.start_mem_support
  have htail' : ∀ x ∈ tail.support, x ∉ U := by
    simpa only [SimpleGraph.Walk.support_cons, List.tail_cons] using htail
  have hopen : IsOpenIn ω Set.univ (SimpleGraph.Walk.cons hab tail) := hq₀
  rw [isOpenIn_cons] at hopen
  have htailAvoid : IsOpenIn ω (Set.univ \ incidence G U) tail :=
    isOpenIn_avoidIncidence_of_tail tail hopen.2 hb
      (fun x hx => htail' x (List.mem_of_mem_tail hx))
  exact ⟨{
    stem := ⟨b, hb⟩
    parent := a
    parent_mem := haU
    adj := hab
    adj_open := hopen.1.2
    conn := ⟨tail, htailAvoid⟩ }⟩

/-- The vertex-cut transport needs only reachability from the cut vertex, not
global connectedness of the spanning subgraph. -/
lemma exists_adj_avoids_of_reachable {H K : SimpleGraph V} (hKH : K ≤ H)
    (x a : V) (hreach : ∀ {y : V}, H.Reachable x y → K.Reachable x y)
    (hxa : H.Adj x a) :
    ∃ u : V, K.Adj x u ∧ Avoids H x u a := by
  obtain ⟨w⟩ := hreach hxa.reachable
  let p := w.toPath
  obtain ⟨u, hu, q, hq⟩ := p.1.exists_eq_cons_of_ne hxa.ne
  have hxq : x ∉ q.support := by
    have hn := p.2.support_nodup
    rw [hq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hn
    exact hn.1
  refine ⟨u, hu, q.map (SimpleGraph.Hom.ofLE hKH), ?_⟩
  rw [SimpleGraph.Walk.support_map]
  simpa only [List.mem_map, SimpleGraph.Hom.ofLE_apply, exists_eq_right] using hxq

/-- Reachability-preserving subgraphs retain degree three at a genuine
three-way vertex cut. -/
theorem three_le_degree_of_three_separated_neighbours_of_reachable
    {H K : SimpleGraph V} [DecidableEq V] [K.LocallyFinite]
    (hKH : K ≤ H) {x a b c : V}
    (hreach : ∀ {y : V}, H.Reachable x y → K.Reachable x y)
    (ha : H.Adj x a) (hb : H.Adj x b) (hc : H.Adj x c)
    (hab : ¬ Avoids H x a b) (hac : ¬ Avoids H x a c)
    (hbc : ¬ Avoids H x b c) : 3 ≤ K.degree x := by
  obtain ⟨a', ha', ha'a⟩ := exists_adj_avoids_of_reachable hKH x a hreach ha
  obtain ⟨b', hb', hb'b⟩ := exists_adj_avoids_of_reachable hKH x b hreach hb
  obtain ⟨c', hc', hc'c⟩ := exists_adj_avoids_of_reachable hKH x c hreach hc
  have hab' : a' ≠ b' := by
    intro h
    subst b'
    exact hab (ha'a.symm.trans hb'b)
  have hac' : a' ≠ c' := by
    intro h
    subst c'
    exact hac (ha'a.symm.trans hc'c)
  have hbc' : b' ≠ c' := by
    intro h
    subst c'
    exact hbc (hb'b.symm.trans hc'c)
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
  simpa [hab', hac', hbc'] using hcard

/-- Three pairwise separated exterior attachments force degree at least three
at the contracted vertex in every reachability-preserving subgraph. -/
theorem three_le_degree_of_contractBox_of_reachable
    {T : SimpleGraph (Option (Exterior U))} [DecidableEq V] [T.LocallyFinite]
    (hTG : T ≤ contractBox G U)
    (hreach : ∀ {y : Option (Exterior U)},
      (contractBox G U).Reachable none y → T.Reachable none y)
    {a b c : Exterior U} {u₀ u₁ u₂ : V}
    (hu₀ : u₀ ∈ U) (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U)
    (ha : G.Adj u₀ a.1) (hb : G.Adj u₁ b.1) (hc : G.Adj u₂ c.1)
    (hab : ¬ IncidenceAvoids G U a.1 b.1)
    (hac : ¬ IncidenceAvoids G U a.1 c.1)
    (hbc : ¬ IncidenceAvoids G U b.1 c.1) : 3 ≤ T.degree none := by
  apply three_le_degree_of_three_separated_neighbours_of_reachable
    hTG hreach (x := none) (a := some a) (b := some b) (c := some c)
  · exact ⟨u₀, hu₀, ha⟩
  · exact ⟨u₁, hu₁, hb⟩
  · exact ⟨u₂, hu₂, hc⟩
  · exact fun h => hab (incidenceAvoids_iff_avoids_contractBox.mpr h)
  · exact fun h => hac (incidenceAvoids_iff_avoids_contractBox.mpr h)
  · exact fun h => hbc (incidenceAvoids_iff_avoids_contractBox.mpr h)

/-- Three pairwise separated exterior attachments force degree at least three
at the contracted vertex in every connected spanning subgraph.  Cycles in the
original graph and disconnected boxes are permitted. -/
theorem three_le_degree_of_contractBox
    {T : SimpleGraph (Option (Exterior U))} [DecidableEq V] [T.LocallyFinite]
    (hTG : T ≤ contractBox G U) (hT : T.Preconnected)
    {a b c : Exterior U} {u₀ u₁ u₂ : V}
    (hu₀ : u₀ ∈ U) (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U)
    (ha : G.Adj u₀ a.1) (hb : G.Adj u₁ b.1) (hc : G.Adj u₂ c.1)
    (hab : ¬ IncidenceAvoids G U a.1 b.1)
    (hac : ¬ IncidenceAvoids G U a.1 c.1)
    (hbc : ¬ IncidenceAvoids G U b.1 c.1) : 3 ≤ T.degree none := by
  apply three_le_degree_of_contractBox_of_reachable hTG
    (fun {y} _ => hT none y)
    (a := a) (b := b) (c := c) (u₀ := u₀) (u₁ := u₁) (u₂ := u₂)
  · exact hu₀
  · exact hu₁
  · exact hu₂
  · exact ha
  · exact hb
  · exact hc
  · exact hab
  · exact hac
  · exact hbc

/-- A genuine trifurcation box becomes a degree-at-least-three vertex after
contraction, in every subgraph preserving reachability from that vertex in the
actual open graph.  The proof constructs its three open last-exit attachments
from the box witnesses; no attachment or bridge premise is assumed. -/
theorem three_le_degree_openContract_of_trifurcationBoxAt_of_reachable
    {ω : G.edgeSet → Bool} {T : SimpleGraph (Option (Exterior U))}
    [DecidableEq V] [T.LocallyFinite]
    (hTG : T ≤ contractBox (openGraph G (openSet ω)) U)
    (hreach : ∀ {y : Option (Exterior U)},
      (contractBox (openGraph G (openSet ω)) U).Reachable none y → T.Reachable none y)
    (htri : BoxTrifurcation.TrifurcationBoxAt G ω U) : 3 ≤ T.degree none := by
  obtain ⟨hU, r₀, r₁, r₂, hi₀, hi₁, hi₂, h₀₁, h₀₂, h₁₂, hc₀₁, hc₀₂⟩ := htri
  have hr₀ : r₀ ∉ U := not_mem_of_infinite_clusterAvoid_incidence hU hi₀
  have hr₁ : r₁ ∉ U := not_mem_of_infinite_clusterAvoid_incidence hU hi₁
  have hr₂ : r₂ ∉ U := not_mem_of_infinite_clusterAvoid_incidence hU hi₂
  let A₀ : OpenAttachment G ω U r₀ :=
    (exists_openAttachment_of_separated_connection hr₀ h₀₁ hc₀₁).some
  let A₁ : OpenAttachment G ω U r₁ :=
    (exists_openAttachment_of_separated_connection hr₁
      (fun h => h₀₁ (openConnected_reverse h)) (openConnected_reverse hc₀₁)).some
  let A₂ : OpenAttachment G ω U r₂ :=
    (exists_openAttachment_of_separated_connection hr₂
      (fun h => h₀₂ (openConnected_reverse h)) (openConnected_reverse hc₀₂)).some
  apply three_le_degree_of_contractBox_of_reachable hTG hreach
    (a := A₀.stem) (b := A₁.stem) (c := A₂.stem)
    (u₀ := A₀.parent) (u₁ := A₁.parent) (u₂ := A₂.parent)
  · exact A₀.parent_mem
  · exact A₁.parent_mem
  · exact A₂.parent_mem
  · exact A₀.openGraph_adj
  · exact A₁.openGraph_adj
  · exact A₂.openGraph_adj
  · intro hav
    apply h₀₁
    have hst : OpenConnected G ω (Set.univ \ incidence G U)
        A₀.stem.1 A₁.stem.1 := (incidenceAvoids_openGraph_iff ω).mp hav
    exact (openConnected_reverse A₀.conn).trans (hst.trans A₁.conn)
  · intro hav
    apply h₀₂
    have hst : OpenConnected G ω (Set.univ \ incidence G U)
        A₀.stem.1 A₂.stem.1 := (incidenceAvoids_openGraph_iff ω).mp hav
    exact (openConnected_reverse A₀.conn).trans (hst.trans A₂.conn)
  · intro hav
    apply h₁₂
    have hst : OpenConnected G ω (Set.univ \ incidence G U)
        A₁.stem.1 A₂.stem.1 := (incidenceAvoids_openGraph_iff ω).mp hav
    exact (openConnected_reverse A₁.conn).trans (hst.trans A₂.conn)

/-- Connected-spanning-subgraph form of the actual trifurcation theorem. -/
theorem three_le_degree_openContract_of_trifurcationBoxAt
    {ω : G.edgeSet → Bool} {T : SimpleGraph (Option (Exterior U))}
    [DecidableEq V] [T.LocallyFinite]
    (hTG : T ≤ contractBox (openGraph G (openSet ω)) U) (hT : T.Preconnected)
    (htri : BoxTrifurcation.TrifurcationBoxAt G ω U) : 3 ≤ T.degree none :=
  three_le_degree_openContract_of_trifurcationBoxAt_of_reachable hTG
    (fun {y} _ => hT none y) htri

/-- The actual open graph is a spanning subgraph of its ambient graph. -/
lemma openGraph_le_ambient (ω : G.edgeSet → Bool) :
    openGraph G (openSet ω) ≤ G := by
  intro x y hxy
  rw [openGraph, SimpleGraph.fromEdgeSet_adj] at hxy
  obtain ⟨⟨e, -, hee⟩, -⟩ := hxy
  have h := e.2
  rw [hee] at h
  exact h

/-- A spanning subgraph of a locally finite graph is locally finite. -/
@[instance_reducible] noncomputable def locallyFinite_of_le
    {H K : SimpleGraph V} [H.LocallyFinite] (hKH : K ≤ H) : K.LocallyFinite := by
  intro v
  apply Set.Finite.fintype
  exact (Set.toFinite (H.neighborSet v)).subset (fun w hw => hKH hw)

/-- Contracting a finite box in a locally finite graph has finite neighbour
sets.  At the contracted vertex they are covered by the finite union of the
original neighbour sets of box vertices; at an exterior vertex they are covered
by one optional copy of its original neighbour set. -/
lemma finite_neighborSet_contractBox [G.LocallyFinite] (hU : U.Finite)
    (x : Option (Exterior U)) : ((contractBox G U).neighborSet x).Finite := by
  classical
  letI := hU.fintype
  cases x with
  | none =>
      let f : (Σ u : U, G.neighborSet u.1) → Option (Exterior U) := fun z =>
        if hz : z.2.1 ∈ U then none else some ⟨z.2.1, hz⟩
      apply (Set.finite_range f).subset
      intro y hy
      change (contractBox G U).Adj none y at hy
      cases y with
      | none => exact hy.elim
      | some y =>
          obtain ⟨u, huU, hadj⟩ := hy
          refine ⟨⟨⟨u, huU⟩, ⟨y.1, hadj⟩⟩, ?_⟩
          simp [f, y.2]
  | some x =>
      let f : Option (G.neighborSet x.1) → Option (Exterior U)
        | none => none
        | some y => if hy : y.1 ∈ U then none else some ⟨y.1, hy⟩
      apply (Set.finite_range f).subset
      intro y hy
      change (contractBox G U).Adj (some x) y at hy
      cases y with
      | none => exact ⟨none, rfl⟩
      | some y =>
          have hadj : G.Adj x.1 y.1 := hy
          refine ⟨some ⟨y.1, hadj⟩, ?_⟩
          simp [f, y.2]

/-- Local finiteness of a finite-box contraction. -/
@[instance_reducible] noncomputable def locallyFiniteContractBox [G.LocallyFinite]
    (hU : U.Finite) :
    (contractBox G U).LocallyFinite := fun x =>
  (finite_neighborSet_contractBox hU x).fintype

/-- A genuine trifurcation box retains degree at least three in an explicitly
constructed acyclic spanning forest of the contracted actual open graph.  The
forest has exactly the same reachability relation, so arbitrary disconnected
exterior configurations are retained rather than discarded. -/
theorem exists_forest_openContract_of_trifurcationBoxAt
    {ω : G.edgeSet → Bool} [G.LocallyFinite] [DecidableEq V]
    (htri : BoxTrifurcation.TrifurcationBoxAt G ω U) :
    ∃ (F : SimpleGraph (Option (Exterior U))) (_ : F.LocallyFinite),
      F ≤ contractBox (openGraph G (openSet ω)) U ∧ F.IsAcyclic ∧
      F.Reachable = (contractBox (openGraph G (openSet ω)) U).Reachable ∧
      3 ≤ F.degree none := by
  classical
  have hU : U.Finite := htri.1
  letI : (openGraph G (openSet ω)).LocallyFinite :=
    locallyFinite_of_le (openGraph_le_ambient ω)
  letI : (contractBox (openGraph G (openSet ω)) U).LocallyFinite :=
    locallyFiniteContractBox hU
  obtain ⟨F, hFle, hFacyc, hFreach⟩ :=
    (contractBox (openGraph G (openSet ω)) U).exists_isAcyclic_reachable_eq_le
  haveI : F.LocallyFinite := locallyFinite_of_le hFle
  refine ⟨F, inferInstance, hFle, hFacyc, hFreach, ?_⟩
  apply three_le_degree_openContract_of_trifurcationBoxAt_of_reachable
    hFle ?_ htri
  intro y hy
  simpa only [hFreach] using hy

end FK.BurtonKeane.BoxComponentContraction

/-! ## Numbered statement and axiom audit -/

-- 01
#check @FK.BurtonKeane.BoxComponentContraction.contractBox
#print axioms FK.BurtonKeane.BoxComponentContraction.contractBox
-- 02
#check @FK.BurtonKeane.BoxComponentContraction.collapse
#print axioms FK.BurtonKeane.BoxComponentContraction.collapse
-- 03
#check @FK.BurtonKeane.BoxComponentContraction.reachable_collapse_of_adj
#print axioms FK.BurtonKeane.BoxComponentContraction.reachable_collapse_of_adj
-- 04
#check @FK.BurtonKeane.BoxComponentContraction.reachable_collapse
#print axioms FK.BurtonKeane.BoxComponentContraction.reachable_collapse
-- 05
#check @FK.BurtonKeane.BoxComponentContraction.preconnected_contractBox
#print axioms FK.BurtonKeane.BoxComponentContraction.preconnected_contractBox
-- 06
#check @FK.BurtonKeane.BoxComponentContraction.connected_contractBox
#print axioms FK.BurtonKeane.BoxComponentContraction.connected_contractBox
-- 07
#check @FK.BurtonKeane.BoxComponentContraction.IncidenceAvoids
#print axioms FK.BurtonKeane.BoxComponentContraction.IncidenceAvoids
-- 08
#check @FK.BurtonKeane.BoxComponentContraction.exists_incidenceAvoids_of_contract_walk
#print axioms FK.BurtonKeane.BoxComponentContraction.exists_incidenceAvoids_of_contract_walk
-- 09
#check @FK.BurtonKeane.BoxComponentContraction.contract_walk_of_original
#print axioms FK.BurtonKeane.BoxComponentContraction.contract_walk_of_original
-- 10
#check @FK.BurtonKeane.BoxComponentContraction.incidenceAvoids_iff_avoids_contractBox
#print axioms FK.BurtonKeane.BoxComponentContraction.incidenceAvoids_iff_avoids_contractBox
-- 11
#check @FK.BurtonKeane.BoxComponentContraction.incidenceAvoids_openGraph_iff
#print axioms FK.BurtonKeane.BoxComponentContraction.incidenceAvoids_openGraph_iff
-- 12
#check @FK.BurtonKeane.BoxComponentContraction.openConnected_reverse
#print axioms FK.BurtonKeane.BoxComponentContraction.openConnected_reverse
-- 13
#check @FK.BurtonKeane.BoxComponentContraction.OpenAttachment
#print axioms FK.BurtonKeane.BoxComponentContraction.OpenAttachment
-- 14
#check @FK.BurtonKeane.BoxComponentContraction.OpenAttachment.openGraph_adj
#print axioms FK.BurtonKeane.BoxComponentContraction.OpenAttachment.openGraph_adj
-- 15
#check @FK.BurtonKeane.BoxComponentContraction.exists_openAttachment_of_separated_connection
#print axioms FK.BurtonKeane.BoxComponentContraction.exists_openAttachment_of_separated_connection
-- 16
#check @FK.BurtonKeane.BoxComponentContraction.exists_adj_avoids_of_reachable
#print axioms FK.BurtonKeane.BoxComponentContraction.exists_adj_avoids_of_reachable
-- 17
#check @FK.BurtonKeane.BoxComponentContraction.three_le_degree_of_three_separated_neighbours_of_reachable
#print axioms FK.BurtonKeane.BoxComponentContraction.three_le_degree_of_three_separated_neighbours_of_reachable
-- 18
#check @FK.BurtonKeane.BoxComponentContraction.three_le_degree_of_contractBox_of_reachable
#print axioms FK.BurtonKeane.BoxComponentContraction.three_le_degree_of_contractBox_of_reachable
-- 19
#check @FK.BurtonKeane.BoxComponentContraction.three_le_degree_of_contractBox
#print axioms FK.BurtonKeane.BoxComponentContraction.three_le_degree_of_contractBox
-- 20
#check @FK.BurtonKeane.BoxComponentContraction.three_le_degree_openContract_of_trifurcationBoxAt_of_reachable
#print axioms FK.BurtonKeane.BoxComponentContraction.three_le_degree_openContract_of_trifurcationBoxAt_of_reachable
-- 21
#check @FK.BurtonKeane.BoxComponentContraction.three_le_degree_openContract_of_trifurcationBoxAt
#print axioms FK.BurtonKeane.BoxComponentContraction.three_le_degree_openContract_of_trifurcationBoxAt
-- 22
#check @FK.BurtonKeane.BoxComponentContraction.openGraph_le_ambient
#print axioms FK.BurtonKeane.BoxComponentContraction.openGraph_le_ambient
-- 23
#check @FK.BurtonKeane.BoxComponentContraction.locallyFinite_of_le
#print axioms FK.BurtonKeane.BoxComponentContraction.locallyFinite_of_le
-- 24
#check @FK.BurtonKeane.BoxComponentContraction.finite_neighborSet_contractBox
#print axioms FK.BurtonKeane.BoxComponentContraction.finite_neighborSet_contractBox
-- 25
#check @FK.BurtonKeane.BoxComponentContraction.locallyFiniteContractBox
#print axioms FK.BurtonKeane.BoxComponentContraction.locallyFiniteContractBox
-- 26
#check @FK.BurtonKeane.BoxComponentContraction.exists_forest_openContract_of_trifurcationBoxAt
#print axioms FK.BurtonKeane.BoxComponentContraction.exists_forest_openContract_of_trifurcationBoxAt
