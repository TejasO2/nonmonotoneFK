import FK.ForestMarkedCount

/-!
# Genuine vertex separation is preserved by connected spanning subgraphs

Three neighbours lying in pairwise distinct components after deleting a vertex
force three distinct incident edges in every connected spanning subgraph.  The
argument only follows a simple path from the centre and takes its first dart.
It does not assume that those edges are bridges, nor that all neighbours of a
vertex have degree at least three in an arbitrary forest.
-/

open scoped Classical BigOperators
open Finset

namespace FK.BurtonKeane.SeparatingSpanningTree

universe u

variable {V : Type u}

/-- There is a walk from `u` to `v` whose entire support avoids `x`. -/
def Avoids (G : SimpleGraph V) (x u v : V) : Prop :=
  ∃ p : G.Walk u v, x ∉ p.support

/-- Inverse and concatenated avoiding walks. -/
lemma Avoids.symm {G : SimpleGraph V} {x u v : V}
    (h : Avoids G x u v) : Avoids G x v u := by
  rcases h with ⟨p, hp⟩
  exact ⟨p.reverse, by simpa using hp⟩

lemma Avoids.trans {G : SimpleGraph V} {x u v w : V}
    (huv : Avoids G x u v) (hvw : Avoids G x v w) : Avoids G x u w := by
  rcases huv with ⟨p, hp⟩
  rcases hvw with ⟨q, hq⟩
  refine ⟨p.append q, ?_⟩
  intro hx
  rw [SimpleGraph.Walk.support_append] at hx
  rcases List.mem_append.mp hx with hxp | hxq
  · exact hp hxp
  · exact hq (List.mem_of_mem_tail hxq)

/-- A connected spanning subgraph has a neighbour of the centre leading to any
original neighbour through a centre-avoiding walk in the original graph. -/
lemma exists_adj_avoids {G T : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.Preconnected) (x a : V) (hxa : G.Adj x a) :
    ∃ u : V, T.Adj x u ∧ Avoids G x u a := by
  obtain ⟨w⟩ := hT x a
  let p := w.toPath
  obtain ⟨u, hu, q, hq⟩ := p.1.exists_eq_cons_of_ne hxa.ne
  have hxq : x ∉ q.support := by
    have hn := p.2.support_nodup
    rw [hq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hn
    exact hn.1
  refine ⟨u, hu, q.map (SimpleGraph.Hom.ofLE hTG), ?_⟩
  rw [SimpleGraph.Walk.support_map]
  simpa only [List.mem_map, SimpleGraph.Hom.ofLE_apply, exists_eq_right] using hxq

private lemma three_le_degree_of_three_distinct {G : SimpleGraph V}
    [DecidableEq V] [G.LocallyFinite] (x a b c : V)
    (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ G.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp only [SimpleGraph.mem_neighborFinset]
    · exact ha
    · exact hb
    · exact hc
  have hcard := Finset.card_le_card hsub
  simpa [hab, hac, hbc] using hcard

/-- Three original neighbours pairwise separated by removal of `x` yield degree
at least three in every connected spanning subgraph, cyclic graphs included.
This is a vertex-cut condition, not the insufficient three-ray arm condition. -/
theorem three_le_degree_of_three_separated_neighbours {G T : SimpleGraph V}
    [DecidableEq V] [T.LocallyFinite] (hTG : T ≤ G) (hT : T.Preconnected)
    {x a b c : V} (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c)
    (hab : ¬ Avoids G x a b) (hac : ¬ Avoids G x a c)
    (hbc : ¬ Avoids G x b c) : 3 ≤ T.degree x := by
  obtain ⟨a', ha', ha'a⟩ := exists_adj_avoids hTG hT x a ha
  obtain ⟨b', hb', hb'b⟩ := exists_adj_avoids hTG hT x b hb
  obtain ⟨c', hc', hc'c⟩ := exists_adj_avoids hTG hT x c hc
  apply three_le_degree_of_three_distinct (G := T) x a' b' c' ha' hb' hc'
  · intro h
    subst b'
    exact hab (ha'a.symm.trans hb'b)
  · intro h
    subst c'
    exact hac (ha'a.symm.trans hc'c)
  · intro h
    subst c'
    exact hbc (hb'b.symm.trans hc'c)

/-- Configurationwise marked-count bound with genuine vertex-separation inputs.
The supplied tree and its non-isolated/boundary bookkeeping remain explicit;
this theorem does not construct either of them. -/
theorem markedCount_le_of_spanningSubgraph
    {Ω : Type*} [MeasurableSpace Ω] [Fintype V] [Nonempty V] [DecidableEq V]
    (A : V → Set Ω) (G T : Ω → SimpleGraph V)
    [∀ ω, DecidableRel (T ω).Adj]
    (hTG : ∀ ω, T ω ≤ G ω) (hconn : ∀ ω, (T ω).Preconnected)
    (hT : ∀ ω, (T ω).IsAcyclic) (hpos : ∀ ω v, 0 < (T ω).degree v)
    (F B : Finset V) (hleaves : ∀ ω v, (T ω).degree v = 1 → v ∈ B)
    (hmarked : ∀ ω v, v ∈ F → ω ∈ A v →
      ∃ a b c : V, (G ω).Adj v a ∧ (G ω).Adj v b ∧ (G ω).Adj v c ∧
        ¬ Avoids (G ω) v a b ∧ ¬ Avoids (G ω) v a c ∧ ¬ Avoids (G ω) v b c)
    (ω : Ω) : Folner.markedCount A F ω ≤ B.card := by
  apply TreeCounting.markedCount_le_of_encounterForest A T hT hpos F B hleaves _ ω
  intro η v hv hmark
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := hmarked η v hv hmark
  exact three_le_degree_of_three_separated_neighbours (hTG η) (hconn η)
    ha hb hc hab hac hbc

end FK.BurtonKeane.SeparatingSpanningTree

#print axioms FK.BurtonKeane.SeparatingSpanningTree.exists_adj_avoids
#print axioms FK.BurtonKeane.SeparatingSpanningTree.three_le_degree_of_three_separated_neighbours
#print axioms FK.BurtonKeane.SeparatingSpanningTree.markedCount_le_of_spanningSubgraph
