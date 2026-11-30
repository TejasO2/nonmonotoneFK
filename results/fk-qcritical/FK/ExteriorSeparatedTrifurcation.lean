import FK.MultiCentreForestObstruction
import FK.InfiniteTriangleWithRays
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Exterior-separated one-edge trifurcations and simultaneous forests

The central-triangle obstruction shows that ordinary `ThreeWayArms` do not
supply a simultaneous encounter forest. This module isolates a stronger
one-edge exterior-separation hypothesis which does supply one: the three arms
are ambient bridges. Two such arms really are exterior-separated: every walk
between their other endpoints must pass through the centre.

The canonical subgraph consisting precisely of the ambient bridge edges is
acyclic and retains all bridge arms simultaneously. Thus any set of centres
carrying three bridge arms in a locally finite graph has a spanning forest of
degree at least three at every centre. This is a local graph-theoretic repair
only; it neither constructs bounded-radius Burton--Keane trifurcations in
percolation nor supplies the remaining Følner/invariance argument.
-/

open scoped Classical BigOperators
open Finset
open CurvatureVariance.Infra.Percolation

namespace FK.BurtonKeane.ExteriorSeparatedTrifurcation

universe u

variable {V : Type u}

/-- Three distinct one-edge arms at `y`, each of which is a bridge in the
ambient graph. The adjacency hypotheses rule out vacuous bridges on nonedges. -/
structure ThreeBridgeArms (G : SimpleGraph V) (y : V) : Type u where
  a : V
  b : V
  c : V
  adj_a : G.Adj y a
  adj_b : G.Adj y b
  adj_c : G.Adj y c
  bridge_a : G.IsBridge s(y, a)
  bridge_b : G.IsBridge s(y, b)
  bridge_c : G.IsBridge s(y, c)
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

/-- The spanning subgraph containing exactly the bridges of `G`. -/
def bridgeSubgraph (G : SimpleGraph V) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ G.IsBridge s(v, w)
  symm := ⟨by
    rintro v w ⟨hadj, hbridge⟩
    exact ⟨hadj.symm, by simpa only [Sym2.eq_swap] using hbridge⟩⟩
  loopless := ⟨by
    intro v hadj
    exact G.loopless.irrefl v hadj.1⟩

@[simp] theorem bridgeSubgraph_adj {G : SimpleGraph V} {v w : V} :
    (bridgeSubgraph G).Adj v w ↔ G.Adj v w ∧ G.IsBridge s(v, w) := Iff.rfl

theorem bridgeSubgraph_le (G : SimpleGraph V) : bridgeSubgraph G ≤ G :=
  fun _ _ h => h.1

/-- Local finiteness descends to the bridge subgraph by neighbour inclusion. -/
noncomputable instance locallyFiniteBridgeSubgraph (G : SimpleGraph V)
    [G.LocallyFinite] : (bridgeSubgraph G).LocallyFinite := by
  classical
  intro v
  apply Set.Finite.fintype
  exact (Set.toFinite (G.neighborSet v)).subset (fun w hw => hw.1)

/-- Every edge of the bridge subgraph is still a bridge in that subgraph;
consequently it is acyclic, with no finiteness or connectivity assumption. -/
theorem isAcyclic_bridgeSubgraph (G : SimpleGraph V) :
    (bridgeSubgraph G).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro v w hvw
  exact SimpleGraph.IsBridge.anti (bridgeSubgraph_le G) hvw.2

/-- Two distinct bridge arms at `y` are exterior-separated: every walk between
their exterior endpoints has `y` in its support. Otherwise the walk and the
second arm would give a `y`-to-`a` walk avoiding the bridge `s(y,a)`. -/
theorem mem_support_of_walk_of_isBridge {G : SimpleGraph V} {y a b : V}
    (hya : G.IsBridge s(y, a)) (hyb : G.Adj y b) (hab : a ≠ b)
    (p : G.Walk a b) : y ∈ p.support := by
  by_contra hy
  have hp : s(y, a) ∉ p.edges := by
    intro hmem
    exact hy (p.fst_mem_support_of_mem_edges hmem)
  have hne : s(y, a) ≠ s(y, b) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with h | h
    · exact hab h.2
    · exact hyb.ne h.1
  have hnotmem : s(y, a) ∉ (SimpleGraph.Walk.cons hyb p.reverse).edges := by
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_reverse,
      List.mem_cons, List.mem_reverse, not_or]
    exact ⟨hne, hp⟩
  exact hnotmem (SimpleGraph.isBridge_iff_forall_walk_mem_edges.mp hya _)

namespace ThreeBridgeArms

variable {G : SimpleGraph V} {y : V} (h : ThreeBridgeArms G y)

/-- The first two arms lie in different components after deleting the centre,
expressed without introducing a vertex-deleted graph. -/
theorem mem_support_ab (p : G.Walk h.a h.b) : y ∈ p.support :=
  mem_support_of_walk_of_isBridge h.bridge_a h.adj_b h.ab p

/-- The first and third arms are exterior-separated. -/
theorem mem_support_ac (p : G.Walk h.a h.c) : y ∈ p.support :=
  mem_support_of_walk_of_isBridge h.bridge_a h.adj_c h.ac p

/-- The last two arms are exterior-separated. -/
theorem mem_support_bc (p : G.Walk h.b h.c) : y ∈ p.support :=
  mem_support_of_walk_of_isBridge h.bridge_b h.adj_c h.bc p

/-- A three-bridge-arm centre has ordinary open three-way arms at scale one. -/
theorem threeWayArms (h : ThreeBridgeArms G y) :
    ThreeWayArms G (fun _ => true) y 1 := by
  exact MultiCentreObstruction.threeWayArms_one_of_adj
    h.adj_a h.adj_b h.adj_c h.ab h.ac h.bc

/-- On an acyclic ambient graph, every triple of distinct incident edges is a
three-bridge-arm witness.  The new hypothesis is not an extension of the old
one on arbitrary graphs: its bridge proviso is exactly what rules out long
exterior shortcuts around the arms. -/
def of_isAcyclic {y a b c : V} (hG : G.IsAcyclic)
    (hya : G.Adj y a) (hyb : G.Adj y b) (hyc : G.Adj y c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ThreeBridgeArms G y where
  a := a
  b := b
  c := c
  adj_a := hya
  adj_b := hyb
  adj_c := hyc
  bridge_a := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG hya
  bridge_b := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG hyb
  bridge_c := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG hyc
  ab := hab
  ac := hac
  bc := hbc

end ThreeBridgeArms

/-- The bridge forest has degree at least three at every three-bridge-arm
centre. Only local finiteness is required; the ambient vertex type and centre
set may be infinite. -/
theorem three_le_degree_bridgeSubgraph {G : SimpleGraph V} {y : V}
    [DecidableEq V] [G.LocallyFinite]
    (h : ThreeBridgeArms G y) : 3 ≤ (bridgeSubgraph G).degree y := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : ({h.a, h.b, h.c} : Finset V) ⊆
      (bridgeSubgraph G).neighborFinset y := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · rw [SimpleGraph.mem_neighborFinset]
      exact ⟨h.adj_a, h.bridge_a⟩
    · rw [SimpleGraph.mem_neighborFinset]
      exact ⟨h.adj_b, h.bridge_b⟩
    · rw [SimpleGraph.mem_neighborFinset]
      exact ⟨h.adj_c, h.bridge_c⟩
  have hcard := Finset.card_le_card hsub
  simpa [h.ab, h.ac, h.bc] using hcard

/-- **Simultaneous exterior-separated encounter forest.** All three-bridge-arm
centres keep degree at least three in one canonical acyclic spanning subgraph.
The centre set may be arbitrary; no selection or pruning depends on it. -/
theorem bridgeSubgraph_encounterForest [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite]
    (centres : Set V) (hcentres : ∀ y ∈ centres, ThreeBridgeArms G y) :
    bridgeSubgraph G ≤ G ∧ (bridgeSubgraph G).IsAcyclic ∧
      ∀ y ∈ centres, 3 ≤ (bridgeSubgraph G).degree y := by
  refine ⟨bridgeSubgraph_le G, isAcyclic_bridgeSubgraph G, ?_⟩
  intro y hy
  exact three_le_degree_bridgeSubgraph (hcentres y hy)

/-- Configurationwise form indexed by configurations. At every configuration,
one canonical forest serves all marked exterior-separated centres at once. -/
theorem bridgeSubgraph_encounterForest_at {Ω : Type*} [DecidableEq V]
    (G : Ω → SimpleGraph V) [∀ ω, (G ω).LocallyFinite]
    (A : V → Set Ω)
    (hcentres : ∀ ω y, ω ∈ A y → ThreeBridgeArms (G ω) y) (ω : Ω) :
    bridgeSubgraph (G ω) ≤ G ω ∧ (bridgeSubgraph (G ω)).IsAcyclic ∧
      ∀ y, ω ∈ A y → 3 ≤ (bridgeSubgraph (G ω)).degree y := by
  refine ⟨bridgeSubgraph_le (G ω), isAcyclic_bridgeSubgraph (G ω), ?_⟩
  intro y hy
  exact three_le_degree_bridgeSubgraph (hcentres ω y hy)

/-- At a centre of ambient degree at most three, three bridge arms force every
ambient incident edge into the bridge forest. -/
theorem neighborFinset_bridgeSubgraph_eq {G : SimpleGraph V} {y : V}
    [DecidableEq V] [G.LocallyFinite]
    (h : ThreeBridgeArms G y) (hdegree : G.degree y ≤ 3) :
    (bridgeSubgraph G).neighborFinset y = G.neighborFinset y := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hw.1
  · exact hdegree.trans (three_le_degree_bridgeSubgraph h)

/-- A degree-three centre cannot carry three bridge arms and lie on a cycle.
This is a single-centre exclusion, not merely a simultaneous-centre argument. -/
theorem not_isCycle_at_of_threeBridgeArms {G : SimpleGraph V} {y : V}
    [DecidableEq V] [G.LocallyFinite]
    (h : ThreeBridgeArms G y) (hdegree : G.degree y ≤ 3)
    (p : G.Walk y y) (hp : p.IsCycle) : False := by
  classical
  have hneighbors := neighborFinset_bridgeSubgraph_eq h hdegree
  cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ z _ hyz tail =>
    have hzT : (bridgeSubgraph G).Adj y z := by
      rw [← SimpleGraph.mem_neighborFinset, hneighbors,
        SimpleGraph.mem_neighborFinset]
      exact hyz
    have hnotmem := hzT.2.notMem_edges_of_isCycle hp
    apply hnotmem
    simp [SimpleGraph.Walk.edges_cons]

/-- Already the zeroth centre of the original finite lollipop cannot satisfy
the strengthened exterior-separation hypothesis. -/
theorem not_threeBridgeArms_lollipop_zero
    (h : ThreeBridgeArms MultiCentreObstruction.lollipopGraph 0) : False := by
  have h01 : MultiCentreObstruction.lollipopGraph.Adj 0 1 := by decide
  have h12 : MultiCentreObstruction.lollipopGraph.Adj 1 2 := by decide
  have h20 : MultiCentreObstruction.lollipopGraph.Adj 2 0 := by decide
  let c : MultiCentreObstruction.lollipopGraph.Walk 0 0 :=
    SimpleGraph.Walk.cons h01
      (SimpleGraph.Walk.cons h12
        (SimpleGraph.Walk.cons h20 SimpleGraph.Walk.nil))
  have hc : c.IsCycle := by
    simp [c, SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
  exact not_isCycle_at_of_threeBridgeArms h
    (by rw [MultiCentreObstruction.degree_zero]) c hc

/-- In particular, the strengthened hypotheses cannot hold simultaneously at
any three centres including the zeroth centre of the finite lollipop. -/
theorem not_simultaneous_threeBridgeArms_lollipop
    (h0 : ThreeBridgeArms MultiCentreObstruction.lollipopGraph 0)
    (_h1 : ThreeBridgeArms MultiCentreObstruction.lollipopGraph 1)
    (_h2 : ThreeBridgeArms MultiCentreObstruction.lollipopGraph 2) : False :=
  not_threeBridgeArms_lollipop_zero h0

/-- The same single-centre exclusion applies to the infinite all-scales
counterexample: its central cycle defeats three bridge arms at `core 0`. -/
theorem not_threeBridgeArms_triangleWithRays_core_zero
    (h : ThreeBridgeArms MultiCentreObstruction.AllScale.triangleWithRays
      (MultiCentreObstruction.AllScale.core 0)) : False := by
  open MultiCentreObstruction.AllScale in
    have h01 : triangleWithRays.Adj (core 0) (core 1) := by simp
    have h12 : triangleWithRays.Adj (core 1) (core 2) := by simp
    have h20 : triangleWithRays.Adj (core 2) (core 0) := by simp
    let c : triangleWithRays.Walk (core 0) (core 0) :=
      SimpleGraph.Walk.cons h01
        (SimpleGraph.Walk.cons h12
          (SimpleGraph.Walk.cons h20 SimpleGraph.Walk.nil))
    have hc : c.IsCycle := by
      simp [c, SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
    exact not_isCycle_at_of_threeBridgeArms h
      (by rw [core_zero_degree]) c hc

/-- The four-vertex star with centre `0`. -/
def fourStar : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0

/-- Nonvacuity: the centre of `fourStar` has three genuinely exterior-separated
one-edge arms.  Hence the simultaneous-forest theorem has explicit models. -/
def fourStar_threeBridgeArms : ThreeBridgeArms fourStar 0 := by
  apply ThreeBridgeArms.of_isAcyclic (a := 1) (b := 2) (c := 3)
    (SimpleGraph.isAcyclic_starGraph 0) <;> decide

/-- In particular, the canonical forest at the explicit star centre has degree
at least three, not merely an existential forest with an unspecified witness. -/
theorem fourStar_degree : 3 ≤ (bridgeSubgraph fourStar).degree 0 :=
  three_le_degree_bridgeSubgraph fourStar_threeBridgeArms

end FK.BurtonKeane.ExteriorSeparatedTrifurcation

#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.bridgeSubgraph
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.bridgeSubgraph_adj
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.bridgeSubgraph_le
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.locallyFiniteBridgeSubgraph
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.isAcyclic_bridgeSubgraph
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.mem_support_of_walk_of_isBridge
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.ThreeBridgeArms.mem_support_ab
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.ThreeBridgeArms.mem_support_ac
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.ThreeBridgeArms.mem_support_bc
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.ThreeBridgeArms.threeWayArms
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.ThreeBridgeArms.of_isAcyclic
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.three_le_degree_bridgeSubgraph
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.bridgeSubgraph_encounterForest
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.bridgeSubgraph_encounterForest_at
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.neighborFinset_bridgeSubgraph_eq
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.not_isCycle_at_of_threeBridgeArms
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.not_threeBridgeArms_lollipop_zero
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.not_simultaneous_threeBridgeArms_lollipop
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.not_threeBridgeArms_triangleWithRays_core_zero
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.fourStar
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.fourStar_threeBridgeArms
#print axioms FK.BurtonKeane.ExteriorSeparatedTrifurcation.fourStar_degree
