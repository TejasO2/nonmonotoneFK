import FK.EmptyCutsetWindow
import FK.CycleBoundaryPaths
import FK.CactusSourceDevices

/-!
# Cycle obstructions to empty closed-cutset certificates

The full-prime comparison in `FK.EmptyCutsetWindow` requires empty certificates.
On any finite embedded box containing a cycle through an edge, the complementary
cycle walk proves that the empty set is not a closed cutset for that edge.  This
module records that complementary geometric fact and its global and cactus
consequences.  It does not assert an enhanced phase theorem.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical BigOperators Topology SimpleGraph Sym2

namespace FK.EmptyCutset

open FKEnhancement
open FK.InfiniteVolume
open FK.EnhancedTransport
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.ConventionTransport.SimpleGraphBoxData
open FK.Finite.Conditional
open FK.FiniteFiber
open FK.QuasiTransitive

noncomputable section

variable {V : Type*} {G : SimpleGraph V}
variable {box : ℕ → FK.InfiniteVolume.FiniteBox G.edgeSet}

/-- An embedded cycle through a localized edge rules out the empty closed
cutset, for every boundary partition and every enhanced set.  The proof uses
the complementary cycle walk; no acyclicity or free-boundary assumption is
needed. -/
lemma not_emptyCutset_of_cycle [DecidableEq V]
    (data : SimpleGraphBoxData G box) (n : ℕ)
    (hinj : Function.Injective (data.vertex n))
    (ξ : (box n).BoundaryPartition) (enhanced : Set (box n).edges)
    (e : (box n).edges) (D : Finset G.edgeSet)
    (hDsub : D ⊆ (box n).edges) {v : V} (c : G.Walk v v)
    (hc : c.IsCycle) (hDcycle : D = walkDevice c)
    (he : (e.1 : Sym2 V) ∈ c.edges) :
    (∅ : Set (box n).edges) ∉
      CutsetFamily (graphConnectionEvent (box n).graph ξ) enhanced e := by
  classical
  intro hempty
  have hevw : (e.1 : Sym2 V) =
      s(data.vertex n ((box n).source e), data.vertex n ((box n).target e)) :=
    (data.endpoint n e).symm
  obtain ⟨p, hp⟩ := exists_alternateWalk_of_mem_cycle c hc he hevw
  have hpBox : ∀ f : G.edgeSet, (f : Sym2 V) ∈ p.edges → f ∈ (box n).edges := by
    intro f hf
    apply hDsub
    rw [hDcycle]
    exact mem_walkDevice.mpr (hp f hf).1
  obtain ⟨y, hy, q, hq⟩ := data.exists_underlyingWalk n hinj p hpBox
    ((box n).source e) rfl
  have hye : y = (box n).target e := hinj hy
  subst y
  apply hempty.2 (box n).graph.allOpen (by simp)
  unfold graphConnectionEvent endpointsConnectedWithout
  apply reachable_of_underlyingWalk (box n) ξ e (box n).graph.allOpen q
  intro a ha
  have hap : (a.1 : Sym2 V) ∈ p.edges := hq a ha
  have ha' := hp a.1 hap
  have hae : a ≠ e := by
    intro h
    exact ha'.2 (Subtype.ext_iff.mp h)
  exact ⟨hae, rfl⟩

/-- Once a box contains the selected global cycle, some localization of the
selected edge has no empty certificate.  This is an eventual statement for
every edge exhaustion and every choice of boundary partition and enhanced set. -/
lemma eventually_exists_not_emptyCutset_of_cycle [DecidableEq V]
    {exh : BoxExhaustion G.edgeSet} (data : SimpleGraphBoxData G exh.box)
    (hinj : ∀ n, Function.Injective (data.vertex n))
    {v : V} (c : G.Walk v v) (hc : c.IsCycle)
    {e₀ : G.edgeSet} (he₀ : (e₀ : Sym2 V) ∈ c.edges) :
    ∀ᶠ n in atTop, ∀ (ξ : (exh.box n).BoundaryPartition)
      (enhanced : Set (exh.box n).edges),
      ∃ e : (exh.box n).edges, e.1 = e₀ ∧
        (∅ : Set (exh.box n).edges) ∉
          CutsetFamily (graphConnectionEvent (exh.box n).graph ξ) enhanced e := by
  classical
  filter_upwards [exh.eventually_subset (walkDevice c)] with n hn
  intro ξ enhanced
  have hebox : e₀ ∈ (exh.box n).edges := hn (mem_walkDevice.mpr he₀)
  let e : (exh.box n).edges := ⟨e₀, hebox⟩
  refine ⟨e, rfl, ?_⟩
  exact not_emptyCutset_of_cycle data n (hinj n) ξ enhanced e
    (walkDevice c) hn c hc rfl he₀

/-- If every box of an embedded free exhaustion has all empty certificates,
then the global graph is acyclic.  This is the global converse to the new
`allEmptyCertificates_of_isAcyclic_free` theorem. -/
theorem isAcyclic_of_allEmptyCertificates_free [DecidableEq V]
    (exh : BoxExhaustion G.edgeSet) (data : SimpleGraphBoxData G exh.box)
    (hinj : ∀ n, Function.Injective (data.vertex n))
    (h : ∀ n, AllEmptyCertificates
      (graphConnectionEvent (exh.box n).graph (exh.box n).graph.freeBoundary)) :
    G.IsAcyclic := by
  classical
  intro v c hc
  have hlen : 3 ≤ c.edges.length := by
    simpa only [SimpleGraph.Walk.length_edges] using hc.three_le_length
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : G.edgeSet, (e₀ : Sym2 V) ∈ c.edges := by
    by_contra hnone
    push Not at hnone
    have hnil : c.edges = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      exact hnone ⟨a, c.edges_subset_edgeSet ha⟩ ha
    simp [hnil] at hlen
  obtain ⟨n, hn⟩ := (exh.eventually_subset (walkDevice c)).exists
  have hebox : e₀ ∈ (exh.box n).edges := hn (mem_walkDevice.mpr he₀)
  let e : (exh.box n).edges := ⟨e₀, hebox⟩
  exact not_emptyCutset_of_cycle data n (hinj n) (exh.box n).graph.freeBoundary
    Set.univ e (walkDevice c) hn c hc rfl he₀ (h n e)

end

end FK.EmptyCutset

namespace Ultra.TriangleCactus

open Ultra V
open FK.EmptyCutset
open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FKEnhancement
open scoped Sym2 Classical

/-- The explicit triangle makes the cactus non-acyclic for every selected
junction-tree edge. -/
theorem graph_not_isAcyclic (e : G.edgeSet) : ¬ graph.IsAcyclic := by
  intro hacyclic
  exact hacyclic (triangle e) (triangle_isCycle e)

/-- Eventually every metric box contains a direct cactus edge whose empty set
is not a closed cutset.  The selected triangle itself supplies the alternative
route, under every boundary partition and enhanced set. -/
theorem eventually_baseEdge_not_emptyCutset (e₀ : G.edgeSet) :
    let exh := FK.InfiniteVolume.NestedMetricGeometry.metricBoxExhaustion
      graph_connected (Sum.inl V.root)
    ∀ᶠ n in atTop, ∀ (ξ : (exh.box n).BoundaryPartition)
      (enhanced : Set (exh.box n).edges),
      ∃ e : (exh.box n).edges, e.1 = baseEdge e₀ ∧
        (∅ : Set (exh.box n).edges) ∉
          CutsetFamily (graphConnectionEvent (exh.box n).graph ξ) enhanced e := by
  classical
  dsimp only
  exact FK.EmptyCutset.eventually_exists_not_emptyCutset_of_cycle
    (FK.InfiniteVolume.NestedMetricGeometry.metricBoxData graph_connected (Sum.inl V.root))
    (FK.InfiniteVolume.NestedMetricGeometry.metricBoxData_vertex_injective graph_connected
      (Sum.inl V.root))
    (triangle e₀) (triangle_isCycle e₀) (baseEdge_mem_triangle_edges e₀)

/-- Consequently the all-empty premise cannot hold throughout the embedded
free metric exhaustion of any nonempty cactus triangle family. -/
theorem not_allEmptyCertificates_metricFree (e₀ : G.edgeSet) :
    ¬ ∀ n, AllEmptyCertificates
      (graphConnectionEvent
        ((FK.InfiniteVolume.NestedMetricGeometry.metricBoxExhaustion
          graph_connected (Sum.inl V.root)).box n).graph
        ((FK.InfiniteVolume.NestedMetricGeometry.metricBoxExhaustion
          graph_connected (Sum.inl V.root)).box n).graph.freeBoundary) := by
  classical
  intro h
  exact graph_not_isAcyclic e₀
    (FK.EmptyCutset.isAcyclic_of_allEmptyCertificates_free
      (FK.InfiniteVolume.NestedMetricGeometry.metricBoxExhaustion graph_connected (Sum.inl V.root))
      (FK.InfiniteVolume.NestedMetricGeometry.metricBoxData graph_connected (Sum.inl V.root))
      (FK.InfiniteVolume.NestedMetricGeometry.metricBoxData_vertex_injective graph_connected
        (Sum.inl V.root)) h)

end Ultra.TriangleCactus

#print axioms FK.EmptyCutset.not_emptyCutset_of_cycle
#print axioms FK.EmptyCutset.eventually_exists_not_emptyCutset_of_cycle
#print axioms FK.EmptyCutset.isAcyclic_of_allEmptyCertificates_free
#print axioms Ultra.TriangleCactus.graph_not_isAcyclic
#print axioms Ultra.TriangleCactus.eventually_baseEdge_not_emptyCutset
#print axioms Ultra.TriangleCactus.not_allEmptyCertificates_metricFree
