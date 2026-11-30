import FK.ArbitraryGridTranslation
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# Ergodic constancy of the number of infinite open clusters

The cluster number used here is the `ℕ∞`-cardinality of the set of infinite
connected components of the actual open graph.  It is measurable on every
countable vertex set and exactly invariant under every graph automorphism.
Consequently it is almost surely constant under an ergodic automorphism.
-/

open Set MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal NNReal unitInterval Classical Topology

namespace FK.InfiniteClusterErgodicity

open CurvatureVariance.Infra.Percolation
open FK.BurtonKeane.Automorphism

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- The graph formed by the open edges of a configuration. -/
abbrev OpenGraph (G : SimpleGraph V) (ω : G.edgeSet → Bool) : SimpleGraph V :=
  openGraph G (openSet ω)

/-- All infinite connected components of the open graph. -/
def infiniteOpenComponents (G : SimpleGraph V) (ω : G.edgeSet → Bool) :
    Set (OpenGraph G ω).ConnectedComponent :=
  {C | C.supp.Infinite}

/-- The number, including the value `⊤`, of infinite open clusters. -/
noncomputable def infiniteClusterCount (G : SimpleGraph V) (ω : G.edgeSet → Bool) : ℕ∞ :=
  (infiniteOpenComponents G ω).encard

/-- There are at least `n` separated infinite open clusters, witnessed by roots. -/
def AtLeastInfiniteClusters (G : SimpleGraph V) (ω : G.edgeSet → Bool) (n : ℕ) : Prop :=
  ∃ f : Fin n → V,
    (∀ i, {z | OpenConnected G ω Set.univ (f i) z}.Infinite) ∧
    ∀ i j, i ≠ j → ¬ OpenConnected G ω Set.univ (f i) (f j)

lemma openGraph_adj_iff (G : SimpleGraph V) (ω : G.edgeSet → Bool) (u v : V) :
    (OpenGraph G ω).Adj u v ↔ ∃ h : G.Adj u v, ω (edgeOf h) = true := by
  constructor
  · rw [OpenGraph, openGraph, SimpleGraph.fromEdgeSet_adj]
    rintro ⟨⟨e, he, hee⟩, -⟩
    have hG : G.Adj u v := by
      rw [← SimpleGraph.mem_edgeSet]
      rw [← hee]
      exact e.2
    refine ⟨hG, ?_⟩
    have heq : e = edgeOf hG := Subtype.ext hee
    rw [← heq]
    exact he
  · rintro ⟨h, ho⟩
    rw [OpenGraph, openGraph, SimpleGraph.fromEdgeSet_adj]
    exact ⟨⟨edgeOf h, ho, rfl⟩, G.ne_of_adj h⟩

/-- Adjacency in the open graph is exactly equivariant under `permConfig`. -/
lemma openGraph_adj_permConfig_iff (φ : G ≃g G) (ω : G.edgeSet → Bool) (u v : V) :
    (OpenGraph G (permConfig φ ω)).Adj (φ u) (φ v) ↔ (OpenGraph G ω).Adj u v := by
  rw [openGraph_adj_iff, openGraph_adj_iff]
  constructor
  · rintro ⟨h, ho⟩
    have h' : G.Adj u v := by
      have hh := φ.symm.toHom.map_adj h
      simpa using hh
    refine ⟨h', ?_⟩
    have hval : (permConfig φ ω) (edgeOf h) = ω (edgeOf h') := by
      rw [permConfig, edgeOf_mapEdgeSet (φ := φ.symm) h]
      congr 1
      apply Subtype.ext
      simp
    rw [← hval]
    exact ho
  · rintro ⟨h, ho⟩
    refine ⟨φ.toHom.map_adj h, ?_⟩
    have hsame : edgeOf (φ.symm.toHom.map_adj (φ.toHom.map_adj h)) = edgeOf h := by
      apply Subtype.ext
      simp
    rw [permConfig, edgeOf_mapEdgeSet (φ := φ.symm) (φ.toHom.map_adj h), hsame]
    exact ho

/-- The graph automorphism `φ` is an isomorphism from the open graph of `ω`
to the open graph of its forward configuration. -/
def openGraphIso (φ : G ≃g G) (ω : G.edgeSet → Bool) :
    OpenGraph G ω ≃g OpenGraph G (permConfig φ ω) where
  toEquiv := φ.toEquiv
  map_rel_iff' := openGraph_adj_permConfig_iff φ ω _ _

lemma rootedComponent_supp (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) :
    ((OpenGraph G ω).connectedComponentMk x).supp =
      {z | OpenConnected G ω Set.univ x z} := by
  ext z
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  change (OpenGraph G ω).Reachable z x ↔ OpenConnected G ω Set.univ x z
  rw [SimpleGraph.reachable_comm]
  exact reachable_openGraph_openSet_iff ω x z

lemma infiniteComponent_mk_iff (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) :
    (OpenGraph G ω).connectedComponentMk x ∈ infiniteOpenComponents G ω ↔
      {z | OpenConnected G ω Set.univ x z}.Infinite := by
  rw [infiniteOpenComponents, Set.mem_ofPred_eq, rootedComponent_supp]

lemma infiniteSupp_openGraphIso (φ : G ≃g G) (ω : G.edgeSet → Bool)
    (C : (OpenGraph G ω).ConnectedComponent) :
    C.supp.Infinite ↔
      ((openGraphIso φ ω).connectedComponentEquiv C).supp.Infinite := by
  rw [← Set.infinite_coe_iff, ← Set.infinite_coe_iff]
  exact Equiv.infinite_iff
    (SimpleGraph.ConnectedComponent.isoEquivSupp (openGraphIso φ ω) C)

/-- The infinite open components themselves, not just their existence, are in
bijection after applying an automorphism to a configuration. -/
def infiniteOpenComponentsEquiv (φ : G ≃g G) (ω : G.edgeSet → Bool) :
    infiniteOpenComponents G ω ≃ infiniteOpenComponents G (permConfig φ ω) :=
  Equiv.subtypeEquiv (openGraphIso φ ω).connectedComponentEquiv
    (infiniteSupp_openGraphIso φ ω)

/-- Exact automorphism invariance of the extended number of infinite clusters. -/
theorem infiniteClusterCount_permConfig (φ : G ≃g G) (ω : G.edgeSet → Bool) :
    infiniteClusterCount G (permConfig φ ω) = infiniteClusterCount G ω := by
  exact (Set.encard_congr (infiniteOpenComponentsEquiv φ ω)).symm

/-- Finite cardinal lower bounds for the component model are equivalent to the
usual separated-root description of at least `n` infinite open clusters. -/
theorem natCast_le_infiniteClusterCount_iff (G : SimpleGraph V) (ω : G.edgeSet → Bool)
    (n : ℕ) :
    (n : ℕ∞) ≤ infiniteClusterCount G ω ↔ AtLeastInfiniteClusters G ω n := by
  constructor
  · intro hn
    obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_encard_eq hn
    let _ : Fintype T := (Set.finite_of_encard_eq_coe hTcard).fintype
    have hcard_cast : (Fintype.card T : ℕ∞) = (n : ℕ∞) := by
      rw [← ENat.card_eq_coe_fintype_card]
      exact hTcard
    have hcard : Fintype.card T = n := ENat.natCast_inj.mp hcard_cast
    let e : Fin n ≃ T := (Fintype.equivFinOfCardEq hcard).symm
    let r : Fin n → V := fun i => Quot.out (e i).1
    have hr (i : Fin n) : (OpenGraph G ω).connectedComponentMk (r i) = (e i).1 := by
      exact Quot.out_eq (e i).1
    refine ⟨r, ?_, ?_⟩
    · intro i
      have hi : (e i).1 ∈ infiniteOpenComponents G ω := hTS (e i).2
      rw [← hr i] at hi
      exact (infiniteComponent_mk_iff G ω (r i)).1 hi
    · intro i j hij hconn
      have hcomps : (e i).1 = (e j).1 := by
        rw [← hr i, ← hr j, SimpleGraph.ConnectedComponent.eq]
        exact (reachable_openGraph_openSet_iff ω (r i) (r j)).2 hconn
      have he : e i = e j := Subtype.ext hcomps
      exact hij (e.injective he)
  · rintro ⟨f, hinf, hsep⟩
    let C : Fin n → (OpenGraph G ω).ConnectedComponent := fun i =>
      (OpenGraph G ω).connectedComponentMk (f i)
    let g : Fin n → infiniteOpenComponents G ω := fun i =>
      ⟨C i, (infiniteComponent_mk_iff G ω (f i)).2 (hinf i)⟩
    have hg : Function.Injective g := by
      intro i j hij
      by_contra hne
      have hc : C i = C j := congrArg Subtype.val hij
      have hr : (OpenGraph G ω).Reachable (f i) (f j) := by
        exact SimpleGraph.ConnectedComponent.eq.mp hc
      exact hsep i j hne ((reachable_openGraph_openSet_iff ω (f i) (f j)).1 hr)
    have hcard := ENat.card_le_card_of_injective hg
    change (n : ℕ∞) ≤ ENat.card (infiniteOpenComponents G ω)
    simpa only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] using hcard

/-- A finite value of the cluster number is isolated by two consecutive
separated-root events. -/
theorem infiniteClusterCount_eq_natCast_iff (G : SimpleGraph V) (ω : G.edgeSet → Bool)
    (n : ℕ) :
    infiniteClusterCount G ω = (n : ℕ∞) ↔
      AtLeastInfiniteClusters G ω n ∧ ¬ AtLeastInfiniteClusters G ω (n + 1) := by
  constructor
  · intro hc
    have hnle : (n : ℕ∞) ≤ infiniteClusterCount G ω := by rw [hc]
    refine ⟨(natCast_le_infiniteClusterCount_iff G ω n).1 hnle, ?_⟩
    intro hsucc
    have hs : ((n + 1 : ℕ) : ℕ∞) ≤ infiniteClusterCount G ω :=
      (natCast_le_infiniteClusterCount_iff G ω (n + 1)).2 hsucc
    rw [hc] at hs
    have hlt : (n : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := by
      exact_mod_cast Nat.lt_succ_self n
    exact (not_le_of_gt hlt) hs
  · rintro ⟨hn, hnext⟩
    apply le_antisymm
    · rw [← ENat.lt_natCast_add_one_iff]
      by_contra hlt
      have hs : (n : ℕ∞) + 1 ≤ infiniteClusterCount G ω := le_of_not_gt hlt
      apply hnext
      apply (natCast_le_infiniteClusterCount_iff G ω (n + 1)).1
      simpa only [Nat.cast_add, Nat.cast_one] using hs
    · exact (natCast_le_infiniteClusterCount_iff G ω n).2 hn

/-- Every separated-root event is measurable on a countable graph. -/
lemma measurableSet_atLeastInfiniteClusters [Countable V] (G : SimpleGraph V) (n : ℕ) :
    MeasurableSet {ω : G.edgeSet → Bool | AtLeastInfiniteClusters G ω n} := by
  let infEvent : V → Set (G.edgeSet → Bool) := fun x =>
    {ω | {z | OpenConnected G ω Set.univ x z}.Infinite}
  let connEvent : V → V → Set (G.edgeSet → Bool) := fun x y =>
    {ω | OpenConnected G ω Set.univ x y}
  have hinfEvent (x : V) : MeasurableSet (infEvent x) :=
    FK.BurtonKeane.Automorphism.measurableSet_rootedInfiniteCluster (G := G) x
  have hconnEvent (x y : V) : MeasurableSet (connEvent x y) :=
    measurableSet_openConnected (G := G) Set.univ x y
  have heq : {ω : G.edgeSet → Bool | AtLeastInfiniteClusters G ω n} =
      ⋃ f : Fin n → V, (⋂ i, infEvent (f i)) ∩
        ⋂ ij : {ij : Fin n × Fin n // ij.1 ≠ ij.2},
          (connEvent (f ij.1.1) (f ij.1.2))ᶜ := by
    ext ω
    simp only [AtLeastInfiniteClusters, infEvent, connEvent, Set.mem_ofPred_eq,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · rintro ⟨f, hinf, hsep⟩
      refine ⟨f, hinf, ?_⟩
      rintro ⟨⟨i, j⟩, hij⟩
      exact hsep i j hij
    · rintro ⟨f, hinf, hsep⟩
      refine ⟨f, hinf, ?_⟩
      intro i j hij
      exact hsep ⟨⟨i, j⟩, hij⟩
  rw [heq]
  exact MeasurableSet.iUnion fun f =>
    (MeasurableSet.iInter fun i => hinfEvent (f i)).inter
      (MeasurableSet.iInter fun ij => (hconnEvent (f ij.1.1) (f ij.1.2)).compl)

/-- The `ℕ∞`-valued number of infinite open clusters is measurable, including
its finite strata and hence also its infinite stratum. -/
theorem measurable_infiniteClusterCount [Countable V] (G : SimpleGraph V) :
    Measurable (infiniteClusterCount G) := by
  apply ENat.measurable_iff.2
  intro n
  have heq : infiniteClusterCount G ⁻¹' ({(n : ℕ∞)} : Set ℕ∞) =
      {ω : G.edgeSet → Bool | AtLeastInfiniteClusters G ω n} ∩
        {ω : G.edgeSet → Bool | AtLeastInfiniteClusters G ω (n + 1)}ᶜ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact infiniteClusterCount_eq_natCast_iff G ω n
  rw [heq]
  exact (measurableSet_atLeastInfiniteClusters G n).inter
    (measurableSet_atLeastInfiniteClusters G (n + 1)).compl

/-- Under one ergodic graph automorphism, the entire finite-or-infinite
cluster number is almost surely equal to one deterministic value. -/
theorem ae_infiniteClusterCount_const_of_ergodic [Countable V] (G : SimpleGraph V)
    (μ : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure μ] (φ : G ≃g G)
    (herg : Ergodic (permConfig φ) μ) :
    ∃ κ : ℕ∞, ∀ᵐ ω ∂μ, infiniteClusterCount G ω = κ := by
  have hcomp : infiniteClusterCount G ∘ permConfig φ = infiniteClusterCount G := by
    funext ω
    exact infiniteClusterCount_permConfig φ ω
  obtain ⟨κ, hκ⟩ := herg.toPreErgodic.ae_eq_const_of_ae_eq_comp
    (measurable_infiniteClusterCount G) hcomp
  refine ⟨κ, ?_⟩
  filter_upwards [hκ] with ω hω
  exact hω

namespace SquareGrid

open FK.PlaneTopology.GridFrontier

/-- Every nonzero translation of i.i.d. square-grid bonds makes the full
finite-or-infinite infinite-cluster count almost surely constant. -/
theorem ae_infiniteClusterCount_const_percolation (p : unitInterval)
    {a : GridV} (ha : a ≠ 0) :
    ∃ κ : ℕ∞, ∀ᵐ ω ∂(percolation gridGraph p),
      infiniteClusterCount gridGraph ω = κ :=
  ae_infiniteClusterCount_const_of_ergodic gridGraph (percolation gridGraph p)
    (FK.BernoulliShift.SquareGrid.gridTranslationIso a)
    (FK.BernoulliShift.SquareGrid.ergodic_translation_percolation p ha)

end SquareGrid

end FK.InfiniteClusterErgodicity
