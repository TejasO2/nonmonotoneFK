import FK.NestedMixture.Transport
import FK.CactusEnhancedUnitTotal
import FK.GraphConnectionTransport

/-!
# A positive-rate cyclic obstruction for the literal enhanced upper law

This module computes an exact finite local profile of
`FK.SourceWindow.upperLaw` on the complete graph on three vertices.  The
parameters are `q = p = 1/2`, the cycle family is the direct edge `01`, `L = 3`
(so the path exponent is two), and the star family is empty.  The resulting
upper rates are `5/8` on the direct edge and `2/3` on the two auxiliary edges.

For the base `{0,1}`, exact free-triangle FK and product-cylinder computations
give the two nonzero stratum terms `1/9` and `20/23`.  Their sum is `203/207`,
not one.  Consequently this configured positive-rate enhanced upper product
fails `HasUnitStratumTotals`.  This is a genuine simple-cycle example and is
different in sign from the known two-vertex `7/6` obstruction.

The result is deliberately a finite-device computation.  It does not decide
unit totality for the infinite triangle-cactus upper law, does not prove a
source-DLR singleton, and does not assert a high-parameter phase interval.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2 BigOperators

namespace FK.CyclicLiteralUpper

open FK.Finite FK.Finite.LabelledMultigraph

noncomputable section

/-- The simple triangle with labelled edges `0 = 01`, `1 = 02`, `2 = 12`. -/
abbrev tri : LabelledMultigraph where
  Vertex := Fin 3
  Edge := Fin 3
  source
    | 0 => 0
    | 1 => 0
    | 2 => 1
  target
    | 0 => 1
    | 1 => 2
    | 2 => 2

/-- A configuration as its three edge bits. -/
def cfg (a b c : Bool) : tri.Configuration
  | 0 => a
  | 1 => b
  | 2 => c

/-- Reindexing configurations by their three bits. -/
def configEquiv : tri.Configuration ≃ (Bool × Bool × Bool) where
  toFun ω := (ω 0, ω 1, ω 2)
  invFun z := cfg z.1 z.2.1 z.2.2
  left_inv ω := by
    funext i
    fin_cases i <;> rfl
  right_inv z := by
    rcases z with ⟨a, b, c⟩
    rfl

@[simp] lemma configEquiv_symm_apply (a b c : Bool) :
    configEquiv.symm (a, b, c) = cfg a b c := rfl

local instance triConfigurationFintype : Fintype tri.Configuration :=
  tri.instFintypeConfiguration

/-- Reachability cannot leave a set closed under adjacency. -/
lemma reachable_mem_of_adj_closed {V : Type*} {H : SimpleGraph V}
    {S : Set V} {u v : V} (hu : u ∈ S)
    (hclosed : ∀ a ∈ S, ∀ b, H.Adj a b → b ∈ S)
    (h : H.Reachable u v) : v ∈ S := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hu
  | cons hab w ih => exact ih (hclosed _ hu _ hab)

lemma componentCount_eq_two_of_representatives (ω : tri.Configuration)
    (a c : Fin 3) (S : Set (Fin 3))
    (hac : ¬ (tri.connectionGraph tri.freeBoundary ω).Reachable a c)
    (hcover : ∀ v, (tri.connectionGraph tri.freeBoundary ω).Reachable v a ∨
      (tri.connectionGraph tri.freeBoundary ω).Reachable v c) :
    tri.componentCount tri.freeBoundary ω = 2 := by
  unfold componentCount
  rw [Nat.card_eq_two_iff]
  let H := tri.connectionGraph tri.freeBoundary ω
  let A := H.connectedComponentMk a
  let C := H.connectedComponentMk c
  refine ⟨A, C, ?_, ?_⟩
  · intro h
    apply hac
    exact SimpleGraph.ConnectedComponent.exact h
  · ext K
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    obtain ⟨v, rfl⟩ := K.exists_rep
    rcases hcover v with h | h
    · exact Or.inl (SimpleGraph.ConnectedComponent.sound h)
    · exact Or.inr (SimpleGraph.ConnectedComponent.sound h)

lemma not_reachable_cfg_of_closed (a b c : Bool) (S : Set (Fin 3))
    (hu : (0 : Fin 3) ∈ S) (hv : (1 : Fin 3) ∉ S)
    (hclosed : ∀ x ∈ S, ∀ y,
      (tri.connectionGraph tri.freeBoundary (cfg a b c)).Adj x y → y ∈ S) :
    ¬ (tri.connectionGraph tri.freeBoundary (cfg a b c)).Reachable 0 1 := by
  intro h
  exact hv (reachable_mem_of_adj_closed hu hclosed h)

lemma adj_cfg_zero_one (a b c : Bool) (ha : a = true) :
    (tri.connectionGraph tri.freeBoundary (cfg a b c)).Adj 0 1 := by
  refine ⟨by decide, Or.inr ⟨0, ha, ?_⟩⟩
  exact Or.inl ⟨rfl, rfl⟩

lemma adj_cfg_zero_two (a b c : Bool) (hb : b = true) :
    (tri.connectionGraph tri.freeBoundary (cfg a b c)).Adj 0 2 := by
  refine ⟨by decide, Or.inr ⟨1, hb, ?_⟩⟩
  exact Or.inl ⟨rfl, rfl⟩

lemma adj_cfg_one_two (a b c : Bool) (hc : c = true) :
    (tri.connectionGraph tri.freeBoundary (cfg a b c)).Adj 1 2 := by
  refine ⟨by decide, Or.inr ⟨2, hc, ?_⟩⟩
  exact Or.inl ⟨rfl, rfl⟩

/-- On the triangle, `0` and `1` are connected exactly when their direct edge
is open or the two-edge path through `2` is open. -/
lemma reachable_cfg_zero_one (a b c : Bool) :
    (tri.connectionGraph tri.freeBoundary (cfg a b c)).Reachable 0 1 ↔
      a = true ∨ (b = true ∧ c = true) := by
  constructor
  · intro h
    cases a <;> cases b <;> cases c
    · exfalso
      apply not_reachable_cfg_of_closed false false false {0} (by simp) (by simp)
      · intro x hx y hxy
        simp only [Set.mem_singleton_iff] at hx ⊢
        subst x
        fin_cases y <;>
          simp [connectionGraph, cfg, tri, Joins, Fin.exists_fin_succ] at hxy ⊢
      exact h
    · exfalso
      apply not_reachable_cfg_of_closed false false true {0} (by simp) (by simp)
      · intro x hx y hxy
        simp only [Set.mem_singleton_iff] at hx ⊢
        subst x
        fin_cases y <;>
          simp [connectionGraph, cfg, tri, Joins, Fin.exists_fin_succ] at hxy ⊢
      exact h
    · exfalso
      apply not_reachable_cfg_of_closed false true false {0, 2} (by simp) (by simp)
      · intro x hx y hxy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl <;>
          fin_cases y <;>
            simp [connectionGraph, cfg, tri, Joins, Fin.exists_fin_succ] at hxy ⊢
      exact h
    · simp
    · simp
    · simp
    · simp
    · simp
  · rintro (ha | ⟨hb, hc⟩)
    · exact (adj_cfg_zero_one a b c ha).reachable
    · exact (adj_cfg_zero_two a b c hb).reachable.trans
        (adj_cfg_one_two a b c hc).reachable.symm

lemma preconnected_cfg_of_two_open (a b c : Bool)
    (h : (a = true ∧ b = true) ∨ (a = true ∧ c = true) ∨ (b = true ∧ c = true)) :
    (tri.connectionGraph tri.freeBoundary (cfg a b c)).Preconnected := by
  have toZero (u : Fin 3) :
      (tri.connectionGraph tri.freeBoundary (cfg a b c)).Reachable u 0 := by
    fin_cases u
    · exact SimpleGraph.Reachable.refl _
    · rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
      · exact (adj_cfg_zero_one a b c ha).reachable.symm
      · exact (adj_cfg_zero_one a b c ha).reachable.symm
      · exact (adj_cfg_one_two a b c hc).reachable.trans
          (adj_cfg_zero_two a b c hb).reachable.symm
    · rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
      · exact (adj_cfg_zero_two a b c hb).reachable.symm
      · exact (adj_cfg_one_two a b c hc).reachable.symm.trans
          (adj_cfg_zero_one a b c ha).reachable.symm
      · exact (adj_cfg_zero_two a b c hb).reachable.symm
  intro u v
  exact (toZero u).trans (toZero v).symm

lemma componentCount_cfg_two_open (a b c : Bool)
    (h : (a = true ∧ b = true) ∨ (a = true ∧ c = true) ∨ (b = true ∧ c = true)) :
    tri.componentCount tri.freeBoundary (cfg a b c) = 1 :=
  Nat.card_eq_one_iff_unique.mpr
    ⟨(preconnected_cfg_of_two_open a b c h).subsingleton_connectedComponent,
      ⟨(tri.connectionGraph tri.freeBoundary (cfg a b c)).connectedComponentMk 0⟩⟩

lemma componentCount_cfg_100 :
    tri.componentCount tri.freeBoundary (cfg true false false) = 2 := by
  apply componentCount_eq_two_of_representatives (cfg true false false) 0 2 {0, 1}
  · intro h
    have hm := reachable_mem_of_adj_closed (S := ({0, 1} : Set (Fin 3)))
      (by simp) (u := 0) (v := 2) (by
        intro x hx y hxy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl <;>
          fin_cases y <;> simp [connectionGraph, cfg, tri, Joins, Fin.exists_fin_succ] at hxy ⊢) h
    simp at hm
  · intro v
    fin_cases v
    · exact Or.inl (SimpleGraph.Reachable.refl _)
    · exact Or.inl (adj_cfg_zero_one true false false rfl).reachable.symm
    · exact Or.inr (SimpleGraph.Reachable.refl _)

lemma componentCount_cfg_010 :
    tri.componentCount tri.freeBoundary (cfg false true false) = 2 := by
  apply componentCount_eq_two_of_representatives (cfg false true false) 0 1 {0, 2}
  · intro h
    have hm := reachable_mem_of_adj_closed (S := ({0, 2} : Set (Fin 3)))
      (by simp) (u := 0) (v := 1) (by
        intro x hx y hxy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl <;>
          fin_cases y <;> simp [connectionGraph, cfg, tri, Joins, Fin.exists_fin_succ] at hxy ⊢) h
    simp at hm
  · intro v
    fin_cases v
    · exact Or.inl (SimpleGraph.Reachable.refl _)
    · exact Or.inr (SimpleGraph.Reachable.refl _)
    · exact Or.inl (adj_cfg_zero_two false true false rfl).reachable.symm

lemma componentCount_cfg_001 :
    tri.componentCount tri.freeBoundary (cfg false false true) = 2 := by
  apply componentCount_eq_two_of_representatives (cfg false false true) 1 0 {1, 2}
  · intro h
    have hm := reachable_mem_of_adj_closed (S := ({1, 2} : Set (Fin 3)))
      (by simp) (u := 1) (v := 0) (by
        intro x hx y hxy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl <;>
          fin_cases y <;> simp [connectionGraph, cfg, tri, Joins, Fin.exists_fin_succ] at hxy ⊢) h
    simp at hm
  · intro v
    fin_cases v
    · exact Or.inr (SimpleGraph.Reachable.refl _)
    · exact Or.inl (SimpleGraph.Reachable.refl _)
    · exact Or.inl (adj_cfg_one_two false false true rfl).reachable.symm

lemma componentCount_cfg (a b c : Bool) :
    tri.componentCount tri.freeBoundary (cfg a b c) =
      if (a = true ∧ b = true) ∨ (a = true ∧ c = true) ∨ (b = true ∧ c = true) then 1
      else if a = true ∨ b = true ∨ c = true then 2 else 3 := by
  cases a <;> cases b <;> cases c
  · simp [show cfg false false false = tri.allClosed by
      funext i; fin_cases i <;> simp [cfg, LabelledMultigraph.allClosed], componentCount_free_allClosed, tri]
  · simp only [Bool.false_eq_true, and_true, or_false,
      true_or, if_false, if_true]
    exact componentCount_cfg_001
  · simp only [Bool.false_eq_true, and_false, false_and,
      or_false, true_or, if_false, if_true]
    exact componentCount_cfg_010
  · simp only [Bool.false_eq_true, and_false, false_and,
      and_true, or_true, if_true]
    exact componentCount_cfg_two_open false true true (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · simp only [Bool.false_eq_true, and_false, false_and,
      or_false, true_or, if_false, if_true]
    exact componentCount_cfg_100
  · simp only [Bool.false_eq_true, and_false, false_and,
      and_true, true_or, if_true]
    exact componentCount_cfg_two_open true false true (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · simp only [Bool.false_eq_true, and_false, false_and,
      and_true, true_or, if_true]
    exact componentCount_cfg_two_open true true false (Or.inl ⟨rfl, rfl⟩)
  · simp only [and_self, true_or, if_true]
    exact componentCount_cfg_two_open true true true (Or.inl ⟨rfl, rfl⟩)

lemma fkWeight_cfg (a b c : Bool) :
    tri.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal) tri.freeBoundary (cfg a b c) =
      (1 / 8 : NNReal) * (1 / 2 : NNReal) ^
        (if (a = true ∧ b = true) ∨ (a = true ∧ c = true) ∨ (b = true ∧ c = true) then 1
         else if a = true ∨ b = true ∨ c = true then 2 else 3) := by
  unfold LabelledMultigraph.fkWeight
  rw [componentCount_cfg]
  have hp : (1 - 1 / 2 : NNReal) = 1 / 2 := by
    apply NNReal.eq
    norm_num [NNReal.coe_sub (show (1 / 2 : NNReal) ≤ 1 by norm_num)]
  cases a <;> cases b <;> cases c <;>
    norm_num [LabelledMultigraph.fkWeight, LabelledMultigraph.edgeWeight, cfg, hp]

lemma tri_free_partitionFunction :
    tri.partitionFunction (1 / 2 : NNReal) (1 / 2 : NNReal) tri.freeBoundary =
      23 / 64 := by
  unfold LabelledMultigraph.partitionFunction
  rw [← Equiv.sum_comp configEquiv.symm
    (fun ω => tri.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal) tri.freeBoundary ω)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, configEquiv_symm_apply]
  norm_num [fkWeight_cfg]

/-- The free triangle FK probability that vertices `0` and `1` are connected. -/
def connectZeroOne : Set tri.Configuration :=
  {ω | (tri.connectionGraph tri.freeBoundary ω).Reachable 0 1}

lemma mem_connectZeroOne_cfg (a b c : Bool) :
    cfg a b c ∈ connectZeroOne ↔ a = true ∨ (b = true ∧ c = true) := by
  change (tri.connectionGraph tri.freeBoundary (cfg a b c)).Reachable 0 1 ↔ _
  exact reachable_cfg_zero_one a b c

lemma mem_connectZeroOne_configEquiv (a b c : Bool) :
    configEquiv.symm (a, b, c) ∈ connectZeroOne ↔
      a = true ∨ (b = true ∧ c = true) := by
  rw [configEquiv_symm_apply, mem_connectZeroOne_cfg]

lemma tri_free_connection_mass :
    tri.fkMeasure (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) tri.freeBoundary connectZeroOne = 18 / 23 := by
  rw [LabelledMultigraph.fkMeasure, PMF.toMeasure_apply_fintype]
  let f : tri.Configuration → ℝ≥0∞ := fun ω =>
    if ω ∈ connectZeroOne then
      tri.fkPMF (q := 1 / 2) (p := (1 / 2 : NNReal))
        (by norm_num) (by norm_num) tri.freeBoundary ω else 0
  change (∑ ω, f ω) = 18 / 23
  rw [← Equiv.sum_comp configEquiv.symm f]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, f]
  simp [mem_connectZeroOne_configEquiv, mem_connectZeroOne_cfg, configEquiv_symm_apply]
  norm_num [LabelledMultigraph.fkPMF_apply, tri_free_partitionFunction, fkWeight_cfg,
    div_eq_mul_inv]
  ring


/-- Attachment of vertex `2` to the two-vertex base `{0,1}`. -/
def attachTwo : Set tri.Configuration :=
  {ω | (tri.connectionGraph tri.freeBoundary ω).Reachable 2 0 ∨
    (tri.connectionGraph tri.freeBoundary ω).Reachable 2 1}

lemma mem_attachTwo_cfg (a b c : Bool) :
    cfg a b c ∈ attachTwo ↔ b = true ∨ c = true := by
  constructor
  · intro h
    cases b <;> cases c
    · exfalso
      have hclosed : ∀ x ∈ ({2} : Set (Fin 3)), ∀ y,
          (tri.connectionGraph tri.freeBoundary (cfg a false false)).Adj x y →
          y ∈ ({2} : Set (Fin 3)) := by
        intro x hx y hxy
        simp only [Set.mem_singleton_iff] at hx ⊢
        subst x
        fin_cases y <;>
          simp [connectionGraph, cfg, tri, Joins, Fin.exists_fin_succ] at hxy ⊢
      rcases h with h | h
      · have hm := reachable_mem_of_adj_closed (u := 2) (v := 0) (by simp) hclosed h
        simp at hm
      · have hm := reachable_mem_of_adj_closed (u := 2) (v := 1) (by simp) hclosed h
        simp at hm
    · simp
    · simp
    · simp
  · rintro (hb | hc)
    · exact Or.inl (adj_cfg_zero_two a b c hb).reachable.symm
    · exact Or.inr (adj_cfg_one_two a b c hc).reachable.symm

lemma mem_attachTwo_configEquiv (a b c : Bool) :
    configEquiv.symm (a, b, c) ∈ attachTwo ↔ b = true ∨ c = true := by
  rw [configEquiv_symm_apply, mem_attachTwo_cfg]

lemma tri_free_attachTwo_mass :
    tri.fkMeasure (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) tri.freeBoundary attachTwo = 20 / 23 := by
  rw [LabelledMultigraph.fkMeasure, PMF.toMeasure_apply_fintype]
  let f : tri.Configuration → ℝ≥0∞ := fun ω =>
    if ω ∈ attachTwo then
      tri.fkPMF (q := 1 / 2) (p := (1 / 2 : NNReal))
        (by norm_num) (by norm_num) tri.freeBoundary ω else 0
  change (∑ ω, f ω) = 20 / 23
  rw [← Equiv.sum_comp configEquiv.symm f]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, f]
  simp [mem_attachTwo_configEquiv, mem_attachTwo_cfg, configEquiv_symm_apply]
  norm_num [LabelledMultigraph.fkPMF_apply, tri_free_partitionFunction, fkWeight_cfg,
    div_eq_mul_inv]
  ring

/-- Free FK event masses depend only on unordered labelled endpoints, not on
which endpoint is called `source` and which is called `target`. -/
lemma fkMeasure_free_eq_of_joins {V E : Type*} [Fintype V] [Fintype E]
    (s₁ t₁ s₂ t₂ : E → V)
    (hjoins : ∀ e u v,
      ({ Vertex := V, Edge := E, source := s₁, target := t₁ } :
        LabelledMultigraph).Joins e u v ↔
      ({ Vertex := V, Edge := E, source := s₂, target := t₂ } :
        LabelledMultigraph).Joins e u v)
    (q p : NNReal) (hq : 0 < q) (hp : p ≤ 1) (A : Set (E → Bool)) :
    ({ Vertex := V, Edge := E, source := s₁, target := t₁ } :
      LabelledMultigraph).fkMeasure hq hp
        ({ Vertex := V, Edge := E, source := s₁, target := t₁ } :
          LabelledMultigraph).freeBoundary A =
    ({ Vertex := V, Edge := E, source := s₂, target := t₂ } :
      LabelledMultigraph).fkMeasure hq hp
        ({ Vertex := V, Edge := E, source := s₂, target := t₂ } :
          LabelledMultigraph).freeBoundary A := by
  let L : LabelledMultigraph := ⟨V, E, s₁, t₁⟩
  let K : LabelledMultigraph := ⟨V, E, s₂, t₂⟩
  have hconn (ω : E → Bool) :
      L.connectionGraph L.freeBoundary ω = K.connectionGraph K.freeBoundary ω := by
    ext u v
    change (u ≠ v ∧ (u = v ∨ ∃ e, ω e = true ∧
      ({ Vertex := V, Edge := E, source := s₁, target := t₁ } :
        LabelledMultigraph).Joins e u v)) ↔
    (u ≠ v ∧ (u = v ∨ ∃ e, ω e = true ∧
      ({ Vertex := V, Edge := E, source := s₂, target := t₂ } :
        LabelledMultigraph).Joins e u v))
    exact and_congr Iff.rfl (or_congr Iff.rfl
      (exists_congr fun e => and_congr Iff.rfl (hjoins e u v)))
  have hweight (ω : E → Bool) :
      L.fkWeight q p L.freeBoundary ω = K.fkWeight q p K.freeBoundary ω := by
    unfold LabelledMultigraph.fkWeight LabelledMultigraph.componentCount
    rw [hconn]
    rfl
  have hZ : L.partitionFunction q p L.freeBoundary =
      K.partitionFunction q p K.freeBoundary := by
    unfold LabelledMultigraph.partitionFunction
    exact Finset.sum_congr rfl (fun ω _ => hweight ω)
  have hpmf : L.fkPMF hq hp L.freeBoundary = K.fkPMF hq hp K.freeBoundary := by
    apply PMF.ext
    intro ω
    rw [LabelledMultigraph.fkPMF_apply, LabelledMultigraph.fkPMF_apply,
      hweight, hZ]
  change L.fkMeasure hq hp L.freeBoundary A = K.fkMeasure hq hp K.freeBoundary A
  unfold LabelledMultigraph.fkMeasure
  rw [hpmf]


namespace FiniteTriangle

open FK.InfiniteVolume FK.RandomClosedBoundary FK.ComparableNonpercolating
open FK.ArbitraryFrontierTotal FK.NestedMixture
open FK.InfiniteVolume.ConventionTransport
open CurvatureVariance.Infra.Percolation

/-- The ambient simple triangle on which the literal strata are computed. -/
abbrev G : SimpleGraph (Fin 3) := ⊤

def e01 : G.edgeSet := ⟨s(0, 1), by simp [G]⟩
def e02 : G.edgeSet := ⟨s(0, 2), by simp [G]⟩
def e12 : G.edgeSet := ⟨s(1, 2), by simp [G]⟩

lemma edge_cases (e : G.edgeSet) : e = e01 ∨ e = e02 ∨ e = e12 := by
  rcases e with ⟨e, he⟩
  revert he
  refine Sym2.inductionOn e ?_
  intro x y he
  have hxy : x ≠ y := by
    change x ≠ y at he
    exact he
  fin_cases x <;> fin_cases y <;> simp_all [e01, e02, e12]

abbrev R : Set (Fin 3) := ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))
lemma hR : R.Finite := Finset.finite_toSet _
abbrev B : FiniteBox G.edgeSet := regionBoxOf (G := G) R hR

lemma edge_mem_box (e : G.edgeSet) : e ∈ B.edges := by
  rw [mem_regionBox_edges_iff]
  intro x hx
  simp [R]

def boxEdge (e : G.edgeSet) : B.edges := ⟨e, edge_mem_box e⟩
def i01 : B.edges := boxEdge e01
def i02 : B.edges := boxEdge e02
def i12 : B.edges := boxEdge e12

lemma boxEdge_cases (i : B.edges) : i = i01 ∨ i = i02 ∨ i = i12 := by
  rcases edge_cases i.1 with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

def vertexEquiv : Fin 3 ≃ B.Vertex where
  toFun x := ⟨x, by simp [R]⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

lemma i02_ne_i01 : i02 ≠ i01 := by
  intro h
  have h' := congrArg (fun i : B.edges => i.1.1) h
  simp [i02, i01, boxEdge, e02, e01] at h'

lemma i12_ne_i01 : i12 ≠ i01 := by
  intro h
  have h' := congrArg (fun i : B.edges => i.1.1) h
  simp [i12, i01, boxEdge, e12, e01] at h'

lemma i12_ne_i02 : i12 ≠ i02 := by
  intro h
  have h' := congrArg (fun i : B.edges => i.1.1) h
  simp [i12, i02, boxEdge, e12, e02] at h'

lemma i01_ne_i02 : i01 ≠ i02 := Ne.symm i02_ne_i01
lemma i01_ne_i12 : i01 ≠ i12 := Ne.symm i12_ne_i01
lemma i02_ne_i12 : i02 ≠ i12 := Ne.symm i12_ne_i02

def edgeMap : Fin 3 → B.edges
  | 0 => i01
  | 1 => i02
  | 2 => i12

lemma edgeMap_bijective : Function.Bijective edgeMap := by
  constructor
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [edgeMap, i02_ne_i01, i12_ne_i01, i12_ne_i02, i01_ne_i02, i01_ne_i12, i02_ne_i12]
  · intro i
    rcases boxEdge_cases i with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

noncomputable def edgeEquiv : Fin 3 ≃ B.edges :=
  Equiv.ofBijective edgeMap edgeMap_bijective

/-- The orientation induced by the actual region box. -/
noncomputable abbrev regionModel : LabelledMultigraph where
  Vertex := Fin 3
  Edge := Fin 3
  source i := vertexEquiv.symm (B.source (edgeEquiv i))
  target i := vertexEquiv.symm (B.target (edgeEquiv i))

lemma transport_graph_eq : regionModel.transport vertexEquiv.symm edgeEquiv.symm = B.graph := by
  unfold LabelledMultigraph.transport regionModel
  congr
  · funext i
    simp [regionModel]
  · funext i
    simp [regionModel]

lemma region_endpoints (i : Fin 3) :
    s(B.source (edgeEquiv i), B.target (edgeEquiv i)) =
      s(vertexEquiv (tri.source i), vertexEquiv (tri.target i)) := by
  fin_cases i
  · apply Sym2.map.injective vertexEquiv.symm.injective
    change s(edgeFst e01, edgeSnd e01) = s(0, 1)
    exact edgeFst_edgeSnd_eq e01
  · apply Sym2.map.injective vertexEquiv.symm.injective
    change s(edgeFst e02, edgeSnd e02) = s(0, 2)
    exact edgeFst_edgeSnd_eq e02
  · apply Sym2.map.injective vertexEquiv.symm.injective
    change s(edgeFst e12, edgeSnd e12) = s(1, 2)
    exact edgeFst_edgeSnd_eq e12

lemma joins_iff_pair (L : LabelledMultigraph) (e : L.Edge) (u v : L.Vertex) :
    L.Joins e u v ↔ s(u, v) = s(L.source e, L.target e) := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Sym2.eq_swap
  · intro h
    rw [Sym2.eq_iff] at h
    rcases h with h | h
    · exact Or.inl ⟨h.1.symm, h.2.symm⟩
    · exact Or.inr ⟨h.2.symm, h.1.symm⟩

lemma regionModel_joins (i u v : Fin 3) :
    regionModel.Joins i u v ↔ tri.Joins i u v := by
  rw [joins_iff_pair regionModel, joins_iff_pair tri]
  have hp : s(regionModel.source i, regionModel.target i) =
      s(tri.source i, tri.target i) := by
    apply Sym2.map.injective vertexEquiv.injective
    simpa [regionModel] using region_endpoints i
  rw [hp]

lemma regionModel_free_attachTwo_mass (A : Set (Fin 3 → Bool))
    (hA : A = attachTwo) :
    regionModel.fkMeasure (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) regionModel.freeBoundary A = 20 / 23 := by
  subst A
  exact fkMeasure_free_eq_of_joins tri.source tri.target
    regionModel.source regionModel.target (fun i u v => (regionModel_joins i u v).symm)
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) attachTwo |>.symm.trans
      tri_free_attachTwo_mass


/-- The canonical embedding of the full region box. -/
def fullBoxData : SimpleGraphBoxData G (fun _ : ℕ => B) where
  vertex _ x := x.1
  endpoint _ i := by
    change s(edgeFst (i : G.edgeSet), edgeSnd (i : G.edgeSet)) = i.1.1
    exact edgeFst_edgeSnd_eq i.1

lemma fullBoxData_injective : Function.Injective (fullBoxData.vertex 0) := by
  intro x y h
  exact Subtype.ext h

lemma openConnected_full_restrict_iff (ω : G.edgeSet → Bool) (x y : Fin 3) :
    OpenConnected G ω (interiorEdgeSet G R : Set (Sym2 (Fin 3))) x y ↔
      OpenConnected G ω Set.univ x y := by
  constructor
  · intro h
    exact OpenConnected.mono_edges h (Set.subset_univ _)
  · rintro ⟨p, hp⟩
    induction p with
    | nil => exact OpenConnected.refl _ _ _
    | @cons u v w hadj p ih =>
      rw [isOpenIn_cons] at hp
      have he : (⟨s(u, v), hadj⟩ : G.edgeSet) ∈ interiorEdgeSet G R := by
        intro z hz
        simp [R]
      exact (OpenConnected.of_adj hadj
        (show s(u, v) ∈ (interiorEdgeSet G R : Set (Sym2 (Fin 3))) from
          ⟨⟨s(u, v), hadj⟩, he, rfl⟩) hp.1.2).trans (ih hp.2)

lemma extendInterior_full (i : B.Interior) :
    extendInterior (G := G) R hR i = fun e => i (boxEdge e) := by
  funext e
  exact extendInterior_apply_of_mem (G := G) R hR (i := i) (edge_mem_box e)

lemma openConnected_full_iff (i : B.Interior) (x y : Fin 3) :
    OpenConnected G (extendInterior (G := G) R hR i)
        (interiorEdgeSet G R : Set (Sym2 (Fin 3))) x y ↔
      (B.graph.connectionGraph B.graph.freeBoundary i).Reachable
        (vertexEquiv x) (vertexEquiv y) := by
  rw [openConnected_full_restrict_iff]
  let ω := extendInterior (G := G) R hR i
  have hclose : FK.NestedFinDLR.closeOutside B ω = ω := by
    funext e
    exact FK.NestedFinDLR.closeOutside_apply_of_mem B ω (edge_mem_box e)
  have hconfig : (fun j : B.edges => ω j.1) = i := by
    funext j
    exact extendInterior_apply_of_mem (G := G) R hR (i := i) j.2
  calc
    OpenConnected G ω Set.univ x y ↔
        (ClusterEscape.wiredGraph G (⊥ : Setoid (Fin 3)) ω).Reachable x y :=
      (FK.NestedFinDLR.reachable_wiredGraph_bot_iff_openConnected ω x y).symm
    _ ↔ (B.graph.connectionGraph B.graph.freeBoundary i).Reachable
        (vertexEquiv x) (vertexEquiv y) := by
      rw [← hclose]
      have h := FK.NestedFinDLR.reachable_wiredGraph_closeOutside_iff
        (B := B) fullBoxData fullBoxData_injective (⊥ : B.BoundaryPartition) ω
        (vertexEquiv x) (vertexEquiv y)
      rw [FK.NestedFinDLR.globalBoundary_bot, hconfig] at h
      have hx : fullBoxData.vertex 0 (vertexEquiv x) = x := rfl
      have hy : fullBoxData.vertex 0 (vertexEquiv y) = y := rfl
      rw [hx, hy] at h
      simpa only [FK.RandomClosedBoundary.freeBoundary_eq_bot] using h

/-- The exact full-region event `interiorConnects {0,1}` in connection-graph
form.  The two base vertices connect to themselves; only vertex `2` has a
nontrivial requirement. -/
def boxAttach : Set B.Interior :=
  {i | (B.graph.connectionGraph B.graph.freeBoundary i).Reachable
      (vertexEquiv 2) (vertexEquiv 0) ∨
    (B.graph.connectionGraph B.graph.freeBoundary i).Reachable
      (vertexEquiv 2) (vertexEquiv 1)}

lemma interiorConnectSet_full :
    interiorConnectSet (G := G) R hR (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) =
      boxAttach := by
  ext i
  constructor
  · intro h
    obtain ⟨t, ht, hconn⟩ := h 2 (by simp [R])
    have ht' : t = 0 ∨ t = 1 := by simpa using ht
    rcases ht' with rfl | rfl
    · exact Or.inl ((openConnected_full_iff i 2 0).mp hconn)
    · exact Or.inr ((openConnected_full_iff i 2 1).mp hconn)
  · intro h x hx
    fin_cases x
    · exact ⟨0, by simp, OpenConnected.refl _ _ _⟩
    · exact ⟨1, by simp, OpenConnected.refl _ _ _⟩
    · rcases h with h | h
      · exact ⟨0, by simp, (openConnected_full_iff i 2 0).mpr h⟩
      · exact ⟨1, by simp, (openConnected_full_iff i 2 1).mpr h⟩

lemma regionModel_connectionGraph (ω : Fin 3 → Bool) :
    regionModel.connectionGraph regionModel.freeBoundary ω =
      tri.connectionGraph tri.freeBoundary ω := by
  ext u v
  change (u ≠ v ∧ (u = v ∨ ∃ e, ω e = true ∧ regionModel.Joins e u v)) ↔
    (u ≠ v ∧ (u = v ∨ ∃ e, ω e = true ∧ tri.Joins e u v))
  simp only [regionModel_joins]

lemma preimage_boxAttach :
    B.graph.transportConfig vertexEquiv edgeEquiv ⁻¹' boxAttach = attachTwo := by
  ext i
  let Φ := B.graph.freeConnectionIso vertexEquiv edgeEquiv i
  change (B.graph.connectionGraph B.graph.freeBoundary
      (B.graph.transportConfig vertexEquiv edgeEquiv i)).Reachable
        (vertexEquiv 2) (vertexEquiv 0) ∨
    (B.graph.connectionGraph B.graph.freeBoundary
      (B.graph.transportConfig vertexEquiv edgeEquiv i)).Reachable
        (vertexEquiv 2) (vertexEquiv 1) ↔
    ((tri.connectionGraph tri.freeBoundary i).Reachable 2 0 ∨
      (tri.connectionGraph tri.freeBoundary i).Reachable 2 1)
  have h20 := Φ.reachable_iff (u := (2 : Fin 3)) (v := (0 : Fin 3))
  have h21 := Φ.reachable_iff (u := (2 : Fin 3)) (v := (1 : Fin 3))
  change (B.graph.connectionGraph B.graph.freeBoundary
      (B.graph.transportConfig vertexEquiv edgeEquiv i)).Reachable
        (vertexEquiv 2) (vertexEquiv 0) ↔
    (regionModel.connectionGraph regionModel.freeBoundary i).Reachable 2 0 at h20
  change (B.graph.connectionGraph B.graph.freeBoundary
      (B.graph.transportConfig vertexEquiv edgeEquiv i)).Reachable
        (vertexEquiv 2) (vertexEquiv 1) ↔
    (regionModel.connectionGraph regionModel.freeBoundary i).Reachable 2 1 at h21
  apply or_congr
  · exact h20.trans (by
      have hc := regionModel_connectionGraph (show Fin 3 → Bool from i)
      exact Iff.of_eq (congrArg
        (fun H : SimpleGraph (Fin 3) => H.Reachable 2 0) hc))
  · exact h21.trans (by
      have hc := regionModel_connectionGraph (show Fin 3 → Bool from i)
      exact Iff.of_eq (congrArg
        (fun H : SimpleGraph (Fin 3) => H.Reachable 2 1) hc))

lemma boxAttach_mass :
    B.graph.fkMeasure (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) B.graph.freeBoundary boxAttach = 20 / 23 := by
  calc
    B.graph.fkMeasure (q := 1 / 2) (p := (1 / 2 : NNReal))
        (by norm_num) (by norm_num) B.graph.freeBoundary boxAttach =
      (B.graph.transport vertexEquiv edgeEquiv).fkMeasure
        (q := 1 / 2) (p := (1 / 2 : NNReal)) (by norm_num) (by norm_num)
        (B.graph.transport vertexEquiv edgeEquiv).freeBoundary
        (B.graph.transportConfig vertexEquiv edgeEquiv ⁻¹' boxAttach) :=
      FK.NestedMixture.fkMeasure_free_transport_apply B.graph vertexEquiv edgeEquiv
        (by norm_num) (by norm_num) (by norm_num) MeasurableSet.of_discrete
    _ = regionModel.fkMeasure (q := 1 / 2) (p := (1 / 2 : NNReal))
        (by norm_num) (by norm_num) regionModel.freeBoundary attachTwo := by
      rw [preimage_boxAttach]
      rfl
    _ = 20 / 23 := regionModel_free_attachTwo_mass attachTwo rfl


/-- The base pair and its region box. -/
abbrev R01 : Set (Fin 3) := (({0, 1} : Finset (Fin 3)) : Set (Fin 3))
lemma hR01 : R01.Finite := by simp [R01]
abbrev B01 : FiniteBox G.edgeSet := regionBoxOf (G := G) R01 hR01

/-- The literal upper product with the direct edge in the cycle family and
path exponent `L - 1 = 2`. -/
noncomputable def enhancedUpperLaw : ProbabilityMeasure (Configuration G.edgeSet) :=
  FK.SourceWindow.upperLaw (∅ : Set G.edgeSet) {e01} 0 3
    (by norm_num : (0 : NNReal) < 1 / 2) (by norm_num : (1 / 2 : NNReal) ≤ 1)

noncomputable def twoThirdsRate : unitInterval := ⟨2 / 3, by norm_num⟩
noncomputable def fiveEighthsRate : unitInterval := ⟨5 / 8, by norm_num⟩

/-- Direct rate `5/8`, and rate `2/3` on each of the two auxiliary edges. -/
noncomputable def enhancedRates : G.edgeSet → unitInterval :=
  fun e => if e = e01 then fiveEighthsRate else twoThirdsRate

lemma enhancedUpperLaw_eq_product :
    enhancedUpperLaw = FKLimit.bernoulliProduct enhancedRates := by
  unfold enhancedUpperLaw FK.SourceWindow.upperLaw
  congr 1
  funext e
  apply Subtype.ext
  change FK.Phases.upperWeightsReal ∅ {e01} 0 2
    (1 / 2 : ℝ) (1 / 2 : ℝ) e = (enhancedRates e : ℝ)
  rw [FK.Phases.upperWeightsReal_of_le
    (by norm_num [FK.Enhancement.fkPrime] : (1 / 2 : ℝ) ≤
      FK.Enhancement.fkPrime (1 / 2) (1 / 2))]
  by_cases he : e = e01
  · subst e
    norm_num [enhancedRates, fiveEighthsRate,
      FK.Enhancement.pathEnhancement, FK.Enhancement.fkPrime]
  · norm_num [enhancedRates, he, twoThirdsRate,
      FK.Enhancement.pathEnhancement, FK.Enhancement.fkPrime]

lemma rate_ne_direct (e : G.edgeSet) (he : e ≠ e01) :
    (enhancedRates e : ℝ) = 2 / 3 := by
  simp [enhancedRates, he, twoThirdsRate]

lemma rate_direct : (enhancedRates e01 : ℝ) = 5 / 8 := by
  norm_num [enhancedRates, fiveEighthsRate]

lemma frontier01_eq_pair :
    ambientFrontier (G := G) R01 hR01 =
      {ω : Configuration G.edgeSet | ω e02 = false ∧ ω e12 = false} := by
  ext ω
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact frontier_closed h ⟨0, by simp [e02, R01], by simp [R01]⟩
        ⟨2, by simp [e02], by simp [R01]⟩
    · exact frontier_closed h ⟨1, by simp [e12, R01], by simp [R01]⟩
        ⟨2, by simp [e12], by simp [R01]⟩
  · rintro ⟨h02, h12⟩
    apply closedBoundary_of_forall_frontier_false
    intro e hin hout
    rcases edge_cases e with rfl | rfl | rfl
    · simp [e01, R01] at hout
    · exact h02
    · exact h12

lemma dependsOn_closed_coordinate (e : G.edgeSet) :
    DependsOn (fun ω : Configuration G.edgeSet => ω ∈ {η | η e = false}) {e} := by
  intro ω η h
  apply propext
  change ω e = false ↔ η e = false
  rw [h e (Set.mem_singleton e)]

lemma e02_ne_e12 : e02 ≠ e12 := by
  intro h
  have h' := congrArg (fun e : G.edgeSet => e.1) h
  simp [e02, e12] at h'

lemma enhancedUpperLaw_pair_closed :
    (enhancedUpperLaw : Measure (Configuration G.edgeSet))
      {ω : Configuration G.edgeSet | ω e02 = false ∧ ω e12 = false} = 1 / 9 := by
  have hm (e : G.edgeSet) : MeasurableSet {ω : Configuration G.edgeSet | ω e = false} := by
    change MeasurableSet ((fun ω : Configuration G.edgeSet => ω e) ⁻¹' {false})
    exact measurable_pi_apply e (measurableSet_singleton false)
  have hd : Disjoint ({e02} : Set G.edgeSet) {e12} :=
    Set.disjoint_singleton.mpr e02_ne_e12
  have hind := FK.AGShift.measure_inter_eq_mul_of_dependsOn_bernoulliProduct
    enhancedRates (hm e02) (hm e12)
    (dependsOn_closed_coordinate e02) (dependsOn_closed_coordinate e12) hd
  rw [enhancedUpperLaw_eq_product]
  change (FKLimit.bernoulliProduct enhancedRates : Measure (Configuration G.edgeSet))
    ({ω | ω e02 = false} ∩ {ω | ω e12 = false}) = 1 / 9
  rw [hind, ← FK.MainIntegration.phases_bernoulliProduct_eq_fkLimit enhancedRates,
    FK.Phases.bernoulliProduct_apply_closed, FK.Phases.bernoulliProduct_apply_closed,
    rate_ne_direct e02 (by
      intro h
      have h' := congrArg (fun e : G.edgeSet => e.1) h
      simp [e02, e01] at h'),
    rate_ne_direct e12 (by
      intro h
      have h' := congrArg (fun e : G.edgeSet => e.1) h
      simp [e12, e01] at h')]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div]

lemma stratumTerm_basePair :
    stratumTerm (G := G) (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) enhancedUpperLaw R01 {0, 1} = 1 / 9 := by
  rw [stratumTerm_base_self, exteriorMeasure_frontierExterior_apply,
    frontier01_eq_pair, enhancedUpperLaw_pair_closed]

lemma frontierExterior_full : frontierExterior (G := G) R hR = Set.univ := by
  ext η
  simp only [frontierExterior, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro e hin hout
  obtain ⟨x, hx, hxR⟩ := hout
  exact (hxR (by simp [R])).elim

lemma stratumTerm_fullPair :
    stratumTerm (G := G) (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) enhancedUpperLaw R01 Finset.univ = 20 / 23 := by
  rw [stratumTerm, dif_pos (by intro x hx; simp)]
  change ((B.exteriorMeasure enhancedUpperLaw : Measure B.Exterior)
      (frontierExterior (G := G) R hR) *
    (regionFreeMeasure (G := G) (q := 1 / 2) (p := (1 / 2 : NNReal))
      R hR (by norm_num) (by norm_num))
      (interiorConnectSet (G := G) R hR
        (({0, 1} : Finset (Fin 3)) : Set (Fin 3)))) = 20 / 23
  rw [frontierExterior_full, measure_univ, one_mul,
    interiorConnectSet_full, boxAttach_mass]

lemma superset_basePair_iff (s : Finset (Fin 3)) :
    ({0, 1} : Finset (Fin 3)) ⊆ s ↔ s = {0, 1} ∨ s = Finset.univ := by
  constructor
  · intro h
    have h0 : (0 : Fin 3) ∈ s := h (by simp)
    have h1 : (1 : Fin 3) ∈ s := h (by simp)
    by_cases h2 : (2 : Fin 3) ∈ s
    · right
      apply Finset.eq_univ_of_forall
      intro x
      fin_cases x <;> assumption
    · left
      apply Finset.ext
      intro x
      fin_cases x <;> simp_all
  · rintro (rfl | rfl) <;> simp

lemma stratumTerm_eq_zero_of_ne (s : Finset (Fin 3))
    (hb : s ≠ ({0, 1} : Finset (Fin 3))) (hf : s ≠ Finset.univ) :
    stratumTerm (G := G) (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) enhancedUpperLaw R01 s = 0 := by
  have hns : ¬ R01 ⊆ (s : Set (Fin 3)) := by
    intro hs
    have hs' : ({0, 1} : Finset (Fin 3)) ⊆ s := hs
    rcases (superset_basePair_iff s).mp hs' with h | h
    · exact hb h
    · exact hf h
  rw [stratumTerm, dif_neg hns]

/-- The exact literal root-base total: only the base pair itself and the full
triangle contribute. -/
theorem enhancedUpperLaw_basePair_total :
    (∑' s : Finset (Fin 3), stratumTerm (G := G) (q := 1 / 2)
      (p := (1 / 2 : NNReal)) (by norm_num) (by norm_num)
      enhancedUpperLaw R01 s) = 203 / 207 := by
  classical
  rw [tsum_fintype]
  let f : Finset (Fin 3) → ℝ≥0∞ := fun s =>
    stratumTerm (G := G) (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) enhancedUpperLaw R01 s
  change (∑ s, f s) = 203 / 207
  have hterm (s : Finset (Fin 3)) : f s =
      (if s = ({0, 1} : Finset (Fin 3)) then 1 / 9 else 0) +
      (if s = Finset.univ then 20 / 23 else 0) := by
    by_cases hb : s = ({0, 1} : Finset (Fin 3))
    · subst s
      rw [if_pos rfl, if_neg (by decide : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ),
        add_zero]
      exact stratumTerm_basePair
    by_cases hf : s = Finset.univ
    · subst s
      rw [if_neg hb, if_pos rfl, zero_add]
      exact stratumTerm_fullPair
    · rw [if_neg hb, if_neg hf, add_zero]
      exact stratumTerm_eq_zero_of_ne s hb hf
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq']
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]

/-- **A cyclic positive-rate failure of the literal unit-stratum identity.**
The defect is below one, unlike the known two-vertex `7/6` example. -/
theorem not_hasUnitStratumTotals_enhancedUpperLaw :
    ¬ HasUnitStratumTotals (G := G) (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) enhancedUpperLaw := by
  intro h
  have ht := h R01 hR01
  rw [enhancedUpperLaw_basePair_total] at ht
  have hr := congrArg ENNReal.toReal ht
  norm_num [ENNReal.toReal_div] at hr

end FiniteTriangle

end

end FK.CyclicLiteralUpper

#print axioms FK.CyclicLiteralUpper.tri_free_partitionFunction
#print axioms FK.CyclicLiteralUpper.tri_free_connection_mass
#print axioms FK.CyclicLiteralUpper.tri_free_attachTwo_mass
#print axioms FK.CyclicLiteralUpper.fkMeasure_free_eq_of_joins
#print axioms FK.CyclicLiteralUpper.FiniteTriangle.transport_graph_eq
#print axioms FK.CyclicLiteralUpper.FiniteTriangle.regionModel_joins
#print axioms FK.CyclicLiteralUpper.FiniteTriangle.regionModel_free_attachTwo_mass
#print axioms FK.CyclicLiteralUpper.FiniteTriangle.openConnected_full_iff
#print axioms FK.CyclicLiteralUpper.FiniteTriangle.interiorConnectSet_full
#print axioms FK.CyclicLiteralUpper.FiniteTriangle.preimage_boxAttach
#print axioms FK.CyclicLiteralUpper.FiniteTriangle.boxAttach_mass
#print axioms FK.CyclicLiteralUpper.FiniteTriangle.enhancedUpperLaw_eq_product
#print axioms FK.CyclicLiteralUpper.FiniteTriangle.rate_direct
#print axioms FK.CyclicLiteralUpper.FiniteTriangle.rate_ne_direct
#print axioms FK.CyclicLiteralUpper.FiniteTriangle.enhancedUpperLaw_pair_closed
#print axioms FK.CyclicLiteralUpper.FiniteTriangle.stratumTerm_basePair
#print axioms FK.CyclicLiteralUpper.FiniteTriangle.stratumTerm_fullPair
#print axioms FK.CyclicLiteralUpper.FiniteTriangle.enhancedUpperLaw_basePair_total
#print axioms FK.CyclicLiteralUpper.FiniteTriangle.not_hasUnitStratumTotals_enhancedUpperLaw
