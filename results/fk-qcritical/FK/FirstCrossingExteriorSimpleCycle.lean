import FK.FirstCrossingExteriorCap

/-!
# Simple cycles for exterior first-height caps

The three exterior cap bonds form a simple path between the endpoints of the
selected top dart.  The horizontal top dart is disjoint from that path's edge
list, so closing the path gives an actual `SimpleGraph.Walk.IsCycle` of length
four in the infinite open graph.  Both orientations of the selected top dart
are handled.  No new probability or criticality assertion is made.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.OrdinaryFirstCrossingExteriorCap

open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.PrimalClosedDuality
open FK.PlaneTopology.BoxSeamBridge
open FK.PlaneTopology.GridBoxCrossing
open FK.OrdinaryFirstCrossingContour
open FK.InfiniteClusterErgodicity

noncomputable section

variable {k : ℕ}

/-- The canonical three-edge exterior detour. -/
def capDetour {ω : gridGraph.edgeSet → Bool} {i : Fin (k + 1)} {r : ℕ}
    (hω : ω ∈ capCylinder i r) :
    (openGraph gridGraph (openSet ω)).Walk (capLowerLeft i r) (capLowerRight i r) := by
  have hc : ω (capLeftEdge i r) = true ∧ ω (capTopEdge i r) = true ∧
      ω (capRightEdge i r) = true := mem_capCylinder.mp hω
  have hL : (openGraph gridGraph (openSet ω)).Adj
      (capLowerLeft i r) (capUpperLeft i r) := by
    apply (openGraph_adj_iff gridGraph ω _ _).mpr
    exact ⟨capLeftGridAdj i r, hc.1⟩
  have hT : (openGraph gridGraph (openSet ω)).Adj
      (capUpperLeft i r) (capUpperRight i r) := by
    apply (openGraph_adj_iff gridGraph ω _ _).mpr
    exact ⟨capTopGridAdj i r, hc.2.1⟩
  have hR : (openGraph gridGraph (openSet ω)).Adj
      (capLowerRight i r) (capUpperRight i r) := by
    apply (openGraph_adj_iff gridGraph ω _ _).mpr
    exact ⟨capRightGridAdj i r, hc.2.2⟩
  exact SimpleGraph.Walk.cons hL
    (SimpleGraph.Walk.cons hT (SimpleGraph.Walk.cons hR.symm SimpleGraph.Walk.nil))

@[simp] lemma capDetour_length {ω : gridGraph.edgeSet → Bool} {i : Fin (k + 1)} {r : ℕ}
    (hω : ω ∈ capCylinder i r) : (capDetour hω).length = 3 := rfl

@[simp] lemma capDetour_support {ω : gridGraph.edgeSet → Bool} {i : Fin (k + 1)} {r : ℕ}
    (hω : ω ∈ capCylinder i r) :
    (capDetour hω).support =
      [capLowerLeft i r, capUpperLeft i r, capUpperRight i r, capLowerRight i r] := rfl

lemma capLowerLeft_ne_capLowerRight (i : Fin (k + 1)) (r : ℕ) :
    capLowerLeft i r ≠ capLowerRight i r := by
  intro h
  have hx := congrArg Prod.fst h
  simp only [capLowerLeft, capLowerRight] at hx
  omega

lemma capLowerLeft_ne_capUpperLeft (i : Fin (k + 1)) (r : ℕ) :
    capLowerLeft i r ≠ capUpperLeft i r := by
  intro h
  have hy := congrArg Prod.snd h
  simp only [capLowerLeft, capUpperLeft] at hy
  omega

lemma capLowerLeft_ne_capUpperRight (i : Fin (k + 1)) (r : ℕ) :
    capLowerLeft i r ≠ capUpperRight i r := by
  intro h
  have hy := congrArg Prod.snd h
  simp only [capLowerLeft, capUpperRight] at hy
  omega

lemma capLowerRight_ne_capUpperLeft (i : Fin (k + 1)) (r : ℕ) :
    capLowerRight i r ≠ capUpperLeft i r := by
  intro h
  have hx := congrArg Prod.fst h
  simp only [capLowerRight, capUpperLeft] at hx
  omega

lemma capLowerRight_ne_capUpperRight (i : Fin (k + 1)) (r : ℕ) :
    capLowerRight i r ≠ capUpperRight i r := by
  intro h
  have hy := congrArg Prod.snd h
  simp only [capLowerRight, capUpperRight] at hy
  omega

lemma capUpperLeft_ne_capUpperRight (i : Fin (k + 1)) (r : ℕ) :
    capUpperLeft i r ≠ capUpperRight i r := by
  intro h
  have hx := congrArg Prod.fst h
  simp only [capUpperLeft, capUpperRight] at hx
  omega

lemma capDetour_isPath {ω : gridGraph.edgeSet → Bool} {i : Fin (k + 1)} {r : ℕ}
    (hω : ω ∈ capCylinder i r) : (capDetour hω).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  simp only [capDetour, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
    List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_false_eq_true, List.nodup_nil, and_true]
  simp [capLowerLeft_ne_capLowerRight, capLowerLeft_ne_capUpperLeft,
    capLowerLeft_ne_capUpperRight, capLowerRight_ne_capUpperLeft,
    capLowerRight_ne_capUpperRight, capUpperLeft_ne_capUpperRight, eq_comm]

lemma capBaseGridAdj (i : Fin (k + 1)) (r : ℕ) :
    gridAdj (capLowerRight i r) (capLowerLeft i r) := by
  right
  exact ⟨rfl, Or.inl rfl⟩

/-- The missing horizontal base edge is not one of the three detour edges. -/
lemma capBase_not_mem_capDetour_edges {ω : gridGraph.edgeSet → Bool}
    {i : Fin (k + 1)} {r : ℕ} (hω : ω ∈ capCylinder i r) :
    s(capLowerRight i r, capLowerLeft i r) ∉ (capDetour hω).edges := by
  simp only [capDetour, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
    List.mem_cons, List.not_mem_nil, or_false]
  push Not
  refine ⟨?_, ?_, ?_⟩ <;>
    intro h <;> simp only [Sym2.eq_iff] at h <;>
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    simp only [capLowerLeft, capLowerRight, capUpperLeft, capUpperRight,
      Prod.mk.injEq] at h₁ h₂ <;> omega

/-- Closing the canonical detour by the base dart gives a simple four-cycle. -/
theorem capDetour_base_isCycle {ω : gridGraph.edgeSet → Bool} {i : Fin (k + 1)} {r : ℕ}
    (hω : ω ∈ capCylinder i r)
    (hbase : (openGraph gridGraph (openSet ω)).Adj (capLowerRight i r) (capLowerLeft i r)) :
    (SimpleGraph.Walk.cons hbase (capDetour hω)).IsCycle := by
  apply (SimpleGraph.Walk.cons_isCycle_iff (capDetour hω) hbase).mpr
  exact ⟨capDetour_isPath hω, capBase_not_mem_capDetour_edges hω⟩

@[simp] lemma capDetour_base_length {ω : gridGraph.edgeSet → Bool} {i : Fin (k + 1)} {r : ℕ}
    (hω : ω ∈ capCylinder i r)
    (hbase : (openGraph gridGraph (openSet ω)).Adj (capLowerRight i r) (capLowerLeft i r)) :
    (SimpleGraph.Walk.cons hbase (capDetour hω)).length = 4 := rfl

lemma capBase_not_mem_capDetour_reverse_edges {ω : gridGraph.edgeSet → Bool}
    {i : Fin (k + 1)} {r : ℕ} (hω : ω ∈ capCylinder i r) :
    s(capLowerLeft i r, capLowerRight i r) ∉ (capDetour hω).reverse.edges := by
  rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
  simpa only [Sym2.eq_swap] using capBase_not_mem_capDetour_edges hω

/-- An attached top dart and its selected cap form a genuine simple four-cycle.
Both orientations of the top dart are transported to the canonical detour. -/
theorem exists_simple_cap_cycle {ω : gridGraph.edgeSet → Bool} {r : ℕ}
    (A : FirstHeightAttachment ω k r) {i : Fin (k + 1)}
    (hi : A.dualEnd.1.1 = ((i : ℕ) : ℤ)) (hω : ω ∈ capCylinder i r) :
    ∃ w : (openGraph gridGraph (openSet ω)).Walk
      A.topDart.fst.1 A.topDart.fst.1, w.IsCycle ∧ w.length = 4 := by
  have hD := topDart_openGraph_adj A
  rcases topDart_endpoints_eq_cap A hi with ⟨hf, hg⟩ | ⟨hf, hg⟩
  · rw [hf, hg] at hD
    rw [hf]
    let w := SimpleGraph.Walk.cons hD (capDetour hω).reverse
    have hw : w.IsCycle := by
      apply (SimpleGraph.Walk.cons_isCycle_iff (capDetour hω).reverse hD).mpr
      exact ⟨(capDetour_isPath hω).reverse, capBase_not_mem_capDetour_reverse_edges hω⟩
    exact ⟨w, hw, rfl⟩
  · rw [hf, hg] at hD
    rw [hf]
    exact ⟨SimpleGraph.Walk.cons hD (capDetour hω),
      capDetour_base_isCycle hω hD, rfl⟩

/-- Every capped first-height configuration contains an actual simple four-cycle
through the selected attachment's top dart. -/
theorem exists_simple_cap_cycle_of_mem_cappedFirstHeight
    {ω : gridGraph.edgeSet → Bool} (hω : ω ∈ CappedFirstHeight k r) :
    ∃ A : FirstHeightAttachment ω k r,
      ∃ w : (openGraph gridGraph (openSet ω)).Walk
        A.topDart.fst.1 A.topDart.fst.1, w.IsCycle ∧ w.length = 4 := by
  obtain ⟨i, hω⟩ := Set.mem_iUnion.mp hω
  obtain ⟨-, hω⟩ := Set.mem_iUnion.mp hω
  change AttachedStratum (k := k) (r := r) i ω ∧ ω ∈ capCylinder i r at hω
  obtain ⟨A, hA⟩ := hω.1.2.1
  obtain ⟨w, hwcycle, hwlength⟩ := exists_simple_cap_cycle A hA hω.2
  exact ⟨A, w, hwcycle, hwlength⟩

end
end FK.OrdinaryFirstCrossingExteriorCap

#print axioms FK.OrdinaryFirstCrossingExteriorCap.capDetour_isPath
#print axioms FK.OrdinaryFirstCrossingExteriorCap.capBase_not_mem_capDetour_edges
#print axioms FK.OrdinaryFirstCrossingExteriorCap.capDetour_base_isCycle
#print axioms FK.OrdinaryFirstCrossingExteriorCap.exists_simple_cap_cycle
#print axioms FK.OrdinaryFirstCrossingExteriorCap.exists_simple_cap_cycle_of_mem_cappedFirstHeight
