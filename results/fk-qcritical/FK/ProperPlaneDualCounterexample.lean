import FK.Literature.PlanarTopology
import FK.NestedRadialCounterexample

/-!
# The current continuous plane-dual record does not encode planar duality

This module gives a completely proved countermodel to the assertion that
`FK.Literature.PlanarDualTopology D` follows merely from the fields of the
current `ProperPlaneDualGraph D`.  The primal is the disjoint sum of two
semi-infinite paths and the dual is the same graph with the identity edge
equivalence.  Its primal and dual vertices have proper realizations in the
plane, and arbitrary continuous paths realize the edges, exactly as required
by that record.  For the all-open primal configuration the dual configuration
is all closed, hence nonpercolating, while the two primal rays are distinct
infinite open components.

This is not a counterexample to Theorem 1.11: the record omits precisely the
plane-embedding and matched face-crossing compatibility that Theorem 1.11
requires.  It shows that proving the named planar input for the present record
is impossible until those fields (or an equivalent genuine plane-dual package)
are supplied.
-/

open Set Metric
open scoped Classical SimpleGraph Sym2
open CurvatureVariance.Infra.Percolation
open FK.Configuration
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.ConventionGeometry
open FK.PlaneTopology FK.PlaneTopology.Continuous

namespace FK.Literature.ProperPlaneDualCounterexample

open FK.InfiniteVolume.NestedMetricGeometry.RegionSplit.RadialCounterexample

/-- Two vertex-disjoint semi-infinite rays. -/
def twinRay : SimpleGraph (ℕ ⊕ ℕ) := lineGraph ⊕g lineGraph

noncomputable instance : twinRay.LocallyFinite := by
  unfold twinRay
  infer_instance

/-- Proper realizations lie on the two positive coordinate axes. -/
def vertex : (ℕ ⊕ ℕ) → Plane
  | .inl n => ((n : ℝ) + 1, 0)
  | .inr n => (0, (n : ℝ) + 1)

/-- Continuous paths, with no embedding or mutual-crossing requirement. -/
noncomputable def realization : OpenPathRealization twinRay vertex where
  arc {x y} _ := PathConnectedSpace.somePath (vertex x) (vertex y)

lemma dist_vertex_zero (x : ℕ ⊕ ℕ) :
    dist (vertex x) 0 =
      x.elim (fun n : ℕ => (n : ℝ) + 1) (fun n : ℕ => (n : ℝ) + 1) := by
  cases x with
  | inl n =>
      simp [vertex, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
      positivity
  | inr n =>
      simp [vertex, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
      positivity

/-- Properness: only finitely many vertices on either axis occur in any ball. -/
theorem finite_vertex_preimage_ball (c : Plane) (r : ℝ) :
    (vertex ⁻¹' ball c r).Finite := by
  let N := ⌈r + dist c 0⌉₊
  have hleft : {n : ℕ | vertex (Sum.inl n) ∈ ball c r} ⊆ Iio N := by
    intro n hn
    have hdist : dist (vertex (Sum.inl n)) c < r := hn
    have htri := dist_triangle (vertex (Sum.inl n)) c 0
    rw [dist_vertex_zero] at htri
    have hnreal : (n : ℝ) < r + dist c 0 := by
      norm_num at htri ⊢
      linarith
    exact Nat.lt_ceil.mpr hnreal
  have hright : {n : ℕ | vertex (Sum.inr n) ∈ ball c r} ⊆ Iio N := by
    intro n hn
    have hdist : dist (vertex (Sum.inr n)) c < r := hn
    have htri := dist_triangle (vertex (Sum.inr n)) c 0
    rw [dist_vertex_zero] at htri
    have hnreal : (n : ℝ) < r + dist c 0 := by
      norm_num at htri ⊢
      linarith
    exact Nat.lt_ceil.mpr hnreal
  apply ((Set.finite_Iio N).image Sum.inl).union
    ((Set.finite_Iio N).image Sum.inr) |>.subset
  intro x hx
  cases x with
  | inl n => exact Or.inl ⟨n, hleft hx, rfl⟩
  | inr n => exact Or.inr ⟨n, hright hx, rfl⟩

/-- A concrete record satisfying every current `ProperPlaneDualGraph` field. -/
noncomputable def malformedProperPlaneDualGraph :
    ProperPlaneDualGraph (ℕ ⊕ ℕ) (ℕ ⊕ ℕ) where
  G := twinRay
  GD := twinRay
  edgeEquiv := Equiv.refl _
  vertex := vertex
  faceVertex := vertex
  primalLocallyFinite := inferInstance
  dualLocallyFinite := inferInstance
  primalEmbedding := realization
  dualEmbedding := realization
  proper := finite_vertex_preimage_ball

/-- Open walk to the `n`-th vertex of the left ray. -/
def leftWalk : (n : ℕ) → twinRay.Walk (.inl 0) (.inl n)
  | 0 => .nil
  | n + 1 => (leftWalk n).concat
      (SimpleGraph.sum_adj_inl.mpr ((lineGraph_adj n (n + 1)).mpr (Or.inl rfl)))

/-- Open walk to the `n`-th vertex of the right ray. -/
def rightWalk : (n : ℕ) → twinRay.Walk (.inr 0) (.inr n)
  | 0 => .nil
  | n + 1 => (rightWalk n).concat
      (SimpleGraph.sum_adj_inr.mpr ((lineGraph_adj n (n + 1)).mpr (Or.inl rfl)))

lemma openConnected_left (n : ℕ) :
    OpenConnected twinRay (fun _ => true) univ (.inl 0) (.inl n) := by
  exact ⟨leftWalk n, fun _ _ => ⟨mem_univ _, rfl⟩⟩

lemma openConnected_right (n : ℕ) :
    OpenConnected twinRay (fun _ => true) univ (.inr 0) (.inr n) := by
  exact ⟨rightWalk n, fun _ _ => ⟨mem_univ _, rfl⟩⟩

/-- The root of the left ray has an infinite all-open component. -/
theorem infinite_left : ExteriorInfiniteCluster twinRay
    (fun _ => true) univ (.inl 0) := by
  apply (Set.infinite_range_of_injective Sum.inl_injective).mono
  rintro _ ⟨n, rfl⟩
  exact openConnected_left n

/-- The root of the right ray has an infinite all-open component. -/
theorem infinite_right : ExteriorInfiniteCluster twinRay
    (fun _ => true) univ (.inr 0) := by
  apply (Set.infinite_range_of_injective Sum.inr_injective).mono
  rintro _ ⟨n, rfl⟩
  exact openConnected_right n

/-- The two all-open rays cannot be connected, even by a closed-edge walk. -/
theorem not_openConnected_left_right :
    ¬ OpenConnected twinRay (fun _ => true) univ (.inl 0) (.inr 0) := by
  rintro ⟨p, _⟩
  exact SimpleGraph.not_reachable_sum_inl_inr 0 0 ⟨p⟩

theorem not_globalAtMostOne_allOpen :
    ¬ GlobalAtMostOne twinRay (fun _ => true) := by
  intro h
  exact not_openConnected_left_right (h _ _ infinite_left infinite_right)

/-- No configuration with every edge closed has an open step. -/
lemma eq_of_openConnected_allClosed {V : Type*} {G : SimpleGraph V}
    {x y : V} (h : OpenConnected G (fun _ => false) univ x y) : x = y := by
  obtain ⟨p, hp⟩ := h
  cases p with
  | nil => rfl
  | cons hab p =>
      have hopen := (isOpenIn_cons.mp hp).1.2
      simp at hopen

/-- Every all-closed open component is a singleton. -/
theorem noInfiniteOpenCluster_allClosed {V : Type*} (G : SimpleGraph V) :
    FK.Planar.NoInfiniteOpenCluster G (fun _ => false) := by
  intro x
  apply (Set.finite_singleton x).subset
  intro y hy
  exact Set.mem_singleton_iff.mpr (eq_of_openConnected_allClosed hy).symm

/-- The identity dual of the all-open primal is all closed. -/
theorem dualConfig_allOpen :
    dualConfig (Equiv.refl twinRay.edgeSet) (fun _ => true) = (fun _ => false) := by
  funext e
  simp [dualConfig]

theorem noInfiniteOpenCluster_identity_dual_allOpen :
    FK.Planar.NoInfiniteOpenCluster twinRay
      (dualConfig (Equiv.refl twinRay.edgeSet) (fun _ => true)) := by
  rw [dualConfig_allOpen]
  exact noInfiniteOpenCluster_allClosed twinRay

/-- **The current record cannot imply the named planar-separation property.**
This record obeys every current field, but `PlanarDualTopology` is false at its
all-open configuration. -/
theorem not_planarDualTopology_malformed :
    ¬ PlanarDualTopology malformedProperPlaneDualGraph := by
  intro h
  apply not_globalAtMostOne_allOpen
  exact h (fun _ => true) noInfiniteOpenCluster_identity_dual_allOpen

end FK.Literature.ProperPlaneDualCounterexample

#print axioms FK.Literature.ProperPlaneDualCounterexample.finite_vertex_preimage_ball
#print axioms FK.Literature.ProperPlaneDualCounterexample.infinite_left
#print axioms FK.Literature.ProperPlaneDualCounterexample.infinite_right
#print axioms FK.Literature.ProperPlaneDualCounterexample.not_globalAtMostOne_allOpen
#print axioms FK.Literature.ProperPlaneDualCounterexample.noInfiniteOpenCluster_allClosed
#print axioms FK.Literature.ProperPlaneDualCounterexample.not_planarDualTopology_malformed
