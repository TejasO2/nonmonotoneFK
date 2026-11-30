import FK.SourceDetourBridge
import FK.HighParameterSourceFamily
import FK.SquarePatchedEncounterObstruction

/-!
# Infinitely open, detour-free source boundaries on wide rectangles

We construct an explicit exterior schedule on the actual `2k × 4k` primal
rectangles.  The only open edges are vertical north rays from every top-row
vertex.  Different rays cannot be joined by an open walk, and no ray meets a
second vertex of its rectangle.  Thus every canonical exterior-component
source boundary is literally free, although the exterior is not closed.

The source conditional sequence therefore converges to `highPrimalStageLaw`
in the existing high-parameter window.  This is a concrete source/free
assembly, not arbitrary-source uniqueness or tail-trim agreement.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology Sym2

namespace FK.PlaneTopology.PicketFenceSource

open FK.InfiniteVolume FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.ConventionGeometry
open FK.InfiniteVolume.SourceDetourBridge
open FK.InfiniteVolume.SourceDetourBridge.Rectangles
open FK.Finite FK.FinitePlane FK.Configuration
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridRectangleDualLimit
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.WideRectangleDualLimit
open CurvatureVariance.Infra.Percolation

noncomputable section

/-- The top row of the actual wide rectangle `[-k,k+1] × [-2k,2k+1]`. -/
def wideTop (k : ℕ) : ℤ := 2 * (k : ℤ) + 1

/-- A point on one of the vertical rays above the wide rectangle. -/
def RayPoint (k : ℕ) (v : GridV) : Prop :=
  -(k : ℤ) ≤ v.1 ∧ v.1 ≤ (k : ℤ) + 1 ∧ wideTop k ≤ v.2

/-- The north-oriented bond from `(x,y)` to `(x,y+1)`. -/
def northBond (x y : ℤ) : gridGraph.edgeSet :=
  ⟨s((x, y), (x, y + 1)), Or.inl ⟨rfl, Or.inr rfl⟩⟩

/-- Open precisely the north rays above all top-row vertices of wide stage `k`. -/
def northRayConfig (k : ℕ) : Configuration gridGraph.edgeSet := fun e =>
  decide (∃ x y : ℤ, -(k : ℤ) ≤ x ∧ x ≤ (k : ℤ) + 1 ∧
    wideTop k ≤ y ∧ e = northBond x y)

/-- The same schedule restricted to the genuine wide-box exterior. -/
noncomputable def picketExterior (k : ℕ) : (wideBox k).Exterior :=
  FKLimit.exteriorRestriction (wideBox k).edges (northRayConfig k)

lemma northRayConfig_eq_true_iff (k : ℕ) (e : gridGraph.edgeSet) :
    northRayConfig k e = true ↔
      ∃ x y : ℤ, -(k : ℤ) ≤ x ∧ x ≤ (k : ℤ) + 1 ∧
        wideTop k ≤ y ∧ e = northBond x y := by
  simp [northRayConfig]

lemma closeInside_le_northRayConfig (k : ℕ) :
    closeInside (wideBox k) (picketExterior k) ≤ northRayConfig k := by
  intro e
  by_cases he : e ∈ (wideBox k).edges
  · simp [closeInside, FiniteBox.glue, he]
  · simp [closeInside, FiniteBox.glue, he, picketExterior,
      FKLimit.exteriorRestriction]

/-- An open north-ray step joins two points of the same ray above the box. -/
lemma rayPoints_of_open_step {k : ℕ} {a b : GridV} (hab : gridGraph.Adj a b)
    (hopen : northRayConfig k (⟨s(a, b), hab⟩ : gridGraph.edgeSet) = true) :
    RayPoint k a ∧ RayPoint k b ∧ a.1 = b.1 := by
  obtain ⟨x, y, hx0, hx1, hy, he⟩ := (northRayConfig_eq_true_iff k _).mp hopen
  have hs : s(a, b) = s((x, y), (x, y + 1)) := congrArg Subtype.val he
  rw [Sym2.eq_iff] at hs
  rcases hs with h | h
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨⟨hx0, hx1, hy⟩, ⟨hx0, hx1, by dsimp; omega⟩, rfl⟩
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨⟨hx0, hx1, by dsimp; omega⟩, ⟨hx0, hx1, hy⟩, rfl⟩

/-- Either no step is used, or an open walk stays on one north ray. -/
def RaySeparated (k : ℕ) (a b : GridV) : Prop :=
  a = b ∨ (RayPoint k a ∧ RayPoint k b ∧ a.1 = b.1)

lemma raySeparated_of_isOpenIn {k : ℕ} {a b : GridV} (p : gridGraph.Walk a b)
    (hp : IsOpenIn (northRayConfig k) Set.univ p) : RaySeparated k a b := by
  induction p with
  | nil => exact Or.inl rfl
  | @cons a b c hab p ih =>
      rw [isOpenIn_cons] at hp
      have hstep := rayPoints_of_open_step hab hp.1.2
      rcases ih hp.2 with hbc | hbc
      · subst c
        exact Or.inr hstep
      · exact Or.inr ⟨hstep.1, hbc.2.1, hstep.2.2.trans hbc.2.2⟩

/-- Two represented wide-rectangle vertices openly connected by the ray
configuration are equal. -/
theorem eq_of_wideInPatch_of_openConnected {k : ℕ} {a b : GridV}
    (ha : WideInPatch k a) (hb : WideInPatch k b)
    (hconn : OpenConnected gridGraph (northRayConfig k) Set.univ a b) : a = b := by
  obtain ⟨p, hp⟩ := hconn
  rcases raySeparated_of_isOpenIn p hp with hab | hab
  · exact hab
  · apply Prod.ext hab.2.2
    rcases ha with ⟨-, -, -, hay1⟩
    rcases hb with ⟨-, -, -, hby1⟩
    rcases hab.1 with ⟨-, -, hay0⟩
    rcases hab.2.1 with ⟨-, -, hby0⟩
    dsimp [wideTop] at hay0 hby0
    omega

/-- The explicit picket-fence exterior is detour-free at every wide stage. -/
theorem picketExterior_detourFree (k : ℕ) :
    DetourFree (NestedFinDLR.constantBoxData widePrimalSourceData k)
      (picketExterior k) := by
  intro x y hxy hconn
  apply hxy
  apply widePrimalSourceData_vertex_injective k
  apply eq_of_wideInPatch_of_openConnected
    ((mem_wideVertex_iff (k := k)).mp ⟨x, rfl⟩)
    ((mem_wideVertex_iff (k := k)).mp ⟨y, rfl⟩)
  exact OpenConnected.mono_config hconn (closeInside_le_northRayConfig k)

/-- The canonical source conditional law on the picket-fence exterior is
literally the constant-free wide-rectangle law on the same exterior. -/
theorem picket_source_conditionalLaw_eq_free (k : ℕ) {q p : NNReal}
    (hq : 0 < q) (hp : p ≤ 1) :
    (wideBox k).conditionalLaw hq hp (widePrimalSourceData.free.partition k)
        (picketExterior k) =
      (wideBox k).conditionalLaw hq hp
        (fun _ => (rectanglePrimal (wideM k) (wideN k)).freeBoundary)
        (picketExterior k) := by
  exact wide_conditionalLaw_eq_free_of_detourFree k hq hp
    (picketExterior_detourFree k)

/-- The infinitely open picket-fence source sequence has the same high-primal
limit as every constant-free wide sequence. -/
theorem tendsto_picket_source_conditionalLaw {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) :
    Tendsto (fun k => (wideBox k).conditionalLaw hq hp₁.le
      (widePrimalSourceData.free.partition k) (picketExterior k)) atTop
      (𝓝 (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual)) := by
  apply (tendsto_wide_free_primal_conditionalLaw_of_complement_first_moment
    hq hq1 hp₀ hp₁ hdual picketExterior).congr'
  filter_upwards with k
  exact (picket_source_conditionalLaw_eq_free k hq hp₁.le).symm

/-! ### Nondegeneracy: genuine infinite exterior branches -/

open FK.BurtonKeane.SquareEncounterObstruction

/-- Every endpoint of an actual wide-box bond lies in the represented patch. -/
lemma wideInPatch_of_mem_wideEdges {k : ℕ} {e : gridGraph.edgeSet}
    (he : e ∈ (wideBox k).edges) {v : GridV}
    (hv : v ∈ (e.1 : Sym2 GridV)) : WideInPatch k v := by
  let e' : (wideBox k).edges := ⟨e, he⟩
  have h := widePrimalSourceData.endpoint k e'
  change s(wideVertex k ((wideBox k).source e'),
    wideVertex k ((wideBox k).target e')) = (e.1 : Sym2 GridV) at h
  rw [← h, Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · exact (mem_wideVertex_iff (k := k)).mp ⟨_, rfl⟩
  · exact (mem_wideVertex_iff (k := k)).mp ⟨_, rfl⟩

/-- A vertical bond whose lower endpoint is at or above the top row is
outside the wide box. -/
lemma northBond_not_mem_wideEdges {k : ℕ} {x y : ℤ}
    (hy : wideTop k ≤ y) : northBond x y ∉ (wideBox k).edges := by
  intro he
  have hv := wideInPatch_of_mem_wideEdges he
    (v := (x, y + 1)) (by simp [northBond])
  rcases hv with ⟨-, -, -, hy1⟩
  dsimp [wideTop] at hy
  omega

/-- Every open north-ray bond is open after closing the wide interior. -/
lemma closeInside_eq_true_of_northRayConfig {k : ℕ} {e : gridGraph.edgeSet}
    (he : northRayConfig k e = true) :
    closeInside (wideBox k) (picketExterior k) e = true := by
  obtain ⟨x, y, hx0, hx1, hy, rfl⟩ := (northRayConfig_eq_true_iff k e).mp he
  have hnot := northBond_not_mem_wideEdges (k := k) (x := x) hy
  simp only [closeInside, FiniteBox.glue, hnot, picketExterior,
    FKLimit.exteriorRestriction]
  exact he

/-- Converse step description: an adjacent pair of points on one north ray
uses an open bond of the configuration. -/
lemma northRayConfig_open_of_rayPoints {k : ℕ} {a b : GridV}
    (hab : gridGraph.Adj a b) (ha : RayPoint k a) (hb : RayPoint k b)
    (hx : a.1 = b.1) :
    northRayConfig k (⟨s(a, b), hab⟩ : gridGraph.edgeSet) = true := by
  apply (northRayConfig_eq_true_iff k _).mpr
  change gridAdj a b at hab
  rcases hab with ⟨-, h | h⟩ | ⟨-, h | h⟩
  · refine ⟨b.1, b.2, hb.1, hb.2.1, hb.2.2, ?_⟩
    apply Subtype.ext
    change s(a, b) = s((b.1, b.2), (b.1, b.2 + 1))
    rw [Sym2.eq_iff]
    exact Or.inr ⟨Prod.ext hx h, Prod.ext rfl rfl⟩
  · refine ⟨a.1, a.2, ha.1, ha.2.1, ha.2.2, ?_⟩
    apply Subtype.ext
    change s(a, b) = s((a.1, a.2), (a.1, a.2 + 1))
    rw [Sym2.eq_iff]
    exact Or.inl ⟨Prod.ext rfl rfl, Prod.ext hx.symm h⟩
  · omega
  · omega

lemma rayPoint_on_ray {k : ℕ} {u : GridV} (hu : RayPoint k u) (n : ℕ) :
    RayPoint k (rayPoint .north u n) := by
  rcases hu with ⟨hx0, hx1, hy⟩
  simp only [rayPoint_eq, displacement, RayPoint,
    mul_zero, add_zero, mul_one] at *
  exact ⟨hx0, hx1, by omega⟩

lemma northRayConfig_open_dart_rayWalk {k : ℕ} {u : GridV}
    (hu : RayPoint k u) {N : ℕ} {d : gridGraph.Dart}
    (hd : d ∈ (rayWalk .north u N).darts) :
    northRayConfig k ⟨d.edge, d.edge_mem⟩ = true := by
  have hfi := (rayWalk .north u N).dart_fst_mem_support_of_mem_darts hd
  have hsj := (rayWalk .north u N).dart_snd_mem_support_of_mem_darts hd
  obtain ⟨i, hi, hfi⟩ := mem_support_rayWalk.mp hfi
  obtain ⟨j, hj, hsj⟩ := mem_support_rayWalk.mp hsj
  apply northRayConfig_open_of_rayPoints d.adj
  · rw [hfi]
    exact rayPoint_on_ray hu i
  · rw [hsj]
    exact rayPoint_on_ray hu j
  · rw [hfi, hsj]
    simp [rayPoint_eq, displacement]

lemma isOpenIn_northRayConfig_rayWalk {k : ℕ} {u : GridV}
    (hu : RayPoint k u) (N : ℕ) :
    IsOpenIn (northRayConfig k) Set.univ (rayWalk .north u N) := by
  intro d hd
  exact ⟨Set.mem_univ _, northRayConfig_open_dart_rayWalk hu hd⟩

/-- The whole north ray is open in the actual closed-interior exterior
configuration of the wide box. -/
lemma isOpenIn_picket_rayWalk {k : ℕ} {u : GridV}
    (hu : RayPoint k u) (N : ℕ) :
    IsOpenIn (closeInside (wideBox k) (picketExterior k)) Set.univ
      (rayWalk .north u N) := by
  intro d hd
  exact ⟨Set.mem_univ _, closeInside_eq_true_of_northRayConfig
    (northRayConfig_open_dart_rayWalk hu hd)⟩

/-- Every point of every picket ray lies in an infinite cluster of the actual
exterior configuration. -/
theorem exteriorInfiniteCluster_of_rayPoint {k : ℕ} {u : GridV}
    (hu : RayPoint k u) :
    ExteriorInfiniteCluster gridGraph
      (closeInside (wideBox k) (picketExterior k)) Set.univ u := by
  apply Set.infinite_of_injective_forall_mem
    (rayPoint_injective .north u)
  intro n
  exact ⟨rayWalk .north u n, isOpenIn_picket_rayWalk hu n⟩

lemma wideInPatch_top {k : ℕ} {x : ℤ}
    (hx0 : -(k : ℤ) ≤ x) (hx1 : x ≤ (k : ℤ) + 1) :
    WideInPatch k (x, wideTop k) := by
  exact ⟨hx0, hx1, by dsimp [wideTop]; omega, le_rfl⟩

/-- Every permitted top-row attachment has an infinite exterior cluster. -/
theorem picket_top_exteriorInfiniteCluster {k : ℕ} {x : ℤ}
    (hx0 : -(k : ℤ) ≤ x) (hx1 : x ≤ (k : ℤ) + 1) :
    ExteriorInfiniteCluster gridGraph
      (closeInside (wideBox k) (picketExterior k)) Set.univ (x, wideTop k) := by
  exact exteriorInfiniteCluster_of_rayPoint ⟨hx0, hx1, le_rfl⟩

/-- Distinct permitted top-row attachments remain in different components of
the closed-interior exterior, even though both components are infinite. -/
theorem picket_top_not_openConnected {k : ℕ} {x y : ℤ}
    (hx0 : -(k : ℤ) ≤ x) (hx1 : x ≤ (k : ℤ) + 1)
    (hy0 : -(k : ℤ) ≤ y) (hy1 : y ≤ (k : ℤ) + 1)
    (hxy : x ≠ y) :
    ¬ OpenConnected gridGraph (closeInside (wideBox k) (picketExterior k))
      Set.univ (x, wideTop k) (y, wideTop k) := by
  intro hconn
  have heq := eq_of_wideInPatch_of_openConnected
    (wideInPatch_top hx0 hx1) (wideInPatch_top hy0 hy1)
    (OpenConnected.mono_config hconn (closeInside_le_northRayConfig k))
  exact hxy (congrArg Prod.fst heq)

/-- The picket schedule is literally not the closed exterior at any stage. -/
theorem picketExterior_ne_closedExterior (k : ℕ) :
    picketExterior k ≠ (wideBox k).closedExterior := by
  intro h
  have hx0 : -(k : ℤ) ≤ (0 : ℤ) := by omega
  have hx1 : (0 : ℤ) ≤ (k : ℤ) + 1 := by omega
  have hnot : northBond 0 (wideTop k) ∉ (wideBox k).edges :=
    northBond_not_mem_wideEdges le_rfl
  have heval := congrFun h ⟨northBond 0 (wideTop k), hnot⟩
  have hfalse : northRayConfig k (northBond 0 (wideTop k)) = false := by
    simpa [picketExterior, FKLimit.exteriorRestriction,
      FiniteBox.closedExterior] using heval
  have hopen : northRayConfig k (northBond 0 (wideTop k)) = true :=
    (northRayConfig_eq_true_iff k _).mpr
      ⟨0, wideTop k, hx0, hx1, le_rfl, rfl⟩
  rw [hopen] at hfalse
  contradiction

/-- A uniform witness that the free source exterior has at least two distinct
infinite open components, at every stage including `k = 0`. -/
theorem picket_two_disjoint_infinite_branches (k : ℕ) :
    ExteriorInfiniteCluster gridGraph
        (closeInside (wideBox k) (picketExterior k)) Set.univ (0, wideTop k) ∧
      ExteriorInfiniteCluster gridGraph
        (closeInside (wideBox k) (picketExterior k)) Set.univ (1, wideTop k) ∧
      ¬ OpenConnected gridGraph (closeInside (wideBox k) (picketExterior k))
        Set.univ (0, wideTop k) (1, wideTop k) := by
  have hk0 : -(k : ℤ) ≤ (0 : ℤ) := by omega
  have hk1 : (0 : ℤ) ≤ (k : ℤ) + 1 := by omega
  have hl0 : -(k : ℤ) ≤ (1 : ℤ) := by omega
  have hl1 : (1 : ℤ) ≤ (k : ℤ) + 1 := by omega
  exact ⟨picket_top_exteriorInfiniteCluster hk0 hk1,
    picket_top_exteriorInfiniteCluster hl0 hl1,
    picket_top_not_openConnected hk0 hk1 hl0 hl1 (by omega)⟩

end
end FK.PlaneTopology.PicketFenceSource

#check @FK.PlaneTopology.PicketFenceSource.picketExterior_detourFree
#print axioms FK.PlaneTopology.PicketFenceSource.picketExterior_detourFree
#check @FK.PlaneTopology.PicketFenceSource.picket_source_conditionalLaw_eq_free
#print axioms FK.PlaneTopology.PicketFenceSource.picket_source_conditionalLaw_eq_free
#check @FK.PlaneTopology.PicketFenceSource.tendsto_picket_source_conditionalLaw
#print axioms FK.PlaneTopology.PicketFenceSource.tendsto_picket_source_conditionalLaw
#check @FK.PlaneTopology.PicketFenceSource.exteriorInfiniteCluster_of_rayPoint
#print axioms FK.PlaneTopology.PicketFenceSource.exteriorInfiniteCluster_of_rayPoint
#check @FK.PlaneTopology.PicketFenceSource.picket_top_not_openConnected
#print axioms FK.PlaneTopology.PicketFenceSource.picket_top_not_openConnected
#check @FK.PlaneTopology.PicketFenceSource.picketExterior_ne_closedExterior
#print axioms FK.PlaneTopology.PicketFenceSource.picketExterior_ne_closedExterior
#check @FK.PlaneTopology.PicketFenceSource.picket_two_disjoint_infinite_branches
#print axioms FK.PlaneTopology.PicketFenceSource.picket_two_disjoint_infinite_branches
