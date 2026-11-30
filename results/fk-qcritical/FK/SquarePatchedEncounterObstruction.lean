import FK.FolnerSquareGridThreeClusters
import FK.SquareLatticeStar

/-!
# The all-open density obstruction to the patched-square Følner interface

The patched encounter event is supposed to have a configurationwise sublinear
bound in centred square windows.  On the actual square lattice this is false:
in the all-open configuration every vertex is a patched encounter centre.  The
argument is geometric and independence-free.  Three explicit coordinate rays
supply the required arms at every scale.  Consequently no affine bound, and in
particular neither the perimeter nor the square-boundary bound used by the
public adapters, can hold for every configuration.

This does not refute Burton--Keane uniqueness.  It identifies a necessary
repair of the all-configurations marked-count interface (for example, a proved
almost-everywhere bound on a null-set-free family of configurations).
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open CurvatureVariance.Infra.Percolation

namespace FK.BurtonKeane.SquareEncounterObstruction

open FK.PlaneTopology.GridFrontier
open FK.BurtonKeane.Automorphism
open FK.BurtonKeane.Folner
open FK.BurtonKeane.Folner.SquareGrid

/-- The three coordinate directions used for disjoint arms. -/
inductive ArmDir where
  | east
  | north
  | west
  deriving DecidableEq

/-- The unit displacement in an arm direction. -/
def displacement : ArmDir → GridV
  | .east => (1, 0)
  | .north => (0, 1)
  | .west => (-1, 0)

/-- The `n`-th vertex of a coordinate ray, with `rayPoint d y 0 = y`
definitionally. -/
def rayPoint (d : ArmDir) (y : GridV) : ℕ → GridV
  | 0 => y
  | n + 1 => rayPoint d y n + displacement d

/-- Closed coordinate formula for a ray. -/
lemma rayPoint_eq (d : ArmDir) (y : GridV) (n : ℕ) :
    rayPoint d y n =
      (y.1 + (n : ℤ) * (displacement d).1,
       y.2 + (n : ℤ) * (displacement d).2) := by
  induction n with
  | zero => simp [rayPoint]
  | succ n ih =>
      rw [show rayPoint d y (n + 1) = rayPoint d y n + displacement d from rfl,
        ih]
      cases d <;>
        simp [displacement, Nat.cast_succ, Prod.ext_iff, Prod.add_def] <;> ring

/-- Each successive pair of ray vertices is an actual square-lattice edge. -/
lemma rayPoint_adj (d : ArmDir) (y : GridV) (n : ℕ) :
    gridGraph.Adj (rayPoint d y n) (rayPoint d y (n + 1)) := by
  change gridAdj (rayPoint d y n) (rayPoint d y n + displacement d)
  cases d <;> simp [gridAdj, displacement]

/-- The explicit prefix of length `n` of a coordinate ray. -/
def rayWalk (d : ArmDir) (y : GridV) : (n : ℕ) →
    gridGraph.Walk y (rayPoint d y n)
  | 0 => .nil
  | n + 1 => (rayWalk d y n).concat (rayPoint_adj d y n)

/-- Exact support of a coordinate-ray prefix. -/
lemma mem_support_rayWalk {d : ArmDir} {y z : GridV} :
    ∀ {n : ℕ}, z ∈ (rayWalk d y n).support ↔
      ∃ k : ℕ, k ≤ n ∧ z = rayPoint d y k := by
  intro n
  induction n with
  | zero => simp [rayWalk, rayPoint]
  | succ n ih =>
      rw [rayWalk, SimpleGraph.Walk.support_concat, List.mem_append, ih]
      simp only [List.mem_singleton]
      constructor
      · intro hz
        rcases hz with hz | hz
        · obtain ⟨k, hk, hz⟩ := hz
          exact ⟨k, Nat.le.step hk, hz⟩
        · exact ⟨n + 1, le_rfl, hz⟩
      · rintro ⟨k, hk, hz⟩
        by_cases hkn : k ≤ n
        · exact Or.inl ⟨k, hkn, hz⟩
        · have hkeq : k = n + 1 := by omega
          subst k
          exact Or.inr hz

/-- Ray indices are determined by their vertices. -/
lemma rayPoint_injective (d : ArmDir) (y : GridV) :
    Function.Injective (rayPoint d y) := by
  intro a b h
  rw [rayPoint_eq, rayPoint_eq] at h
  cases d <;> simp [displacement, Prod.ext_iff] at h <;> omega

/-- Every coordinate-ray prefix is simple. -/
lemma isPath_rayWalk (d : ArmDir) (y : GridV) : ∀ n, (rayWalk d y n).IsPath := by
  intro n
  induction n with
  | zero => exact SimpleGraph.Walk.IsPath.nil
  | succ n ih =>
      rw [rayWalk, SimpleGraph.Walk.isPath_concat]
      refine ⟨ih, ?_⟩
      intro hz
      obtain ⟨k, hk, hEq⟩ := mem_support_rayWalk.mp hz
      have hnk : n + 1 = k := rayPoint_injective d y hEq
      omega

/-- The signed coordinate in an arm direction. -/
def score (d : ArmDir) (y z : GridV) : ℤ :=
  (z.1 - y.1) * (displacement d).1 + (z.2 - y.2) * (displacement d).2

@[simp] lemma score_self (d : ArmDir) (y : GridV) : score d y y = 0 := by
  simp [score]

@[simp] lemma score_rayPoint (d : ArmDir) (y : GridV) (n : ℕ) :
    score d y (rayPoint d y n) = (n : ℤ) := by
  rw [rayPoint_eq]
  cases d <;> simp [score, displacement]

/-- The directional score is one-Lipschitz along every lattice edge. -/
lemma score_le_of_adj (d : ArmDir) (y : GridV) {u v : GridV}
    (h : gridGraph.Adj u v) : score d y v ≤ score d y u + 1 := by
  change gridAdj u v at h
  cases d <;> rcases h with ⟨hu, hv | hv⟩ | ⟨hu, hv | hv⟩ <;>
    simp [score, displacement] at * <;> omega

/-- Along any walk, the increase of directional score is at most its length. -/
lemma score_le_length (d : ArmDir) (y : GridV) {u v : GridV}
    (p : gridGraph.Walk u v) :
    score d y v ≤ score d y u + (p.length : ℤ) := by
  induction p with
  | nil => simp
  | cons h p ih =>
      have hstep := score_le_of_adj d y h
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      omega

/-- The ray endpoint is at graph distance at least its index from the centre. -/
lemma dist_rayPoint_lower (d : ArmDir) (y : GridV) (n : ℕ) :
    n ≤ gridGraph.dist y (rayPoint d y n) := by
  obtain ⟨p, hp⟩ := (rayWalk d y n).reachable.exists_walk_length_eq_dist
  have h := score_le_length d y p
  simp only [score_self, score_rayPoint, zero_add] at h
  omega

/-- Two different coordinate rays from the same centre intersect only there. -/
lemma indices_eq_zero_of_rayPoint_eq {d e : ArmDir} (hde : d ≠ e)
    (y : GridV) {a b : ℕ} (h : rayPoint d y a = rayPoint e y b) :
    a = 0 ∧ b = 0 := by
  rw [rayPoint_eq, rayPoint_eq] at h
  cases d <;> cases e <;>
    simp_all [displacement, Prod.ext_iff]

/-- Support disjointness, away from the common centre, for two ray prefixes. -/
lemma eq_center_of_mem_rayWalk_of_mem_rayWalk {d e : ArmDir} (hde : d ≠ e)
    {y z : GridV} {n m : ℕ}
    (hzd : z ∈ (rayWalk d y n).support)
    (hze : z ∈ (rayWalk e y m).support) : z = y := by
  obtain ⟨a, ha, hza⟩ := mem_support_rayWalk.mp hzd
  obtain ⟨b, hb, hzb⟩ := mem_support_rayWalk.mp hze
  have hab : rayPoint d y a = rayPoint e y b := hza.symm.trans hzb
  obtain ⟨rfl, rfl⟩ := indices_eq_zero_of_rayPoint_eq hde y hab
  exact hza

/-- At every square-lattice vertex and every scale, the east, north and west
coordinate rays are three open simple arms in the all-open configuration. -/
theorem threeWayArms_grid_allOpen (y : GridV) (n : ℕ) :
    ThreeWayArms gridGraph (fun _ => true) y n := by
  refine ⟨rayPoint .east y n, rayPoint .north y n, rayPoint .west y n,
    rayWalk .east y n, rayWalk .north y n, rayWalk .west y n,
    dist_rayPoint_lower .east y n, dist_rayPoint_lower .north y n,
    dist_rayPoint_lower .west y n, isPath_rayWalk .east y n,
    isPath_rayWalk .north y n, isPath_rayWalk .west y n,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    exact ⟨Set.mem_univ _, rfl⟩
  · intro d hd
    exact ⟨Set.mem_univ _, rfl⟩
  · intro d hd
    exact ⟨Set.mem_univ _, rfl⟩
  · exact fun z hz hz' => eq_center_of_mem_rayWalk_of_mem_rayWalk
      (d := .east) (e := .north) (by decide) hz hz'
  · exact fun z hz hz' => eq_center_of_mem_rayWalk_of_mem_rayWalk
      (d := .east) (e := .west) (by decide) hz hz'
  · exact fun z hz hz' => eq_center_of_mem_rayWalk_of_mem_rayWalk
      (d := .north) (e := .west) (by decide) hz hz'

/-- Opening internal edges does not change the all-open configuration. -/
@[simp] lemma openInternal_grid_allOpen (U : Set GridV) :
    openInternal U (fun _ : gridGraph.edgeSet => true) = (fun _ => true) := by
  funext e
  simp [openInternal]

/-- Every vertex belongs to its patched centre-local encounter event in the
all-open configuration; the empty patch already suffices. -/
theorem patchedEncounterAt_grid_allOpen (y : GridV) :
    (fun _ : gridGraph.edgeSet => true) ∈ PatchedEncounterAt gridGraph y := by
  refine ⟨∅, Set.finite_empty, fun n => ?_⟩
  simpa using threeWayArms_grid_allOpen y n

/-- The all-open marked count in a centred square is exactly its area. -/
theorem markedCount_grid_allOpen (n : ℕ) :
    markedCount (PatchedEncounterAt gridGraph) (squareWindow n)
      (fun _ : gridGraph.edgeSet => true) = (squareWindow n).card := by
  classical
  change ((squareWindow n).filter fun v =>
    (fun _ : gridGraph.edgeSet => true) ∈
      PatchedEncounterAt gridGraph v).card = (squareWindow n).card
  rw [Finset.filter_true_of_mem]
  intro v hv
  exact patchedEncounterAt_grid_allOpen v

/-- **No zero-density bound sequence exists for the original Følner adapter.**
The all-open configuration forces every ratio to be at least one wherever the
uniform marked-count bound holds, contradicting convergence to zero. -/
theorem not_square_zero_density_bound_patchedEncounterAt :
    ¬ ∃ b : ℕ → ℕ,
      (∀ n ω, markedCount (PatchedEncounterAt gridGraph) (squareWindow n) ω ≤ b n) ∧
        Tendsto (fun n => (b n : ℝ≥0∞) /
          ((squareWindow n).card : ℝ≥0∞)) atTop (𝓝 0) := by
  rintro ⟨b, hbound, hzero⟩
  have hratio : ∀ n, (1 : ℝ≥0∞) ≤ (b n : ℝ≥0∞) /
      ((squareWindow n).card : ℝ≥0∞) := by
    intro n
    have hnat := hbound n (fun _ : gridGraph.edgeSet => true)
    rw [markedCount_grid_allOpen] at hnat
    have hcast : (((squareWindow n).card : ℕ) : ℝ≥0∞) ≤ (b n : ℝ≥0∞) := by
      exact_mod_cast hnat
    have hne : (((squareWindow n).card : ℕ) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr (squareWindow_nonempty n))
    calc
      (1 : ℝ≥0∞) = ((squareWindow n).card : ℝ≥0∞) /
          ((squareWindow n).card : ℝ≥0∞) :=
        (ENNReal.div_self hne (ENNReal.natCast_ne_top _)).symm
      _ ≤ (b n : ℝ≥0∞) / ((squareWindow n).card : ℝ≥0∞) :=
        ENNReal.div_le_div_right hcast _
  have hone : (1 : ℝ≥0∞) ≤ 0 := ge_of_tendsto' hzero hratio
  norm_num at hone

/-- **No affine all-configurations bound exists for the public square adapter.**
For `n = C + D + 1`, the all-open marked count `(2*n+1)²` exceeds `C*n+D`. -/
theorem not_square_affine_bound_patchedEncounterAt (C D : ℕ) :
    ¬ (∀ n ω, markedCount (PatchedEncounterAt gridGraph) (squareWindow n) ω ≤
      C * n + D) := by
  intro hbound
  let n := C + D + 1
  have hn := hbound n (fun _ : gridGraph.edgeSet => true)
  rw [markedCount_grid_allOpen, card_squareWindow] at hn
  have hCn : C * n ≤ n * n :=
    Nat.mul_le_mul_right n (by dsimp [n]; omega)
  have hD : D ≤ n := by dsimp [n]; omega
  nlinarith

/-- In particular, the perimeter bound `8*n+4` is impossible. -/
theorem not_square_perimeter_bound_patchedEncounterAt :
    ¬ (∀ n ω, markedCount (PatchedEncounterAt gridGraph) (squareWindow n) ω ≤
      8 * n + 4) :=
  not_square_affine_bound_patchedEncounterAt 8 4

/-- The geometric square-boundary version is impossible too, since that
boundary has at most `8*n+4` vertices. -/
theorem not_square_boundary_bound_patchedEncounterAt :
    ¬ (∀ n ω, markedCount (PatchedEncounterAt gridGraph) (squareWindow n) ω ≤
      (squareBoundary n).card) := by
  intro hbound
  apply not_square_perimeter_bound_patchedEncounterAt
  intro n ω
  exact (hbound n ω).trans (card_squareBoundary_le n)

end FK.BurtonKeane.SquareEncounterObstruction

#check FK.BurtonKeane.SquareEncounterObstruction.threeWayArms_grid_allOpen
#check FK.BurtonKeane.SquareEncounterObstruction.patchedEncounterAt_grid_allOpen
#check FK.BurtonKeane.SquareEncounterObstruction.markedCount_grid_allOpen
#check FK.BurtonKeane.SquareEncounterObstruction.not_square_zero_density_bound_patchedEncounterAt
#check FK.BurtonKeane.SquareEncounterObstruction.not_square_affine_bound_patchedEncounterAt
#check FK.BurtonKeane.SquareEncounterObstruction.not_square_perimeter_bound_patchedEncounterAt
#check FK.BurtonKeane.SquareEncounterObstruction.not_square_boundary_bound_patchedEncounterAt

#print axioms FK.BurtonKeane.SquareEncounterObstruction.threeWayArms_grid_allOpen
#print axioms FK.BurtonKeane.SquareEncounterObstruction.patchedEncounterAt_grid_allOpen
#print axioms FK.BurtonKeane.SquareEncounterObstruction.markedCount_grid_allOpen
#print axioms FK.BurtonKeane.SquareEncounterObstruction.not_square_zero_density_bound_patchedEncounterAt
#print axioms FK.BurtonKeane.SquareEncounterObstruction.not_square_affine_bound_patchedEncounterAt
#print axioms FK.BurtonKeane.SquareEncounterObstruction.not_square_perimeter_bound_patchedEncounterAt
#print axioms FK.BurtonKeane.SquareEncounterObstruction.not_square_boundary_bound_patchedEncounterAt
