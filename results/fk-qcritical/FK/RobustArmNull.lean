import FK.HarrisContactCollision
import FK.PcPos

/-!
# Bernoulli nullity of the literal robust-arm events

The robust arm predicates in `HarrisContactCollision` quantify over *all*
integer rectangles, including height-zero rectangles for primal horizontal
arms. A path in such a rectangle is confined to one row. Crossing each
vertical cut therefore forces the unique horizontal bond across that cut.
Consequently a robust left arm forces the entire straight west coordinate
ray, independently of whether the path supplied by the definition backtracks.

Under ordinary Bernoulli percolation with `p < 1`, the fixed-contact robust
left-arm event has mass at most `p ^ N` for every `N`, and hence has mass zero.
The event that there is a robust left arm at some integer contact is also null,
by a countable union. In particular the four-arm input to
`not_criticalCoexistence_of_robustAlternatingArms` has zero critical Bernoulli
mass. This is a definitional obstruction to the literal robust-arm route, not
an ordinary-percolation threshold theorem.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Classical Sym2 Topology
open CurvatureVariance.Infra.Percolation

namespace FK.PlaneTopology.RobustArmNull

open FK.Configuration
open FK.InfiniteClusterErgodicity
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.PrimalClosedDuality
open FK.PlaneTopology.HarrisContactCollision
open FK.BurtonKeane.SquareEncounterObstruction
open FK.BurtonKeane.Automorphism

/-- A walk crossing a set cut uses an edge which is the unique crossing edge
among adjacencies supported in `B`. Unlike the unrestricted cut lemma, this
version also applies to proper subgraphs such as a one-row rectangle. -/
theorem mem_edges_of_cut_walk_of_support {V : Type*} {G : SimpleGraph V}
    (B S : Set V) (e : Sym2 V)
    (hcross : ∀ {a b : V}, a ∈ B → b ∈ B → G.Adj a b →
      a ∈ S → b ∉ S → s(a, b) = e) :
    ∀ {u v : V} (p : G.Walk u v), (∀ z ∈ p.support, z ∈ B) →
      u ∈ S → v ∉ S → e ∈ p.edges := by
  intro u v p
  induction p with
  | nil =>
      intro _ hu hv
      exact (hv hu).elim
  | @cons a b c hab p ih =>
      intro hB hu hv
      by_cases hb : b ∈ S
      · apply List.mem_cons_of_mem
        apply ih (fun z hz => hB z (by simp [hz])) hb hv
      · have haB : a ∈ B := hB a (by simp)
        have hbB : b ∈ B := hB b (by simp)
        have he := hcross haB hbB hab hu hb
        simp only [SimpleGraph.Walk.edges_cons, he, List.mem_cons, true_or]

/-- The `i`-th bond of the straight west ray from `u`. -/
def westRayBond (u : GridV) (i : ℕ) : gridGraph.edgeSet :=
  edgeOf (rayPoint_adj .west u i)

@[simp] lemma rayPoint_west_fst (u : GridV) (i : ℕ) :
    (rayPoint .west u i).1 = u.1 - (i : ℤ) := by
  simp [rayPoint_eq, displacement, sub_eq_add_neg]

@[simp] lemma rayPoint_west_snd (u : GridV) (i : ℕ) :
    (rayPoint .west u i).2 = u.2 := by
  simp [rayPoint_eq, displacement]

lemma westRayBond_injective (u : GridV) : Function.Injective (westRayBond u) := by
  intro i j hij
  have hs : s(rayPoint .west u i, rayPoint .west u (i + 1)) =
      s(rayPoint .west u j, rayPoint .west u (j + 1)) := by
    simpa only [westRayBond, edgeOf] using congrArg Subtype.val hij
  rcases Sym2.eq_iff.mp hs with h | h
  · exact rayPoint_injective .west u h.1
  · have hi := congrArg Prod.fst h.1
    have hj := congrArg Prod.fst h.2
    simp only [rayPoint_west_fst] at hi hj
    omega

/-- A robust left arm forces every bond of the full straight west ray. The
proof uses a height-zero rectangle ending `i + 1` steps to the west. -/
theorem westRayBond_eq_true_of_robustLeftArm {ω : gridGraph.edgeSet → Bool}
    {u : GridV} (hu : RobustLeftArm ω u) (i : ℕ) :
    ω (westRayBond u i) = true := by
  let N := i + 1
  let a : GridV := (u.1 - (N : ℤ), u.2)
  have hua : ShiftedBox a N 0 u := by
    simp only [ShiftedBox, inBox, Prod.sub_def]
    dsimp [a]
    omega
  obtain ⟨x, hx, p, hp⟩ := hu a N 0 hua
  let B : Set GridV := ShiftedBox a N 0
  let S : Set GridV := {z | (rayPoint .west u i).1 ≤ z.1}
  have huS : u ∈ S := by
    simp only [S, Set.mem_ofPred_eq, rayPoint_west_fst]
    omega
  have hxS : x ∉ S := by
    simp only [S, Set.mem_ofPred_eq, rayPoint_west_fst, not_le]
    rw [hx]
    dsimp [a, N]
    omega
  have hcross : ∀ {b c : GridV}, b ∈ B → c ∈ B →
      (OpenGraph gridGraph ω).Adj b c → b ∈ S → c ∉ S →
      s(b, c) = s(rayPoint .west u i, rayPoint .west u (i + 1)) := by
    intro b c hbBc hcBc hbc hbS hcS
    have hbc' : gridAdj b c := ((openGraph_adj_iff gridGraph ω b c).mp hbc).choose
    change ShiftedBox a N 0 b at hbBc
    change ShiftedBox a N 0 c at hcBc
    simp only [ShiftedBox, inBox, Prod.sub_def] at hbBc hcBc
    have hby : b.2 = u.2 := by
      dsimp [a] at hbBc
      omega
    have hcy : c.2 = u.2 := by
      dsimp [a] at hcBc
      omega
    have hbcx : c.1 + 1 = b.1 := by
      rcases hbc' with ⟨hcol, hy | hy⟩ | ⟨hrow, hx | hx⟩
      · omega
      · omega
      · simp only [S, Set.mem_ofPred_eq, not_le] at hbS hcS
        omega
      · simp only [S, Set.mem_ofPred_eq, not_le] at hbS hcS
        omega
    have hbx : b.1 = (rayPoint .west u i).1 := by
      simp only [S, Set.mem_ofPred_eq, not_le] at hbS hcS
      omega
    have hcx : c.1 = (rayPoint .west u (i + 1)).1 := by
      simp only [rayPoint_west_fst] at hbx hbcx ⊢
      omega
    have hb : b = rayPoint .west u i := Prod.ext hbx (hby.trans (rayPoint_west_snd u i).symm)
    have hc : c = rayPoint .west u (i + 1) :=
      Prod.ext hcx (hcy.trans (rayPoint_west_snd u (i + 1)).symm)
    rw [hb, hc]
  have hmem : s(rayPoint .west u i, rayPoint .west u (i + 1)) ∈ p.edges :=
    mem_edges_of_cut_walk_of_support B S _ hcross p hp huS hxS
  have hadj : (OpenGraph gridGraph ω).Adj
      (rayPoint .west u i) (rayPoint .west u (i + 1)) := by
    rw [← SimpleGraph.mem_edgeSet]
    exact p.edges_subset_edgeSet hmem
  obtain ⟨hgrid, hopen⟩ := (openGraph_adj_iff gridGraph ω _ _).mp hadj
  simpa only [westRayBond, edgeOf] using hopen

/-- Every finite prefix of the straight west ray is open under a robust left
arm. -/
theorem isOpenIn_westRayWalk_of_robustLeftArm {ω : gridGraph.edgeSet → Bool}
    {u : GridV} (hu : RobustLeftArm ω u) (N : ℕ) :
    IsOpenIn ω Set.univ (rayWalk .west u N) := by
  induction N with
  | zero => exact isOpenIn_nil
  | succ N ih =>
      rw [rayWalk, SimpleGraph.Walk.concat, isOpenIn_append]
      refine ⟨ih, ?_⟩
      rw [isOpenIn_cons]
      exact ⟨⟨Set.mem_univ _, westRayBond_eq_true_of_robustLeftArm hu N⟩,
        isOpenIn_nil⟩

/-- **Exact degeneration of the literal robust left-arm predicate.** It is
equivalent to openness of the entire straight coordinate ray, not to the
existence of arbitrarily far open paths of unspecified geometry. -/
theorem robustLeftArm_iff_openWestRay (ω : gridGraph.edgeSet → Bool) (u : GridV) :
    RobustLeftArm ω u ↔ ∀ N : ℕ, IsOpenIn ω Set.univ (rayWalk .west u N) :=
  ⟨isOpenIn_westRayWalk_of_robustLeftArm, robustLeftArm_of_openWestRay u⟩

/-- The finite-cylinder upper bound for a fixed robust left arm. -/
theorem measure_robustLeftArm_le_pow (p : unitInterval) (u : GridV) (N : ℕ) :
    percolation gridGraph p {ω | RobustLeftArm ω u} ≤
      (ENNReal.ofReal (p : ℝ)) ^ N := by
  let F : Finset gridGraph.edgeSet := (Finset.range N).image (westRayBond u)
  let C : Set (gridGraph.edgeSet → Bool) := {ω | ∀ e ∈ F, ω e = true}
  have hsub : {ω | RobustLeftArm ω u} ⊆ C := by
    intro ω hω e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    exact westRayBond_eq_true_of_robustLeftArm hω i
  calc
    percolation gridGraph p {ω | RobustLeftArm ω u} ≤ percolation gridGraph p C :=
      measure_mono hsub
    _ = (ENNReal.ofReal (p : ℝ)) ^ F.card := bernoulliProduct_cylinder _ _ _
    _ = (ENNReal.ofReal (p : ℝ)) ^ N := by
      rw [show F.card = N from by
        simp only [F, Finset.card_image_of_injective _ (westRayBond_injective u),
          Finset.card_range]]

/-- A fixed literal robust left arm is Bernoulli-null at every `p < 1`. -/
theorem measure_robustLeftArm_eq_zero {p : unitInterval} (hp : p < 1) (u : GridV) :
    percolation gridGraph p {ω | RobustLeftArm ω u} = 0 := by
  apply le_antisymm ?_ bot_le
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.ofReal_lt_one.2 hp))
  exact Filter.Eventually.of_forall (measure_robustLeftArm_le_pow p u)

/-- Even the existential event over all integer contacts is null. -/
theorem measure_exists_robustLeftArm_eq_zero {p : unitInterval} (hp : p < 1) :
    percolation gridGraph p {ω | ∃ u : GridV, RobustLeftArm ω u} = 0 := by
  have heq : {ω | ∃ u : GridV, RobustLeftArm ω u} =
      ⋃ u : GridV, {ω | RobustLeftArm ω u} := by
    ext ω
    simp
  rw [heq]
  exact measure_iUnion_null (measure_robustLeftArm_eq_zero hp)

/-- The literal four-robust-arm configuration, without any additional
coexistence or infinite-cluster hypotheses, is already Bernoulli-null. -/
theorem measure_fourRobustAlternatingArms_eq_zero {p : unitInterval} (hp : p < 1) :
    percolation gridGraph p
      {ω | ∃ u v f g : GridV, RobustLeftArm ω u ∧ RobustRightArm ω v ∧
        RobustBottomArm ω f ∧ RobustTopArm ω g} = 0 := by
  apply measure_mono_null ?_ (measure_exists_robustLeftArm_eq_zero hp)
  intro ω hω
  obtain ⟨u, v, f, g, hu, _⟩ := hω
  exact ⟨u, hu⟩

/-- Critical specialization: no positive-mass robust-arm input can be supplied
to the finite alternating-contact collision theorem as currently defined. -/
theorem measure_fourRobustAlternatingArms_half_eq_zero :
    percolation gridGraph FK.CriticalSelfDuality.half
      {ω | ∃ u v f g : GridV, RobustLeftArm ω u ∧ RobustRightArm ω v ∧
        RobustBottomArm ω f ∧ RobustTopArm ω g} = 0 :=
  measure_fourRobustAlternatingArms_eq_zero FK.CriticalSelfDuality.half_lt_one

end FK.PlaneTopology.RobustArmNull

#print axioms FK.PlaneTopology.RobustArmNull.mem_edges_of_cut_walk_of_support
#print axioms FK.PlaneTopology.RobustArmNull.westRayBond_injective
#print axioms FK.PlaneTopology.RobustArmNull.westRayBond_eq_true_of_robustLeftArm
#print axioms FK.PlaneTopology.RobustArmNull.isOpenIn_westRayWalk_of_robustLeftArm
#print axioms FK.PlaneTopology.RobustArmNull.robustLeftArm_iff_openWestRay
#print axioms FK.PlaneTopology.RobustArmNull.measure_robustLeftArm_le_pow
#print axioms FK.PlaneTopology.RobustArmNull.measure_robustLeftArm_eq_zero
#print axioms FK.PlaneTopology.RobustArmNull.measure_exists_robustLeftArm_eq_zero
#print axioms FK.PlaneTopology.RobustArmNull.measure_fourRobustAlternatingArms_eq_zero
#print axioms FK.PlaneTopology.RobustArmNull.measure_fourRobustAlternatingArms_half_eq_zero
