import FK.RiserTower
import FK.FirstCrossingExteriorSimpleCycle

/-!
# Two-sided riser forks over an exterior cap

The fresh left risers of `FK.RiserTower` are supplemented by fresh risers on the
right side of the same cap. The cap, left branch and right branch have pairwise
disjoint finite supports. Their joint open cylinder is increasing, nonempty,
and has exact Bernoulli mass `p^(3+m+n)`. The same fork has conditional mass
`p^(m+n)` after the whole capped attachment.

A reversed left tower, the cap roof, and the right tower concatenate to an
actual simple open path between the two branch tips. This is a finite supported
connection, not an infinite-arm, RSW, or uniform joining statement.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.OrdinaryFirstCrossingRiserFork

open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.PrimalClosedDuality
open FK.PlaneTopology.BoxSeamBridge
open FK.PlaneTopology.GridBoxCrossing
open FK.OrdinarySelfDualCrossing
open FK.OrdinaryWideCrossingSymmetry
open FK.InfiniteClusterErgodicity
open FK.OrdinaryFirstCrossingContour
open FK.OrdinaryFirstCrossingHeight
open FK.OrdinaryOverlapCrossingGluing
open FK.OrdinaryFirstCrossingExteriorCap
open FK.OrdinaryFirstCrossingRiserTower

noncomputable section

variable {k : ℕ}

/-- Fresh right-riser stages above the original cap. -/
def rightRiserEmbedding (i : Fin (k + 1)) (r : ℕ) : ℕ ↪ gridGraph.edgeSet where
  toFun j := capRightEdge i (r + 1 + j)
  inj' := by
    intro a b hab
    have h := congrArg Subtype.val hab
    simp only [capRightEdge, Sym2.eq_iff] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hy : (((r + 1 + a : ℕ) : ℤ) + 1) = (((r + 1 + b : ℕ) : ℤ) + 1) :=
        congrArg Prod.snd h₁
      omega
    · have hy : (((r + 1 + a : ℕ) : ℤ) + 1) =
          ((((r + 1 + b : ℕ) : ℤ) + 1) + 1) := congrArg Prod.snd h₁
      have hy' : ((((r + 1 + a : ℕ) : ℤ) + 1) + 1) =
          (((r + 1 + b : ℕ) : ℤ) + 1) := congrArg Prod.snd h₂
      omega

/-- The finite support of `n` fresh risers above the cap's right contact. -/
def rightRiserEdges (i : Fin (k + 1)) (r n : ℕ) : Finset gridGraph.edgeSet :=
  (Finset.range n).map (rightRiserEmbedding i r)

lemma rightRiserEdges_card (i : Fin (k + 1)) (r n : ℕ) :
    (rightRiserEdges i r n).card = n := by
  simp [rightRiserEdges]

lemma mem_rightRiserEdges {i : Fin (k + 1)} {r n : ℕ} {e : gridGraph.edgeSet} :
    e ∈ rightRiserEdges i r n ↔ ∃ j < n, capRightEdge i (r + 1 + j) = e := by
  simp only [rightRiserEdges, Finset.mem_map, Finset.mem_range]
  constructor <;> rintro ⟨j, hj, hje⟩ <;> exact ⟨j, hj, hje⟩

/-- Open precisely on the fresh right-riser coordinates. -/
def rightRiserCylinder (i : Fin (k + 1)) (r n : ℕ) :
    Set (gridGraph.edgeSet → Bool) :=
  CoordinateCylinder (rightRiserEdges i r n) (fun _ => true)

lemma dependsOnCoordinates_rightRiserCylinder (i : Fin (k + 1)) (r n : ℕ) :
    FKLimit.DependsOnCoordinates (rightRiserCylinder i r n) (rightRiserEdges i r n) := by
  intro ω η h
  simp only [rightRiserCylinder, mem_coordinateCylinder]
  constructor <;> intro hω e he
  · rw [← h e he]
    exact hω e he
  · rw [h e he]
    exact hω e he

lemma measurableSet_rightRiserCylinder (i : Fin (k + 1)) (r n : ℕ) :
    MeasurableSet (rightRiserCylinder i r n) :=
  (dependsOnCoordinates_rightRiserCylinder i r n).measurableSet

lemma isUpperSet_rightRiserCylinder (i : Fin (k + 1)) (r n : ℕ) :
    IsUpperSet (rightRiserCylinder i r n) := by
  intro ω η hωη hω
  apply mem_coordinateCylinder.mpr
  intro e he
  exact (Bool.le_iff_imp.mp (hωη e)) (mem_coordinateCylinder.mp hω e he)

theorem measure_rightRiserCylinder (p : unitInterval) (i : Fin (k + 1)) (r n : ℕ) :
    (percolation gridGraph p) (rightRiserCylinder i r n) =
      (ENNReal.ofReal (p : ℝ)) ^ n := by
  rw [rightRiserCylinder, measure_coordinateCylinder_allTrue, rightRiserEdges_card]

lemma capRightEdge_eq_true_of_mem_rightRiserCylinder
    {ω : gridGraph.edgeSet → Bool} {i : Fin (k + 1)} {r n : ℕ}
    (hω : ω ∈ rightRiserCylinder i r n) {j : ℕ} (hj : j < n) :
    ω (capRightEdge i (r + 1 + j)) = true := by
  apply mem_coordinateCylinder.mp hω
  exact mem_rightRiserEdges.mpr ⟨j, hj, rfl⟩

/-- Every fresh right riser avoids the original attachment box. -/
lemma capRightEdge_not_mem_original_boxEdges_of_le
    {i : Fin (k + 1)} {r s : ℕ} (hrs : r ≤ s)
    {e : gridGraph.edgeSet} (he : e ∈ boxEdges k (r + 1))
    (hee : e = capRightEdge i s) : False := by
  subst e
  apply capRightEdge_not_mem_boxEdges i s
  exact boxEdges_mono_height (Nat.add_le_add_right hrs 1) he

lemma disjoint_original_boxEdges_rightRiserEdges (i : Fin (k + 1)) (r n : ℕ) :
    Disjoint (boxEdges k (r + 1) : Set gridGraph.edgeSet)
      (rightRiserEdges i r n : Set gridGraph.edgeSet) := by
  apply Set.disjoint_left.mpr
  intro e heBox heRiser
  obtain ⟨j, hj, rfl⟩ := mem_rightRiserEdges.mp heRiser
  exact capRightEdge_not_mem_original_boxEdges_of_le (i := i)
    (r := r) (s := r + 1 + j) (by omega) heBox rfl

/-- A higher right riser is not one of the three original cap bonds. -/
lemma fresh_capRightEdge_not_mem_capEdges (i : Fin (k + 1)) (r j : ℕ) :
    capRightEdge i (r + 1 + j) ∉ capEdges i r := by
  simp [capEdges, capLeftEdge, capRightEdge, capTopEdge, capLowerLeft,
    capLowerRight, capUpperLeft, capUpperRight, Prod.ext_iff] ; omega

lemma disjoint_capEdges_rightRiserEdges (i : Fin (k + 1)) (r n : ℕ) :
    Disjoint (capEdges i r : Set gridGraph.edgeSet)
      (rightRiserEdges i r n : Set gridGraph.edgeSet) := by
  apply Set.disjoint_left.mpr
  intro e heCap heRiser
  obtain ⟨j, hj, rfl⟩ := mem_rightRiserEdges.mp heRiser
  exact fresh_capRightEdge_not_mem_capEdges i r j heCap

lemma disjoint_cappedAttachedSupport_rightRiserEdges (i : Fin (k + 1)) (r n : ℕ) :
    Disjoint (cappedAttachedSupport i r : Set gridGraph.edgeSet)
      (rightRiserEdges i r n : Set gridGraph.edgeSet) := by
  apply Set.disjoint_left.mpr
  intro e heSupport heRiser
  have heSupport' : e ∈ cappedAttachedSupport i r := heSupport
  rw [cappedAttachedSupport, Finset.mem_union] at heSupport'
  rcases heSupport' with heBox | heCap
  · exact Set.disjoint_left.mp (disjoint_original_boxEdges_rightRiserEdges i r n)
      heBox heRiser
  · exact Set.disjoint_left.mp (disjoint_capEdges_rightRiserEdges i r n) heCap heRiser

/-- Fresh left and right risers are disjoint by their horizontal coordinates. -/
lemma disjoint_upperRiserEdges_rightRiserEdges (i : Fin (k + 1)) (r m n : ℕ) :
    Disjoint (upperRiserEdges i r m : Set gridGraph.edgeSet)
      (rightRiserEdges i r n : Set gridGraph.edgeSet) := by
  apply Set.disjoint_left.mpr
  intro e heLeft heRight
  obtain ⟨a, ha, rfl⟩ := mem_upperRiserEdges.mp heLeft
  obtain ⟨b, hb, h⟩ := mem_rightRiserEdges.mp heRight
  have h' := congrArg Subtype.val h
  simp only [capLeftEdge, capRightEdge, Sym2.eq_iff] at h'
  rcases h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    have hx := congrArg Prod.fst h₁ <;>
    simp only [capLowerLeft, capUpperLeft, capLowerRight] at hx <;>
    omega

/-- The three open pieces of the two-sided construction: cap, left and right. -/
def crossCapEdges (i : Fin (k + 1)) (r m n : ℕ) : Finset gridGraph.edgeSet :=
  (capEdges i r ∪ upperRiserEdges i r m) ∪ rightRiserEdges i r n

/-- Open precisely on the cap and on both finite riser branches. -/
def crossCapCylinder (i : Fin (k + 1)) (r m n : ℕ) :
    Set (gridGraph.edgeSet → Bool) :=
  (capCylinder i r ∩ upperRiserCylinder i r m) ∩ rightRiserCylinder i r n

lemma mem_crossCapCylinder_iff {ω : gridGraph.edgeSet → Bool}
    {i : Fin (k + 1)} {r m n : ℕ} :
    ω ∈ crossCapCylinder i r m n ↔
      ω ∈ CoordinateCylinder (crossCapEdges i r m n) (fun _ => true) := by
  simp only [crossCapCylinder, crossCapEdges, capCylinder, upperRiserCylinder,
    rightRiserCylinder, Set.mem_inter_iff, mem_coordinateCylinder, Finset.mem_union]
  constructor
  · rintro ⟨⟨hc, hl⟩, hr⟩ e he
    rcases he with (he | he) | he
    · exact hc e he
    · exact hl e he
    · exact hr e he
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro e he <;> exact h e (by simp [he])

lemma dependsOnCoordinates_crossCapCylinder (i : Fin (k + 1)) (r m n : ℕ) :
    FKLimit.DependsOnCoordinates (crossCapCylinder i r m n) (crossCapEdges i r m n) := by
  intro ω η h
  rw [mem_crossCapCylinder_iff, mem_crossCapCylinder_iff]
  simp only [mem_coordinateCylinder]
  constructor <;> intro hω e he
  · rw [← h e he]
    exact hω e he
  · rw [h e he]
    exact hω e he

lemma measurableSet_crossCapCylinder (i : Fin (k + 1)) (r m n : ℕ) :
    MeasurableSet (crossCapCylinder i r m n) :=
  (dependsOnCoordinates_crossCapCylinder i r m n).measurableSet

/-- The joint cap-and-two-branch event is genuinely increasing. -/
lemma isUpperSet_crossCapCylinder (i : Fin (k + 1)) (r m n : ℕ) :
    IsUpperSet (crossCapCylinder i r m n) := by
  intro ω η hωη hω
  rw [mem_crossCapCylinder_iff] at hω ⊢
  apply mem_coordinateCylinder.mpr
  intro e he
  exact (Bool.le_iff_imp.mp (hωη e)) (mem_coordinateCylinder.mp hω e he)

/-- The all-open configuration realizes every finite cross-cap cylinder. -/
lemma crossCapCylinder_nonempty (i : Fin (k + 1)) (r m n : ℕ) :
    (crossCapCylinder i r m n).Nonempty := by
  refine ⟨fun _ => true, ?_⟩
  rw [mem_crossCapCylinder_iff]
  intro e he
  rfl

lemma disjoint_capEdges_upperRiserEdges_rightRiserEdges
    (i : Fin (k + 1)) (r m n : ℕ) :
    Disjoint ((capEdges i r ∪ upperRiserEdges i r m : Finset gridGraph.edgeSet) :
      Set gridGraph.edgeSet) (rightRiserEdges i r n : Set gridGraph.edgeSet) := by
  apply Set.disjoint_left.mpr
  intro e he hright
  have he' : e ∈ capEdges i r ∪ upperRiserEdges i r m := he
  rw [Finset.mem_union] at he'
  rcases he' with he | he
  · exact Set.disjoint_left.mp (disjoint_capEdges_rightRiserEdges i r n) he hright
  · exact Set.disjoint_left.mp (disjoint_upperRiserEdges_rightRiserEdges i r m n) he hright

lemma crossCapEdges_card (i : Fin (k + 1)) (r m n : ℕ) :
    (crossCapEdges i r m n).card = 3 + m + n := by
  have hleft : Disjoint (capEdges i r) (upperRiserEdges i r m) := by
    apply Finset.disjoint_left.mpr
    intro e heCap heLeft
    exact Set.disjoint_left.mp (disjoint_capEdges_upperRiserEdges i r m) heCap heLeft
  have hright : Disjoint (capEdges i r ∪ upperRiserEdges i r m)
      (rightRiserEdges i r n) := by
    apply Finset.disjoint_left.mpr
    intro e he heRight
    exact Set.disjoint_left.mp
      (disjoint_capEdges_upperRiserEdges_rightRiserEdges i r m n) he heRight
  rw [crossCapEdges, Finset.card_union_eq_card_add_card.mpr hright,
    Finset.card_union_eq_card_add_card.mpr hleft, capEdges_card, upperRiserEdges_card,
    rightRiserEdges_card]

/-- Exact unconditional mass of the increasing two-branch open certificate. -/
theorem measure_crossCapCylinder (p : unitInterval) (i : Fin (k + 1)) (r m n : ℕ) :
    (percolation gridGraph p) (crossCapCylinder i r m n) =
      (ENNReal.ofReal (p : ℝ)) ^ (3 + m + n) := by
  have hset : crossCapCylinder i r m n =
      CoordinateCylinder (crossCapEdges i r m n) (fun _ => true) :=
    Set.ext fun _ => mem_crossCapCylinder_iff
  rw [hset, measure_coordinateCylinder_allTrue, crossCapEdges_card]

/-- Interior nonvacuity in measure, not merely by inclusion of a positive event. -/
theorem measure_crossCapCylinder_pos (p : unitInterval)
    (hp : 0 < (p : ℝ)) (i : Fin (k + 1)) (r m n : ℕ) :
    0 < (percolation gridGraph p) (crossCapCylinder i r m n) := by
  rw [measure_crossCapCylinder]
  exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hp) _

/-- The capped attachment together with both finite fresh branches. -/
def CappedRiserFork (i : Fin (k + 1)) (r m n : ℕ) :
    Set (gridGraph.edgeSet → Bool) :=
  (CappedAttachedStratum i r ∩ upperRiserCylinder i r m) ∩ rightRiserCylinder i r n

lemma measurableSet_cappedRiserFork (i : Fin (k + 1)) (r m n : ℕ) :
    MeasurableSet (CappedRiserFork i r m n) :=
  (measurableSet_cappedRiserStratum i r m).inter (measurableSet_rightRiserCylinder i r n)

lemma dependsOnCoordinates_cappedRiserStratum (i : Fin (k + 1)) (r m : ℕ) :
    FKLimit.DependsOnCoordinates (CappedRiserStratum i r m)
      (cappedAttachedSupport i r ∪ upperRiserEdges i r m) := by
  intro ω η h
  change (ω ∈ CappedAttachedStratum i r ∧ ω ∈ upperRiserCylinder i r m) ↔
    (η ∈ CappedAttachedStratum i r ∧ η ∈ upperRiserCylinder i r m)
  apply and_congr
  · apply dependsOnCoordinates_cappedAttachedStratum i r
    intro e he
    exact h e (Finset.mem_union_left _ he)
  · apply dependsOnCoordinates_upperRiserCylinder i r m
    intro e he
    exact h e (Finset.mem_union_right _ he)

lemma disjoint_cappedRiserSupport_rightRiserEdges (i : Fin (k + 1)) (r m n : ℕ) :
    Disjoint ((cappedAttachedSupport i r ∪ upperRiserEdges i r m : Finset gridGraph.edgeSet) :
      Set gridGraph.edgeSet) (rightRiserEdges i r n : Set gridGraph.edgeSet) := by
  apply Set.disjoint_left.mpr
  intro e he hright
  have he' : e ∈ cappedAttachedSupport i r ∪ upperRiserEdges i r m := he
  rw [Finset.mem_union] at he'
  rcases he' with he | he
  · exact Set.disjoint_left.mp (disjoint_cappedAttachedSupport_rightRiserEdges i r n) he hright
  · exact Set.disjoint_left.mp (disjoint_upperRiserEdges_rightRiserEdges i r m n) he hright

/-- Exact mass after a capped attachment: the two fresh branches are independent
of it and of one another on their proved finite supports. -/
theorem measure_cappedRiserFork (p : unitInterval) (i : Fin (k + 1)) (r m n : ℕ) :
    (percolation gridGraph p) (CappedRiserFork i r m n) =
      (percolation gridGraph p) (CappedAttachedStratum i r) *
        (ENNReal.ofReal (p : ℝ)) ^ (m + n) := by
  have hfactor : (percolation gridGraph p) (CappedRiserFork i r m n) =
      (percolation gridGraph p) (CappedRiserStratum i r m) *
        (percolation gridGraph p) (rightRiserCylinder i r n) := by
    apply measure_inter_eq_mul_of_dependsOn
      (measurableSet_cappedRiserStratum i r m) (measurableSet_rightRiserCylinder i r n)
    · intro ω η h
      exact propext (dependsOnCoordinates_cappedRiserStratum i r m ω η h)
    · intro ω η h
      exact propext (dependsOnCoordinates_rightRiserCylinder i r n ω η h)
    · exact disjoint_cappedRiserSupport_rightRiserEdges i r m n
  rw [hfactor, measure_cappedRiserStratum, measure_rightRiserCylinder,
    mul_assoc, ← pow_add]

/-- The enlarged two-branch event has exact conditional probability `p^(m+n)`
after the whole original capped attachment. -/
theorem cond_cappedAttachedStratum_cappedRiserFork
    (p : unitInterval) (i : Fin (k + 1)) (r m n : ℕ)
    (hC : (percolation gridGraph p) (CappedAttachedStratum i r) ≠ 0) :
    (percolation gridGraph p)[CappedRiserFork i r m n | CappedAttachedStratum i r] =
      (ENNReal.ofReal (p : ℝ)) ^ (m + n) := by
  have hsub : CappedRiserFork i r m n ⊆ CappedAttachedStratum i r :=
    fun _ hω => hω.1.1
  rw [ProbabilityTheory.cond_apply (measurableSet_cappedAttachedStratum i r),
    Set.inter_eq_right.mpr hsub, measure_cappedRiserFork, ← mul_assoc,
    ENNReal.inv_mul_cancel hC (measure_ne_top _ _), one_mul]

/-- The public top-two cap has positive mass for every finite fork at interior
parameters. -/
theorem measure_cappedRiserFork_topTwo_pos (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (m n : ℕ) :
    0 < (percolation gridGraph p) (CappedRiserFork (k := 0) 0 1 m n) := by
  rw [measure_cappedRiserFork]
  exact ENNReal.mul_pos
    (ne_of_gt (measure_cappedAttachedStratum_topTwo_pos p hp0 hp1))
    (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hp0)))

/-- The vertices on the vertical line above the cap's right roof contact. -/
def rightTowerVertex (i : Fin (k + 1)) (r j : ℕ) : GridV :=
  (((i : ℕ) : ℤ) + 1, (r : ℤ) + 2 + (j : ℤ))

lemma rightTowerVertex_zero (i : Fin (k + 1)) (r : ℕ) :
    rightTowerVertex i r 0 = capUpperRight i r := by
  apply Prod.ext
  · rfl
  · simp [rightTowerVertex, capUpperRight]
    ring

lemma capLowerRight_fresh_eq_rightTowerVertex (i : Fin (k + 1)) (r j : ℕ) :
    capLowerRight i (r + 1 + j) = rightTowerVertex i r j := by
  apply Prod.ext
  · rfl
  · simp only [capLowerRight, rightTowerVertex, Nat.cast_add, Nat.cast_one]
    ring

lemma capUpperRight_fresh_eq_rightTowerVertex (i : Fin (k + 1)) (r j : ℕ) :
    capUpperRight i (r + 1 + j) = rightTowerVertex i r (j + 1) := by
  apply Prod.ext
  · rfl
  · simp only [capUpperRight, rightTowerVertex, Nat.cast_add, Nat.cast_one]
    ring

lemma rightTowerVertex_injective (i : Fin (k + 1)) (r : ℕ) :
    Function.Injective (rightTowerVertex i r) := by
  intro a b hab
  have hy := congrArg Prod.snd hab
  simp only [rightTowerVertex] at hy
  omega

lemma rightTowerAdj_of_capRightEdge_eq_true {ω : gridGraph.edgeSet → Bool}
    (i : Fin (k + 1)) (r j : ℕ)
    (hopen : ω (capRightEdge i (r + 1 + j)) = true) :
    (openGraph gridGraph (openSet ω)).Adj
      (rightTowerVertex i r j) (rightTowerVertex i r (j + 1)) := by
  have h := (openGraph_adj_iff gridGraph ω _ _).mpr
    ⟨capRightGridAdj i (r + 1 + j), hopen⟩
  rwa [capLowerRight_fresh_eq_rightTowerVertex,
    capUpperRight_fresh_eq_rightTowerVertex] at h

/-- The explicit open vertical walk supplied by the fresh right coordinates. -/
def rightTowerWalk {ω : gridGraph.edgeSet → Bool} (i : Fin (k + 1)) (r : ℕ) :
    ∀ (n : ℕ), (∀ j < n, ω (capRightEdge i (r + 1 + j)) = true) →
      (openGraph gridGraph (openSet ω)).Walk
        (rightTowerVertex i r 0) (rightTowerVertex i r n)
  | 0, _ => SimpleGraph.Walk.nil
  | n + 1, h => (rightTowerWalk i r n (fun j hj => h j (by omega))).concat
      (rightTowerAdj_of_capRightEdge_eq_true i r n (h n (by omega)))

lemma rightTowerWalk_length {ω : gridGraph.edgeSet → Bool}
    (i : Fin (k + 1)) (r n : ℕ)
    (hopen : ∀ j < n, ω (capRightEdge i (r + 1 + j)) = true) :
    (rightTowerWalk i r n hopen).length = n := by
  revert hopen
  induction n with
  | zero => intro hopen; rfl
  | succ n ih =>
      intro hopen
      simp only [rightTowerWalk, SimpleGraph.Walk.length_concat]
      rw [ih]

lemma rightTowerWalk_support {ω : gridGraph.edgeSet → Bool}
    (i : Fin (k + 1)) (r n : ℕ)
    (hopen : ∀ j < n, ω (capRightEdge i (r + 1 + j)) = true) :
    (rightTowerWalk i r n hopen).support =
      (List.range (n + 1)).map (rightTowerVertex i r) := by
  revert hopen
  induction n with
  | zero => intro hopen; rfl
  | succ n ih =>
      intro hopen
      simp only [rightTowerWalk, SimpleGraph.Walk.support_concat]
      rw [ih]
      simp [List.range_succ]

/-- The fresh right risers form a genuine simple path. -/
lemma rightTowerWalk_isPath {ω : gridGraph.edgeSet → Bool}
    (i : Fin (k + 1)) (r n : ℕ)
    (hopen : ∀ j < n, ω (capRightEdge i (r + 1 + j)) = true) :
    (rightTowerWalk i r n hopen).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  rw [rightTowerWalk_support]
  exact List.nodup_range.map (rightTowerVertex_injective i r)

/-- Concatenation of the reversed left tower, the cap roof, and the right tower.
The endpoints are the two prescribed branch tips. -/
def crossCapWalk {ω : gridGraph.edgeSet → Bool} (i : Fin (k + 1)) (r m n : ℕ)
    (hleft : ∀ j < m, ω (capLeftEdge i (r + 1 + j)) = true)
    (hright : ∀ j < n, ω (capRightEdge i (r + 1 + j)) = true)
    (hroof : (openGraph gridGraph (openSet ω)).Adj
      (towerVertex i r 0) (rightTowerVertex i r 0)) :
    (openGraph gridGraph (openSet ω)).Walk
      (towerVertex i r m) (rightTowerVertex i r n) :=
  ((towerWalk i r m hleft).reverse.concat hroof).append (rightTowerWalk i r n hright)

lemma crossCapWalk_length {ω : gridGraph.edgeSet → Bool}
    (i : Fin (k + 1)) (r m n : ℕ)
    (hleft : ∀ j < m, ω (capLeftEdge i (r + 1 + j)) = true)
    (hright : ∀ j < n, ω (capRightEdge i (r + 1 + j)) = true)
    (hroof : (openGraph gridGraph (openSet ω)).Adj
      (towerVertex i r 0) (rightTowerVertex i r 0)) :
    (crossCapWalk i r m n hleft hright hroof).length = m + 1 + n := by
  simp [crossCapWalk, towerWalk_length, rightTowerWalk_length]

/-- The exact support of the cross-cap walk. The shared roof endpoint occurs
only once because append removes the duplicate at the join. -/
lemma crossCapWalk_support {ω : gridGraph.edgeSet → Bool}
    (i : Fin (k + 1)) (r m n : ℕ)
    (hleft : ∀ j < m, ω (capLeftEdge i (r + 1 + j)) = true)
    (hright : ∀ j < n, ω (capRightEdge i (r + 1 + j)) = true)
    (hroof : (openGraph gridGraph (openSet ω)).Adj
      (towerVertex i r 0) (rightTowerVertex i r 0)) :
    (crossCapWalk i r m n hleft hright hroof).support =
      ((List.range (m + 1)).map (towerVertex i r)).reverse ++
        (List.range (n + 1)).map (rightTowerVertex i r) := by
  have hdrop :
      (((towerWalk i r m hleft).reverse.concat hroof).support.dropLast) =
        (towerWalk i r m hleft).reverse.support := by
    simp
  rw [crossCapWalk, SimpleGraph.Walk.support_append_eq_support_dropLast_append,
    hdrop, SimpleGraph.Walk.support_reverse, towerWalk_support, rightTowerWalk_support]

/-- The cross-cap walk is simple: its support consists of the reversed left
vertex list followed by the right vertex list, and the two vertical lines have
different horizontal coordinates. -/
lemma crossCapWalk_isPath {ω : gridGraph.edgeSet → Bool}
    (i : Fin (k + 1)) (r m n : ℕ)
    (hleft : ∀ j < m, ω (capLeftEdge i (r + 1 + j)) = true)
    (hright : ∀ j < n, ω (capRightEdge i (r + 1 + j)) = true)
    (hroof : (openGraph gridGraph (openSet ω)).Adj
      (towerVertex i r 0) (rightTowerVertex i r 0)) :
    (crossCapWalk i r m n hleft hright hroof).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  rw [crossCapWalk_support]
  apply List.Nodup.append
  · exact List.nodup_reverse.mpr (List.nodup_range.map (towerVertex_injective i r))
  · exact List.nodup_range.map (rightTowerVertex_injective i r)
  · rw [List.disjoint_left]
    intro x hxleft hxright
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hxleft)
    obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hxright
    have hx := congrArg Prod.fst hEq
    simp only [rightTowerVertex, towerVertex] at hx
    omega

/-- Every increasing cross-cap certificate contains an actual simple open path
of length `m+1+n` between its left and right branch tips. -/
theorem exists_simple_crossCapWalk_of_mem_crossCapCylinder
    {ω : gridGraph.edgeSet → Bool} {i : Fin (k + 1)} {r m n : ℕ}
    (hω : ω ∈ crossCapCylinder i r m n) :
    ∃ w : (openGraph gridGraph (openSet ω)).Walk
      (towerVertex i r m) (rightTowerVertex i r n),
      w.IsPath ∧ w.length = m + 1 + n := by
  have hleft : ∀ j < m, ω (capLeftEdge i (r + 1 + j)) = true := by
    intro j hj
    exact capLeftEdge_eq_true_of_mem_upperRiserCylinder hω.1.2 hj
  have hright : ∀ j < n, ω (capRightEdge i (r + 1 + j)) = true := by
    intro j hj
    exact capRightEdge_eq_true_of_mem_rightRiserCylinder hω.2 hj
  have hroof : (openGraph gridGraph (openSet ω)).Adj
      (towerVertex i r 0) (rightTowerVertex i r 0) := by
    rw [towerVertex_zero, rightTowerVertex_zero]
    apply (openGraph_adj_iff gridGraph ω _ _).mpr
    exact ⟨capTopGridAdj i r, (mem_capCylinder.mp hω.1.1).2.1⟩
  exact ⟨crossCapWalk i r m n hleft hright hroof,
    crossCapWalk_isPath i r m n hleft hright hroof,
    crossCapWalk_length i r m n hleft hright hroof⟩

/-- The same actual cross-cap connection occurs on the full capped-attachment
fork, whose extra non-open history constraints are irrelevant to the path. -/
theorem exists_simple_crossCapWalk_of_mem_cappedRiserFork
    {ω : gridGraph.edgeSet → Bool} {i : Fin (k + 1)} {r m n : ℕ}
    (hω : ω ∈ CappedRiserFork i r m n) :
    ∃ w : (openGraph gridGraph (openSet ω)).Walk
      (towerVertex i r m) (rightTowerVertex i r n),
      w.IsPath ∧ w.length = m + 1 + n := by
  apply exists_simple_crossCapWalk_of_mem_crossCapCylinder
  exact ⟨⟨hω.1.1.2, hω.1.2⟩, hω.2⟩

/-- A capped fork simultaneously contains the previously constructed genuine
open four-cycle and the new simple path between its two finite branch tips.
The cycle and path may share the original cap; no edge-disjointness is claimed. -/
theorem exists_simple_cap_cycle_and_crossCapWalk_of_mem_cappedRiserFork
    {ω : gridGraph.edgeSet → Bool} {i : Fin (k + 1)} {r m n : ℕ}
    (hω : ω ∈ CappedRiserFork i r m n) :
    (∃ A : FirstHeightAttachment ω k r,
      ∃ c : (openGraph gridGraph (openSet ω)).Walk A.topDart.fst.1 A.topDart.fst.1,
        c.IsCycle ∧ c.length = 4) ∧
    ∃ w : (openGraph gridGraph (openSet ω)).Walk
      (towerVertex i r m) (rightTowerVertex i r n),
        w.IsPath ∧ w.length = m + 1 + n := by
  constructor
  · apply exists_simple_cap_cycle_of_mem_cappedFirstHeight
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    apply Set.mem_iUnion.mpr
    exact ⟨Finset.mem_univ i, hω.1.1⟩
  · exact exists_simple_crossCapWalk_of_mem_cappedRiserFork hω

end

end FK.OrdinaryFirstCrossingRiserFork

#print axioms FK.OrdinaryFirstCrossingRiserFork.rightRiserEmbedding
#print axioms FK.OrdinaryFirstCrossingRiserFork.disjoint_upperRiserEdges_rightRiserEdges
#print axioms FK.OrdinaryFirstCrossingRiserFork.crossCapEdges_card
#print axioms FK.OrdinaryFirstCrossingRiserFork.isUpperSet_crossCapCylinder
#print axioms FK.OrdinaryFirstCrossingRiserFork.crossCapCylinder_nonempty
#print axioms FK.OrdinaryFirstCrossingRiserFork.measure_crossCapCylinder
#print axioms FK.OrdinaryFirstCrossingRiserFork.measure_crossCapCylinder_pos
#print axioms FK.OrdinaryFirstCrossingRiserFork.measure_cappedRiserFork
#print axioms FK.OrdinaryFirstCrossingRiserFork.cond_cappedAttachedStratum_cappedRiserFork
#print axioms FK.OrdinaryFirstCrossingRiserFork.measure_cappedRiserFork_topTwo_pos
#print axioms FK.OrdinaryFirstCrossingRiserFork.rightTowerWalk_support
#print axioms FK.OrdinaryFirstCrossingRiserFork.rightTowerWalk_isPath
#print axioms FK.OrdinaryFirstCrossingRiserFork.crossCapWalk_support
#print axioms FK.OrdinaryFirstCrossingRiserFork.crossCapWalk_length
#print axioms FK.OrdinaryFirstCrossingRiserFork.crossCapWalk_isPath
#print axioms FK.OrdinaryFirstCrossingRiserFork.exists_simple_crossCapWalk_of_mem_crossCapCylinder
#print axioms FK.OrdinaryFirstCrossingRiserFork.exists_simple_crossCapWalk_of_mem_cappedRiserFork
#print axioms FK.OrdinaryFirstCrossingRiserFork.exists_simple_cap_cycle_and_crossCapWalk_of_mem_cappedRiserFork
