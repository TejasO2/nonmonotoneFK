import FK.FirstCrossingExteriorCap

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.OrdinaryFirstCrossingRiserTower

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

noncomputable section

variable {k : ℕ}

/-- The fresh riser stages above the original exterior cap. -/
def upperRiserEmbedding (i : Fin (k + 1)) (r : ℕ) : ℕ ↪ gridGraph.edgeSet where
  toFun j := capLeftEdge i (r + 1 + j)
  inj' := by
    intro a b hab
    have h := congrArg Subtype.val hab
    simp only [capLeftEdge, Sym2.eq_iff] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hy : (((r + 1 + a : ℕ) : ℤ) + 1) = (((r + 1 + b : ℕ) : ℤ) + 1) :=
        congrArg Prod.snd h₁
      omega
    · have hy : (((r + 1 + a : ℕ) : ℤ) + 1) =
          ((((r + 1 + b : ℕ) : ℤ) + 1) + 1) := congrArg Prod.snd h₁
      have hy' : ((((r + 1 + a : ℕ) : ℤ) + 1) + 1) =
          (((r + 1 + b : ℕ) : ℤ) + 1) := congrArg Prod.snd h₂
      omega

/-- The finite support of `n` fresh vertical risers above the original cap. -/
def upperRiserEdges (i : Fin (k + 1)) (r n : ℕ) : Finset gridGraph.edgeSet :=
  (Finset.range n).map (upperRiserEmbedding i r)

lemma upperRiserEdges_card (i : Fin (k + 1)) (r n : ℕ) :
    (upperRiserEdges i r n).card = n := by
  simp [upperRiserEdges]

lemma mem_upperRiserEdges {i : Fin (k + 1)} {r n : ℕ} {e : gridGraph.edgeSet} :
    e ∈ upperRiserEdges i r n ↔ ∃ j < n, capLeftEdge i (r + 1 + j) = e := by
  simp only [upperRiserEdges, Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, hje⟩
    refine ⟨j, hj, ?_⟩
    exact hje
  · rintro ⟨j, hj, hje⟩
    exact ⟨j, hj, hje⟩

/-- Open precisely on the `n` fresh riser coordinates. -/
def upperRiserCylinder (i : Fin (k + 1)) (r n : ℕ) :
    Set (gridGraph.edgeSet → Bool) :=
  CoordinateCylinder (upperRiserEdges i r n) (fun _ => true)

lemma dependsOnCoordinates_upperRiserCylinder (i : Fin (k + 1)) (r n : ℕ) :
    FKLimit.DependsOnCoordinates (upperRiserCylinder i r n) (upperRiserEdges i r n) := by
  intro ω η h
  simp only [upperRiserCylinder, mem_coordinateCylinder]
  constructor <;> intro hω e he
  · rw [← h e he]
    exact hω e he
  · rw [h e he]
    exact hω e he

lemma measurableSet_upperRiserCylinder (i : Fin (k + 1)) (r n : ℕ) :
    MeasurableSet (upperRiserCylinder i r n) :=
  (dependsOnCoordinates_upperRiserCylinder i r n).measurableSet

/-- The fresh `n`-riser cylinder has exact unconditional mass `p^n`. -/
theorem measure_upperRiserCylinder (p : unitInterval) (i : Fin (k + 1)) (r n : ℕ) :
    (percolation gridGraph p) (upperRiserCylinder i r n) =
      (ENNReal.ofReal (p : ℝ)) ^ n := by
  rw [upperRiserCylinder, measure_coordinateCylinder_allTrue, upperRiserEdges_card]

lemma capLeftEdge_eq_true_of_mem_upperRiserCylinder
    {ω : gridGraph.edgeSet → Bool} {i : Fin (k + 1)} {r n : ℕ}
    (hω : ω ∈ upperRiserCylinder i r n) {j : ℕ} (hj : j < n) :
    ω (capLeftEdge i (r + 1 + j)) = true := by
  apply mem_coordinateCylinder.mp hω
  exact mem_upperRiserEdges.mpr ⟨j, hj, rfl⟩

/-- Every fresh riser avoids the original attachment box. -/
lemma capLeftEdge_not_mem_original_boxEdges_of_le
    {i : Fin (k + 1)} {r s : ℕ} (hrs : r ≤ s)
    {e : gridGraph.edgeSet} (he : e ∈ boxEdges k (r + 1))
    (hee : e = capLeftEdge i s) : False := by
  subst e
  apply capLeftEdge_not_mem_boxEdges i s
  exact boxEdges_mono_height (Nat.add_le_add_right hrs 1) he

lemma disjoint_original_boxEdges_upperRiserEdges (i : Fin (k + 1)) (r n : ℕ) :
    Disjoint (boxEdges k (r + 1) : Set gridGraph.edgeSet)
      (upperRiserEdges i r n : Set gridGraph.edgeSet) := by
  apply Set.disjoint_left.mpr
  intro e heBox heRiser
  obtain ⟨j, hj, rfl⟩ := mem_upperRiserEdges.mp heRiser
  exact capLeftEdge_not_mem_original_boxEdges_of_le (i := i)
    (r := r) (s := r + 1 + j) (by omega) heBox rfl

/-- A higher left riser is not one of the three original cap bonds. -/
lemma fresh_capLeftEdge_not_mem_capEdges (i : Fin (k + 1)) (r j : ℕ) :
    capLeftEdge i (r + 1 + j) ∉ capEdges i r := by
  simp [capEdges, capLeftEdge, capTopEdge, capRightEdge, capLowerLeft,
    capLowerRight, capUpperLeft, capUpperRight, Prod.ext_iff] ; omega

lemma disjoint_capEdges_upperRiserEdges (i : Fin (k + 1)) (r n : ℕ) :
    Disjoint (capEdges i r : Set gridGraph.edgeSet)
      (upperRiserEdges i r n : Set gridGraph.edgeSet) := by
  apply Set.disjoint_left.mpr
  intro e heCap heRiser
  obtain ⟨j, hj, rfl⟩ := mem_upperRiserEdges.mp heRiser
  exact fresh_capLeftEdge_not_mem_capEdges i r j heCap

/-- A finite support for the original capped stratum. -/
def cappedAttachedSupport (i : Fin (k + 1)) (r : ℕ) : Finset gridGraph.edgeSet :=
  boxEdges k (r + 1) ∪ capEdges i r

lemma dependsOnCoordinates_cappedAttachedStratum (i : Fin (k + 1)) (r : ℕ) :
    FKLimit.DependsOnCoordinates (CappedAttachedStratum i r) (cappedAttachedSupport i r) := by
  intro ω η h
  change (AttachedStratum (k := k) (r := r) i ω ∧ ω ∈ capCylinder i r) ↔
    (AttachedStratum (k := k) (r := r) i η ∧ η ∈ capCylinder i r)
  apply and_congr
  · apply dependsOnCoordinates_attachedStratum i
    intro e he
    exact h e (Finset.mem_union_left _ he)
  · apply dependsOnCoordinates_capCylinder i r
    intro e he
    exact h e (Finset.mem_union_right _ he)

lemma disjoint_cappedAttachedSupport_upperRiserEdges (i : Fin (k + 1)) (r n : ℕ) :
    Disjoint (cappedAttachedSupport i r : Set gridGraph.edgeSet)
      (upperRiserEdges i r n : Set gridGraph.edgeSet) := by
  apply Set.disjoint_left.mpr
  intro e heSupport heRiser
  have heSupport' : e ∈ cappedAttachedSupport i r := heSupport
  rw [cappedAttachedSupport, Finset.mem_union] at heSupport'
  rcases heSupport' with heBox | heCap
  · exact Set.disjoint_left.mp (disjoint_original_boxEdges_upperRiserEdges i r n)
      heBox heRiser
  · exact Set.disjoint_left.mp (disjoint_capEdges_upperRiserEdges i r n) heCap heRiser

/-- The original cap together with `n` additional fresh risers. -/
def CappedRiserStratum (i : Fin (k + 1)) (r n : ℕ) :
    Set (gridGraph.edgeSet → Bool) :=
  CappedAttachedStratum i r ∩ upperRiserCylinder i r n

lemma measurableSet_cappedRiserStratum (i : Fin (k + 1)) (r n : ℕ) :
    MeasurableSet (CappedRiserStratum i r n) :=
  (measurableSet_cappedAttachedStratum i r).inter (measurableSet_upperRiserCylinder i r n)

/-- Actual Bernoulli independence after the original cap: adding `n` fresh
risers multiplies the capped-stratum mass by exactly `p^n`. -/
theorem measure_cappedRiserStratum (p : unitInterval) (i : Fin (k + 1)) (r n : ℕ) :
    (percolation gridGraph p) (CappedRiserStratum i r n) =
      (percolation gridGraph p) (CappedAttachedStratum i r) *
        (ENNReal.ofReal (p : ℝ)) ^ n := by
  rw [CappedRiserStratum, ← measure_upperRiserCylinder p i r n]
  apply measure_inter_eq_mul_of_dependsOn
    (measurableSet_cappedAttachedStratum i r) (measurableSet_upperRiserCylinder i r n)
  · intro ω η h
    exact propext (dependsOnCoordinates_cappedAttachedStratum i r ω η h)
  · intro ω η h
    exact propext (dependsOnCoordinates_upperRiserCylinder i r n ω η h)
  · exact disjoint_cappedAttachedSupport_upperRiserEdges i r n

/-- Expanded exact mass relative to the original attached stratum. -/
theorem measure_cappedRiserStratum_expanded (p : unitInterval) (i : Fin (k + 1)) (r n : ℕ) :
    (percolation gridGraph p) (CappedRiserStratum i r n) =
      (percolation gridGraph p) {ω | AttachedStratum (k := k) (r := r) i ω} *
        (ENNReal.ofReal (p : ℝ)) ^ 3 * (ENNReal.ofReal (p : ℝ)) ^ n := by
  rw [measure_cappedRiserStratum, measure_cappedAttachedStratum]

/-- On a positive capped stratum, the whole fresh riser extension has
conditional probability exactly `p^n`. -/
theorem cond_cappedAttachedStratum_upperRiserCylinder
    (p : unitInterval) (i : Fin (k + 1)) (r n : ℕ)
    (hC : (percolation gridGraph p) (CappedAttachedStratum i r) ≠ 0) :
    (percolation gridGraph p)[upperRiserCylinder i r n | CappedAttachedStratum i r] =
      (ENNReal.ofReal (p : ℝ)) ^ n := by
  rw [ProbabilityTheory.cond_apply (measurableSet_cappedAttachedStratum i r),
    ← CappedRiserStratum, measure_cappedRiserStratum]
  rw [← mul_assoc, ENNReal.inv_mul_cancel hC (measure_ne_top _ _), one_mul]

/-- The same exact conditional probability for the enlarged joining event
itself, rather than for its off-support cylinder alone. -/
theorem cond_cappedAttachedStratum_cappedRiserStratum
    (p : unitInterval) (i : Fin (k + 1)) (r n : ℕ)
    (hC : (percolation gridGraph p) (CappedAttachedStratum i r) ≠ 0) :
    (percolation gridGraph p)[CappedRiserStratum i r n | CappedAttachedStratum i r] =
      (ENNReal.ofReal (p : ℝ)) ^ n := by
  have hsub : CappedRiserStratum i r n ⊆ CappedAttachedStratum i r := fun _ hω => hω.1
  rw [ProbabilityTheory.cond_apply (measurableSet_cappedAttachedStratum i r),
    Set.inter_eq_right.mpr hsub, measure_cappedRiserStratum]
  rw [← mul_assoc, ENNReal.inv_mul_cancel hC (measure_ne_top _ _), one_mul]

/-- The vertices on the vertical line above the original roof's left contact. -/
def towerVertex (i : Fin (k + 1)) (r j : ℕ) : GridV :=
  (((i : ℕ) : ℤ), (r : ℤ) + 2 + (j : ℤ))

lemma towerVertex_zero (i : Fin (k + 1)) (r : ℕ) :
    towerVertex i r 0 = capUpperLeft i r := by
  apply Prod.ext
  · rfl
  · simp [towerVertex, capUpperLeft]
    ring

lemma capLowerLeft_fresh_eq_towerVertex (i : Fin (k + 1)) (r j : ℕ) :
    capLowerLeft i (r + 1 + j) = towerVertex i r j := by
  apply Prod.ext
  · rfl
  · simp only [capLowerLeft, towerVertex, Nat.cast_add, Nat.cast_one]
    ring

lemma capUpperLeft_fresh_eq_towerVertex (i : Fin (k + 1)) (r j : ℕ) :
    capUpperLeft i (r + 1 + j) = towerVertex i r (j + 1) := by
  apply Prod.ext
  · rfl
  · simp only [capUpperLeft, towerVertex, Nat.cast_add, Nat.cast_one]
    ring

lemma towerVertex_injective (i : Fin (k + 1)) (r : ℕ) :
    Function.Injective (towerVertex i r) := by
  intro a b hab
  have hy := congrArg Prod.snd hab
  simp only [towerVertex] at hy
  omega

lemma towerAdj_of_capLeftEdge_eq_true {ω : gridGraph.edgeSet → Bool}
    (i : Fin (k + 1)) (r j : ℕ)
    (hopen : ω (capLeftEdge i (r + 1 + j)) = true) :
    (openGraph gridGraph (openSet ω)).Adj (towerVertex i r j) (towerVertex i r (j + 1)) := by
  have h := (openGraph_adj_iff gridGraph ω _ _).mpr
    ⟨capLeftGridAdj i (r + 1 + j), hopen⟩
  rwa [capLowerLeft_fresh_eq_towerVertex, capUpperLeft_fresh_eq_towerVertex] at h

/-- The explicit open vertical walk supplied by the fresh riser coordinates. -/
def towerWalk {ω : gridGraph.edgeSet → Bool} (i : Fin (k + 1)) (r : ℕ) : ∀ (n : ℕ),
    (∀ j < n, ω (capLeftEdge i (r + 1 + j)) = true) →
      (openGraph gridGraph (openSet ω)).Walk (towerVertex i r 0) (towerVertex i r n)
  | 0, _ => SimpleGraph.Walk.nil
  | n + 1, h => (towerWalk i r n (fun j hj => h j (by omega))).concat
      (towerAdj_of_capLeftEdge_eq_true i r n (h n (by omega)))

lemma towerWalk_length {ω : gridGraph.edgeSet → Bool} (i : Fin (k + 1)) (r n : ℕ)
    (hopen : ∀ j < n, ω (capLeftEdge i (r + 1 + j)) = true) :
    (towerWalk i r n hopen).length = n := by
  revert hopen
  induction n with
  | zero => intro hopen; rfl
  | succ n ih =>
      intro hopen
      simp only [towerWalk, SimpleGraph.Walk.length_concat]
      rw [ih]

lemma towerWalk_support {ω : gridGraph.edgeSet → Bool} (i : Fin (k + 1)) (r n : ℕ)
    (hopen : ∀ j < n, ω (capLeftEdge i (r + 1 + j)) = true) :
    (towerWalk i r n hopen).support = (List.range (n + 1)).map (towerVertex i r) := by
  revert hopen
  induction n with
  | zero => intro hopen; rfl
  | succ n ih =>
      intro hopen
      simp only [towerWalk, SimpleGraph.Walk.support_concat]
      rw [ih]
      simp [List.range_succ]

/-- The fresh risers form a genuine simple path of the prescribed length. -/
lemma towerWalk_isPath {ω : gridGraph.edgeSet → Bool} (i : Fin (k + 1)) (r n : ℕ)
    (hopen : ∀ j < n, ω (capLeftEdge i (r + 1 + j)) = true) :
    (towerWalk i r n hopen).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  rw [towerWalk_support]
  exact List.nodup_range.map (towerVertex_injective i r)

/-- Every enlarged capped stratum contains an actual simple length-`n` open
walk continuing from the original cap's upper-left roof contact. -/
theorem exists_simple_towerWalk_of_mem_cappedRiserStratum
    {ω : gridGraph.edgeSet → Bool} {i : Fin (k + 1)} {r n : ℕ}
    (hω : ω ∈ CappedRiserStratum i r n) :
    ∃ w : (openGraph gridGraph (openSet ω)).Walk (capUpperLeft i r) (towerVertex i r n),
      w.IsPath ∧ w.length = n := by
  rw [← towerVertex_zero i r]
  have hopen : ∀ j < n, ω (capLeftEdge i (r + 1 + j)) = true := by
    intro j hj
    exact capLeftEdge_eq_true_of_mem_upperRiserCylinder hω.2 hj
  exact ⟨towerWalk i r n hopen, towerWalk_isPath i r n hopen, towerWalk_length i r n hopen⟩

/-- Including the original cap's left riser gives a simple path of length
`n + 1` starting at the selected attachment's top-dart row. -/
theorem exists_simple_fullRiserWalk_of_mem_cappedRiserStratum
    {ω : gridGraph.edgeSet → Bool} {i : Fin (k + 1)} {r n : ℕ}
    (hω : ω ∈ CappedRiserStratum i r n) :
    ∃ w : (openGraph gridGraph (openSet ω)).Walk (capLowerLeft i r) (towerVertex i r n),
      w.IsPath ∧ w.length = n + 1 := by
  have hopen : ∀ j < n, ω (capLeftEdge i (r + 1 + j)) = true := by
    intro j hj
    exact capLeftEdge_eq_true_of_mem_upperRiserCylinder hω.2 hj
  have hL : (openGraph gridGraph (openSet ω)).Adj (capLowerLeft i r) (capUpperLeft i r) := by
    apply (openGraph_adj_iff gridGraph ω _ _).mpr
    exact ⟨capLeftGridAdj i r, (mem_capCylinder.mp hω.1.2).1⟩
  rw [← towerVertex_zero i r] at hL
  let w : (openGraph gridGraph (openSet ω)).Walk (capLowerLeft i r) (towerVertex i r n) :=
    SimpleGraph.Walk.cons hL (towerWalk i r n hopen)
  refine ⟨w, ?_, ?_⟩
  · apply SimpleGraph.Walk.IsPath.mk'
    change (capLowerLeft i r :: (towerWalk i r n hopen).support).Nodup
    rw [towerWalk_support]
    apply List.nodup_cons.mpr
    constructor
    · intro hmem
      obtain ⟨j, hj, heq⟩ := List.mem_map.mp hmem
      have hy := congrArg Prod.snd heq
      simp only [List.mem_range] at hj
      simp only [capLowerLeft, towerVertex] at hy
      omega
    · exact List.nodup_range.map (towerVertex_injective i r)
  · simp [w, towerWalk_length]

/-- The public one-edge capped example, opened additionally on any chosen
finite number of fresh risers. -/
def topTwoRiserConfig (n : ℕ) (e : gridGraph.edgeSet) : Bool :=
  if e ∈ upperRiserEdges (k := 0) 0 1 n then true else topTwoCappedConfig e

lemma topTwoRiserConfig_eq_of_mem_cappedAttachedSupport {e : gridGraph.edgeSet}
    (n : ℕ) (he : e ∈ cappedAttachedSupport (k := 0) 0 1) :
    topTwoRiserConfig n e = topTwoCappedConfig e := by
  unfold topTwoRiserConfig
  split_ifs with hRiser
  · exact (Set.disjoint_left.mp
      (disjoint_cappedAttachedSupport_upperRiserEdges (k := 0) 0 1 n) he hRiser).elim
  · rfl

lemma cappedAttachedStratum_topTwoRiserConfig (n : ℕ) :
    CappedAttachedStratum (k := 0) 0 1 (topTwoRiserConfig n) := by
  apply (dependsOnCoordinates_cappedAttachedStratum (k := 0) 0 1
    topTwoCappedConfig (topTwoRiserConfig n) (fun e he =>
      (topTwoRiserConfig_eq_of_mem_cappedAttachedSupport n he).symm)).mp
  exact ⟨attachedStratum_topTwoCappedConfig, topTwoCappedConfig_mem_capCylinder⟩

lemma topTwoRiserConfig_mem_upperRiserCylinder (n : ℕ) :
    topTwoRiserConfig n ∈ upperRiserCylinder (k := 0) 0 1 n := by
  apply mem_coordinateCylinder.mpr
  intro e he
  simp [topTwoRiserConfig, he]

/-- Nonvacuity of every finite riser extension on the actual public example. -/
theorem cappedRiserStratum_topTwo_nonempty (n : ℕ) :
    (CappedRiserStratum (k := 0) 0 1 n).Nonempty := by
  exact ⟨topTwoRiserConfig n, cappedAttachedStratum_topTwoRiserConfig n,
    topTwoRiserConfig_mem_upperRiserCylinder n⟩

/-- The original capped public stratum has positive mass at every interior
Bernoulli parameter, discharging the conditioning denominator explicitly. -/
theorem measure_cappedAttachedStratum_topTwo_pos (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    0 < (percolation gridGraph p) (CappedAttachedStratum (k := 0) 0 1) := by
  apply measure_pos_of_nonempty_dependsOnCoordinates p hp0 hp1
    (dependsOnCoordinates_cappedAttachedStratum (k := 0) 0 1)
  exact ⟨topTwoCappedConfig, attachedStratum_topTwoCappedConfig,
    topTwoCappedConfig_mem_capCylinder⟩

/-- Fully nonvacuous exact conditional law on the public example: every finite
fresh `n`-riser path has conditional probability `p^n` after the original cap. -/
theorem cond_topTwoCappedAttachedStratum_upperRiserCylinder
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (n : ℕ) :
    (percolation gridGraph p)[upperRiserCylinder (k := 0) 0 1 n |
      CappedAttachedStratum (k := 0) 0 1] = (ENNReal.ofReal (p : ℝ)) ^ n := by
  exact cond_cappedAttachedStratum_upperRiserCylinder p 0 1 n
    (ne_of_gt (measure_cappedAttachedStratum_topTwo_pos p hp0 hp1))

/-- The enlarged event itself has positive mass, not merely a nonempty set of
configurations, throughout the interior parameter range. -/
theorem measure_cappedRiserStratum_topTwo_pos (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (n : ℕ) :
    0 < (percolation gridGraph p) (CappedRiserStratum (k := 0) 0 1 n) := by
  rw [measure_cappedRiserStratum]
  apply ENNReal.mul_pos (ne_of_gt (measure_cappedAttachedStratum_topTwo_pos p hp0 hp1))
  exact pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hp0))

end

end FK.OrdinaryFirstCrossingRiserTower

#print axioms FK.OrdinaryFirstCrossingRiserTower.upperRiserEmbedding
#print axioms FK.OrdinaryFirstCrossingRiserTower.upperRiserEdges_card
#print axioms FK.OrdinaryFirstCrossingRiserTower.measure_upperRiserCylinder
#print axioms FK.OrdinaryFirstCrossingRiserTower.disjoint_original_boxEdges_upperRiserEdges
#print axioms FK.OrdinaryFirstCrossingRiserTower.disjoint_capEdges_upperRiserEdges
#print axioms FK.OrdinaryFirstCrossingRiserTower.dependsOnCoordinates_cappedAttachedStratum
#print axioms FK.OrdinaryFirstCrossingRiserTower.disjoint_cappedAttachedSupport_upperRiserEdges
#print axioms FK.OrdinaryFirstCrossingRiserTower.measure_cappedRiserStratum
#print axioms FK.OrdinaryFirstCrossingRiserTower.measure_cappedRiserStratum_expanded
#print axioms FK.OrdinaryFirstCrossingRiserTower.cond_cappedAttachedStratum_upperRiserCylinder
#print axioms FK.OrdinaryFirstCrossingRiserTower.cond_cappedAttachedStratum_cappedRiserStratum
#print axioms FK.OrdinaryFirstCrossingRiserTower.towerWalk_length
#print axioms FK.OrdinaryFirstCrossingRiserTower.towerWalk_support
#print axioms FK.OrdinaryFirstCrossingRiserTower.towerWalk_isPath
#print axioms FK.OrdinaryFirstCrossingRiserTower.exists_simple_towerWalk_of_mem_cappedRiserStratum
#print axioms FK.OrdinaryFirstCrossingRiserTower.exists_simple_fullRiserWalk_of_mem_cappedRiserStratum
#print axioms FK.OrdinaryFirstCrossingRiserTower.cappedRiserStratum_topTwo_nonempty
#print axioms FK.OrdinaryFirstCrossingRiserTower.measure_cappedAttachedStratum_topTwo_pos
#print axioms FK.OrdinaryFirstCrossingRiserTower.cond_topTwoCappedAttachedStratum_upperRiserCylinder
#print axioms FK.OrdinaryFirstCrossingRiserTower.measure_cappedRiserStratum_topTwo_pos
