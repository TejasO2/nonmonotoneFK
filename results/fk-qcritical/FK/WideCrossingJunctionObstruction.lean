import FK.OrdinaryFourWallContact
import FK.WideCrossing

/-!
# A junction obstruction for naive wide-crossing gluing

Two touching square horizontal crossings and a vertical crossing of the whole
wide rectangle do not, by themselves, imply a horizontal crossing of that
rectangle. This file constructs an actual square-lattice configuration at every
positive scale proving that non-inclusion. Its open support consists of the
left bottom segment, the right top segment, and the far-right vertical segment.
Every open component meeting the left wall is classified explicitly.

The same three-event premise has critical Bernoulli mass at least `1/8` for
scale at least two, using finite-cylinder measurability, monotonicity, and FKG.
Thus the obstruction is geometric, not a zero-probability exception. It does
not refute rightmost-crossing selection, reflection, or RSW, none of which is
asserted here.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.OrdinaryWideCrossingJunctionObstruction

open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.PrimalClosedDuality
open FK.PlaneTopology.BoxSeamBridge
open FK.OrdinarySelfDualCrossing
open FK.OrdinaryWideCrossing
open FK.OrdinaryWideCrossingSymmetry
open FK.Configuration
open FK.BernoulliShift.SquareGrid
open FK.PlaneTopology.HarrisContactCollision

noncomputable section

/-- The shifted event is finite-cylinder measurable. -/
lemma measurableSet_shiftedHorizontalCrossing (a : GridV) (k n : ℕ) :
    MeasurableSet {ω | ShiftedHorizontalCrossing a k n ω} := by
  let T : Finset gridGraph.edgeSet := (boxEdges k n).image (edgeTranslation a)
  exact (show FKLimit.DependsOnCoordinates
      {ω | ShiftedHorizontalCrossing a k n ω} T from by
    intro ω η hωη
    change PrimalOpenCrossing (backPrimal a ω) k n ↔
      PrimalOpenCrossing (backPrimal a η) k n
    apply primalOpenCrossing_congr_of_agree
    intro e he
    exact hωη (edgeTranslation a e) (Finset.mem_image.mpr ⟨e, he, rfl⟩)).measurableSet

/-- The shifted event is increasing for the pointwise Boolean order. -/
lemma isUpperSet_shiftedHorizontalCrossing (a : GridV) (k n : ℕ) :
    IsUpperSet {ω | ShiftedHorizontalCrossing a k n ω} := by
  intro ω η hωη hω
  exact primalOpenCrossing_mono_config (fun e => hωη (edgeTranslation a e)) hω

/-- Lower-left corner of the right half-box. -/
def rightOrigin (n : ℕ) : GridV := ((n : ℤ) + 1, 0)

/-- Translation taking the origin-box bottom row to the right half-box top row. -/
def rightTopOrigin (n : ℕ) : GridV := ((n : ℤ) + 1, (n : ℤ))

/-- The `i`-th vertex on the top row of a public box. -/
def topPoint (k n : ℕ) (i : Fin (k + 2)) : BVert k n :=
  ⟨(((i : ℕ) : ℤ), (n : ℤ)), by
    have hi := i.isLt
    simp only [inBox]
    push_cast
    omega⟩

/-- A horizontal top-row lattice adjacency. -/
def topBondAdj (k n : ℕ) (i : Fin (k + 1)) :
    gridAdj (((i : ℕ) : ℤ), (n : ℤ)) (((i : ℕ) : ℤ) + 1, (n : ℤ)) := by
  right
  exact ⟨rfl, Or.inr rfl⟩

/-- The actual lattice label of a top-row bond. -/
def topEdge (k n : ℕ) (i : Fin (k + 1)) : gridGraph.edgeSet :=
  ⟨s((((i : ℕ) : ℤ), (n : ℤ)), (((i : ℕ) : ℤ) + 1, (n : ℤ))),
    topBondAdj k n i⟩

/-- Translating a top-row bond of the right half-box gives its global top edge. -/
lemma edgeTranslation_rightOrigin_topEdge (n : ℕ) (i : Fin (n + 1)) :
    edgeTranslation (rightOrigin n) (topEdge n n i) =
      edgeTranslation (rightTopOrigin n) (bottomEdge n i) := by
  apply Subtype.ext
  simp [edgeTranslation_val, rightOrigin, rightTopOrigin, topEdge, bottomEdge,
    Prod.add_def, add_assoc]

/-- The far-right vertical bond from row `i` to row `i+1`. -/
def wallBondAdj (n : ℕ) (i : Fin n) :
    gridAdj (((2 * n + 2 : ℕ) : ℤ), ((i : ℕ) : ℤ))
      (((2 * n + 2 : ℕ) : ℤ), ((i : ℕ) : ℤ) + 1) := by
  left
  exact ⟨rfl, Or.inr rfl⟩

/-- The actual lattice label of `wallBondAdj`. -/
def wallEdge (n : ℕ) (i : Fin n) : gridGraph.edgeSet :=
  ⟨s((((2 * n + 2 : ℕ) : ℤ), ((i : ℕ) : ℤ)),
    (((2 * n + 2 : ℕ) : ℤ), ((i : ℕ) : ℤ) + 1)), wallBondAdj n i⟩

/-- Exact support: a left bottom path, translated right top path, and far-right wall. -/
def obstacleSupport (n : ℕ) : Set gridGraph.edgeSet :=
  Set.range (bottomEdge n) ∪
    Set.range (fun i => edgeTranslation (rightTopOrigin n) (bottomEdge n i)) ∪
      Set.range (wallEdge n)

/-- Open precisely on `obstacleSupport`. -/
def obstacleConfig (n : ℕ) : gridGraph.edgeSet → Bool :=
  fun e => decide (e ∈ obstacleSupport n)

lemma obstacleConfig_eq_true_iff (n : ℕ) (e : gridGraph.edgeSet) :
    obstacleConfig n e = true ↔ e ∈ obstacleSupport n := by
  simp [obstacleConfig]

lemma obstacle_bottom_open (n : ℕ) (i : Fin (n + 1)) :
    obstacleConfig n (bottomEdge n i) = true := by
  apply (obstacleConfig_eq_true_iff _ _).mpr
  exact Or.inl (Or.inl ⟨i, rfl⟩)

lemma obstacle_right_top_open (n : ℕ) (i : Fin (n + 1)) :
    backPrimal (rightOrigin n) (obstacleConfig n) (topEdge n n i) = true := by
  change obstacleConfig n (edgeTranslation (rightOrigin n) (topEdge n n i)) = true
  rw [edgeTranslation_rightOrigin_topEdge]
  apply (obstacleConfig_eq_true_iff _ _).mpr
  exact Or.inl (Or.inr ⟨i, rfl⟩)

lemma obstacle_wall_open (n : ℕ) (i : Fin n) :
    obstacleConfig n (wallEdge n i) = true := by
  apply (obstacleConfig_eq_true_iff _ _).mpr
  exact Or.inr ⟨i, rfl⟩

/-- One open step on the top row. -/
theorem topGraphStep {k n : ℕ} (i : Fin (k + 1))
    (ω : gridGraph.edgeSet → Bool) (hω : ω (topEdge k n i) = true) :
    (primalGraph ω k n).Adj (topPoint k n i.castSucc)
      (topPoint k n ⟨i.val + 1, by have := i.isLt; omega⟩) := by
  change bondOpen ω (((i : ℕ) : ℤ), (n : ℤ)) (((i : ℕ) : ℤ) + 1, (n : ℤ))
  exact ⟨topBondAdj k n i, hω⟩

/-- Natural-number induction form of top-row reachability. -/
lemma topReachableAux {k n : ℕ} (ω : gridGraph.edgeSet → Bool) :
    ∀ (m : ℕ) (hm : m < k + 2),
      (∀ j : Fin (k + 1), j.val < m → ω (topEdge k n j) = true) →
      (primalGraph ω k n).Reachable (topPoint k n 0)
        (topPoint k n ⟨m, hm⟩) := by
  intro m
  induction m with
  | zero => intro _ _; exact SimpleGraph.Reachable.refl _
  | succ m ih =>
      intro hm hω
      have hreach := ih (by omega) (fun j hj => hω j (by omega))
      let j : Fin (k + 1) := ⟨m, by omega⟩
      have hopen : ω (topEdge k n j) = true := hω j (by simp [j])
      have hstep := topGraphStep j ω hopen
      have hstep' : (primalGraph ω k n).Adj (topPoint k n ⟨m, by omega⟩)
          (topPoint k n ⟨m + 1, hm⟩) := hstep
      exact hreach.trans hstep'.reachable

/-- If every preceding top bond is open, the left wall reaches that top vertex. -/
lemma topReachable {k n : ℕ} (ω : gridGraph.edgeSet → Bool) :
    ∀ i : Fin (k + 2),
      (∀ j : Fin (k + 1), j.val < i.val → ω (topEdge k n j) = true) →
      (primalGraph ω k n).Reachable (topPoint k n 0) (topPoint k n i) := by
  intro i hω
  exact topReachableAux ω i.val i.isLt hω

/-- The left square has its bottom horizontal crossing. -/
theorem obstacle_leftCrossing (n : ℕ) :
    PrimalOpenCrossing (obstacleConfig n) n n := by
  refine ⟨bottomPoint n n 0, bottomPoint n n (Fin.last (n + 1)), rfl, ?_, ?_⟩
  · change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1
    push_cast
    rfl
  · apply bottomReachable
    intro j hj
    exact obstacle_bottom_open n j

/-- The right half-box, translated only horizontally, has its top crossing. -/
theorem obstacle_rightCrossing (n : ℕ) :
    ShiftedHorizontalCrossing (rightOrigin n) n n (obstacleConfig n) := by
  refine ⟨topPoint n n 0, topPoint n n (Fin.last (n + 1)), rfl, ?_, ?_⟩
  · change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1
    push_cast
    rfl
  · apply topReachable
    intro j hj
    exact obstacle_right_top_open n j

/-- Vertices on the far-right wall of the wide box. -/
def wallPoint (n : ℕ) (i : Fin (n + 1)) : BVert (2 * n + 1) n :=
  ⟨(((2 * n + 2 : ℕ) : ℤ), ((i : ℕ) : ℤ)), by
    have hi := i.isLt
    simp only [inBox]
    push_cast
    omega⟩

/-- One open vertical step on the far-right wall. -/
theorem obstacle_wallStep (n : ℕ) (i : Fin n) :
    (primalGraph (obstacleConfig n) (2 * n + 1) n).Adj
      (wallPoint n i.castSucc)
      (wallPoint n ⟨i.val + 1, by have := i.isLt; omega⟩) := by
  change bondOpen (obstacleConfig n)
    (((2 * n + 2 : ℕ) : ℤ), ((i : ℕ) : ℤ))
    (((2 * n + 2 : ℕ) : ℤ), ((i : ℕ) : ℤ) + 1)
  exact ⟨wallBondAdj n i, obstacle_wall_open n i⟩

/-- Upward reachability along the far-right wall. -/
lemma obstacle_wallReachableAux (n : ℕ) :
    ∀ (m : ℕ) (hm : m < n + 1),
      (primalGraph (obstacleConfig n) (2 * n + 1) n).Reachable
        (wallPoint n 0) (wallPoint n ⟨m, hm⟩) := by
  intro m
  induction m with
  | zero => intro _; exact SimpleGraph.Reachable.refl _
  | succ m ih =>
      intro hm
      have hreach := ih (by omega)
      let i : Fin n := ⟨m, by omega⟩
      have hstep := obstacle_wallStep n i
      have hstep' : (primalGraph (obstacleConfig n) (2 * n + 1) n).Adj
          (wallPoint n ⟨m, by omega⟩) (wallPoint n ⟨m + 1, hm⟩) := hstep
      exact hreach.trans hstep'.reachable

/-- The wide box also has an open vertical crossing. -/
theorem obstacle_wideVerticalCrossing {n : ℕ} (hn : 0 < n) :
    PrimalVerticalCrossing (obstacleConfig n) (2 * n + 1) n := by
  refine ⟨wallPoint n 0, wallPoint n (Fin.last n), rfl, ?_, ?_⟩
  · rfl
  · exact obstacle_wallReachableAux n n (by omega)

/-- The bottom segment carrying the only open component meeting the left wall. -/
def LeftSegment (n : ℕ) (p : GridV) : Prop :=
  p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ (n : ℤ) + 1

/-- The translated top segment in the right square. -/
def RightTopSegment (n : ℕ) (p : GridV) : Prop :=
  p.2 = (n : ℤ) ∧ (n : ℤ) + 1 ≤ p.1 ∧ p.1 ≤ ((2 * n + 2 : ℕ) : ℤ)

/-- The vertical segment on the far-right wall. -/
def RightWallSegment (n : ℕ) (p : GridV) : Prop :=
  p.1 = ((2 * n + 2 : ℕ) : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ (n : ℤ)

lemma leftSegment_bottom_left (n : ℕ) (i : Fin (n + 1)) :
    LeftSegment n (((i : ℕ) : ℤ), 0) := by
  have hi := i.isLt
  simp only [LeftSegment, Prod.fst, Prod.snd, true_and]
  push_cast
  omega

lemma leftSegment_bottom_right (n : ℕ) (i : Fin (n + 1)) :
    LeftSegment n (((i : ℕ) : ℤ) + 1, 0) := by
  have hi := i.isLt
  simp only [LeftSegment, Prod.fst, Prod.snd, true_and]
  push_cast
  omega

lemma rightTopSegment_bottom_left (n : ℕ) (i : Fin (n + 1)) :
    RightTopSegment n (rightTopOrigin n + (((i : ℕ) : ℤ), 0)) := by
  have hi := i.isLt
  simp only [RightTopSegment, rightTopOrigin, Prod.add_def, Prod.fst, Prod.snd,
    add_zero]
  push_cast
  simp only [true_and]
  omega

lemma rightTopSegment_bottom_right (n : ℕ) (i : Fin (n + 1)) :
    RightTopSegment n (rightTopOrigin n + ((((i : ℕ) : ℤ) + 1, 0) : GridV)) := by
  have hi := i.isLt
  simp only [RightTopSegment, rightTopOrigin, Prod.add_def, Prod.fst, Prod.snd,
    add_zero]
  push_cast
  simp only [true_and]
  omega

lemma rightWallSegment_lower (n : ℕ) (i : Fin n) :
    RightWallSegment n (((2 * n + 2 : ℕ) : ℤ), ((i : ℕ) : ℤ)) := by
  have hi := i.isLt
  simp only [RightWallSegment, Prod.fst, Prod.snd, true_and]
  omega

lemma rightWallSegment_upper (n : ℕ) (i : Fin n) :
    RightWallSegment n (((2 * n + 2 : ℕ) : ℤ), ((i : ℕ) : ℤ) + 1) := by
  have hi := i.isLt
  simp only [RightWallSegment, Prod.fst, Prod.snd, true_and]
  push_cast
  omega

/-- Every open bond has both endpoints on one of the three explicit paths. -/
lemma obstacle_bondOpen_ends {n : ℕ} {p q : GridV}
    (h : bondOpen (obstacleConfig n) p q) :
    (LeftSegment n p ∧ LeftSegment n q) ∨
      (RightTopSegment n p ∧ RightTopSegment n q) ∨
        (RightWallSegment n p ∧ RightWallSegment n q) := by
  obtain ⟨hadj, hopen⟩ := h
  let e : gridGraph.edgeSet := ⟨s(p, q), hadj⟩
  have he : e ∈ obstacleSupport n :=
    (obstacleConfig_eq_true_iff n e).mp hopen
  rcases he with (he | he) | he
  · obtain ⟨i, hi⟩ := he
    have hs : s((((i : ℕ) : ℤ), 0), (((i : ℕ) : ℤ) + 1, 0)) = s(p, q) := by
      exact congrArg Subtype.val hi
    rcases Sym2.eq_iff.mp hs with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · left
      rw [← hp, ← hq]
      exact ⟨leftSegment_bottom_left n i, leftSegment_bottom_right n i⟩
    · left
      rw [← hp, ← hq]
      exact ⟨leftSegment_bottom_right n i, leftSegment_bottom_left n i⟩
  · obtain ⟨i, hi⟩ := he
    have hs : s(rightTopOrigin n + (((i : ℕ) : ℤ), 0),
        rightTopOrigin n + ((((i : ℕ) : ℤ) + 1, 0) : GridV)) = s(p, q) := by
      have hs' := congrArg Subtype.val hi
      simpa only [edgeTranslation_val, bottomEdge, Sym2.map_mk] using hs'
    rcases Sym2.eq_iff.mp hs with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · right; left
      rw [← hp, ← hq]
      exact ⟨rightTopSegment_bottom_left n i, rightTopSegment_bottom_right n i⟩
    · right; left
      rw [← hp, ← hq]
      exact ⟨rightTopSegment_bottom_right n i, rightTopSegment_bottom_left n i⟩
  · obtain ⟨i, hi⟩ := he
    have hs : s((((2 * n + 2 : ℕ) : ℤ), ((i : ℕ) : ℤ)),
        (((2 * n + 2 : ℕ) : ℤ), ((i : ℕ) : ℤ) + 1)) = s(p, q) := by
      exact congrArg Subtype.val hi
    rcases Sym2.eq_iff.mp hs with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · right; right
      rw [← hp, ← hq]
      exact ⟨rightWallSegment_lower n i, rightWallSegment_upper n i⟩
    · right; right
      rw [← hp, ← hq]
      exact ⟨rightWallSegment_upper n i, rightWallSegment_lower n i⟩

/-- No open step leaves the left bottom segment. -/
lemma obstacle_right_of_adjacent_left {n : ℕ} (hn : 0 < n)
    {u v : BVert (2 * n + 1) n} (hu : LeftSegment n u.1)
    (h : (primalGraph (obstacleConfig n) (2 * n + 1) n).Adj u v) :
    LeftSegment n v.1 := by
  have hb : bondOpen (obstacleConfig n) u.1 v.1 := h
  rcases obstacle_bondOpen_ends hb with hlr | hlr | hlr
  · exact hlr.2
  · simp only [LeftSegment, RightTopSegment] at hu hlr
    have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    omega
  · simp only [LeftSegment, RightWallSegment] at hu hlr
    push_cast at hu hlr ⊢
    omega

/-- A left-wall vertex outside the left bottom segment is isolated. -/
lemma obstacle_not_adjacent_of_leftWall_not_leftSegment {n : ℕ} (hn : 0 < n)
    {u v : BVert (2 * n + 1) n} (hu0 : u.1.1 = 0)
    (hu : ¬ LeftSegment n u.1)
    (h : (primalGraph (obstacleConfig n) (2 * n + 1) n).Adj u v) : False := by
  have hb : bondOpen (obstacleConfig n) u.1 v.1 := h
  rcases obstacle_bondOpen_ends hb with hlr | hlr | hlr
  · exact hu hlr.1
  · simp only [RightTopSegment] at hlr
    have hn0 : (0 : ℤ) ≤ (n : ℤ) := by positivity
    omega
  · simp only [RightWallSegment] at hlr
    have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    push_cast at hlr
    omega

/-- Open reachability from the left segment stays in that segment. -/
lemma obstacle_leftSegment_of_reachable {n : ℕ} (hn : 0 < n)
    {u v : BVert (2 * n + 1) n} (hu : LeftSegment n u.1)
    (h : (primalGraph (obstacleConfig n) (2 * n + 1) n).Reachable u v) :
    LeftSegment n v.1 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hu
  | @cons a b c hab p ih =>
      exact ih (obstacle_right_of_adjacent_left hn hu hab)

/-- A left-wall point outside the bottom segment cannot move along an open walk. -/
lemma obstacle_eq_of_reachable_of_leftWall_not_leftSegment {n : ℕ} (hn : 0 < n)
    {u v : BVert (2 * n + 1) n} (hu0 : u.1.1 = 0)
    (hu : ¬ LeftSegment n u.1)
    (h : (primalGraph (obstacleConfig n) (2 * n + 1) n).Reachable u v) : u = v := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | @cons a b c hab p =>
      exact (obstacle_not_adjacent_of_leftWall_not_leftSegment hn hu0 hu hab).elim

/-- **No wide horizontal crossing.** The only possible non-isolated component
from the left wall stays in its bottom segment and cannot reach the right wall. -/
theorem obstacle_not_wideHorizontalCrossing {n : ℕ} (hn : 0 < n) :
    ¬ PrimalOpenCrossing (obstacleConfig n) (2 * n + 1) n := by
  rintro ⟨u, v, hu0, hv, hreach⟩
  change u.1.1 = 0 at hu0
  change v.1.1 = ((2 * n + 1 : ℕ) : ℤ) + 1 at hv
  by_cases hu : LeftSegment n u.1
  · have hvseg := obstacle_leftSegment_of_reachable hn hu hreach
    simp only [LeftSegment] at hvseg
    push_cast at hv hvseg
    omega
  · have huv := obstacle_eq_of_reachable_of_leftWall_not_leftSegment hn hu0 hu hreach
    rw [← huv] at hv
    push_cast at hv
    omega

/-- The naive gluing premise: horizontal crossings in the two touching half-boxes,
followed by a vertical crossing of the whole wide box. -/
def NaiveGluingPremise (n : ℕ) : Set (gridGraph.edgeSet → Bool) :=
  ({ω | PrimalOpenCrossing ω n n} ∩
    {ω | ShiftedHorizontalCrossing (rightOrigin n) n n ω}) ∩
      {ω | PrimalVerticalCrossing ω (2 * n + 1) n}

/-- The separating configuration satisfies all three inputs to the naive gluing. -/
theorem obstacle_mem_naiveGluingPremise {n : ℕ} (hn : 0 < n) :
    obstacleConfig n ∈ NaiveGluingPremise n := by
  exact ⟨⟨obstacle_leftCrossing n, obstacle_rightCrossing n⟩,
    obstacle_wideVerticalCrossing hn⟩

/-- **The naive gluing implication is false on the actual square lattice at every
positive scale.** No claim is made about rightmost-crossing selection or RSW itself. -/
theorem naiveGluingPremise_not_subset_wide {n : ℕ} (hn : 0 < n) :
    ¬ NaiveGluingPremise n ⊆
      {ω | PrimalOpenCrossing ω (2 * n + 1) n} := by
  intro hsub
  exact obstacle_not_wideHorizontalCrossing hn
    (hsub (obstacle_mem_naiveGluingPremise hn))

/-- FKG applies to the intersection of the two half-box horizontal events. -/
lemma mul_le_inter_twoHalfCrossings (p : unitInterval) (n : ℕ) :
    (percolation gridGraph p) {ω | PrimalOpenCrossing ω n n} *
        (percolation gridGraph p)
          {ω | ShiftedHorizontalCrossing (rightOrigin n) n n ω} ≤
      (percolation gridGraph p)
        ({ω | PrimalOpenCrossing ω n n} ∩
          {ω | ShiftedHorizontalCrossing (rightOrigin n) n n ω}) := by
  exact mul_le_inter_percolation p
    (measurableSet_primalOpenCrossing n n) (isUpperSet_primalOpenCrossing n n)
    (measurableSet_shiftedHorizontalCrossing (rightOrigin n) n n)
    (isUpperSet_shiftedHorizontalCrossing (rightOrigin n) n n)

/-- FKG also applies after adjoining the wide vertical crossing. -/
lemma mul_le_naiveGluingPremise (p : unitInterval) (n : ℕ) :
    (percolation gridGraph p)
          ({ω | PrimalOpenCrossing ω n n} ∩
            {ω | ShiftedHorizontalCrossing (rightOrigin n) n n ω}) *
        (percolation gridGraph p)
          {ω | PrimalVerticalCrossing ω (2 * n + 1) n} ≤
      (percolation gridGraph p) (NaiveGluingPremise n) := by
  apply mul_le_inter_percolation p
  · exact (measurableSet_primalOpenCrossing n n).inter
      (measurableSet_shiftedHorizontalCrossing (rightOrigin n) n n)
  · intro ω η hωη hω
    exact ⟨primalOpenCrossing_mono_config hωη hω.1,
      primalOpenCrossing_mono_config (fun e => hωη (edgeTranslation (rightOrigin n) e))
        hω.2⟩
  · exact measurableSet_primalVerticalCrossing (2 * n + 1) n
  · exact isUpperSet_primalVerticalCrossing (2 * n + 1) n

/-- The premise nevertheless has scale-uniform positive critical mass. This makes
the obstruction a failure of the geometric inclusion, not a zero-probability or
mass-escape issue. -/
theorem one_div_eight_le_naiveGluingPremise_mass {n : ℕ} (hn : 2 ≤ n) :
    (1 / 8 : ℝ≥0∞) ≤ (percolation gridGraph halfRate) (NaiveGluingPremise n) := by
  let μ : Measure (gridGraph.edgeSet → Bool) := percolation gridGraph halfRate
  let A : Set (gridGraph.edgeSet → Bool) := {ω | PrimalOpenCrossing ω n n}
  let B : Set (gridGraph.edgeSet → Bool) :=
    {ω | ShiftedHorizontalCrossing (rightOrigin n) n n ω}
  let C : Set (gridGraph.edgeSet → Bool) :=
    {ω | PrimalVerticalCrossing ω (2 * n + 1) n}
  have hA : (1 / 2 : ℝ≥0∞) ≤ μ A := by
    exact primalCrossing_mass_ge_half (by omega)
  have hB : (1 / 2 : ℝ≥0∞) ≤ μ B := by
    exact shiftedHorizontalCrossing_mass_ge_half_of_le_height
      (rightOrigin n) (by omega) (by omega)
  have hC : (1 / 2 : ℝ≥0∞) ≤ μ C := by
    exact verticalCrossing_mass_ge_half (k := 2 * n + 1) (n := n) (by omega) (by omega)
  have hAB : μ A * μ B ≤ μ (A ∩ B) := by
    exact mul_le_inter_twoHalfCrossings halfRate n
  have hABC : μ (A ∩ B) * μ C ≤ μ ((A ∩ B) ∩ C) := by
    exact mul_le_naiveGluingPremise halfRate n
  change (1 / 8 : ℝ≥0∞) ≤ μ ((A ∩ B) ∩ C)
  calc
    (1 / 8 : ℝ≥0∞) = ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) * (1 / 2 : ℝ≥0∞) := by
      simp only [one_div]
      rw [← ENNReal.mul_inv (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
        (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ∞))]
      rw [← ENNReal.mul_inv (a := (2 : ℝ≥0∞) * 2) (b := 2)
        (Or.inl (by norm_num : ((2 : ℝ≥0∞) * 2) ≠ 0))
        (Or.inl (by norm_num : ((2 : ℝ≥0∞) * 2) ≠ ∞))]
      norm_num
    _ ≤ (μ A * μ B) * μ C := by
      apply mul_le_mul
      · exact mul_le_mul hA hB (by positivity) (by positivity)
      · exact hC
      · positivity
      · positivity
    _ ≤ μ (A ∩ B) * μ C := by
      exact mul_le_mul hAB (le_refl (μ C)) (by positivity) (by positivity)
    _ ≤ μ ((A ∩ B) ∩ C) := hABC

end

end FK.OrdinaryWideCrossingJunctionObstruction

#print axioms FK.OrdinaryWideCrossingJunctionObstruction.measurableSet_shiftedHorizontalCrossing
#print axioms FK.OrdinaryWideCrossingJunctionObstruction.isUpperSet_shiftedHorizontalCrossing
#print axioms FK.OrdinaryWideCrossingJunctionObstruction.obstacle_leftCrossing
#print axioms FK.OrdinaryWideCrossingJunctionObstruction.obstacle_rightCrossing
#print axioms FK.OrdinaryWideCrossingJunctionObstruction.obstacle_wideVerticalCrossing
#print axioms FK.OrdinaryWideCrossingJunctionObstruction.obstacle_bondOpen_ends
#print axioms FK.OrdinaryWideCrossingJunctionObstruction.obstacle_not_wideHorizontalCrossing
#print axioms FK.OrdinaryWideCrossingJunctionObstruction.obstacle_mem_naiveGluingPremise
#print axioms FK.OrdinaryWideCrossingJunctionObstruction.naiveGluingPremise_not_subset_wide
#print axioms FK.OrdinaryWideCrossingJunctionObstruction.mul_le_inter_twoHalfCrossings
#print axioms FK.OrdinaryWideCrossingJunctionObstruction.mul_le_naiveGluingPremise
#print axioms FK.OrdinaryWideCrossingJunctionObstruction.one_div_eight_le_naiveGluingPremise_mass
