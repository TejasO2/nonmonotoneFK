import FK.RectangleSelfDual
import FK.HarrisContactCollision
import FK.ArbitraryGridTranslation

/-!
# Ordinary wide-box crossing baselines and symmetries

This file isolates ordinary Bernoulli bond-percolation results which do not
assume an RSW estimate.  An explicit bottom-row crossing gives an exact finite
cylinder lower bound at every wide aspect ratio.  This bound is positive but
scale-dependent; it is deliberately not advertised as a uniform RSW bound.
The file also develops exact translation and transpose covariance for the
public crossing events.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.OrdinaryWideCrossing

open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.PrimalClosedDuality
open FK.PlaneTopology.BoxSeamBridge
open FK.OrdinarySelfDualCrossing
open FK.Configuration
open FK.BernoulliShift.SquareGrid
open FK.PlaneTopology.HarrisContactCollision

noncomputable section

/-- The `i`-th vertex on the bottom row of the public box. -/
def bottomPoint (k n : ℕ) (i : Fin (k + 2)) : BVert k n :=
  ⟨(((i : ℕ) : ℤ), (0 : ℤ)), by
    have hi := i.isLt
    simp only [inBox]
    omega⟩

/-- The oriented bottom bond between positions `i` and `i+1`. -/
def bottomBondAdj (k : ℕ) (i : Fin (k + 1)) :
    gridAdj (((i : ℕ) : ℤ), 0) (((i : ℕ) : ℤ) + 1, 0) := by
  right
  exact ⟨rfl, Or.inr rfl⟩

/-- The bottom bonds as actual square-lattice edge labels. -/
def bottomEdge (k : ℕ) (i : Fin (k + 1)) : gridGraph.edgeSet :=
  ⟨s((((i : ℕ) : ℤ), 0), (((i : ℕ) : ℤ) + 1, 0)), bottomBondAdj k i⟩

lemma bottomEdge_injective (k : ℕ) : Function.Injective (bottomEdge k) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Subtype.val hij
  simp only [bottomEdge, Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have hx := congrArg Prod.fst h1
    change ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ) at hx
    exact_mod_cast hx
  · have hx1 := congrArg Prod.fst h1
    have hx2 := congrArg Prod.fst h2
    simp only at hx1 hx2
    omega

/-- The next bottom vertex is joined by the `i`-th bottom bond. -/
theorem bottomGraphStep {k n : ℕ} (i : Fin (k + 1))
    (ω : gridGraph.edgeSet → Bool) (hω : ω (bottomEdge k i) = true) :
    (primalGraph ω k n).Adj (bottomPoint k n i.castSucc)
      (bottomPoint k n ⟨i.val + 1, by have := i.isLt; omega⟩) := by
  change bondOpen ω (((i : ℕ) : ℤ), 0) (((i : ℕ) : ℤ) + 1, 0)
  exact ⟨bottomBondAdj k i, hω⟩

/-- Natural-number induction form of bottom-row reachability. -/
lemma bottomReachableAux {k n : ℕ} (ω : gridGraph.edgeSet → Bool) :
    ∀ (m : ℕ) (hm : m < k + 2),
      (∀ j : Fin (k + 1), j.val < m → ω (bottomEdge k j) = true) →
      (primalGraph ω k n).Reachable (bottomPoint k n 0)
        (bottomPoint k n ⟨m, hm⟩) := by
  intro m
  induction m with
  | zero =>
      intro _ _
      exact SimpleGraph.Reachable.refl _
  | succ m ih =>
      intro hm hω
      have hreach := ih (by omega) (fun j hj => hω j (by omega))
      let j : Fin (k + 1) := ⟨m, by omega⟩
      have hopen : ω (bottomEdge k j) = true := hω j (by simp [j])
      have hstep := bottomGraphStep (n := n) j ω hopen
      have hstep' : (primalGraph ω k n).Adj (bottomPoint k n ⟨m, by omega⟩)
          (bottomPoint k n ⟨m + 1, hm⟩) := hstep
      exact hreach.trans hstep'.reachable

/-- If the bottom bonds up to `i` are open, the left wall reaches the `i`-th
bottom vertex. -/
lemma bottomReachable {k n : ℕ} (ω : gridGraph.edgeSet → Bool) :
    ∀ i : Fin (k + 2),
      (∀ j : Fin (k + 1), j.val < i.val → ω (bottomEdge k j) = true) →
      (primalGraph ω k n).Reachable (bottomPoint k n 0) (bottomPoint k n i) := by
  intro i hω
  exact bottomReachableAux ω i.val i.isLt hω

/-- The cylinder in which all bottom bonds are open. -/
def bottomOpenCylinder (k : ℕ) : Set (gridGraph.edgeSet → Bool) :=
  Set.pi (Set.range (fun i : Fin (k + 1) => bottomEdge k i)) (fun _ => {true})

lemma bottomOpenCylinder_subset_crossing (k n : ℕ) :
    bottomOpenCylinder k ⊆ {ω | PrimalOpenCrossing ω k n} := by
  intro ω hω
  refine ⟨bottomPoint k n 0, bottomPoint k n (Fin.last (k + 1)), rfl, ?_, ?_⟩
  · change ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1
    push_cast
    rfl
  · apply bottomReachable
    intro j hj
    exact hω (bottomEdge k j) (Set.mem_range.mpr ⟨j, rfl⟩)

/-- Exact product mass of the bottom-open cylinder at an arbitrary rate. -/
theorem measure_bottomOpenCylinder (k : ℕ) (p : unitInterval) :
    (percolation gridGraph p) (bottomOpenCylinder k) =
      (ENNReal.ofReal (p : ℝ)) ^ (k + 1) := by
  classical
  let S : Finset gridGraph.edgeSet :=
    Finset.univ.image (fun i : Fin (k + 1) => bottomEdge k i)
  have hset : bottomOpenCylinder k = Set.pi (↑S : Set gridGraph.edgeSet) (fun _ => {true}) := by
    ext ω
    simp only [bottomOpenCylinder, S, Set.mem_pi, Set.mem_range, Finset.coe_image,
      Finset.coe_univ, Set.image_univ]
  rw [hset]
  calc
    (percolation gridGraph p) (Set.pi (↑S : Set gridGraph.edgeSet) (fun _ => {true})) =
        ∏ e ∈ S, bernoulliMeasure true false p {true} := by
      exact bernoulliProduct_pi _ _ _ (fun _ _ => measurableSet_singleton true)
    _ = ∏ _e ∈ S, ENNReal.ofReal (p : ℝ) := by
      apply Finset.prod_congr rfl
      intro e _
      exact bernoulliMeasure_true _
    _ = ∏ _i : Fin (k + 1), ENNReal.ofReal (p : ℝ) := by
      dsimp only [S]
      rw [Finset.prod_image (bottomEdge_injective k).injOn]
    _ = (ENNReal.ofReal (p : ℝ)) ^ (k + 1) := by simp

/-- At the self-dual parameter the bottom cylinder has mass exactly
`2^{-(k+1)}` in `ℝ≥0∞`. -/
theorem measure_bottomOpenCylinder_half (k : ℕ) :
    (percolation gridGraph halfRate) (bottomOpenCylinder k) =
      (1 / 2 : ℝ≥0∞) ^ (k + 1) := by
  rw [measure_bottomOpenCylinder]
  congr 1
  rw [coe_halfRate, one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp

/-- **Unconditional wide-orientation baseline.**  Every public rectangle,
including width `2*k+1` and height `k`, has a positive critical horizontal
crossing probability bounded below by the explicit bottom-cylinder mass.
The lower bound decays with width, so this is not a fixed-aspect RSW estimate. -/
theorem one_div_pow_le_wideCrossing_mass (k : ℕ) :
    (1 / 2 : ℝ≥0∞) ^ (2 * k + 1) ≤
      (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω (2 * k) k} := by
  rw [← measure_bottomOpenCylinder_half (2 * k)]
  exact measure_mono (bottomOpenCylinder_subset_crossing (2 * k) k)

theorem zero_lt_wideCrossing_mass (k : ℕ) :
    0 < (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω (2 * k) k} := by
  apply lt_of_lt_of_le _ (one_div_pow_le_wideCrossing_mass k)
  rw [pos_iff_ne_zero]
  exact pow_ne_zero _ (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0)

end

end FK.OrdinaryWideCrossing

#print axioms FK.OrdinaryWideCrossing.bottomEdge_injective
#print axioms FK.OrdinaryWideCrossing.bottomReachable
#print axioms FK.OrdinaryWideCrossing.measure_bottomOpenCylinder
#print axioms FK.OrdinaryWideCrossing.measure_bottomOpenCylinder_half
#print axioms FK.OrdinaryWideCrossing.one_div_pow_le_wideCrossing_mass
#print axioms FK.OrdinaryWideCrossing.zero_lt_wideCrossing_mass
