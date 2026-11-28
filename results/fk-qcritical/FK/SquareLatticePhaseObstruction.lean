import FK.SourceWindow
import FK.SquareLatticeStar
import FK.PhasesCoordinate
import FK.ReferenceBaselinePercolating

/-!
# Exact scalar obstruction for the square-grid FK upper phase

For `q ≤ 1`, Proposition 4.2's upper product has rate `p'` off its cycle set
and `p' - ε` on that set.  This file proves the resulting two-sided homogeneous
sandwich.  Consequently, above the ordinary critical point, a nonpercolating
upper law must have `p' - ε ≤ pc`, and no homogeneous subcritical product can
majorize it through an unthinned edge.  This is an obstruction to homogeneous
product comparison only, not to a geometric inhomogeneous enhancement proof.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace FK.SquareLatticePhase

open FK.Enhancement FK.Phases FK.EssentialWindow
open CurvatureVariance.Infra.Percolation
open FK.PlaneTopology.GridFrontier

noncomputable section

/-- Convert the project's two equivalent presentations of stochastic order. -/
theorem stochLe_of_stochasticallyDominates {E : Type*}
    {μ ν : ProbabilityMeasure (E → Bool)}
    (h : FKLimit.StochasticallyDominates ν μ) : FK.Phases.StochLe μ ν := by
  intro A hA hmeas
  apply (ENNReal.toNNReal_le_toNNReal (measure_ne_top _ _)
    (measure_ne_top _ _)).mp
  exact h A hmeas hA

/-- A single open-edge cylinder detects coordinate rates under domination. -/
theorem coe_le_coe_of_stochLe {E : Type*} (r s : E → unitInterval) (e : E)
    (h : FK.Phases.StochLe (FK.Phases.bernoulliProduct r)
      (FK.Phases.bernoulliProduct s)) : (r e : ℝ) ≤ (s e : ℝ) := by
  have hm : MeasurableSet {ω : E → Bool | ω e = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply e)
  have hu : IsUpperSet {ω : E → Bool | ω e = true} := by
    intro ω η hωη hω
    change ω e = true at hω
    change η e = true
    have hle := hωη e
    cases hη : η e with
    | false =>
      rw [hω, hη] at hle
      exact ((by decide : ¬ ((true : Bool) ≤ false)) hle).elim
    | true => rfl
  have hh := h hu hm
  rw [FK.Phases.bernoulliProduct_apply_open,
    FK.Phases.bernoulliProduct_apply_open] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (s e).2.1).mp hh

/-- In the antiferromagnetic branch, an unthinned edge forces every homogeneous
majorant of the literal upper product to have rate at least `p'`. -/
theorem fkPrime_le_of_upper_dominates_const {E : Type*}
    (Eb Ee : Set E) (n m : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 < q) (hple : p ≤ fkPrime p q) (e : E) (he : e ∉ Ee) (r : unitInterval)
    (hdom : FKLimit.StochasticallyDominates
      (FKLimit.bernoulliProduct (fun _ : E => r))
      (FKLimit.bernoulliProduct
        (FK.Phases.upperWeights Eb Ee n m hp0 hp1 hq))) :
    fkPrime p q ≤ (r : ℝ) := by
  have h := coe_le_coe_of_stochLe
    (FK.Phases.upperWeights Eb Ee n m hp0 hp1 hq) (fun _ : E => r) e
    (stochLe_of_stochasticallyDominates hdom)
  rw [FK.Phases.coe_upperWeights, FK.Phases.upperWeightsReal_of_le hple] at h
  simpa [he] using h

/-- No strictly subcritical homogeneous product majorizes the upper law above
the ordinary critical point if at least one edge is left unthinned. -/
theorem no_subcritical_const_majorant {E : Type*}
    (Eb Ee : Set E) (n m : ℕ) {p q pc : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 < q) (hple : p ≤ fkPrime p q) (e : E) (he : e ∉ Ee)
    (hpc : pc < fkPrime p q) :
    ¬ ∃ r : unitInterval, (r : ℝ) < pc ∧
      FKLimit.StochasticallyDominates
        (FKLimit.bernoulliProduct (fun _ : E => r))
        (FKLimit.bernoulliProduct
          (FK.Phases.upperWeights Eb Ee n m hp0 hp1 hq)) := by
  rintro ⟨r, hr, hdom⟩
  have hle := fkPrime_le_of_upper_dominates_const Eb Ee n m hp0 hp1 hq hple
    e he r hdom
  linarith

/-- The simultaneous-open cylinder on a finite set of coordinates. -/
def OpenCylinder {E : Type*} (s : Finset E) : Set (E → Bool) :=
  (s : Set E).pi fun _ => {true}

/-- Exact finite-dimensional product formula, with no finiteness assumption on
the ambient edge type. -/
theorem bernoulliProduct_openCylinder {E : Type*} (r : E → unitInterval)
    (s : Finset E) :
    (FK.Phases.bernoulliProduct r : Measure (E → Bool)) (OpenCylinder s) =
      ∏ e ∈ s, ENNReal.ofReal (r e : ℝ) := by
  change Measure.infinitePi (fun e => bernoulliMeasure true false (r e))
    ((s : Set E).pi fun _ => {true}) = _
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton true)]
  simp only [CurvatureVariance.Infra.Percolation.bernoulliMeasure_true]

/-- The exact upper product lies between the two homogeneous products with
rates `p' - ε` and `p'`. -/
theorem upper_product_homogeneous_sandwich {E : Type*} [Countable E]
    (Eb Ee : Set E) (n m : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 < q) (hple : p ≤ fkPrime p q)
    (hp'0 : 0 ≤ fkPrime p q) (hp'1 : fkPrime p q ≤ 1)
    (hε0 : 0 ≤ pathEnhancement p q m)
    (hεle : pathEnhancement p q m ≤ fkPrime p q) :
    let P : unitInterval := ⟨fkPrime p q, hp'0, hp'1⟩
    let B : unitInterval := ⟨fkPrime p q - pathEnhancement p q m,
      sub_nonneg.mpr hεle, (sub_le_self _ hε0).trans hp'1⟩
    FKLimit.StochasticallyDominates
      (FKLimit.bernoulliProduct (fun _ : E => P))
      (FKLimit.bernoulliProduct
        (FK.Phases.upperWeights Eb Ee n m hp0 hp1 hq)) ∧
    FKLimit.StochasticallyDominates
      (FKLimit.bernoulliProduct
        (FK.Phases.upperWeights Eb Ee n m hp0 hp1 hq))
      (FKLimit.bernoulliProduct (fun _ : E => B)) := by
  dsimp only
  constructor
  · apply FK.EssentialWindow.stochasticallyDominates_bernoulliProduct_of_le
    intro e
    change FK.Phases.upperWeightsReal Eb Ee n m p q e ≤ fkPrime p q
    rw [FK.Phases.upperWeightsReal_of_le hple]
    by_cases he : e ∈ Ee
    · simp only [ite_eq_left he]
      exact sub_le_self _ hε0
    · simp [he]
  · apply FK.EssentialWindow.stochasticallyDominates_bernoulliProduct_of_le
    intro e
    change fkPrime p q - pathEnhancement p q m ≤
      FK.Phases.upperWeightsReal Eb Ee n m p q e
    rw [FK.Phases.upperWeightsReal_of_le hple]
    by_cases he : e ∈ Ee
    · simp [he]
    · simp only [ite_eq_right he, sub_zero]
      exact sub_le_self _ hε0

/-- Above `pc`, even the lower homogeneous law in the sandwich percolates.
Thus zero percolation of the upper product is impossible unless the scalar
thinned rate has been brought down to `pc` or below. -/
theorem upper_percolates_of_prime_sub_path_supercritical
    {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) (o : V)
    (Eb Ee : Set G.edgeSet) (n m : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 < q) (hple : p ≤ fkPrime p q)
    (hp'0 : 0 ≤ fkPrime p q) (hp'1 : fkPrime p q ≤ 1)
    (hε0 : 0 ≤ pathEnhancement p q m)
    (hεle : pathEnhancement p q m ≤ fkPrime p q)
    (hpc : criticalProb G o < fkPrime p q - pathEnhancement p q m) :
    (FKLimit.bernoulliProduct
      (FK.Phases.upperWeights Eb Ee n m hp0 hp1 hq) : Measure (G.edgeSet → Bool))
        (FK.EssentialWindow.Percolating G) = 1 := by
  have hpc0 : 0 ≤ criticalProb G o := (criticalProb_mem_Icc G o).1
  have hB0 : 0 ≤ fkPrime p q - pathEnhancement p q m := hpc0.trans hpc.le
  have hB1 : fkPrime p q - pathEnhancement p q m ≤ 1 :=
    (sub_le_self _ hε0).trans hp'1
  let B : unitInterval := ⟨fkPrime p q - pathEnhancement p q m, hB0, hB1⟩
  have hbase : (FKLimit.bernoulliProduct (fun _ : G.edgeSet => B) :
      Measure (G.edgeSet → Bool)) (FK.EssentialWindow.Percolating G) = 1 :=
    FK.ReferenceBaseline.percolation_percolating_eq_one G o hpc
  have hdom := (upper_product_homogeneous_sandwich Eb Ee n m hp0 hp1 hq hple
    hp'0 hp'1 hε0 hεle).2
  exact FK.EssentialWindow.measure_eq_one_of_stochasticallyDominates hdom
    (FK.EssentialWindow.measurableSet_percolating G hG)
    (FK.EssentialWindow.isUpperSet_percolating G) hbase

/-- If `p'` itself is below ordinary `pc`, the upper member of the sandwich
proves nonpercolation of the inhomogeneous upper law. -/
theorem upper_nonpercolates_of_prime_subcritical
    {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) (o : V)
    (Eb Ee : Set G.edgeSet) (n m : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 < q) (hple : p ≤ fkPrime p q)
    (hp'0 : 0 ≤ fkPrime p q) (hp'1 : fkPrime p q ≤ 1)
    (hε0 : 0 ≤ pathEnhancement p q m)
    (hεle : pathEnhancement p q m ≤ fkPrime p q)
    (hpc : fkPrime p q < criticalProb G o) :
    (FKLimit.bernoulliProduct
      (FK.Phases.upperWeights Eb Ee n m hp0 hp1 hq) : Measure (G.edgeSet → Bool))
        (FK.EssentialWindow.Percolating G) = 0 := by
  let P : unitInterval := ⟨fkPrime p q, hp'0, hp'1⟩
  have hbase : (FKLimit.bernoulliProduct (fun _ : G.edgeSet => P) :
      Measure (G.edgeSet → Bool)) (FK.EssentialWindow.Percolating G) = 0 :=
    FK.PercolationRoot.percolation_percolating_eq_zero hG hp'0 hpc
  have hdom := (upper_product_homogeneous_sandwich Eb Ee n m hp0 hp1 hq hple
    hp'0 hp'1 hε0 hεle).1
  exact FK.EssentialWindow.measure_eq_zero_of_stochasticallyDominates hdom
    (FK.EssentialWindow.measurableSet_percolating G hG)
    (FK.EssentialWindow.isUpperSet_percolating G) hbase

/-- Necessary scalar condition for a subcritical upper reference law. -/
theorem prime_sub_path_le_of_upper_nonpercolating
    {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) (o : V)
    (Eb Ee : Set G.edgeSet) (n m : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 < q) (hple : p ≤ fkPrime p q)
    (hp'0 : 0 ≤ fkPrime p q) (hp'1 : fkPrime p q ≤ 1)
    (hε0 : 0 ≤ pathEnhancement p q m)
    (hεle : pathEnhancement p q m ≤ fkPrime p q)
    (hzero : (FKLimit.bernoulliProduct
      (FK.Phases.upperWeights Eb Ee n m hp0 hp1 hq) : Measure (G.edgeSet → Bool))
        (FK.EssentialWindow.Percolating G) = 0) :
    fkPrime p q - pathEnhancement p q m ≤ criticalProb G o := by
  by_contra h
  have hpc : criticalProb G o < fkPrime p q - pathEnhancement p q m :=
    lt_of_not_ge h
  have hone := upper_percolates_of_prime_sub_path_supercritical G hG o Eb Ee n m
    hp0 hp1 hq hple hp'0 hp'1 hε0 hεle hpc
  rw [hzero] at hone
  exact zero_ne_one hone

/-- Any homogeneous majorant through an unthinned edge is itself supercritical
whenever `p'` is above ordinary `pc`. -/
theorem const_majorant_percolates
    {V : Type*} [Countable V] (G : SimpleGraph V) (o : V)
    (Eb Ee : Set G.edgeSet) (n m : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 < q) (hple : p ≤ fkPrime p q) (e : G.edgeSet) (he : e ∉ Ee)
    (r : unitInterval)
    (hdom : FKLimit.StochasticallyDominates
      (FKLimit.bernoulliProduct (fun _ : G.edgeSet => r))
      (FKLimit.bernoulliProduct
        (FK.Phases.upperWeights Eb Ee n m hp0 hp1 hq)))
    (hpc : criticalProb G o < fkPrime p q) :
    (FKLimit.bernoulliProduct (fun _ : G.edgeSet => r) : Measure (G.edgeSet → Bool))
      (FK.EssentialWindow.Percolating G) = 1 := by
  apply FK.ReferenceBaseline.percolation_percolating_eq_one G o
  exact hpc.trans_le (fkPrime_le_of_upper_dominates_const Eb Ee n m hp0 hp1 hq
    hple e he r hdom)

/-- The sharp scalar obstruction on the actual square grid: in the potentially
subcritical regime above ordinary `pc`, thinning must cross `pc` downwards and
no constant-rate subcritical product majorant is available. -/
theorem squareGrid_upper_scalar_obstruction
    (Eb Ee : Set gridGraph.edgeSet) (n m : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q) (hple : p ≤ fkPrime p q)
    (hp'0 : 0 ≤ fkPrime p q) (hp'1 : fkPrime p q ≤ 1)
    (hε0 : 0 ≤ pathEnhancement p q m)
    (hεle : pathEnhancement p q m ≤ fkPrime p q)
    (e : gridGraph.edgeSet) (he : e ∉ Ee)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < fkPrime p q)
    (hzero : (FKLimit.bernoulliProduct
      (FK.Phases.upperWeights Eb Ee n m hp0 hp1 hq) : Measure (gridGraph.edgeSet → Bool))
        (FK.EssentialWindow.Percolating gridGraph) = 0) :
    fkPrime p q - pathEnhancement p q m ≤
      criticalProb gridGraph FK.SquareLatticeStar.origin ∧
    ¬ ∃ r : unitInterval,
      (r : ℝ) < criticalProb gridGraph FK.SquareLatticeStar.origin ∧
      FKLimit.StochasticallyDominates
        (FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet => r))
        (FKLimit.bernoulliProduct
          (FK.Phases.upperWeights Eb Ee n m hp0 hp1 hq)) := by
  exact ⟨prime_sub_path_le_of_upper_nonpercolating gridGraph
      FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin Eb Ee n m
      hp0 hp1 hq hple hp'0 hp'1 hε0 hεle hzero,
    no_subcritical_const_majorant Eb Ee n m hp0 hp1 hq hple e he hpc⟩

/-- Paper-regime form of `squareGrid_upper_scalar_obstruction`: all parameter
and enhancement bounds are proved from `0 < p < 1` and `0 < q < 1`. -/
theorem squareGrid_upper_scalar_obstruction_q_lt_one
    (Eb Ee : Set gridGraph.edgeSet) (n m : ℕ) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1)
    (e : gridGraph.edgeSet) (he : e ∉ Ee)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < fkPrime p q)
    (hzero : (FKLimit.bernoulliProduct
      (FK.Phases.upperWeights Eb Ee n m hp0.le hp1.le hq) :
        Measure (gridGraph.edgeSet → Bool))
        (FK.EssentialWindow.Percolating gridGraph) = 0) :
    fkPrime p q - pathEnhancement p q m ≤
      criticalProb gridGraph FK.SquareLatticeStar.origin ∧
    ¬ ∃ r : unitInterval,
      (r : ℝ) < criticalProb gridGraph FK.SquareLatticeStar.origin ∧
      FKLimit.StochasticallyDominates
        (FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet => r))
        (FKLimit.bernoulliProduct
          (FK.Phases.upperWeights Eb Ee n m hp0.le hp1.le hq)) := by
  have hple : p ≤ fkPrime p q :=
    le_fkPrime_of_q_le_one hp0.le hp1.le hq hq1.le
  have hp'0 : 0 ≤ fkPrime p q := fkPrime_nonneg hp0.le hp1.le hq
  have hp'1 : fkPrime p q ≤ 1 := fkPrime_le_one hp0.le hp1.le hq
  have hε0 : 0 ≤ pathEnhancement p q m := pathEnhancement_nonneg hp0.le hp1.le hq m
  have hεle : pathEnhancement p q m ≤ fkPrime p q := by
    have h := pathEnhancement_le_gap hp0.le hp1.le hq m
    rw [abs_of_nonneg (sub_nonneg.mpr hple)] at h
    linarith
  exact squareGrid_upper_scalar_obstruction Eb Ee n m hp0.le hp1.le hq hple
    hp'0 hp'1 hε0 hεle e he hpc hzero

/-! ### A fully explicit two-edge square-grid calculation -/

/-- Horizontal grid edge from `(0,0)` to `(1,0)`. -/
def thinEdge : gridGraph.edgeSet := ⟨s((0, 0), (1, 0)), gridAdj_fst_add 0 0⟩

/-- Vertical grid edge from `(0,0)` to `(0,1)`. -/
def freeEdge : gridGraph.edgeSet := ⟨s((0, 0), (0, 1)), gridAdj_snd_add 0 0⟩

theorem freeEdge_ne_thinEdge : freeEdge ≠ thinEdge := by
  intro h
  have h' := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp h' with h'' | h'' <;> norm_num [freeEdge, thinEdge] at h''

theorem example_fkPrime : fkPrime (3 / 5 : ℝ) (1 / 2 : ℝ) = 3 / 4 := by
  norm_num [fkPrime]

theorem example_pathEnhancement :
    pathEnhancement (3 / 5 : ℝ) (1 / 2 : ℝ) 3 = 81 / 2500 := by
  norm_num [pathEnhancement, fkPrime, abs_of_nonneg]

theorem example_p_le_prime : (3 / 5 : ℝ) ≤ fkPrime (3 / 5) (1 / 2) := by
  rw [example_fkPrime]
  norm_num

theorem example_upper_free (Eb : Set gridGraph.edgeSet) (n : ℕ) :
    upperWeightsReal Eb {thinEdge} n 3 (3 / 5 : ℝ) (1 / 2 : ℝ) freeEdge = 3 / 4 := by
  rw [upperWeightsReal_of_le example_p_le_prime,
    ite_eq_right (by simpa using freeEdge_ne_thinEdge), sub_zero, example_fkPrime]

theorem example_upper_thin (Eb : Set gridGraph.edgeSet) (n : ℕ) :
    upperWeightsReal Eb {thinEdge} n 3 (3 / 5 : ℝ) (1 / 2 : ℝ) thinEdge =
      897 / 1250 := by
  rw [upperWeightsReal_of_le example_p_le_prime, ite_eq_left (Set.mem_singleton thinEdge),
    example_fkPrime, example_pathEnhancement]
  norm_num

/-- The literal off-set singleton probability in the numerical example. -/
theorem example_free_open_probability (Eb : Set gridGraph.edgeSet) (n : ℕ)
    (hp0 : 0 ≤ (3 / 5 : ℝ)) (hp1 : (3 / 5 : ℝ) ≤ 1) (hq : 0 < (1 / 2 : ℝ)) :
    (FK.Phases.bernoulliProduct
      (FK.Phases.upperWeights Eb {thinEdge} n 3 hp0 hp1 hq) :
        Measure (gridGraph.edgeSet → Bool)) {ω | ω freeEdge = true} =
      ENNReal.ofReal (3 / 4) := by
  rw [FK.Phases.bernoulliProduct_apply_open, FK.Phases.coe_upperWeights,
    example_upper_free]

/-- The literal thinned singleton probability in the numerical example. -/
theorem example_thin_open_probability (Eb : Set gridGraph.edgeSet) (n : ℕ)
    (hp0 : 0 ≤ (3 / 5 : ℝ)) (hp1 : (3 / 5 : ℝ) ≤ 1) (hq : 0 < (1 / 2 : ℝ)) :
    (FK.Phases.bernoulliProduct
      (FK.Phases.upperWeights Eb {thinEdge} n 3 hp0 hp1 hq) :
        Measure (gridGraph.edgeSet → Bool)) {ω | ω thinEdge = true} =
      ENNReal.ofReal (897 / 1250) := by
  rw [FK.Phases.bernoulliProduct_apply_open, FK.Phases.coe_upperWeights,
    example_upper_thin]

/-- Exact joint probability that both explicit square-grid edges are open. -/
theorem example_joint_open_probability (Eb : Set gridGraph.edgeSet) (n : ℕ)
    (hp0 : 0 ≤ (3 / 5 : ℝ)) (hp1 : (3 / 5 : ℝ) ≤ 1) (hq : 0 < (1 / 2 : ℝ)) :
    (FK.Phases.bernoulliProduct
      (FK.Phases.upperWeights Eb {thinEdge} n 3 hp0 hp1 hq) :
        Measure (gridGraph.edgeSet → Bool)) (OpenCylinder {thinEdge, freeEdge}) =
      ENNReal.ofReal (2691 / 5000) := by
  rw [bernoulliProduct_openCylinder]
  have hne : thinEdge ∉ ({freeEdge} : Finset gridGraph.edgeSet) := by
    simpa using freeEdge_ne_thinEdge.symm
  rw [Finset.prod_insert hne, Finset.prod_singleton]
  rw [FK.Phases.coe_upperWeights, FK.Phases.coe_upperWeights,
    example_upper_thin, example_upper_free]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 897 / 1250)]
  norm_num

end

end FK.SquareLatticePhase

#check @FK.SquareLatticePhase.fkPrime_le_of_upper_dominates_const
#check @FK.SquareLatticePhase.no_subcritical_const_majorant
#check @FK.SquareLatticePhase.bernoulliProduct_openCylinder
#check @FK.SquareLatticePhase.upper_product_homogeneous_sandwich
#check @FK.SquareLatticePhase.upper_nonpercolates_of_prime_subcritical
#check @FK.SquareLatticePhase.upper_percolates_of_prime_sub_path_supercritical
#check @FK.SquareLatticePhase.prime_sub_path_le_of_upper_nonpercolating
#check @FK.SquareLatticePhase.const_majorant_percolates
#check @FK.SquareLatticePhase.squareGrid_upper_scalar_obstruction
#check @FK.SquareLatticePhase.squareGrid_upper_scalar_obstruction_q_lt_one
#check @FK.SquareLatticePhase.example_free_open_probability
#check @FK.SquareLatticePhase.example_thin_open_probability
#check @FK.SquareLatticePhase.example_joint_open_probability

#print axioms FK.SquareLatticePhase.fkPrime_le_of_upper_dominates_const
#print axioms FK.SquareLatticePhase.no_subcritical_const_majorant
#print axioms FK.SquareLatticePhase.bernoulliProduct_openCylinder
#print axioms FK.SquareLatticePhase.upper_product_homogeneous_sandwich
#print axioms FK.SquareLatticePhase.upper_nonpercolates_of_prime_subcritical
#print axioms FK.SquareLatticePhase.upper_percolates_of_prime_sub_path_supercritical
#print axioms FK.SquareLatticePhase.prime_sub_path_le_of_upper_nonpercolating
#print axioms FK.SquareLatticePhase.const_majorant_percolates
#print axioms FK.SquareLatticePhase.squareGrid_upper_scalar_obstruction
#print axioms FK.SquareLatticePhase.squareGrid_upper_scalar_obstruction_q_lt_one
#print axioms FK.SquareLatticePhase.example_free_open_probability
#print axioms FK.SquareLatticePhase.example_thin_open_probability
#print axioms FK.SquareLatticePhase.example_joint_open_probability
