import FK.FolnerFirstMoment
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval

/-!
# Centred square windows for the first-moment Følner interface

This file supplies an actual sequence of finite windows on `ℤ × ℤ` for
`FK.BurtonKeane.Folner`, together with the elementary boundary-over-volume
asymptotic. It does **not** construct an encounter forest: that combinatorial
input remains the hypothesis `hbound` in the final theorem.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter

namespace FK.BurtonKeane.Folner.SquareGrid

/-- The centred integer interval `[-n,n]`. -/
def coordWindow (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)

/-- The centred square `[-n,n] × [-n,n]` in the integer lattice. -/
def squareWindow (n : ℕ) : Finset (ℤ × ℤ) := coordWindow n ×ˢ coordWindow n

/-- The two extreme coordinates of a centred interval. -/
def sideCoordinates (n : ℕ) : Finset ℤ := {-(n : ℤ), (n : ℤ)}

/-- The actual four topological sides of the centred square.  Corners occur in
both factors of the union, which is harmless for the upper bound below. -/
def squareBoundary (n : ℕ) : Finset (ℤ × ℤ) :=
  (sideCoordinates n ×ˢ coordWindow n) ∪ (coordWindow n ×ˢ sideCoordinates n)

/-- A centred integer interval has exactly `2*n+1` points. -/
lemma card_coordWindow (n : ℕ) : (coordWindow n).card = 2 * n + 1 := by
  rw [coordWindow, Int.card_Icc]
  omega

/-- Exact area of a centred square window. -/
@[simp] lemma card_squareWindow (n : ℕ) :
    (squareWindow n).card = (2 * n + 1) * (2 * n + 1) := by
  simp only [squareWindow, Finset.card_product, card_coordWindow]

/-- Every centred square contains the origin. -/
lemma squareWindow_nonempty (n : ℕ) : (squareWindow n).Nonempty := by
  refine ⟨(0, 0), ?_⟩
  simp [squareWindow, coordWindow]

/-- The extreme coordinates lie in the centred interval. -/
lemma sideCoordinates_subset_coordWindow (n : ℕ) :
    sideCoordinates n ⊆ coordWindow n := by
  intro x hx
  simp only [sideCoordinates, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [coordWindow]

/-- There are at most two extreme coordinates. -/
lemma card_sideCoordinates_le (n : ℕ) : (sideCoordinates n).card ≤ 2 := by
  exact Finset.card_le_two

/-- The four sides are contained in their square. -/
lemma squareBoundary_subset_squareWindow (n : ℕ) :
    squareBoundary n ⊆ squareWindow n := by
  intro z hz
  simp only [squareBoundary, Finset.mem_union, Finset.mem_product] at hz
  simp only [squareWindow, Finset.mem_product]
  rcases hz with hz | hz
  · exact ⟨sideCoordinates_subset_coordWindow n hz.1, hz.2⟩
  · exact ⟨hz.1, sideCoordinates_subset_coordWindow n hz.2⟩

/-- The four-side boundary has at most `8*n+4` vertices. -/
lemma card_squareBoundary_le (n : ℕ) : (squareBoundary n).card ≤ 8 * n + 4 := by
  calc
    (squareBoundary n).card
        ≤ (sideCoordinates n ×ˢ coordWindow n).card +
          (coordWindow n ×ˢ sideCoordinates n).card :=
      Finset.card_union_le _ _
    _ = (sideCoordinates n).card * (2 * n + 1) +
          (2 * n + 1) * (sideCoordinates n).card := by
      simp only [Finset.card_product, card_coordWindow]
    _ ≤ 2 * (2 * n + 1) + (2 * n + 1) * 2 :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (card_sideCoordinates_le n))
        (Nat.mul_le_mul_left _ (card_sideCoordinates_le n))
    _ = 8 * n + 4 := by ring

/-- The required extended-nonnegative-real limit for every affine, hence in
particular every perimeter-linear, marked-centre bound. -/
theorem tendsto_affine_div_card_squareWindow (C D : ℕ) :
    Tendsto (fun n : ℕ =>
      ((C * n + D : ℕ) : ℝ≥0∞) / ((squareWindow n).card : ℝ≥0∞))
      atTop (𝓝 0) := by
  have hfin : ∀ n : ℕ,
      (((C * n + D : ℕ) : ℝ≥0∞) / ((squareWindow n).card : ℝ≥0∞)) ≠ ∞ := by
    intro n
    apply ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
    exact_mod_cast (Finset.card_ne_zero.mpr (squareWindow_nonempty n))
  apply (ENNReal.tendsto_toReal_zero_iff hfin).mp
  have hmajorant : Tendsto (fun n : ℕ => ((C + D : ℕ) : ℝ) / (n + 1))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat ((C + D : ℕ) : ℝ)).comp
        (tendsto_add_atTop_nat 1)
  apply squeeze_zero (fun n => by positivity)
    (g := fun n : ℕ => ((C + D : ℕ) : ℝ) / (n + 1)) (fun n => ?_) hmajorant
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    card_squareWindow]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hC : (0 : ℝ) ≤ C := by positivity
  have hD : (0 : ℝ) ≤ D := by positivity
  have hn : (0 : ℝ) ≤ n := by positivity
  nlinarith [mul_nonneg hC hn, mul_nonneg hD hn,
    mul_nonneg hC (sq_nonneg (n : ℝ)), mul_nonneg hD (sq_nonneg (n : ℝ))]

/-- The actual square-boundary cardinality has zero density in the square. -/
theorem tendsto_boundaryCard_div_card_squareWindow :
    Tendsto (fun n : ℕ =>
      ((squareBoundary n).card : ℝ≥0∞) / ((squareWindow n).card : ℝ≥0∞))
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_affine_div_card_squareWindow 8 4)
  · exact Eventually.of_forall (fun _ => bot_le)
  · exact Eventually.of_forall (fun n =>
      ENNReal.div_le_div_right (by exact_mod_cast card_squareBoundary_le n) _)

/-- **Square-window first-moment obstruction.** Translation-invariant marked
events whose configurationwise number in every centred square is at most an
affine function of the side parameter have zero root mass. This supplies the
analytic Følner input, while retaining the multi-centre counting bound as an
explicit hypothesis. -/
theorem HomogeneousEvents.measure_root_eq_zero_of_square_affine_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {root : ℤ × ℤ} (E : HomogeneousEvents Ω (ℤ × ℤ) μ root) (C D : ℕ)
    (hbound : ∀ n ω, markedCount E.event (squareWindow n) ω ≤ C * n + D) :
    μ (E.event root) = 0 := by
  exact E.measure_root_eq_zero_of_folner squareWindow (fun n => C * n + D)
    squareWindow_nonempty hbound (tendsto_affine_div_card_squareWindow C D)

/-- The usual perimeter bound `8*n+4` is a special case. -/
theorem HomogeneousEvents.measure_root_eq_zero_of_square_perimeter_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {root : ℤ × ℤ} (E : HomogeneousEvents Ω (ℤ × ℤ) μ root)
    (hbound : ∀ n ω, markedCount E.event (squareWindow n) ω ≤ 8 * n + 4) :
    μ (E.event root) = 0 := by
  exact HomogeneousEvents.measure_root_eq_zero_of_square_affine_bound E 8 4 hbound

/-- Geometric boundary-cardinality form of the square-window obstruction. -/
theorem HomogeneousEvents.measure_root_eq_zero_of_square_boundary_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {root : ℤ × ℤ} (E : HomogeneousEvents Ω (ℤ × ℤ) μ root)
    (hbound : ∀ n ω, markedCount E.event (squareWindow n) ω ≤ (squareBoundary n).card) :
    μ (E.event root) = 0 := by
  exact E.measure_root_eq_zero_of_folner squareWindow
    (fun n => (squareBoundary n).card) squareWindow_nonempty hbound
    tendsto_boundaryCard_div_card_squareWindow

end FK.BurtonKeane.Folner.SquareGrid
