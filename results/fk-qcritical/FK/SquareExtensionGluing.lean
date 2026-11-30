import FK.OverlapCrossingGluing

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.OrdinarySquareExtensionGluing

open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.PrimalClosedDuality
open FK.PlaneTopology.BoxSeamBridge
open FK.PlaneTopology.GridBoxCrossing
open FK.OrdinarySelfDualCrossing
open FK.OrdinaryWideCrossingSymmetry
open FK.OrdinaryWideCrossingJunctionObstruction
open FK.OrdinaryFirstCrossingContour
open FK.OrdinaryOverlapCrossingGluing
open FK.PlaneTopology.HarrisContactCollision
open FK.BernoulliShift.SquareGrid

noncomputable section

/-- Unequal-width overlap gluing.  The vertical strip is embedded at the
left edge of the translated right crossing and somewhere in the left
crossing.  Unlike the public congruent-box theorem, the two horizontal
widths `w₀` and `w₁` are independent. -/
theorem primalOpenCrossing_of_overlap_left_right {ω : gridGraph.edgeSet → Bool}
    {w₀ w₁ s K n : ℕ} {a : GridV} (haY : a.2 = 0)
    (hright : a.1 + (w₁ : ℤ) + 1 = (K : ℤ) + 1)
    (hLeftTarget : ∀ v : BVert w₀ n, inBox K n v.1)
    (hRightTarget : ∀ v : BVert w₁ n, inBox K n (v.1 + a))
    (hVertLeft : ∀ v : BVert s n, inBox w₀ n (v.1 + a))
    (hVertRight : ∀ v : BVert s n, inBox w₁ n v.1)
    (hVertTarget : ∀ v : BVert s n, inBox K n (v.1 + a))
    (hH : PrimalOpenCrossing ω w₀ n)
    (hH' : ShiftedHorizontalCrossing a w₁ n ω)
    (hV : ShiftedVerticalCrossing a s n ω) :
    PrimalOpenCrossing ω K n := by
  let WL : primalGraph ω w₀ n →g primalGraph ω K n := widenHom ω hLeftTarget
  let WR : primalGraph (backPrimal a ω) w₁ n →g primalGraph ω K n :=
    translatedHom a ω hRightTarget
  let VL : primalGraph (backPrimal a ω) s n →g primalGraph ω w₀ n :=
    translatedHom a ω hVertLeft
  let VR : primalGraph (backPrimal a ω) s n →g
      primalGraph (backPrimal a ω) w₁ n := widenHom _ hVertRight
  let VT : primalGraph (backPrimal a ω) s n →g primalGraph ω K n :=
    translatedHom a ω hVertTarget
  obtain ⟨l, r, hl, hr, ⟨H⟩⟩ := hH
  obtain ⟨l', r', hl', hr', ⟨H'⟩⟩ := hH'
  obtain ⟨b, t, hb, ht, ⟨V⟩⟩ := hV
  have hbL : VL b ∈ bottomWall w₀ n := by
    change (b.1 + a).2 = 0
    have hb0 : b.1.2 = 0 := hb
    simp [hb0, haY]
  have htL : VL t ∈ topWall w₀ n := by
    change (t.1 + a).2 = (n : ℤ)
    have ht0 : t.1.2 = (n : ℤ) := ht
    simp [ht0, haY]
  have hbR : VR b ∈ bottomWall w₁ n := hb
  have htR : VR t ∈ topWall w₁ n := ht
  obtain ⟨zL, hzLH, hzLV⟩ := exists_common_vertex_of_horizontal_vertical
    hl hr hbL htL H (V.map VL)
  obtain ⟨zR, hzRH, hzRV⟩ := exists_common_vertex_of_horizontal_vertical
    hl' hr' hbR htR H' (V.map VR)
  let zLT : BVert K n := WL zL
  let zRT : BVert K n := WR zR
  have hzLHT : zLT ∈ (H.map WL).support := by
    rw [SimpleGraph.Walk.support_map]
    exact List.mem_map_of_mem hzLH
  have hzRHT : zRT ∈ (H'.map WR).support := by
    rw [SimpleGraph.Walk.support_map]
    exact List.mem_map_of_mem hzRH
  have hzLVT : zLT ∈ (V.map VT).support := by
    rw [SimpleGraph.Walk.support_map] at hzLV ⊢
    obtain ⟨v, hv, hvz⟩ := List.mem_map.mp hzLV
    apply List.mem_map.mpr
    refine ⟨v, hv, ?_⟩
    apply Subtype.ext
    change (VT v).1 = (WL zL).1
    rw [← hvz]
    rfl
  have hzRVT : zRT ∈ (V.map VT).support := by
    rw [SimpleGraph.Walk.support_map] at hzRV ⊢
    obtain ⟨v, hv, hvz⟩ := List.mem_map.mp hzRV
    apply List.mem_map.mpr
    refine ⟨v, hv, ?_⟩
    apply Subtype.ext
    change (VT v).1 = (WR zR).1
    rw [← hvz]
    rfl
  have hlz : (primalGraph ω K n).Reachable (WL l) zLT :=
    ⟨(H.map WL).takeUntil zLT hzLHT⟩
  have hzz : (primalGraph ω K n).Reachable zLT zRT := by
    let P := V.map VT
    exact ⟨(P.takeUntil zLT hzLVT).reverse.append (P.takeUntil zRT hzRVT)⟩
  have hzr : (primalGraph ω K n).Reachable zRT (WR r') :=
    ⟨(H'.map WR).dropUntil zRT hzRHT⟩
  refine ⟨WL l, WR r', ?_, ?_, hlz.trans (hzz.trans hzr)⟩
  · change l.1.1 = 0
    exact hl
  · change r'.1.1 + a.1 = (K : ℤ) + 1
    have hrw : r'.1.1 = (w₁ : ℤ) + 1 := hr'
    omega

/-- The translation of the square right box used to add two columns. -/
def squareExtensionOrigin (k n : ℕ) : GridV :=
  ((k : ℤ) + 2 - (n : ℤ), 0)

/-- One crossing of the current width, one translated square crossing, and
one translated vertical crossing of their width-`n-1` vertex-column overlap. -/
def SquareExtensionPremise (k n : ℕ) : Set (gridGraph.edgeSet → Bool) :=
  ({ω | PrimalOpenCrossing ω k n} ∩
    {ω | ShiftedHorizontalCrossing (squareExtensionOrigin k n) n n ω}) ∩
      {ω | ShiftedVerticalCrossing (squareExtensionOrigin k n) (n - 2) n ω}

/-- Exact unequal-width geometry for adding two columns. -/
theorem squareExtensionPremise_subset_crossing {k n : ℕ}
    (hn : 2 ≤ n) (hkn : n ≤ k + 2) :
    SquareExtensionPremise k n ⊆ {ω | PrimalOpenCrossing ω (k + 2) n} := by
  rintro ω ⟨⟨hH, hH'⟩, hV⟩
  apply primalOpenCrossing_of_overlap_left_right
    (a := squareExtensionOrigin k n) (w₀ := k) (w₁ := n)
    (s := n - 2) (K := k + 2) (n := n) (by rfl)
  · simp only [squareExtensionOrigin]
    push_cast [Nat.cast_sub (by omega : 2 ≤ n)] at *
    omega
  · intro v
    have hv := v.2
    simp only [inBox] at hv ⊢
    push_cast at *
    omega
  · intro v
    have hv := v.2
    simp only [inBox, squareExtensionOrigin, Prod.add_def] at hv ⊢
    push_cast at *
    omega
  · intro v
    have hv := v.2
    simp only [inBox, squareExtensionOrigin, Prod.add_def] at hv ⊢
    push_cast [Nat.cast_sub (by omega : 2 ≤ n)] at *
    omega
  · intro v
    have hv := v.2
    simp only [inBox] at hv ⊢
    push_cast [Nat.cast_sub (by omega : 2 ≤ n)] at *
    omega
  · intro v
    have hv := v.2
    simp only [inBox, squareExtensionOrigin, Prod.add_def] at hv ⊢
    push_cast [Nat.cast_sub (by omega : 2 ≤ n)] at *
    omega
  · exact hH
  · exact hH'
  · exact hV

lemma measurableSet_squareExtensionPremise (k n : ℕ) :
    MeasurableSet (SquareExtensionPremise k n) := by
  exact ((measurableSet_primalOpenCrossing k n).inter
    (measurableSet_shiftedHorizontalCrossing (squareExtensionOrigin k n) n n)).inter
      (measurableSet_shiftedVerticalCrossing (squareExtensionOrigin k n) (n - 2) n)

lemma isUpperSet_squareExtensionPremise (k n : ℕ) :
    IsUpperSet (SquareExtensionPremise k n) := by
  intro ω η hωη ⟨⟨hH, hH'⟩, hV⟩
  exact ⟨⟨primalOpenCrossing_mono_config hωη hH,
    isUpperSet_shiftedHorizontalCrossing (squareExtensionOrigin k n) n n hωη hH'⟩,
      isUpperSet_shiftedVerticalCrossing (squareExtensionOrigin k n) (n - 2) n hωη hV⟩

/-- Ordinary-product FKG for the unequal-width extension premise. -/
theorem fkg_squareExtensionPremise (p : unitInterval) (k n : ℕ) :
    ((percolation gridGraph p) {ω | PrimalOpenCrossing ω k n} *
      (percolation gridGraph p)
        {ω | ShiftedHorizontalCrossing (squareExtensionOrigin k n) n n ω}) *
      (percolation gridGraph p)
        {ω | ShiftedVerticalCrossing (squareExtensionOrigin k n) (n - 2) n ω} ≤
    (percolation gridGraph p) (SquareExtensionPremise k n) := by
  let μ : Measure (gridGraph.edgeSet → Bool) := percolation gridGraph p
  let A : Set (gridGraph.edgeSet → Bool) := {ω | PrimalOpenCrossing ω k n}
  let B : Set (gridGraph.edgeSet → Bool) :=
    {ω | ShiftedHorizontalCrossing (squareExtensionOrigin k n) n n ω}
  let C : Set (gridGraph.edgeSet → Bool) :=
    {ω | ShiftedVerticalCrossing (squareExtensionOrigin k n) (n - 2) n ω}
  have hAB : μ A * μ B ≤ μ (A ∩ B) := by
    apply mul_le_inter_percolation p
    · exact measurableSet_primalOpenCrossing k n
    · exact isUpperSet_primalOpenCrossing k n
    · exact measurableSet_shiftedHorizontalCrossing (squareExtensionOrigin k n) n n
    · exact isUpperSet_shiftedHorizontalCrossing (squareExtensionOrigin k n) n n
  have hABC : μ (A ∩ B) * μ C ≤ μ (SquareExtensionPremise k n) := by
    apply mul_le_inter_percolation p
    · exact (measurableSet_primalOpenCrossing k n).inter
        (measurableSet_shiftedHorizontalCrossing (squareExtensionOrigin k n) n n)
    · intro ω η hωη ⟨hH, hH'⟩
      exact ⟨primalOpenCrossing_mono_config hωη hH,
        isUpperSet_shiftedHorizontalCrossing (squareExtensionOrigin k n) n n hωη hH'⟩
    · exact measurableSet_shiftedVerticalCrossing (squareExtensionOrigin k n) (n - 2) n
    · exact isUpperSet_shiftedVerticalCrossing (squareExtensionOrigin k n) (n - 2) n
  exact (mul_le_mul hAB (le_refl (μ C)) (by positivity) (by positivity)).trans hABC

/-- Adding two columns multiplies a known critical lower bound by at least
`1/4`: only one copy of the wide crossing is needed, unlike the public
congruent-width recursion. -/
theorem mul_half_mul_half_le_squareExtensionCrossing_mass_of_bound
    {c : ℝ≥0∞} {k n : ℕ} (hn : 2 ≤ n) (hkn : n ≤ k + 2)
    (hH : c ≤ (percolation gridGraph halfRate)
      {ω | PrimalOpenCrossing ω k n}) :
    c * (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ≤
      (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω (k + 2) n} := by
  have hfkg := fkg_squareExtensionPremise halfRate k n
  rw [measure_shiftedHorizontalCrossing,
    measure_shiftedVerticalCrossing (by omega : 0 < n),
    ← measure_verticalCrossing (by omega : 0 < n)] at hfkg
  calc
    c * (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ≤
        ((percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω k n} *
          (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω n n}) *
          (percolation gridGraph halfRate) {ω | PrimalVerticalCrossing ω (n - 2) n} := by
      gcongr
      · exact primalCrossing_mass_ge_half (by omega)
      · exact verticalCrossing_mass_ge_half (by omega) (by omega)
    _ ≤ (percolation gridGraph halfRate) (SquareExtensionPremise k n) := hfkg
    _ ≤ _ := measure_mono (squareExtensionPremise_subset_crossing hn hkn)

/-- Exponential (not double-exponential) loss under arbitrary finite additive
widening.  At even widening `2*m`, the exponent is linear in `m`. -/
theorem linearAdditiveExtendedCrossing_mass_lower_bound :
    ∀ (m n : ℕ), 2 ≤ n →
      (1 / 2 : ℝ≥0∞) ^ (2 * m + 1) ≤
        (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω (n + 2 * m) n} := by
  intro m
  induction m with
  | zero =>
      intro n hn
      simpa using primalCrossing_mass_ge_half (n := n) (by omega)
  | succ m ih =>
      intro n hn
      have hgeom : n + 2 * (m + 1) = (n + 2 * m) + 2 := by omega
      rw [hgeom]
      have hrec := mul_half_mul_half_le_squareExtensionCrossing_mass_of_bound
        (c := (1 / 2 : ℝ≥0∞) ^ (2 * m + 1)) (k := n + 2 * m) (n := n)
        hn (by omega) (ih n hn)
      calc
        (1 / 2 : ℝ≥0∞) ^ (2 * (m + 1) + 1) =
            (1 / 2 : ℝ≥0∞) ^ (2 * m + 1) * (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) := by
          rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, pow_two, mul_assoc]
        _ ≤ _ := hrec

/-- A fixed parameter-aspect corollary: crossing parameter `k = 3*n` at
height `n` has an explicit exponential-in-scale lower bound.  (The box has
`3*n+2` vertex columns.)  The lower bound tends to zero, so this is not a
scale-uniform RSW estimate. -/
theorem tripleWidthParameterCrossing_mass_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 : ℝ≥0∞) ^ (2 * n + 1) ≤
      (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω (3 * n) n} := by
  have h := linearAdditiveExtendedCrossing_mass_lower_bound n n hn
  rw [show n + 2 * n = 3 * n by omega] at h
  exact h

/-- The first nontrivial improvement over the public two-step estimate:
width `n+4` has lower bound `1/32`, rather than `1/128`. -/
theorem one_div_32_le_squarePlusFourCrossing_mass {n : ℕ} (hn : 2 ≤ n) :
    (1 / 32 : ℝ≥0∞) ≤
      (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω (n + 4) n} := by
  have h := linearAdditiveExtendedCrossing_mass_lower_bound 2 n hn
  norm_num at h
  rw [show (1 / 32 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) ^ 5 by
    simp only [one_div]
    rw [show (32 : ℝ≥0∞) = 2 ^ 5 by norm_num]
    exact ENNReal.inv_pow]
  simpa only [one_div] using h

end

end FK.OrdinarySquareExtensionGluing

#print axioms FK.OrdinarySquareExtensionGluing.primalOpenCrossing_of_overlap_left_right
#print axioms FK.OrdinarySquareExtensionGluing.squareExtensionPremise_subset_crossing
#print axioms FK.OrdinarySquareExtensionGluing.fkg_squareExtensionPremise
#print axioms FK.OrdinarySquareExtensionGluing.mul_half_mul_half_le_squareExtensionCrossing_mass_of_bound
#print axioms FK.OrdinarySquareExtensionGluing.linearAdditiveExtendedCrossing_mass_lower_bound
#print axioms FK.OrdinarySquareExtensionGluing.tripleWidthParameterCrossing_mass_lower_bound
#print axioms FK.OrdinarySquareExtensionGluing.one_div_32_le_squarePlusFourCrossing_mass
