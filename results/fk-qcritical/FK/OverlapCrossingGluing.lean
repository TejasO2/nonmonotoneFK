import FK.FirstCrossingContour
import FK.WideCrossingJunctionObstruction

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.OrdinaryOverlapCrossingGluing

open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.PrimalClosedDuality
open FK.PlaneTopology.BoxSeamBridge
open FK.PlaneTopology.GridBoxCrossing
open FK.OrdinarySelfDualCrossing
open FK.OrdinaryWideCrossingSymmetry
open FK.OrdinaryWideCrossingJunctionObstruction
open FK.OrdinaryFirstCrossingContour
open FK.PlaneTopology.HarrisContactCollision
open FK.BernoulliShift.SquareGrid

noncomputable section

/-- Inclusion of two public boxes of the same height. -/
def widenHom (ω : gridGraph.edgeSet → Bool) {k n K : ℕ}
    (h : ∀ v : BVert k n, inBox K n v.1) :
    primalGraph ω k n →g primalGraph ω K n where
  toFun v := ⟨v.1, h v⟩
  map_rel' huv := huv

lemma gridAdj_add (a : GridV) {p q : GridV} (h : gridAdj p q) :
    gridAdj (p + a) (q + a) := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
    simp only [gridAdj, Prod.add_def] at * <;> omega

/-- Translate a local public box into an origin public box in the original
configuration.  The support condition is part of the graph homomorphism. -/
def translatedHom (a : GridV) (ω : gridGraph.edgeSet → Bool) {k n K : ℕ}
    (h : ∀ v : BVert k n, inBox K n (v.1 + a)) :
    primalGraph (backPrimal a ω) k n →g primalGraph ω K n where
  toFun v := ⟨v.1 + a, h v⟩
  map_rel' := by
    intro u v huv
    change bondOpen (backPrimal a ω) u.1 v.1 at huv
    change bondOpen ω (u.1 + a) (v.1 + a)
    obtain ⟨hadj, hopen⟩ := huv
    refine ⟨gridAdj_add a hadj, ?_⟩
    change ω (edgeTranslation a ⟨s(u.1, v.1), hadj⟩) = true at hopen
    have he : edgeTranslation a ⟨s(u.1, v.1), hadj⟩ =
        (⟨s(u.1 + a, v.1 + a), gridAdj_add a hadj⟩ : gridGraph.edgeSet) := by
      apply Subtype.ext
      simp [edgeTranslation_val, add_comm]
    rw [← he]
    exact hopen

/-- Two horizontal crossings in congruent boxes and a vertical crossing of
their overlap produce a horizontal crossing of the union.  The hypotheses say
that the overlap lies in each summand and that all three boxes embed in the
target; the last equation identifies the target right wall. -/
theorem primalOpenCrossing_of_overlap {ω : gridGraph.edgeSet → Bool}
    {w s K n : ℕ} {a : GridV} (haY : a.2 = 0)
    (hright : a.1 + (w : ℤ) + 1 = (K : ℤ) + 1)
    (hLeftTarget : ∀ v : BVert w n, inBox K n v.1)
    (hRightTarget : ∀ v : BVert w n, inBox K n (v.1 + a))
    (hVertLeft : ∀ v : BVert s n, inBox w n (v.1 + a))
    (hVertRight : ∀ v : BVert s n, inBox w n v.1)
    (hVertTarget : ∀ v : BVert s n, inBox K n (v.1 + a))
    (hH : PrimalOpenCrossing ω w n)
    (hH' : ShiftedHorizontalCrossing a w n ω)
    (hV : ShiftedVerticalCrossing a s n ω) :
    PrimalOpenCrossing ω K n := by
  let WL : primalGraph ω w n →g primalGraph ω K n := widenHom ω hLeftTarget
  let WR : primalGraph (backPrimal a ω) w n →g primalGraph ω K n :=
    translatedHom a ω hRightTarget
  let VL : primalGraph (backPrimal a ω) s n →g primalGraph ω w n :=
    translatedHom a ω hVertLeft
  let VR : primalGraph (backPrimal a ω) s n →g
      primalGraph (backPrimal a ω) w n := widenHom _ hVertRight
  let VT : primalGraph (backPrimal a ω) s n →g primalGraph ω K n :=
    translatedHom a ω hVertTarget
  obtain ⟨l, r, hl, hr, ⟨H⟩⟩ := hH
  obtain ⟨l', r', hl', hr', ⟨H'⟩⟩ := hH'
  obtain ⟨b, t, hb, ht, ⟨V⟩⟩ := hV
  have hbL : VL b ∈ bottomWall w n := by
    change (b.1 + a).2 = 0
    have hb0 : b.1.2 = 0 := hb
    simp [hb0, haY]
  have htL : VL t ∈ topWall w n := by
    change (t.1 + a).2 = (n : ℤ)
    have ht0 : t.1.2 = (n : ℤ) := ht
    simp [ht0, haY]
  have hbR : VR b ∈ bottomWall w n := hb
  have htR : VR t ∈ topWall w n := ht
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
    have hrw : r'.1.1 = (w : ℤ) + 1 := hr'
    omega

/-! ## The concrete width-two to width-three recursion -/

/-- Shifted vertical crossings are finite-cylinder measurable. -/
lemma measurableSet_shiftedVerticalCrossing (a : GridV) (k n : ℕ) :
    MeasurableSet {ω | ShiftedVerticalCrossing a k n ω} := by
  let T : Finset gridGraph.edgeSet := (boxEdges k n).image (edgeTranslation a)
  exact (show FKLimit.DependsOnCoordinates
      {ω | ShiftedVerticalCrossing a k n ω} T from by
    intro ω η hωη
    change PrimalVerticalCrossing (backPrimal a ω) k n ↔
      PrimalVerticalCrossing (backPrimal a η) k n
    have hG : primalGraph (backPrimal a ω) k n =
        primalGraph (backPrimal a η) k n :=
      primalGraph_congr_of_agree (fun e he =>
        hωη (edgeTranslation a e) (Finset.mem_image.mpr ⟨e, he, rfl⟩))
    unfold PrimalVerticalCrossing
    rw [hG]).measurableSet

/-- Shifted vertical crossings are increasing. -/
lemma isUpperSet_shiftedVerticalCrossing (a : GridV) (k n : ℕ) :
    IsUpperSet {ω | ShiftedVerticalCrossing a k n ω} := by
  intro ω η hωη hω
  exact primalVerticalCrossing_mono_config (fun e => hωη (edgeTranslation a e)) hω

/-- Two width-`2*n+2` boxes, translated by `n+1`, and their width-`n+1`
vertical overlap.  The target has width `3*n+3`. -/
def OverlapGluingPremise (n : ℕ) : Set (gridGraph.edgeSet → Bool) :=
  ({ω | PrimalOpenCrossing ω (2 * n + 1) n} ∩
    {ω | ShiftedHorizontalCrossing (rightOrigin n) (2 * n + 1) n ω}) ∩
      {ω | ShiftedVerticalCrossing (rightOrigin n) n n ω}

/-- The exact geometric inclusion behind the recursion. -/
theorem overlapGluingPremise_subset_crossing (n : ℕ) :
    OverlapGluingPremise n ⊆ {ω | PrimalOpenCrossing ω (3 * n + 2) n} := by
  rintro ω ⟨⟨hH, hH'⟩, hV⟩
  apply primalOpenCrossing_of_overlap (a := rightOrigin n) (w := 2 * n + 1)
    (s := n) (K := 3 * n + 2) (n := n) (by rfl)
  · simp only [rightOrigin]
    push_cast
    ring
  · intro v
    have hv := v.2
    simp only [inBox] at hv ⊢
    push_cast at *
    omega
  · intro v
    have hv := v.2
    simp only [inBox, rightOrigin, Prod.add_def] at hv ⊢
    push_cast at *
    omega
  · intro v
    have hv := v.2
    simp only [inBox, rightOrigin, Prod.add_def] at hv ⊢
    push_cast at *
    omega
  · intro v
    have hv := v.2
    simp only [inBox] at hv ⊢
    push_cast at *
    omega
  · intro v
    have hv := v.2
    simp only [inBox, rightOrigin, Prod.add_def] at hv ⊢
    push_cast at *
    omega
  · exact hH
  · exact hH'
  · exact hV

lemma measurableSet_overlapGluingPremise (n : ℕ) :
    MeasurableSet (OverlapGluingPremise n) := by
  exact ((measurableSet_primalOpenCrossing (2 * n + 1) n).inter
    (measurableSet_shiftedHorizontalCrossing (rightOrigin n) (2 * n + 1) n)).inter
      (measurableSet_shiftedVerticalCrossing (rightOrigin n) n n)

lemma isUpperSet_overlapGluingPremise (n : ℕ) :
    IsUpperSet (OverlapGluingPremise n) := by
  intro ω η hωη ⟨⟨hH, hH'⟩, hV⟩
  exact ⟨⟨primalOpenCrossing_mono_config hωη hH,
    isUpperSet_shiftedHorizontalCrossing (rightOrigin n) (2 * n + 1) n hωη hH'⟩,
      isUpperSet_shiftedVerticalCrossing (rightOrigin n) n n hωη hV⟩

/-- FKG for the actual three-event overlap premise. -/
theorem fkg_overlapGluingPremise (p : unitInterval) (n : ℕ) :
    ((percolation gridGraph p) {ω | PrimalOpenCrossing ω (2 * n + 1) n} *
      (percolation gridGraph p)
        {ω | ShiftedHorizontalCrossing (rightOrigin n) (2 * n + 1) n ω}) *
      (percolation gridGraph p)
        {ω | ShiftedVerticalCrossing (rightOrigin n) n n ω} ≤
    (percolation gridGraph p) (OverlapGluingPremise n) := by
  let μ : Measure (gridGraph.edgeSet → Bool) := percolation gridGraph p
  let A : Set (gridGraph.edgeSet → Bool) := {ω | PrimalOpenCrossing ω (2 * n + 1) n}
  let B : Set (gridGraph.edgeSet → Bool) :=
    {ω | ShiftedHorizontalCrossing (rightOrigin n) (2 * n + 1) n ω}
  let C : Set (gridGraph.edgeSet → Bool) :=
    {ω | ShiftedVerticalCrossing (rightOrigin n) n n ω}
  have hAB : μ A * μ B ≤ μ (A ∩ B) := by
    apply mul_le_inter_percolation p
    · exact measurableSet_primalOpenCrossing (2 * n + 1) n
    · exact isUpperSet_primalOpenCrossing (2 * n + 1) n
    · exact measurableSet_shiftedHorizontalCrossing (rightOrigin n) (2 * n + 1) n
    · exact isUpperSet_shiftedHorizontalCrossing (rightOrigin n) (2 * n + 1) n
  have hABC : μ (A ∩ B) * μ C ≤ μ (OverlapGluingPremise n) := by
    apply mul_le_inter_percolation p
    · exact (measurableSet_primalOpenCrossing (2 * n + 1) n).inter
        (measurableSet_shiftedHorizontalCrossing (rightOrigin n) (2 * n + 1) n)
    · intro ω η hωη ⟨hH, hH'⟩
      exact ⟨primalOpenCrossing_mono_config hωη hH,
        isUpperSet_shiftedHorizontalCrossing (rightOrigin n) (2 * n + 1) n hωη hH'⟩
    · exact measurableSet_shiftedVerticalCrossing (rightOrigin n) n n
    · exact isUpperSet_shiftedVerticalCrossing (rightOrigin n) n n
  exact (mul_le_mul hAB (le_refl (μ C)) (by positivity) (by positivity)).trans hABC

/-- **Overlap recursion at every parameter.**  Two width-`2*n+2` horizontal
crossing masses and the vertical mass of their width-`n+1` overlap bound the
width-`3*n+3` horizontal crossing mass. -/
theorem mul_mul_le_overlapCrossing_mass (p : unitInterval) (n : ℕ) :
    ((percolation gridGraph p) {ω | PrimalOpenCrossing ω (2 * n + 1) n} *
      (percolation gridGraph p)
        {ω | ShiftedHorizontalCrossing (rightOrigin n) (2 * n + 1) n ω}) *
      (percolation gridGraph p)
        {ω | ShiftedVerticalCrossing (rightOrigin n) n n ω} ≤
    (percolation gridGraph p) {ω | PrimalOpenCrossing ω (3 * n + 2) n} :=
  (fkg_overlapGluingPremise p n).trans (measure_mono (overlapGluingPremise_subset_crossing n))

/-- Translation-invariant form of the recursion. -/
theorem mul_mul_le_overlapCrossing_mass_unshifted (p : unitInterval) {n : ℕ}
    (hn : 0 < n) :
    ((percolation gridGraph p) {ω | PrimalOpenCrossing ω (2 * n + 1) n} *
      (percolation gridGraph p) {ω | PrimalOpenCrossing ω (2 * n + 1) n}) *
      (percolation gridGraph p) {ω | PrimalVerticalCrossing ω n n} ≤
    (percolation gridGraph p) {ω | PrimalOpenCrossing ω (3 * n + 2) n} := by
  have h := mul_mul_le_overlapCrossing_mass p n
  rw [measure_shiftedHorizontalCrossing,
    measure_shiftedVerticalCrossing hn, ← measure_verticalCrossing hn] at h
  exact h

/-- A critical RSW-forcing form: any lower bound `c` for the width-two input,
together with the established square vertical bound, gives `c²/2` at width
three.  The width-two hypothesis is substantive and is not proved here. -/
theorem sq_mul_half_le_overlapCrossing_mass_of_widthTwo_bound
    {c : ℝ≥0∞} {n : ℕ} (hn : 2 ≤ n)
    (hH : c ≤ (percolation gridGraph halfRate)
      {ω | PrimalOpenCrossing ω (2 * n + 1) n}) :
    c * c * (1 / 2 : ℝ≥0∞) ≤
      (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω (3 * n + 2) n} := by
  calc
    c * c * (1 / 2 : ℝ≥0∞) ≤
        ((percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω (2 * n + 1) n} *
          (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω (2 * n + 1) n}) *
          (percolation gridGraph halfRate) {ω | PrimalVerticalCrossing ω n n} := by
      gcongr
      exact verticalCrossing_mass_ge_half (by omega) (by omega)
    _ ≤ _ := mul_mul_le_overlapCrossing_mass_unshifted halfRate (by omega)

/-- If the width-two bound is uniform at every scale, the conclusion is also
uniform.  This exposes precisely the remaining input rather than calling the
recursion an unconditional RSW theorem. -/
theorem uniform_overlapCrossing_of_uniform_widthTwo_bound {c : ℝ≥0∞}
    (hH : ∀ n ≥ 2, c ≤ (percolation gridGraph halfRate)
      {ω | PrimalOpenCrossing ω (2 * n + 1) n}) :
    ∀ n ≥ 2, c * c * (1 / 2 : ℝ≥0∞) ≤
      (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω (3 * n + 2) n} := by
  intro n hn
  exact sq_mul_half_le_overlapCrossing_mass_of_widthTwo_bound hn (hH n hn)

/-! ## Unconditional two-column extensions -/

/-- A horizontal translation by two columns. -/
def twoColumnOrigin : GridV := (2, 0)

/-- The events used to extend a crossing by two columns. -/
def TwoColumnExtensionPremise (k n : ℕ) : Set (gridGraph.edgeSet → Bool) :=
  ({ω | PrimalOpenCrossing ω k n} ∩
    {ω | ShiftedHorizontalCrossing twoColumnOrigin k n ω}) ∩
      {ω | ShiftedVerticalCrossing twoColumnOrigin (k - 2) n ω}

/-- Exact geometry for an extension by two columns. -/
theorem twoColumnExtensionPremise_subset_crossing {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    TwoColumnExtensionPremise k n ⊆ {ω | PrimalOpenCrossing ω (k + 2) n} := by
  rintro ω ⟨⟨hH, hH'⟩, hV⟩
  apply primalOpenCrossing_of_overlap (a := twoColumnOrigin) (w := k)
    (s := k - 2) (K := k + 2) (n := n) (by rfl)
  · simp only [twoColumnOrigin]
    push_cast
    ring
  · intro v
    have hv := v.2
    simp only [inBox] at hv ⊢
    omega
  · intro v
    have hv := v.2
    simp only [inBox, twoColumnOrigin, Prod.add_def] at hv ⊢
    omega
  · intro v
    have hv := v.2
    simp only [inBox, twoColumnOrigin, Prod.add_def] at hv ⊢
    push_cast [Nat.cast_sub hk] at *
    omega
  · intro v
    have hv := v.2
    simp only [inBox] at hv ⊢
    push_cast [Nat.cast_sub hk] at *
    omega
  · intro v
    have hv := v.2
    simp only [inBox, twoColumnOrigin, Prod.add_def] at hv ⊢
    push_cast [Nat.cast_sub hk] at *
    omega
  · exact hH
  · exact hH'
  · exact hV

/-- FKG for the two-column extension premise. -/
theorem fkg_twoColumnExtensionPremise (p : unitInterval) (k n : ℕ) :
    ((percolation gridGraph p) {ω | PrimalOpenCrossing ω k n} *
      (percolation gridGraph p) {ω | ShiftedHorizontalCrossing twoColumnOrigin k n ω}) *
      (percolation gridGraph p) {ω | ShiftedVerticalCrossing twoColumnOrigin (k - 2) n ω} ≤
    (percolation gridGraph p) (TwoColumnExtensionPremise k n) := by
  let μ : Measure (gridGraph.edgeSet → Bool) := percolation gridGraph p
  let A : Set (gridGraph.edgeSet → Bool) := {ω | PrimalOpenCrossing ω k n}
  let B : Set (gridGraph.edgeSet → Bool) :=
    {ω | ShiftedHorizontalCrossing twoColumnOrigin k n ω}
  let C : Set (gridGraph.edgeSet → Bool) :=
    {ω | ShiftedVerticalCrossing twoColumnOrigin (k - 2) n ω}
  have hAB : μ A * μ B ≤ μ (A ∩ B) := by
    apply mul_le_inter_percolation p
    · exact measurableSet_primalOpenCrossing k n
    · exact isUpperSet_primalOpenCrossing k n
    · exact measurableSet_shiftedHorizontalCrossing twoColumnOrigin k n
    · exact isUpperSet_shiftedHorizontalCrossing twoColumnOrigin k n
  have hABC : μ (A ∩ B) * μ C ≤ μ (TwoColumnExtensionPremise k n) := by
    apply mul_le_inter_percolation p
    · exact (measurableSet_primalOpenCrossing k n).inter
        (measurableSet_shiftedHorizontalCrossing twoColumnOrigin k n)
    · intro ω η hωη ⟨hH, hH'⟩
      exact ⟨primalOpenCrossing_mono_config hωη hH,
        isUpperSet_shiftedHorizontalCrossing twoColumnOrigin k n hωη hH'⟩
    · exact measurableSet_shiftedVerticalCrossing twoColumnOrigin (k - 2) n
    · exact isUpperSet_shiftedVerticalCrossing twoColumnOrigin (k - 2) n
  exact (mul_le_mul hAB (le_refl (μ C)) (by positivity) (by positivity)).trans hABC

/-- Any critical lower bound for a crossing extends two columns further at the
cost of squaring and multiplying by the easy-orientation overlap mass `1/2`. -/
theorem sq_mul_half_le_twoColumnExtension_mass_of_bound {c : ℝ≥0∞} {k n : ℕ}
    (hk : 2 ≤ k) (hkn : n ≤ k) (hn : 2 ≤ n)
    (hH : c ≤ (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω k n}) :
    c * c * (1 / 2 : ℝ≥0∞) ≤
      (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω (k + 2) n} := by
  have hfkg := fkg_twoColumnExtensionPremise halfRate k n
  rw [measure_shiftedHorizontalCrossing,
    measure_shiftedVerticalCrossing (by omega : 0 < n),
    ← measure_verticalCrossing (by omega : 0 < n)] at hfkg
  calc
    c * c * (1 / 2 : ℝ≥0∞) ≤
        ((percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω k n} *
          (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω k n}) *
          (percolation gridGraph halfRate) {ω | PrimalVerticalCrossing ω (k - 2) n} := by
      gcongr
      exact verticalCrossing_mass_ge_half (by omega) (by omega)
    _ ≤ (percolation gridGraph halfRate) (TwoColumnExtensionPremise k n) := hfkg
    _ ≤ _ := measure_mono (twoColumnExtensionPremise_subset_crossing hk n)

/-- A new unconditional critical bound: after widening a square by two public
columns, crossing still has mass at least `1/8`, uniformly in the scale. -/
theorem one_div_eight_le_squareExtendedCrossing_mass {n : ℕ} (hn : 2 ≤ n) :
    (1 / 8 : ℝ≥0∞) ≤
      (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω (n + 2) n} := by
  calc
    (1 / 8 : ℝ≥0∞) = ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) * (1 / 2 : ℝ≥0∞) := by
      simp only [one_div]
      rw [← ENNReal.mul_inv (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
        (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ∞))]
      rw [← ENNReal.mul_inv (a := (2 : ℝ≥0∞) * 2) (b := 2)
        (Or.inl (by norm_num : ((2 : ℝ≥0∞) * 2) ≠ 0))
        (Or.inl (by norm_num : ((2 : ℝ≥0∞) * 2) ≠ ∞))]
      norm_num
    _ ≤ _ := sq_mul_half_le_twoColumnExtension_mass_of_bound (by omega) (by omega) hn
      (primalCrossing_mass_ge_half (by omega))

/-- Explicit scale-uniform bounds for every fixed finite additive widening.
The constant `2^{-(2^(m+1)-1)}` depends on `m`; this is not a fixed-aspect
RSW assertion because the widening is additive rather than multiplicative. -/
theorem additiveExtendedCrossing_mass_lower_bound :
    ∀ (m n : ℕ), 2 ≤ n →
      (1 / 2 : ℝ≥0∞) ^ (2 ^ (m + 1) - 1) ≤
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
      let d := 2 ^ (m + 1) - 1
      have hrec := sq_mul_half_le_twoColumnExtension_mass_of_bound
        (c := (1 / 2 : ℝ≥0∞) ^ d) (k := n + 2 * m) (n := n)
        (by omega) (by omega) hn (ih n hn)
      have hpowpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
      have hexp : 2 ^ (m + 2) - 1 = d + d + 1 := by
        simp only [d, pow_succ]
        omega
      calc
        (1 / 2 : ℝ≥0∞) ^ (2 ^ (m + 2) - 1) =
            (1 / 2 : ℝ≥0∞) ^ (d + d + 1) := by rw [hexp]
        _ = ((1 / 2 : ℝ≥0∞) ^ d * (1 / 2 : ℝ≥0∞) ^ d) * (1 / 2 : ℝ≥0∞) := by
          rw [pow_add, pow_add, pow_one]
        _ ≤ _ := hrec

/-! ## Exact conditioning off an attached first-height box -/

/-- The finite cylinder determined by one Boolean value on each supporting
coordinate. -/
def CoordinateCylinder {E : Type*} (S : Finset E) (b : E → Bool) : Set (E → Bool) :=
  Set.pi (S : Set E) (fun e => {b e})

@[simp] lemma mem_coordinateCylinder {E : Type*} {S : Finset E} {b ω : E → Bool} :
    ω ∈ CoordinateCylinder S b ↔ ∀ e ∈ S, ω e = b e := by
  simp [CoordinateCylinder]

/-- Interior Bernoulli laws give positive mass to every finite Boolean
pattern, including its closed coordinates. -/
theorem measure_coordinateCylinder_pos {E : Type*} [Countable E]
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (S : Finset E) (b : E → Bool) :
    0 < (CurvatureVariance.Infra.Percolation.bernoulliProduct E p)
      (CoordinateCylinder S b) := by
  classical
  rw [CoordinateCylinder]
  unfold CurvatureVariance.Infra.Percolation.bernoulliProduct
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro e _he
  cases h : b e with
  | false =>
      rw [bernoulliMeasure_false]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1))
  | true =>
      rw [bernoulliMeasure_true]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr hp0)

/-- A nonempty event depending on finitely many coordinates has positive
mass at every interior Bernoulli parameter. -/
theorem measure_pos_of_nonempty_dependsOnCoordinates {E : Type*} [Countable E]
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {A : Set (E → Bool)} {S : Finset E}
    (hdep : FKLimit.DependsOnCoordinates A S) (hA : A.Nonempty) :
    0 < (CurvatureVariance.Infra.Percolation.bernoulliProduct E p) A := by
  obtain ⟨ω, hω⟩ := hA
  have hsub : CoordinateCylinder S ω ⊆ A := by
    intro η hη
    apply (hdep ω η ?_).mp hω
    intro e he
    exact (mem_coordinateCylinder.mp hη e he).symm
  exact (measure_coordinateCylinder_pos p hp0 hp1 S ω).trans_le (measure_mono hsub)

/-- Nonempty attached strata therefore have positive mass at every interior
parameter. -/
theorem measure_attachedStratum_pos {k r : ℕ} (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (i : Fin (k + 1))
    (hne : {ω | AttachedStratum (r := r) i ω}.Nonempty) :
    0 < (percolation gridGraph p) {ω | AttachedStratum (r := r) i ω} :=
  measure_pos_of_nonempty_dependsOnCoordinates p hp0 hp1
    (dependsOnCoordinates_attachedStratum i) hne

/-- **Exact conditional off-support law.**  Conditioning on a positive-mass
refined attachment stratum does not change the Bernoulli probability of any
event supported disjointly from the whole attachment box.  This is a fixed
finite-coordinate statement, not independence given a random contour. -/
theorem cond_attachedStratum_offSupport {k r : ℕ} (p : unitInterval)
    (i : Fin (k + 1)) {B : Set (gridGraph.edgeSet → Bool)}
    {T : Finset gridGraph.edgeSet}
    (hA : (percolation gridGraph p) {ω | AttachedStratum (r := r) i ω} ≠ 0)
    (hB : MeasurableSet B) (hBdep : FKLimit.DependsOnCoordinates B T)
    (hdisj : Disjoint (boxEdges k (r + 1) : Set gridGraph.edgeSet)
      (T : Set gridGraph.edgeSet)) :
    (percolation gridGraph p)[B | {ω | AttachedStratum (r := r) i ω}] =
      (percolation gridGraph p) B := by
  rw [ProbabilityTheory.cond_apply (measurableSet_attachedStratum i)]
  rw [percolation_attachedStratum_inter_eq_mul_of_disjoint p i hB hBdep hdisj]
  rw [← mul_assoc, ENNReal.inv_mul_cancel hA (measure_ne_top _ _), one_mul]

/-- Off-support FKG persists literally after conditioning on a refined
attachment stratum. -/
theorem cond_attachedStratum_mul_le_inter_offSupport {k r : ℕ} (p : unitInterval)
    (i : Fin (k + 1)) {B C : Set (gridGraph.edgeSet → Bool)}
    {T : Finset gridGraph.edgeSet}
    (hA : (percolation gridGraph p) {ω | AttachedStratum (r := r) i ω} ≠ 0)
    (hB : MeasurableSet B) (hBup : IsUpperSet B)
    (hC : MeasurableSet C) (hCup : IsUpperSet C)
    (hBdep : FKLimit.DependsOnCoordinates B T)
    (hCdep : FKLimit.DependsOnCoordinates C T)
    (hdisj : Disjoint (boxEdges k (r + 1) : Set gridGraph.edgeSet)
      (T : Set gridGraph.edgeSet)) :
    (percolation gridGraph p)[B | {ω | AttachedStratum (r := r) i ω}] *
        (percolation gridGraph p)[C | {ω | AttachedStratum (r := r) i ω}] ≤
      (percolation gridGraph p)[B ∩ C | {ω | AttachedStratum (r := r) i ω}] := by
  have hBCdep : FKLimit.DependsOnCoordinates (B ∩ C) T := by
    intro ω η hωη
    exact and_congr (hBdep ω η hωη) (hCdep ω η hωη)
  rw [cond_attachedStratum_offSupport p i hA hB hBdep hdisj,
    cond_attachedStratum_offSupport p i hA hC hCdep hdisj,
    cond_attachedStratum_offSupport p i hA (hB.inter hC) hBCdep hdisj]
  exact mul_le_inter_percolation p hB hBup hC hCup

#print axioms FK.OrdinaryOverlapCrossingGluing.translatedHom
#print axioms FK.OrdinaryOverlapCrossingGluing.primalOpenCrossing_of_overlap
#print axioms FK.OrdinaryOverlapCrossingGluing.measurableSet_shiftedVerticalCrossing
#print axioms FK.OrdinaryOverlapCrossingGluing.overlapGluingPremise_subset_crossing
#print axioms FK.OrdinaryOverlapCrossingGluing.fkg_overlapGluingPremise
#print axioms FK.OrdinaryOverlapCrossingGluing.mul_mul_le_overlapCrossing_mass_unshifted
#print axioms FK.OrdinaryOverlapCrossingGluing.sq_mul_half_le_overlapCrossing_mass_of_widthTwo_bound
#print axioms FK.OrdinaryOverlapCrossingGluing.twoColumnExtensionPremise_subset_crossing
#print axioms FK.OrdinaryOverlapCrossingGluing.fkg_twoColumnExtensionPremise
#print axioms FK.OrdinaryOverlapCrossingGluing.sq_mul_half_le_twoColumnExtension_mass_of_bound
#print axioms FK.OrdinaryOverlapCrossingGluing.one_div_eight_le_squareExtendedCrossing_mass
#print axioms FK.OrdinaryOverlapCrossingGluing.additiveExtendedCrossing_mass_lower_bound
#print axioms FK.OrdinaryOverlapCrossingGluing.measure_coordinateCylinder_pos
#print axioms FK.OrdinaryOverlapCrossingGluing.measure_pos_of_nonempty_dependsOnCoordinates
#print axioms FK.OrdinaryOverlapCrossingGluing.measure_attachedStratum_pos
#print axioms FK.OrdinaryOverlapCrossingGluing.cond_attachedStratum_offSupport
#print axioms FK.OrdinaryOverlapCrossingGluing.cond_attachedStratum_mul_le_inter_offSupport

end

end FK.OrdinaryOverlapCrossingGluing
