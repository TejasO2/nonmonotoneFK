import FK.CriticalSelfDuality

/-!
# Off-critical primal/dual coexistence

The public critical self-duality module treats the parameter `1/2`. This file
uses the actual face-dual Bernoulli law at an arbitrary interior parameter and
identifies exactly when exact-one primal/dual coexistence has full mass. No
critical nonpercolation, exact critical value, RSW statement, or decision
between the two possible cases is asserted.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.CriticalSelfDuality.OffCritical

open FK.Configuration
open FK.ClusterCover
open FK.OrdinaryExactOne
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence

noncomputable section

/-- Positive root probabilities on both the primal and the actual complementary
face-dual law force almost-sure exact-one coexistence. -/
theorem ae_criticalCoexistence_of_roots_ne_zero (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hp : percolationProb gridGraph FK.SquareLatticeStar.origin p ≠ 0)
    (hpd : percolationProb gridDual FK.SquareLatticeStar.origin (σ p) ≠ 0) :
    ∀ᵐ ω ∂(percolation gridGraph p), CriticalCoexistence ω := by
  have hprimal : ∀ᵐ ω ∂(percolation gridGraph p),
      GlobalExactlyOne gridGraph ω :=
    ae_globalExactlyOne_of_percolationProb_ne_zero p hp0 hp1 hp
  have hsd0 : 0 < (σ p : ℝ) := by
    rw [unitInterval.coe_symm_eq]
    linarith
  have hsd1 : (σ p : ℝ) < 1 := by
    rw [unitInterval.coe_symm_eq]
    linarith
  have hmapped : ∀ᵐ η ∂(Measure.map (dualMeasurableEquiv gridCrossEquiv)
      (percolation gridGraph p)), GlobalExactlyOne gridDual η := by
    rw [map_dual_percolation]
    exact ae_globalExactlyOne_of_percolationProb_ne_zero (σ p) hsd0 hsd1 hpd
  have hdual : ∀ᵐ ω ∂(percolation gridGraph p),
      GlobalExactlyOne gridDual (dualConfig gridCrossEquiv ω) :=
    (ae_map_iff (dualMeasurableEquiv gridCrossEquiv).measurable.aemeasurable
      (measurableSet_globalExactlyOne gridDual)).mp hmapped
  filter_upwards [hprimal, hdual] with ω hω hωd
  exact ⟨hω, hωd⟩

/-- If the primal root probability vanishes, coexistence is null. -/
theorem measure_criticalCoexistence_eq_zero_of_primal_eq_zero (p : unitInterval)
    (hp : percolationProb gridGraph FK.SquareLatticeStar.origin p = 0) :
    (percolation gridGraph p) {ω | CriticalCoexistence ω} = 0 := by
  have hnull := measure_hasInfiniteCluster_eq_zero_of_percolationProb_eq_zero
    gridGraph FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin p hp
  apply measure_mono_null _ hnull
  intro ω hω
  exact hω.1.1

/-- If the dual root probability vanishes, coexistence is null on the primal
sample as well. -/
theorem measure_criticalCoexistence_eq_zero_of_dual_eq_zero (p : unitInterval)
    (hpd : percolationProb gridDual FK.SquareLatticeStar.origin (σ p) = 0) :
    (percolation gridGraph p) {ω | CriticalCoexistence ω} = 0 := by
  have hdnull : (percolation gridDual (σ p))
      {η | HasInfiniteCluster gridDual η} = 0 :=
    measure_hasInfiniteCluster_eq_zero_of_percolationProb_eq_zero
      gridDual FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin (σ p) hpd
  have hmapnull : (Measure.map (dualMeasurableEquiv gridCrossEquiv)
      (percolation gridGraph p)) {η | HasInfiniteCluster gridDual η} = 0 := by
    rw [map_dual_percolation]
    exact hdnull
  have hnull : (percolation gridGraph p)
      ((dualMeasurableEquiv gridCrossEquiv) ⁻¹'
        {η | HasInfiniteCluster gridDual η}) = 0 := by
    rw [← Measure.map_apply (dualMeasurableEquiv gridCrossEquiv).measurable
      (FK.ClusterTail.measurableSet_hasInfiniteCluster gridDual)]
    exact hmapnull
  apply measure_mono_null _ hnull
  intro ω hω
  exact hω.2.1

/-- At every interior parameter the exact-one coexistence event is a zero-one
event. The dual root is evaluated at the complementary parameter. -/
theorem measure_criticalCoexistence_eq_zero_or_one (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (percolation gridGraph p) {ω | CriticalCoexistence ω} = 0 ∨
      (percolation gridGraph p) {ω | CriticalCoexistence ω} = 1 := by
  by_cases hp : percolationProb gridGraph FK.SquareLatticeStar.origin p = 0
  · exact Or.inl (measure_criticalCoexistence_eq_zero_of_primal_eq_zero p hp)
  by_cases hpd : percolationProb gridDual FK.SquareLatticeStar.origin (σ p) = 0
  · exact Or.inl (measure_criticalCoexistence_eq_zero_of_dual_eq_zero p hpd)
  · exact Or.inr ((mem_ae_iff_prob_eq_one measurableSet_criticalCoexistence).mp
      (ae_criticalCoexistence_of_roots_ne_zero p hp0 hp1 hp hpd))

/-- Exact characterization of the full-mass case at an arbitrary interior
parameter. -/
theorem measure_criticalCoexistence_eq_one_iff_roots_ne_zero (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (percolation gridGraph p) {ω | CriticalCoexistence ω} = 1 ↔
      percolationProb gridGraph FK.SquareLatticeStar.origin p ≠ 0 ∧
        percolationProb gridDual FK.SquareLatticeStar.origin (σ p) ≠ 0 := by
  constructor
  · intro hone
    constructor
    · intro hp
      rw [measure_criticalCoexistence_eq_zero_of_primal_eq_zero p hp] at hone
      exact zero_ne_one hone
    · intro hpd
      rw [measure_criticalCoexistence_eq_zero_of_dual_eq_zero p hpd] at hone
      exact zero_ne_one hone
  · rintro ⟨hp, hpd⟩
    exact (mem_ae_iff_prob_eq_one measurableSet_criticalCoexistence).mp
      (ae_criticalCoexistence_of_roots_ne_zero p hp0 hp1 hp hpd)

/-- Exact characterization of the null case at an arbitrary interior
parameter. -/
theorem measure_criticalCoexistence_eq_zero_iff_root_eq_zero (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (percolation gridGraph p) {ω | CriticalCoexistence ω} = 0 ↔
      percolationProb gridGraph FK.SquareLatticeStar.origin p = 0 ∨
        percolationProb gridDual FK.SquareLatticeStar.origin (σ p) = 0 := by
  constructor
  · intro hzero
    by_contra h
    simp only [not_or] at h
    have hone := (measure_criticalCoexistence_eq_one_iff_roots_ne_zero
      p hp0 hp1).mpr h
    rw [hzero] at hone
    exact zero_ne_one hone
  · rintro (hp | hpd)
    · exact measure_criticalCoexistence_eq_zero_of_primal_eq_zero p hp
    · exact measure_criticalCoexistence_eq_zero_of_dual_eq_zero p hpd

/-- Strictly above the common primal/dual threshold at both complementary
parameters gives full-mass coexistence. -/
theorem measure_criticalCoexistence_eq_one_of_criticalProb_lt_min (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin <
      min (p : ℝ) (1 - (p : ℝ))) :
    (percolation gridGraph p) {ω | CriticalCoexistence ω} = 1 := by
  apply (measure_criticalCoexistence_eq_one_iff_roots_ne_zero p hp0 hp1).mpr
  constructor
  · exact FK.ReferenceBaseline.percolationProb_ne_zero_of_criticalProb_lt
      gridGraph FK.SquareLatticeStar.origin (hpc.trans_le (min_le_left _ _))
  · apply FK.ReferenceBaseline.percolationProb_ne_zero_of_criticalProb_lt
    change criticalProb gridGraph FK.SquareLatticeStar.origin < (σ p : ℝ)
    rw [unitInterval.coe_symm_eq]
    exact hpc.trans_le (min_le_right _ _)

/-- Below either complementary threshold, coexistence is null. Together with
`measure_criticalCoexistence_eq_one_of_criticalProb_lt_min`, this decides the
mass throughout the strict interior of the threshold diagram; only boundary
points can require the root-probability characterization. -/
theorem measure_criticalCoexistence_eq_zero_of_min_lt_criticalProb (p : unitInterval)
    (hpc : min (p : ℝ) (1 - (p : ℝ)) <
      criticalProb gridGraph FK.SquareLatticeStar.origin) :
    (percolation gridGraph p) {ω | CriticalCoexistence ω} = 0 := by
  rcases min_lt_iff.mp hpc with hp | hpd
  · apply measure_criticalCoexistence_eq_zero_of_primal_eq_zero
    exact percolationProb_eq_zero_of_lt_criticalProb
      FK.SquareLatticeStar.grid_connected hp
  · apply measure_criticalCoexistence_eq_zero_of_dual_eq_zero
    apply percolationProb_eq_zero_of_lt_criticalProb
      FK.SquareLatticeStar.grid_connected
    rwa [unitInterval.coe_symm_eq]

/-- Full-mass coexistence at an off-centre parameter forces the strict phase
window `p_c < 1/2`. At the centre itself only `p_c ≤ 1/2` would follow. -/
theorem criticalProb_lt_half_of_offCritical_ne_zero (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hne : p ≠ half)
    (hone : (percolation gridGraph p) {ω | CriticalCoexistence ω} = 1) :
    criticalProb gridGraph FK.SquareLatticeStar.origin < (1 : ℝ) / 2 := by
  obtain ⟨hp, hpd⟩ :=
    (measure_criticalCoexistence_eq_one_iff_roots_ne_zero p hp0 hp1).mp hone
  have hple : criticalProb gridGraph FK.SquareLatticeStar.origin ≤ (p : ℝ) :=
    criticalProb_le_of_percolationProb_ne_zero gridGraph
      FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin hp
  have hdle : criticalProb gridGraph FK.SquareLatticeStar.origin ≤ 1 - (p : ℝ) := by
    have h := criticalProb_le_of_percolationProb_ne_zero gridDual
      FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin hpd
    change criticalProb gridGraph FK.SquareLatticeStar.origin ≤ (σ p : ℝ) at h
    rwa [unitInterval.coe_symm_eq] at h
  have hne' : (p : ℝ) ≠ (1 : ℝ) / 2 := by
    intro h
    apply hne
    apply Subtype.ext
    rw [coe_half]
    exact h
  have hmin : min (p : ℝ) (1 - (p : ℝ)) < (1 : ℝ) / 2 := by
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact (min_le_left _ _).trans_lt hlt
    · exact (min_le_right _ _).trans_lt (by linarith)
  exact (le_min hple hdle).trans_lt hmin

/-- If `p_c < 1/2`, an explicit parameter strictly between `p_c` and `1/2`
has full-mass primal/dual coexistence. -/
theorem exists_offCritical_ne_zero_of_criticalProb_lt_half
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (1 : ℝ) / 2) :
    ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ p ≠ half ∧
      (percolation gridGraph p) {ω | CriticalCoexistence ω} = 1 := by
  let x : ℝ := (criticalProb gridGraph FK.SquareLatticeStar.origin + 1 / 2) / 2
  have hpc0 : 0 ≤ criticalProb gridGraph FK.SquareLatticeStar.origin :=
    (criticalProb_mem_Icc gridGraph FK.SquareLatticeStar.origin).1
  have hpcx : criticalProb gridGraph FK.SquareLatticeStar.origin < x := by
    dsimp [x]
    linarith
  have hxhalf : x < (1 : ℝ) / 2 := by
    dsimp [x]
    linarith
  have hx0 : 0 < x := by linarith
  have hx1 : x < 1 := by linarith
  let p : unitInterval := ⟨x, hx0.le, hx1.le⟩
  have hp0 : 0 < (p : ℝ) := hx0
  have hp1 : (p : ℝ) < 1 := hx1
  have hpcmin : criticalProb gridGraph FK.SquareLatticeStar.origin <
      min (p : ℝ) (1 - (p : ℝ)) := by
    apply lt_min
    · exact hpcx
    · change criticalProb gridGraph FK.SquareLatticeStar.origin < 1 - x
      linarith
  refine ⟨p, hp0, hp1, ?_, ?_⟩
  · intro h
    have hx : x = (1 : ℝ) / 2 := by
      change (p : ℝ) = (1 : ℝ) / 2
      rw [h, coe_half]
    exact (ne_of_lt hxhalf) hx
  · exact measure_criticalCoexistence_eq_one_of_criticalProb_lt_min
      p hp0 hp1 hpcmin

/-- **Exact off-critical phase dichotomy.** There is an interior parameter
other than `1/2` at which unique primal and dual infinite clusters coexist
almost surely if and only if the actual root threshold is strictly below
`1/2`. This does not decide the critical case `p_c = 1/2`. -/
theorem criticalProb_lt_half_iff_exists_offCritical_ne_zero :
    criticalProb gridGraph FK.SquareLatticeStar.origin < (1 : ℝ) / 2 ↔
      ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ p ≠ half ∧
        (percolation gridGraph p) {ω | CriticalCoexistence ω} = 1 := by
  constructor
  · exact exists_offCritical_ne_zero_of_criticalProb_lt_half
  · rintro ⟨p, hp0, hp1, hne, hone⟩
    exact criticalProb_lt_half_of_offCritical_ne_zero p hp0 hp1 hne hone

/-- It suffices to rule out full-mass coexistence at every off-centre interior
parameter to obtain Harris' lower threshold bound. This is complementary to,
and does not replace, the remaining critical-point nonpercolation problem. -/
theorem half_le_criticalProb_of_no_offCritical_ne_zero
    (h : ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 → p ≠ half →
      (percolation gridGraph p) {ω | CriticalCoexistence ω} ≠ 1) :
    (1 : ℝ) / 2 ≤ criticalProb gridGraph FK.SquareLatticeStar.origin := by
  by_contra hpc
  obtain ⟨p, hp0, hp1, hne, hone⟩ :=
    exists_offCritical_ne_zero_of_criticalProb_lt_half (lt_of_not_ge hpc)
  exact h p hp0 hp1 hne hone

end

end FK.CriticalSelfDuality.OffCritical

#print axioms FK.CriticalSelfDuality.OffCritical.ae_criticalCoexistence_of_roots_ne_zero
#print axioms FK.CriticalSelfDuality.OffCritical.measure_criticalCoexistence_eq_zero_of_primal_eq_zero
#print axioms FK.CriticalSelfDuality.OffCritical.measure_criticalCoexistence_eq_zero_of_dual_eq_zero
#print axioms FK.CriticalSelfDuality.OffCritical.measure_criticalCoexistence_eq_zero_or_one
#print axioms FK.CriticalSelfDuality.OffCritical.measure_criticalCoexistence_eq_one_iff_roots_ne_zero
#print axioms FK.CriticalSelfDuality.OffCritical.measure_criticalCoexistence_eq_zero_iff_root_eq_zero
#print axioms FK.CriticalSelfDuality.OffCritical.measure_criticalCoexistence_eq_one_of_criticalProb_lt_min
#print axioms FK.CriticalSelfDuality.OffCritical.measure_criticalCoexistence_eq_zero_of_min_lt_criticalProb
#print axioms FK.CriticalSelfDuality.OffCritical.criticalProb_lt_half_of_offCritical_ne_zero
#print axioms FK.CriticalSelfDuality.OffCritical.exists_offCritical_ne_zero_of_criticalProb_lt_half
#print axioms FK.CriticalSelfDuality.OffCritical.criticalProb_lt_half_iff_exists_offCritical_ne_zero
#print axioms FK.CriticalSelfDuality.OffCritical.half_le_criticalProb_of_no_offCritical_ne_zero
