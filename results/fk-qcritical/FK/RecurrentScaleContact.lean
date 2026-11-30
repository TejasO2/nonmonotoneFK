import FK.ScaleContactCertificate
import FK.WideCrossingSymmetry
import CurvatureVariance.Infra.EfronStein.Coordinates
import Mathlib.Probability.BorelCantelli

/-!
# Recurrent bounded alternating contacts at criticality

This module upgrades the fixed-block `scaleContactCylinder` certificate to an
almost-sure recurrence statement.  Widely separated horizontal translates of
the finite controlling cylinder are independent and have one fixed positive
mass.  The second Borel--Cantelli lemma therefore gives infinitely many
occurrences almost surely.  Every occurrence has the genuine two-primal and
two-complementary-dual bounded arms of `ScaleAlternatingArms`.

This is not an infinite-arm statement and it does not assign positive mass to
`CriticalCoexistence`.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.CriticalSelfDuality.RecurrentScaleContact

open FK.Configuration
open FK.BurtonKeane
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.HarrisContactCollision
open FK.BernoulliShift.SquareGrid
open FK.OrdinaryWideCrossingSymmetry
open FK.CriticalSelfDuality
open FK.CriticalSelfDuality.FiniteContactCertificate
open FK.CriticalSelfDuality.ScaleContactCertificate

noncomputable section

/-- Coordinate dependence used in the block-independence lemma. -/
def DependsOn {E : Type*} (A : Set (E → Bool)) (D : Set E) : Prop :=
  ∀ ω η, (∀ e ∈ D, ω e = η e) → (ω ∈ A ↔ η ∈ A)

/-- Extend a finite-pattern restriction by closed coordinates. -/
def extendClosed {E : Type*} (D : Set E) (ξ : D → Bool) : E → Bool :=
  fun e => if h : e ∈ D then ξ ⟨e, h⟩ else false

lemma measurable_extendClosed {E : Type*} (D : Set E) :
    Measurable (extendClosed D) := by
  classical
  apply measurable_pi_lambda
  intro e
  by_cases he : e ∈ D
  · simp only [extendClosed, he, dite_true]
    exact measurable_pi_apply (⟨e, he⟩ : D)
  · simp only [extendClosed, he, dite_false]
    exact measurable_const

lemma extendClosed_restrict {E : Type*} (D : Set E) (ω : E → Bool)
    {e : E} (he : e ∈ D) : extendClosed D (D.domRestrict ω) e = ω e := by
  simp [extendClosed, Set.domRestrict, he]

/-- Events supported on pairwise disjoint finite coordinate sets are
independent under an arbitrary independent infinite product. -/
theorem iIndepSet_of_disjoint_finiteSupport {E K : Type*}
    (m : E → Measure Bool) [∀ e, IsProbabilityMeasure (m e)]
    (A : K → Set (E → Bool)) (D : K → Finset E)
    (hdisj : Pairwise (fun i j => Disjoint (D i : Set E) (D j : Set E)))
    (hmeas : ∀ i, MeasurableSet (A i))
    (hdep : ∀ i, DependsOn (A i) (D i : Set E)) :
    iIndepSet A (Measure.infinitePi m) := by
  classical
  apply (iIndepSet_iff_meas_biInter hmeas).2
  intro K
  have hind : iIndepFun (fun i (ω : E → Bool) => fun e : D i => ω e.1)
      (Measure.infinitePi m) :=
    CurvatureVariance.Infra.EfronStein.iIndepFun_comp_restrict_infinitePi
      m (fun i => (D i : Set E)) hdisj (fun _ => id) (fun _ => measurable_id)
  let B : ∀ i, Set (D i → Bool) := fun i =>
    extendClosed (D i : Set E) ⁻¹' A i
  have hB : ∀ i, MeasurableSet (B i) := by
    intro i
    exact (hmeas i).preimage (measurable_extendClosed (D i : Set E))
  have hA : ∀ i, A i = (fun (ω : E → Bool) => fun e : D i => ω e.1) ⁻¹' B i := by
    intro i
    ext ω
    change (ω ∈ A i ↔ extendClosed (D i : Set E) (fun e : D i => ω e.1) ∈ A i)
    apply hdep i
    intro e he
    exact (extendClosed_restrict (D i : Set E) ω he).symm
  have hmul := hind.measure_inter_preimage_eq_mul K
    (sets := B) (fun i _ => hB i)
  simpa only [hA] using hmul

/-- A finite pattern event is measurable. -/
lemma measurableSet_patternEvent' {E : Type*} (F : Finset E) (b : E → Bool) :
    MeasurableSet (patternEvent F b) := by
  unfold patternEvent
  exact MeasurableSet.pi F.countable_toSet (fun _ _ => measurableSet_singleton _)

lemma measurableSet_scaleContactCylinder (N : ℕ) :
    MeasurableSet (scaleContactCylinder N) := by
  exact measurableSet_patternEvent' _ _

/-- A strict bound on the least endpoint column of every bond in the
finite controlling support. -/
def contactSupportBound (N : ℕ) : ℕ :=
  (scaleContactSupport N).sup (fun e => (bondMinX e).natAbs) + 1

lemma bondMinX_abs_lt_contactSupportBound {N : ℕ} {e : gridGraph.edgeSet}
    (he : e ∈ scaleContactSupport N) :
    |bondMinX e| < (contactSupportBound N : ℤ) := by
  have hle : (bondMinX e).natAbs ≤
      (scaleContactSupport N).sup (fun f => (bondMinX f).natAbs) :=
    Finset.le_sup (f := fun f => (bondMinX f).natAbs) he
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Nat.lt_succ_of_le hle)

/-- Horizontal origins of successive separated blocks. -/
def contactOrigin (N j : ℕ) : GridV :=
  ((j : ℤ) * (2 * (contactSupportBound N : ℤ)), 0)

/-- The finite controlling support translated to block `j`. -/
def translatedContactSupport (N j : ℕ) : Finset gridGraph.edgeSet :=
  (scaleContactSupport N).image (edgeTranslation (contactOrigin N j))

/-- The controlling cylinder translated to block `j`. -/
def ShiftedContactCylinder (N j : ℕ) : Set (gridGraph.edgeSet → Bool) :=
  backPrimal (contactOrigin N j) ⁻¹' scaleContactCylinder N

/-- The actual bounded four-arm event translated to block `j`. -/
def ShiftedScaleAlternatingArms (N j : ℕ) : Set (gridGraph.edgeSet → Bool) :=
  backPrimal (contactOrigin N j) ⁻¹' ScaleAlternatingArms N

lemma shiftedContactCylinder_subset (N j : ℕ) :
    ShiftedContactCylinder N j ⊆ ShiftedScaleAlternatingArms N j := by
  intro ω hω
  exact scaleContactCylinder_subset_scaleAlternatingArms N hω

lemma measurableSet_shiftedContactCylinder (N j : ℕ) :
    MeasurableSet (ShiftedContactCylinder N j) := by
  rw [ShiftedContactCylinder, backPrimal_eq_permConfig_apply]
  exact (measurableSet_scaleContactCylinder N).preimage
    (measurePreserving_permConfig_gridTranslation half
      (-contactOrigin N j)).measurable

lemma measure_shiftedContactCylinder (N j : ℕ) :
    percolation gridGraph half (ShiftedContactCylinder N j) =
      percolation gridGraph half (scaleContactCylinder N) := by
  rw [ShiftedContactCylinder, backPrimal_eq_permConfig_apply]
  exact (measurePreserving_permConfig_gridTranslation half
    (-contactOrigin N j)).measure_preimage
      (measurableSet_scaleContactCylinder N).nullMeasurableSet

/-- The translated cylinder depends precisely on its translated finite
support for the purpose of block independence. -/
lemma dependsOn_shiftedContactCylinder (N j : ℕ) :
    DependsOn (ShiftedContactCylinder N j) (translatedContactSupport N j : Set _) := by
  intro ω η hagree
  change backPrimal (contactOrigin N j) ω ∈ scaleContactCylinder N ↔
    backPrimal (contactOrigin N j) η ∈ scaleContactCylinder N
  unfold scaleContactCylinder patchEvent
  rw [mem_patternEvent, mem_patternEvent]
  constructor <;> intro h e he
  · rw [← h e he]
    exact (hagree (edgeTranslation (contactOrigin N j) e)
      (Finset.mem_image.mpr ⟨e, he, rfl⟩)).symm
  · rw [← h e he]
    exact hagree (edgeTranslation (contactOrigin N j) e)
      (Finset.mem_image.mpr ⟨e, he, rfl⟩)

/-- The horizontal spacing makes every pair of translated finite supports
disjoint. -/
lemma disjoint_translatedContactSupport {N : ℕ} :
    Pairwise (fun j k => Disjoint
      (translatedContactSupport N j : Set gridGraph.edgeSet)
      (translatedContactSupport N k : Set gridGraph.edgeSet)) := by
  intro j k hjk
  rw [Set.disjoint_left]
  intro f hfj hfk
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hfj
  obtain ⟨e', he', heq⟩ := Finset.mem_image.mp hfk
  have hx := congrArg bondMinX heq
  rw [bondMinX_edgeTranslation, bondMinX_edgeTranslation] at hx
  have heabs := bondMinX_abs_lt_contactSupportBound he
  have he'abs := bondMinX_abs_lt_contactSupportBound he'
  rw [abs_lt] at heabs he'abs
  simp only [contactOrigin] at hx
  by_cases hlt : j < k
  · have hstep : ((j : ℤ) + 1) * (2 * (contactSupportBound N : ℤ)) ≤
        (k : ℤ) * (2 * (contactSupportBound N : ℤ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.succ_le_of_lt hlt
    have hB : 0 ≤ (contactSupportBound N : ℤ) := by positivity
    rcases heabs with ⟨helo, hehi⟩
    rcases he'abs with ⟨he'lo, he'hi⟩
    nlinarith
  · have hkj : k < j := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hjk)
    have hstep : ((k : ℤ) + 1) * (2 * (contactSupportBound N : ℤ)) ≤
        (j : ℤ) * (2 * (contactSupportBound N : ℤ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.succ_le_of_lt hkj
    have hB : 0 ≤ (contactSupportBound N : ℤ) := by positivity
    rcases heabs with ⟨helo, hehi⟩
    rcases he'abs with ⟨he'lo, he'hi⟩
    nlinarith

/-- The separated controlling cylinders are mutually independent. -/
lemma iIndepSet_shiftedContactCylinder (N : ℕ) :
    iIndepSet (ShiftedContactCylinder N) (percolation gridGraph half) := by
  change iIndepSet (ShiftedContactCylinder N)
    (Measure.infinitePi (fun _ : gridGraph.edgeSet => bernoulliMeasure true false half))
  exact iIndepSet_of_disjoint_finiteSupport _ (ShiftedContactCylinder N)
    (translatedContactSupport N) disjoint_translatedContactSupport
    (fun j => measurableSet_shiftedContactCylinder N j)
    (fun j => dependsOn_shiftedContactCylinder N j)

lemma measure_scaleContactCylinder_half_pos (N : ℕ) :
    0 < percolation gridGraph half (scaleContactCylinder N) := by
  rw [measure_scaleContactCylinder_half]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))

/-- Infinitely many of the separated controlling cylinders occur almost surely. -/
def RecurrentContactCylinders (N : ℕ) : Set (gridGraph.edgeSet → Bool) :=
  limsup (ShiftedContactCylinder N) atTop

lemma measurableSet_recurrentContactCylinders (N : ℕ) :
    MeasurableSet (RecurrentContactCylinders N) := by
  rw [RecurrentContactCylinders, limsup_eq_iInf_iSup_of_nat]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun _ => measurableSet_shiftedContactCylinder N i

lemma measure_recurrentContactCylinders (N : ℕ) :
    percolation gridGraph half (RecurrentContactCylinders N) = 1 := by
  apply measure_limsup_eq_one (fun j => measurableSet_shiftedContactCylinder N j)
    (iIndepSet_shiftedContactCylinder N)
  simp_rw [measure_shiftedContactCylinder]
  exact ENNReal.tsum_const_eq_top_of_ne_zero
    (measure_scaleContactCylinder_half_pos N).ne'

/-- The event of infinitely many blocks having the actual bounded four-arm
configuration at scale `N`. -/
def RecurrentScaleAlternatingArms (N : ℕ) : Set (gridGraph.edgeSet → Bool) :=
  limsup (ShiftedScaleAlternatingArms N) atTop

lemma recurrentContactCylinders_subset_recurrentArms (N : ℕ) :
    RecurrentContactCylinders N ⊆ RecurrentScaleAlternatingArms N := by
  intro ω hω
  rw [RecurrentContactCylinders, mem_limsup_iff_frequently_mem] at hω
  rw [RecurrentScaleAlternatingArms, mem_limsup_iff_frequently_mem]
  exact hω.mono (fun j hj => shiftedContactCylinder_subset N j hj)

/-- At every fixed scale, infinitely many separated bounded four-arm blocks
occur almost surely. -/
theorem measure_recurrentScaleAlternatingArms (N : ℕ) :
    percolation gridGraph half (RecurrentScaleAlternatingArms N) = 1 := by
  apply one_le_prob_iff.mp
  calc
    1 = percolation gridGraph half (RecurrentContactCylinders N) :=
      (measure_recurrentContactCylinders N).symm
    _ ≤ percolation gridGraph half (RecurrentScaleAlternatingArms N) :=
      measure_mono (recurrentContactCylinders_subset_recurrentArms N)

/-- Membership has the explicit unbounded-index meaning: past every finite
index there is another block whose pulled-back configuration has all four
bounded arms. -/
lemma mem_recurrentScaleAlternatingArms_iff {N : ℕ} {ω : gridGraph.edgeSet → Bool} :
    ω ∈ RecurrentScaleAlternatingArms N ↔
      ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧
        ScaleAlternatingArms N (backPrimal (contactOrigin N k) ω) := by
  rw [RecurrentScaleAlternatingArms, mem_limsup_iff_frequently_mem,
    frequently_atTop]
  rfl

/-- Simultaneous recurrence at every scale is a countable intersection of
full-measure cylinder events. -/
def AllScaleRecurrentContactCylinders : Set (gridGraph.edgeSet → Bool) :=
  ⋂ N, RecurrentContactCylinders N

/-- On the all-scale event, every scale has infinitely many genuine bounded
four-arm blocks. -/
def AllScaleRecurrentScaleAlternatingArms : Set (gridGraph.edgeSet → Bool) :=
  ⋂ N, RecurrentScaleAlternatingArms N

lemma allScaleCylinders_subset_allScaleArms :
    AllScaleRecurrentContactCylinders ⊆ AllScaleRecurrentScaleAlternatingArms := by
  intro ω hω
  have hc : ∀ N, ω ∈ RecurrentContactCylinders N := by
    intro N
    apply Set.mem_iInter.mp hω
  apply Set.mem_iInter.mpr
  intro N
  exact recurrentContactCylinders_subset_recurrentArms N (hc N)

lemma ae_mem_allScaleRecurrentContactCylinders :
    ∀ᵐ ω ∂(percolation gridGraph half),
      ω ∈ AllScaleRecurrentContactCylinders := by
  have h : ∀ᵐ ω ∂(percolation gridGraph half),
      ∀ N, ω ∈ RecurrentContactCylinders N := by
    apply ae_all_iff.2
    intro N
    exact (ae_mem_iff_measure_eq
      (measurableSet_recurrentContactCylinders N).nullMeasurableSet).2
        (by simp [measure_recurrentContactCylinders])
  filter_upwards [h] with ω hω
  exact Set.mem_iInter.mpr hω

lemma measure_allScaleRecurrentContactCylinders :
    percolation gridGraph half AllScaleRecurrentContactCylinders = 1 := by
  calc
    percolation gridGraph half AllScaleRecurrentContactCylinders =
        percolation gridGraph half Set.univ :=
      measure_of_measure_compl_eq_zero
        ((ae_iff (μ := percolation gridGraph half)).1
          ae_mem_allScaleRecurrentContactCylinders)
    _ = 1 := measure_univ

/-- Almost surely, for **every** finite scale `N` and every finite index `j`
one can find a later separated block `k ≥ j` having the two primal and two
complementary-dual bounded arms.  This is not an infinite arm at a fixed
contact and does not assert coexistence of infinite primal and dual clusters. -/
theorem measure_allScaleRecurrentScaleAlternatingArms :
    percolation gridGraph half AllScaleRecurrentScaleAlternatingArms = 1 := by
  apply one_le_prob_iff.mp
  calc
    1 = percolation gridGraph half AllScaleRecurrentContactCylinders :=
      measure_allScaleRecurrentContactCylinders.symm
    _ ≤ percolation gridGraph half AllScaleRecurrentScaleAlternatingArms :=
      measure_mono allScaleCylinders_subset_allScaleArms

/-- Unfolded pointwise form of the all-scale theorem. -/
theorem ae_allScale_unbounded_bounded_arms :
    ∀ᵐ ω ∂(percolation gridGraph half), ∀ N j : ℕ, ∃ k : ℕ, j ≤ k ∧
      ScaleAlternatingArms N (backPrimal (contactOrigin N k) ω) := by
  filter_upwards [ae_mem_allScaleRecurrentContactCylinders] with ω hω N j
  have hall : ω ∈ AllScaleRecurrentScaleAlternatingArms :=
    allScaleCylinders_subset_allScaleArms hω
  have hN : ω ∈ RecurrentScaleAlternatingArms N := Set.mem_iInter.mp hall N
  exact mem_recurrentScaleAlternatingArms_iff.mp hN j

end

end FK.CriticalSelfDuality.RecurrentScaleContact

#print axioms FK.CriticalSelfDuality.RecurrentScaleContact.iIndepSet_of_disjoint_finiteSupport
#print axioms FK.CriticalSelfDuality.RecurrentScaleContact.disjoint_translatedContactSupport
#print axioms FK.CriticalSelfDuality.RecurrentScaleContact.iIndepSet_shiftedContactCylinder
#print axioms FK.CriticalSelfDuality.RecurrentScaleContact.measure_recurrentContactCylinders
#print axioms FK.CriticalSelfDuality.RecurrentScaleContact.measure_recurrentScaleAlternatingArms
#print axioms FK.CriticalSelfDuality.RecurrentScaleContact.measure_allScaleRecurrentScaleAlternatingArms
#print axioms FK.CriticalSelfDuality.RecurrentScaleContact.ae_allScale_unbounded_bounded_arms
