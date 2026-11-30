import FK.SourceAutomorphismInvariance
import FK.GridFrontier
import FK.SquareLatticeStar
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Dynamics.Ergodic.Ergodic

/-!
# Ergodic reindexing shifts of independent product measures

This file proves the finite-cylinder approximation form of ergodicity for a
coordinate permutation whose iterates eventually move every finite set off
itself.  It is deliberately a product-measure argument, not a finite-
modification tail argument.
-/

open Set MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal NNReal unitInterval Classical Topology symmDiff

namespace FK.BernoulliShift

universe u v

variable {ι : Type u} {X : Type v} [MeasurableSpace X]
variable (P : ι → Measure X) [∀ i, IsProbabilityMeasure (P i)]

/-- Reindex a configuration by an equivalence. -/
def coordShift (e : ι ≃ ι) (ω : ι → X) : ι → X := fun i => ω (e.symm i)

lemma measurable_coordShift (e : ι ≃ ι) : Measurable (coordShift (X := X) e) := by
  unfold coordShift
  fun_prop

lemma coordShift_iterate (e : ι ≃ ι) (n : ℕ) (ω : ι → X) (i : ι) :
    (coordShift (X := X) e)^[n] ω i = ω ((e.symm ^ n) i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      change (coordShift (X := X) e)^[n] ω (e.symm i) = _
      rw [ih]
      simp [Equiv.Perm.coe_pow, pow_succ, Function.iterate_succ_apply']

/-- The finite-dimensional base obtained by reindexing a cylinder. -/
def reindexBase (d : ι → ι) (s : Finset ι) (S : Set (s → X)) :
    Set (s.image d → X) :=
  {u | (fun j : s => u ⟨d j, Finset.mem_image.mpr ⟨j, j.property, rfl⟩⟩) ∈ S}

lemma measurableSet_reindexBase (d : ι → ι) (s : Finset ι)
    {S : Set (s → X)} (hS : MeasurableSet S) :
    MeasurableSet (reindexBase (X := X) d s S) := by
  apply hS.preimage
  fun_prop

lemma preimage_cylinder_coordShift_iterate (e : ι ≃ ι) (n : ℕ)
    (s : Finset ι) (S : Set (s → X)) :
    (coordShift (X := X) e)^[n] ⁻¹' cylinder s S =
      cylinder (s.image (e.symm ^ n)) (reindexBase (e.symm ^ n) s S) := by
  ext ω
  simp only [Set.mem_preimage, mem_cylinder, reindexBase, Set.mem_ofPred_eq]
  have heq : s.restrict ((coordShift (X := X) e)^[n] ω) =
      (fun j : s => (s.image (e.symm ^ n)).restrict ω
        ⟨(e.symm ^ n) j, Finset.mem_image.mpr ⟨j, j.property, rfl⟩⟩) := by
    funext j
    exact coordShift_iterate e n ω j
  rw [heq]

lemma measure_inter_cylinders_of_disjoint
    {s t : Finset ι} {S : Set (s → X)} {T : Set (t → X)}
    (hst : Disjoint s t) (hS : MeasurableSet S) (hT : MeasurableSet T) :
    Measure.infinitePi P (cylinder s S ∩ cylinder t T) =
      Measure.infinitePi P (cylinder s S) * Measure.infinitePi P (cylinder t T) := by
  have hi := (iIndepFun_infinitePi (P := P) (X := fun _ (x : X) => x)
    (fun _ => measurable_id)).indepFun_finset s t hst (fun _ => measurable_pi_apply _)
  exact hi.measure_inter_preimage_eq_mul S T hS hT

/-- A homogeneous product measure is preserved by every coordinate shift. -/
theorem measurePreserving_coordShift (ν : Measure X) [IsProbabilityMeasure ν]
    (e : ι ≃ ι) :
    MeasurePreserving (coordShift (X := X) e)
      (Measure.infinitePi (fun _ : ι => ν)) (Measure.infinitePi (fun _ : ι => ν)) := by
  have heq : coordShift (X := X) e =
      MeasurableEquiv.piCongrLeft (fun _ : ι => X) e := by
    funext ω i
    have h := Equiv.piCongrLeft_apply_apply (fun _ : ι => X) e ω (e.symm i)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  rw [heq]
  refine ⟨MeasurableEquiv.measurable _, ?_⟩
  simpa using (Measure.infinitePi_map_piCongrLeft (fun _ : ι => ν) e)

lemma exists_measurableCylinder_symmDiff_lt {A : Set (ι → X)}
    (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B ∈ measurableCylinders (fun _ : ι => X),
      Measure.infinitePi P (B ∆ A) < ε := by
  apply exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders _ generateFrom_measurableCylinders.symm hA hε
  refine ⟨{Set.univ}, Set.countable_singleton _, ?_, ?_⟩
  · exact Set.singleton_subset_iff.mpr (univ_mem_measurableCylinders _)
  · simp

/-- **Zero-one law for a wandering coordinate shift.**  If every finite set of
coordinates is disjoint from some iterate of its image under `e.symm`, then a
strictly invariant measurable event under the product-preserving coordinate
shift has probability zero or one. -/
theorem measure_eq_zero_or_one_of_invariant
    (e : ι ≃ ι)
    (hmp : MeasurePreserving (coordShift (X := X) e)
      (Measure.infinitePi P) (Measure.infinitePi P))
    (hwander : ∀ s : Finset ι, ∃ n : ℕ, Disjoint s (s.image (e.symm ^ n)))
    {A : Set (ι → X)} (hA : MeasurableSet A)
    (hinv : coordShift (X := X) e ⁻¹' A = A) :
    Measure.infinitePi P A = 0 ∨ Measure.infinitePi P A = 1 := by
  let μ : Measure (ι → X) := Measure.infinitePi P
  let a : ℝ := μ.real A
  have hmain : ∀ ε : ℝ, 0 < ε → |a - a ^ 2| < 4 * ε := by
    intro ε hε
    obtain ⟨B, hBc, hBA⟩ := exists_measurableCylinder_symmDiff_lt (P := P) hA
      (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders B).mp hBc
    obtain ⟨n, hn⟩ := hwander s
    let T : (ι → X) → (ι → X) := coordShift e
    let d : ι ≃ ι := e.symm ^ n
    let C : Set (ι → X) := T^[n] ⁻¹' cylinder s S
    have hCeq : C = cylinder (s.image d) (reindexBase d s S) := by
      exact preimage_cylinder_coordShift_iterate e n s S
    have hAn : T^[n] ⁻¹' A = A := Function.IsFixedPt.preimage_iterate hinv n
    have hTn : MeasurePreserving T^[n] μ μ := hmp.iterate n
    have hC : μ C = μ (cylinder s S) := by
      exact hTn.measure_preimage hS.cylinder.nullMeasurableSet
    have hCA : C ∆ A = T^[n] ⁻¹' ((cylinder s S) ∆ A) := by
      rw [preimage_symmDiff]
      change C ∆ A = C ∆ (T^[n] ⁻¹' A)
      rw [hAn]
    have hdCA : μ.real (C ∆ A) = μ.real (cylinder s S ∆ A) := by
      have hm : μ (C ∆ A) = μ ((cylinder s S) ∆ A) := by
        rw [hCA]
        exact hTn.measure_preimage
          (hS.cylinder.nullMeasurableSet.symmDiff hA.nullMeasurableSet)
      exact congrArg ENNReal.toReal hm
    have hprod : μ.real (cylinder s S ∩ C) = μ.real (cylinder s S) ^ 2 := by
      rw [hCeq]
      have hi := measure_inter_cylinders_of_disjoint (P := P) hn hS
        (measurableSet_reindexBase d s hS)
      have hiReal := congrArg ENNReal.toReal hi
      rw [ENNReal.toReal_mul] at hiReal
      dsimp [d] at hiReal
      change μ.real (cylinder s S ∩ cylinder (s.image d) (reindexBase d s S)) =
        μ.real (cylinder s S) * μ.real (cylinder (s.image d) (reindexBase d s S)) at hiReal
      rw [hCeq] at hC
      have hCReal : μ.real (cylinder (s.image d) (reindexBase d s S)) =
          μ.real (cylinder s S) := congrArg ENNReal.toReal hC
      calc
        μ.real (cylinder s S ∩ cylinder (s.image d) (reindexBase d s S)) =
            μ.real (cylinder s S) * μ.real (cylinder (s.image d) (reindexBase d s S)) := hiReal
        _ = μ.real (cylinder s S) ^ 2 := by rw [hCReal]; ring
    have hrealBA : μ.real (cylinder s S ∆ A) < ε := by
      rw [Measure.real]
      calc
        (μ (cylinder s S ∆ A)).toReal < (ENNReal.ofReal ε).toReal :=
          ENNReal.toReal_strict_mono (by simp) hBA
        _ = ε := ENNReal.toReal_ofReal hε.le
    have hBmeas : MeasurableSet (cylinder s S) :=
      MeasurableSet.cylinder (α := fun _ : ι => X) s hS
    have hCmeas : MeasurableSet C := by
      rw [hCeq]
      exact (measurableSet_reindexBase d s hS).cylinder
    have hset : (cylinder s S ∩ C) ∆ A ⊆ (cylinder s S ∆ A) ∪ (C ∆ A) := by
      rw [← Set.inter_self A]
      intro ω hω
      simp only [mem_symmDiff, mem_inter_iff, mem_union] at hω ⊢
      by_cases hB : ω ∈ cylinder s S <;> by_cases hC' : ω ∈ C <;>
        by_cases hA' : ω ∈ A <;> simp_all
    have hinter : |μ.real (cylinder s S ∩ C) - a| < 2 * ε := by
      calc
        |μ.real (cylinder s S ∩ C) - a| ≤ μ.real ((cylinder s S ∩ C) ∆ A) :=
          abs_measureReal_sub_le_measureReal_symmDiff
            (hBmeas.inter hCmeas).nullMeasurableSet hA.nullMeasurableSet
        _ ≤ μ.real ((cylinder s S ∆ A) ∪ (C ∆ A)) := measureReal_mono hset
        _ ≤ μ.real (cylinder s S ∆ A) + μ.real (C ∆ A) := measureReal_union_le _ _
        _ = 2 * μ.real (cylinder s S ∆ A) := by rw [hdCA]; ring
        _ < 2 * ε := by nlinarith
    have hab : |μ.real (cylinder s S) - a| < ε := by
      calc
        |μ.real (cylinder s S) - a| ≤ μ.real (cylinder s S ∆ A) :=
          abs_measureReal_sub_le_measureReal_symmDiff
            hBmeas.nullMeasurableSet hA.nullMeasurableSet
        _ < ε := hrealBA
    have hb0 : 0 ≤ μ.real (cylinder s S) := measureReal_nonneg
    have hb1 : μ.real (cylinder s S) ≤ 1 := measureReal_le_one
    have ha0 : 0 ≤ a := measureReal_nonneg
    have ha1 : a ≤ 1 := measureReal_le_one
    rw [hprod] at hinter
    have hfactor : μ.real (cylinder s S) ^ 2 - a ^ 2 =
        (μ.real (cylinder s S) - a) * (μ.real (cylinder s S) + a) := by ring
    have hsq : |μ.real (cylinder s S) ^ 2 - a ^ 2| ≤ 2 * ε := by
      rw [hfactor, abs_mul]
      have hab' := abs_lt.mp hab
      have hsum : |μ.real (cylinder s S) + a| ≤ 2 := by
        rw [abs_of_nonneg (by positivity)]
        linarith
      calc
        |μ.real (cylinder s S) - a| * |μ.real (cylinder s S) + a| ≤ ε * 2 := by
          apply mul_le_mul hab.le hsum (abs_nonneg _) (by positivity)
        _ = 2 * ε := by ring
    rw [show a - a ^ 2 = (a - μ.real (cylinder s S) ^ 2) +
      (μ.real (cylinder s S) ^ 2 - a ^ 2) by ring]
    calc
      |(a - μ.real (cylinder s S) ^ 2) + (μ.real (cylinder s S) ^ 2 - a ^ 2)| ≤
          |a - μ.real (cylinder s S) ^ 2| + |μ.real (cylinder s S) ^ 2 - a ^ 2| :=
        abs_add_le _ _
      _ < 2 * ε + 2 * ε := by
        apply add_lt_add_of_lt_of_le
        · rwa [abs_sub_comm]
        · exact hsq
      _ = 4 * ε := by ring
  have haz : |a - a ^ 2| = 0 := by
    by_contra hnz
    have hp : 0 < |a - a ^ 2| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hnz)
    have h := hmain (|a - a ^ 2| / 8) (by positivity)
    linarith
  have ha : a * (1 - a) = 0 := by
    have := abs_eq_zero.mp haz
    nlinarith
  rcases mul_eq_zero.mp ha with ha0 | ha1
  · left
    exact (measureReal_eq_zero_iff (measure_ne_top μ A)).mp ha0
  · right
    have ha' : a = 1 := by linarith
    exact (ENNReal.toReal_eq_one_iff (μ A)).mp ha'

/-- The wandering hypothesis gives an ergodic transformation. -/
theorem ergodic_coordShift
    (e : ι ≃ ι)
    (hmp : MeasurePreserving (coordShift (X := X) e)
      (Measure.infinitePi P) (Measure.infinitePi P))
    (hwander : ∀ s : Finset ι, ∃ n : ℕ, Disjoint s (s.image (e.symm ^ n))) :
    Ergodic (coordShift (X := X) e) (Measure.infinitePi P) := by
  apply Ergodic.of_preimage_eq hmp
  intro A hA hinv
  rw [eventuallyEmptyOrUniv_iff']
  rcases measure_eq_zero_or_one_of_invariant (P := P) e hmp hwander hA hinv with h0 | h1
  · left
    exact ae_eq_empty.mpr h0
  · right
    have hc : (Measure.infinitePi P) Aᶜ = 0 := (prob_compl_eq_zero_iff hA).mpr h1
    exact ae_eq_univ.mpr hc

namespace SquareGrid

open FK.PlaneTopology.GridFrontier
open FK.BurtonKeane.Automorphism
open CurvatureVariance.Infra.Percolation

/-- Translation by a lattice vector, as an automorphism of the actual square
lattice. -/
def gridTranslationIso (a : GridV) : gridGraph ≃g gridGraph where
  toEquiv := Equiv.addLeft a
  map_rel_iff' := by
    intro p q
    change gridAdj (a + p) (a + q) ↔ gridAdj p q
    rcases a with ⟨a₁, a₂⟩
    rcases p with ⟨x, y⟩
    rcases q with ⟨u, v⟩
    simp only [Prod.add_def, gridAdj, Prod.fst, Prod.snd]
    omega

@[simp] lemma gridTranslationIso_apply (a p : GridV) : gridTranslationIso a p = a + p := rfl

@[simp] lemma gridTranslationIso_zero_apply (p : GridV) : gridTranslationIso 0 p = p := by simp

@[simp] lemma gridTranslationIso_add_apply (a b p : GridV) :
    gridTranslationIso (a + b) p = gridTranslationIso a (gridTranslationIso b p) := by
  simp [add_assoc]

/-- The induced translation on square-lattice bonds. -/
def edgeTranslation (a : GridV) : Equiv.Perm gridGraph.edgeSet :=
  (gridTranslationIso a).mapEdgeSet

lemma edgeTranslation_val (a : GridV) (e : gridGraph.edgeSet) :
    (edgeTranslation a e).1 = e.1.map (fun p => a + p) := rfl

@[simp] lemma edgeTranslation_zero_apply (e : gridGraph.edgeSet) :
    edgeTranslation 0 e = e := by
  apply Subtype.ext
  rw [edgeTranslation_val]
  simpa using e.1.map_id

lemma edgeTranslation_add_apply (a b : GridV) (e : gridGraph.edgeSet) :
    edgeTranslation (a + b) e = edgeTranslation a (edgeTranslation b e) := by
  apply Subtype.ext
  simp only [edgeTranslation_val, Sym2.map_map, Function.comp_def, add_assoc]

/-- The least first coordinate of an endpoint of an unoriented bond. -/
def endpointMinX : Sym2 GridV → ℤ :=
  Sym2.lift ⟨fun p q => min p.1 q.1, fun p q => min_comm _ _⟩

/-- The translation-sensitive coordinate used to prove wandering. -/
def bondMinX (e : gridGraph.edgeSet) : ℤ := endpointMinX e.1

@[simp] lemma bondMinX_mk {p q : GridV} (h : gridGraph.Adj p q) :
    bondMinX (⟨s(p, q), h⟩ : gridGraph.edgeSet) = min p.1 q.1 := by
  exact Sym2.lift_mk _ _ _

lemma bondMinX_edgeTranslation (a : GridV) (e : gridGraph.edgeSet) :
    bondMinX (edgeTranslation a e) = a.1 + bondMinX e := by
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ p q =>
      simp [bondMinX, endpointMinX, edgeTranslation, gridTranslationIso,
        SimpleGraph.Iso.mapEdgeSet_apply, SimpleGraph.Hom.mapEdgeSet,
        min_add_add_left]

lemma bondMinX_edgeTranslation_pow (a : GridV) (n : ℕ) (e : gridGraph.edgeSet) :
    bondMinX ((edgeTranslation a ^ n) e) = (n : ℤ) * a.1 + bondMinX e := by
  simp only [Equiv.Perm.coe_pow]
  induction n generalizing e with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', bondMinX_edgeTranslation, ih]
      push_cast
      ring

lemma gridTranslationIso_symm (a : GridV) :
    (gridTranslationIso a).symm = gridTranslationIso (-a) := by
  ext p <;> rfl

lemma edgeTranslation_symm (a : GridV) :
    (edgeTranslation a).symm = edgeTranslation (-a) := by
  apply Equiv.ext
  intro e
  rw [show (edgeTranslation a).symm e = (gridTranslationIso a).symm.mapEdgeSet e from rfl,
    gridTranslationIso_symm]
  rfl

/-- Eastward unit translation has arbitrarily remote finite bond translates. -/
theorem wandering_eastEdgeTranslation (s : Finset gridGraph.edgeSet) :
    ∃ n : ℕ, Disjoint s (@Finset.image gridGraph.edgeSet gridGraph.edgeSet
      (fun a b => Classical.propDecidable (a = b))
      ⇑((edgeTranslation (1, 0)).symm ^ n) s) := by
  let K : ℕ := s.sup fun e => (bondMinX e).natAbs
  refine ⟨2 * K + 1, ?_⟩
  rw [Finset.disjoint_left]
  intro x hx
  simp only [Finset.mem_image]
  rintro ⟨y, hy, hyx⟩
  have hxK : (bondMinX x).natAbs ≤ K := by
    exact Finset.le_sup (f := fun e => (bondMinX e).natAbs) hx
  have hyK : (bondMinX y).natAbs ≤ K := by
    exact Finset.le_sup (f := fun e => (bondMinX e).natAbs) hy
  have hpow : ((edgeTranslation (1, 0)).symm ^ (2 * K + 1)) =
      edgeTranslation (-(1, 0)) ^ (2 * K + 1) := by
    rw [edgeTranslation_symm]
  have hz := congrArg bondMinX hyx
  rw [hpow, bondMinX_edgeTranslation_pow] at hz
  norm_num at hz
  omega

lemma edgeTranslation_zero : edgeTranslation (0 : GridV) = 1 := by
  apply Equiv.ext
  exact edgeTranslation_zero_apply

lemma edgeTranslation_add (a b : GridV) :
    edgeTranslation (a + b) = edgeTranslation a * edgeTranslation b := by
  apply Equiv.ext
  intro e
  exact edgeTranslation_add_apply a b e

/-- Eastward translation coincides with the existing square-grid automorphism
configuration action. -/
lemma coordShift_edgeTranslation_eq_permConfig (a : GridV) :
    coordShift (X := Bool) (edgeTranslation a) = permConfig (gridTranslationIso a) := by
  funext ω e
  rfl

/-- Bernoulli bond percolation is invariant under every explicit lattice
translation. -/
theorem measurePreserving_permConfig_gridTranslation (p : unitInterval) (a : GridV) :
    MeasurePreserving (permConfig (gridTranslationIso a)) (percolation gridGraph p)
      (percolation gridGraph p) :=
  measurePreserving_permConfig_percolation p (gridTranslationIso a)

/-- The positive horizontal shift of i.i.d. Bernoulli bonds on `Z²` is ergodic. -/
theorem ergodic_eastTranslation_percolation (p : unitInterval) :
    Ergodic (permConfig (gridTranslationIso (1, 0))) (percolation gridGraph p) := by
  rw [← coordShift_edgeTranslation_eq_permConfig]
  apply ergodic_coordShift (fun _ : gridGraph.edgeSet => bernoulliMeasure true false p)
    (edgeTranslation (1, 0)) (measurePreserving_coordShift _ _)
  intro s
  obtain ⟨n, hn⟩ := wandering_eastEdgeTranslation s
  exact ⟨n, by simpa using hn⟩

/-- Zero/one law for every measurable event strictly invariant under the
actual eastward grid translation. -/
theorem measure_eq_zero_or_one_of_eastInvariant (p : unitInterval)
    (A : Set (gridGraph.edgeSet → Bool)) (hA : MeasurableSet A)
    (hinv : permConfig (gridTranslationIso (1, 0)) ⁻¹' A = A) :
    percolation gridGraph p A = 0 ∨ percolation gridGraph p A = 1 := by
  apply (ergodic_eastTranslation_percolation p).toPreErgodic.prob_eq_zero_or_one
    hA.nullMeasurableSet
  exact Eq.eventuallyEq hinv

/-- **Exactly-two exclusion for actual i.i.d. bonds on `Z²`.**  This uses the
new explicit ergodic shift together with the previously proved deterministic
exactly-two patch and Bernoulli insertion tolerance. -/
theorem measure_exactlyTwoInfiniteClusters_eq_zero_percolation
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    percolation gridGraph p {ω | ExactlyTwoInfiniteClusters gridGraph ω} = 0 := by
  exact measure_exactlyTwoInfiniteClusters_eq_zero_of_ergodic
    FK.SquareLatticeStar.grid_connected (percolation gridGraph p)
    (FK.BurtonKeane.finitePatternInsertionTolerance_bernoulliProduct p hp0 hp1)
    (gridTranslationIso (1, 0)) (ergodic_eastTranslation_percolation p)

end SquareGrid

end FK.BernoulliShift
