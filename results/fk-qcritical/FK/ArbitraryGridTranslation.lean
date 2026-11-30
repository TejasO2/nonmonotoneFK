import FK.BernoulliShift

/-!
# Ergodicity of every nonzero square-lattice translation

The public `FK.BernoulliShift` module proves the eastward unit shift.  This
module replaces its first-coordinate calculation by an arbitrary additive
coordinate functional and consequently obtains every nonzero lattice vector.
-/

open Set MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal NNReal unitInterval Classical Topology symmDiff

namespace FK.BernoulliShift.SquareGrid

open FK.PlaneTopology.GridFrontier
open FK.BurtonKeane.Automorphism
open CurvatureVariance.Infra.Percolation

/-- Least value of an additive coordinate functional at an endpoint of an
unoriented pair. -/
def endpointMinHom (c : GridV →+ ℤ) : Sym2 GridV → ℤ :=
  Sym2.lift ⟨fun p q => min (c p) (c q), fun p q => min_comm _ _⟩

/-- The translation-sensitive coordinate associated to `c`. -/
def bondMinHom (c : GridV →+ ℤ) (e : gridGraph.edgeSet) : ℤ := endpointMinHom c e.1

@[simp] lemma bondMinHom_mk (c : GridV →+ ℤ) {p q : GridV} (h : gridGraph.Adj p q) :
    bondMinHom c (⟨s(p, q), h⟩ : gridGraph.edgeSet) = min (c p) (c q) := by
  exact Sym2.lift_mk _ _ _

lemma bondMinHom_edgeTranslation (c : GridV →+ ℤ) (a : GridV) (e : gridGraph.edgeSet) :
    bondMinHom c (edgeTranslation a e) = c a + bondMinHom c e := by
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ p q =>
      simp [bondMinHom, endpointMinHom, edgeTranslation, gridTranslationIso,
        SimpleGraph.Iso.mapEdgeSet_apply, SimpleGraph.Hom.mapEdgeSet,
        min_add_add_left]

lemma bondMinHom_edgeTranslation_pow (c : GridV →+ ℤ) (a : GridV) (n : ℕ)
    (e : gridGraph.edgeSet) :
    bondMinHom c ((edgeTranslation a ^ n) e) = (n : ℤ) * c a + bondMinHom c e := by
  simp only [Equiv.Perm.coe_pow]
  induction n generalizing e with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', bondMinHom_edgeTranslation, ih]
      push_cast
      ring

private lemma neg_natCast_natAbs_le (z : ℤ) : -((z.natAbs : ℕ) : ℤ) ≤ z := by
  have h := Int.le_natAbs (a := -z)
  rw [Int.natAbs_neg] at h
  have h' := neg_le_neg h
  simpa only [neg_neg] using h'

/-- The endpoint-coordinate wandering argument for any additive coordinate
which is nonzero on the translation vector. -/
theorem wandering_edgeTranslation_of_hom_ne_zero
    (c : GridV →+ ℤ) (a : GridV) (ha : c a ≠ 0)
    (s : Finset gridGraph.edgeSet) :
    ∃ n : ℕ, Disjoint s (s.image ((edgeTranslation a).symm ^ n)) := by
  let K : ℕ := s.sup fun e => (bondMinHom c e).natAbs
  let n : ℕ := 2 * K + 1
  refine ⟨n, ?_⟩
  rw [Finset.disjoint_left]
  intro x hx
  simp only [Finset.mem_image]
  rintro ⟨y, hy, hyx⟩
  have hxK : (bondMinHom c x).natAbs ≤ K := by
    exact Finset.le_sup (f := fun e => (bondMinHom c e).natAbs) hx
  have hyK : (bondMinHom c y).natAbs ≤ K := by
    exact Finset.le_sup (f := fun e => (bondMinHom c e).natAbs) hy
  have hpow : ((edgeTranslation a).symm ^ n) = edgeTranslation (-a) ^ n := by
    rw [edgeTranslation_symm]
  have hz := congrArg (bondMinHom c) hyx
  rw [hpow, bondMinHom_edgeTranslation_pow] at hz
  simp only [map_neg] at hz
  have hpos : 0 < (c a).natAbs := Int.natAbs_pos.mpr ha
  have hmul : n ≤ n * (c a).natAbs := Nat.le_mul_of_pos_right n hpos
  have hN : 2 * K < n * (c a).natAbs := by
    dsimp [n] at hmul ⊢
    omega
  have hNZ : (2 * K : ℤ) < ((n * (c a).natAbs : ℕ) : ℤ) := by exact_mod_cast hN
  have hxu : bondMinHom c x ≤ (K : ℤ) := by
    calc
      bondMinHom c x ≤ ((bondMinHom c x).natAbs : ℤ) := Int.le_natAbs
      _ ≤ (K : ℤ) := by exact_mod_cast hxK
  have hyu : bondMinHom c y ≤ (K : ℤ) := by
    calc
      bondMinHom c y ≤ ((bondMinHom c y).natAbs : ℤ) := Int.le_natAbs
      _ ≤ (K : ℤ) := by exact_mod_cast hyK
  have hxKZ : (((bondMinHom c x).natAbs : ℕ) : ℤ) ≤ (K : ℤ) := by exact_mod_cast hxK
  have hyKZ : (((bondMinHom c y).natAbs : ℕ) : ℤ) ≤ (K : ℤ) := by exact_mod_cast hyK
  have hxl : -(K : ℤ) ≤ bondMinHom c x := by
    calc
      -(K : ℤ) ≤ -(((bondMinHom c x).natAbs : ℕ) : ℤ) := neg_le_neg hxKZ
      _ ≤ bondMinHom c x := neg_natCast_natAbs_le _
  have hyl : -(K : ℤ) ≤ bondMinHom c y := by
    calc
      -(K : ℤ) ≤ -(((bondMinHom c y).natAbs : ℕ) : ℤ) := neg_le_neg hyKZ
      _ ≤ bondMinHom c y := neg_natCast_natAbs_le _
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hcoef : (n : ℤ) * -(c a) = ((n * (c a).natAbs : ℕ) : ℤ) := by
      push_cast
      rw [abs_of_neg hneg]
    rw [hcoef] at hz
    omega
  · have hcoef : (n : ℤ) * -(c a) = -((n * (c a).natAbs : ℕ) : ℤ) := by
      push_cast
      rw [abs_of_pos hpos]
      ring
    rw [hcoef] at hz
    omega

/-- First-coordinate additive functional. -/
def coordXHom : GridV →+ ℤ where
  toFun p := p.1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Second-coordinate additive functional. -/
def coordYHom : GridV →+ ℤ where
  toFun p := p.2
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Every nonzero lattice translation wanders off every finite bond set. -/
theorem wandering_edgeTranslation_of_ne_zero {a : GridV} (ha : a ≠ 0)
    (s : Finset gridGraph.edgeSet) :
    ∃ n : ℕ, Disjoint s (s.image ((edgeTranslation a).symm ^ n)) := by
  by_cases hax : a.1 = 0
  · have hay : a.2 ≠ 0 := by
      intro h
      exact ha (Prod.ext hax h)
    exact wandering_edgeTranslation_of_hom_ne_zero coordYHom a hay s
  · exact wandering_edgeTranslation_of_hom_ne_zero coordXHom a hax s

/-- **Every nonzero translation of i.i.d. bonds on `Z²` is ergodic.** -/
theorem ergodic_translation_percolation (p : unitInterval) {a : GridV} (ha : a ≠ 0) :
    Ergodic (permConfig (gridTranslationIso a)) (percolation gridGraph p) := by
  rw [← coordShift_edgeTranslation_eq_permConfig]
  apply ergodic_coordShift (fun _ : gridGraph.edgeSet => bernoulliMeasure true false p)
    (edgeTranslation a) (measurePreserving_coordShift _ _)
  intro s
  obtain ⟨n, hn⟩ := wandering_edgeTranslation_of_ne_zero ha s
  exact ⟨n, by simpa only [Finset.disjoint_left, Finset.mem_image] using hn⟩

/-- Zero-one law for events invariant under any prescribed nonzero lattice
translation. -/
theorem measure_eq_zero_or_one_of_translationInvariant (p : unitInterval)
    {a : GridV} (ha : a ≠ 0) (A : Set (gridGraph.edgeSet → Bool))
    (hA : MeasurableSet A) (hinv : permConfig (gridTranslationIso a) ⁻¹' A = A) :
    percolation gridGraph p A = 0 ∨ percolation gridGraph p A = 1 := by
  apply (ergodic_translation_percolation p ha).toPreErgodic.prob_eq_zero_or_one
    hA.nullMeasurableSet
  exact Eq.eventuallyEq hinv

/-- Exactly-two exclusion using any prescribed nonzero translation. -/
theorem measure_exactlyTwoInfiniteClusters_eq_zero_percolation_of_translation
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {a : GridV} (ha : a ≠ 0) :
    percolation gridGraph p {ω | ExactlyTwoInfiniteClusters gridGraph ω} = 0 := by
  exact FK.BurtonKeane.Automorphism.measure_exactlyTwoInfiniteClusters_eq_zero_of_ergodic
    FK.SquareLatticeStar.grid_connected (percolation gridGraph p)
    (FK.BurtonKeane.finitePatternInsertionTolerance_bernoulliProduct p hp0 hp1)
    (gridTranslationIso a) (ergodic_translation_percolation p ha)

end FK.BernoulliShift.SquareGrid
