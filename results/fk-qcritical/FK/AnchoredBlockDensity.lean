import FK.AnchoredBlockRecurrence
import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Positive upper density of recurrent anchored blocks

For a measure-preserving ergodic map, a measurable event's upper orbit-visit
frequency is a shift-invariant measurable function.  Bounded reverse Fatou and
stationarity show that it is at least the event's measure on a positive-measure
set; ergodicity then gives the same inequality almost everywhere.  This proves
an upper-density, not a convergence, consequence of recurrence.

The argument does not use independence, disjoint infinite arms, or an unproved
pointwise Birkhoff ergodic theorem.
-/

open Set MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal NNReal unitInterval Classical Topology Sym2 BigOperators

namespace FK.AnchoredBlockDensity

open CurvatureVariance.Infra.Percolation
open FK.AnchoredBlockLimit
open FK.AnchoredBlockRecurrence
open FK.BurtonKeane
open FK.BurtonKeane.Automorphism
open FK.BurtonKeane.BoxTrifurcation

noncomputable section

/-- The number of visits to `A` among the first `n` orbit points. -/
def OrbitVisitCount {Ω : Type*} (f : Ω → Ω) (A : Set Ω) (n : ℕ) (x : Ω) : ℕ :=
  ((Finset.range n).filter fun j => f^[j] x ∈ A).card

/-- The frequency of visits to `A` among the first `n` orbit points. -/
def OrbitVisitFrequency {Ω : Type*} (f : Ω → Ω) (A : Set Ω) (n : ℕ) (x : Ω) : ℝ≥0∞ :=
  (n : ℝ≥0∞)⁻¹ * OrbitVisitCount f A n x

/-- The upper asymptotic frequency of visits to `A`. -/
def OrbitUpperFrequency {Ω : Type*} (f : Ω → Ω) (A : Set Ω) (x : Ω) : ℝ≥0∞ :=
  limsup (fun n => OrbitVisitFrequency f A n x) atTop

/-- The reciprocal-scaled indicator Birkhoff sum. -/
def OrbitVisitAverage {Ω : Type*} (f : Ω → Ω) (A : Set Ω) (n : ℕ) (x : Ω) : ℝ≥0∞ :=
  (n : ℝ≥0∞)⁻¹ * birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n x

/-- The indicator orbit average is exactly the orbit-visit frequency. -/
lemma orbitVisitAverage_eq_frequency {Ω : Type*} (f : Ω → Ω) (A : Set Ω)
    (n : ℕ) (x : Ω) :
    OrbitVisitAverage f A n x = OrbitVisitFrequency f A n x := by
  classical
  simp [OrbitVisitAverage, birkhoffSum, OrbitVisitFrequency, OrbitVisitCount,
    Set.indicator_apply, Finset.sum_boole]

/-- Orbit averages are measurable for a measurable map and measurable event. -/
lemma measurable_orbitVisitAverage {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → Ω} (hf : Measurable f) {A : Set Ω} (hA : MeasurableSet A) (n : ℕ) :
    Measurable (fun x => OrbitVisitAverage f A n x) := by
  unfold OrbitVisitAverage birkhoffSum
  fun_prop (disch := exact hA.preimage (hf.iterate _))

/-- Every indicator orbit average lies between zero and one. -/
lemma orbitVisitAverage_le_one {Ω : Type*} (f : Ω → Ω) (A : Set Ω)
    (n : ℕ) (x : Ω) :
    OrbitVisitAverage f A n x ≤ 1 := by
  unfold OrbitVisitAverage birkhoffSum
  calc
    (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, A.indicator (1 : Ω → ℝ≥0∞) (f^[k] x)
        ≤ (n : ℝ≥0∞)⁻¹ * ∑ _k ∈ Finset.range n, (1 : ℝ≥0∞) := by
          gcongr with k hk
          exact Set.indicator_le (fun _ _ => le_rfl) _
    _ = (n : ℝ≥0∞)⁻¹ * n := by simp
    _ ≤ 1 := by
      by_cases hn : n = 0
      · simp [hn]
      · rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn) (ENNReal.natCast_ne_top n)]

/-- Upper orbit frequency is measurable. -/
lemma measurable_orbitUpperFrequency {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → Ω} (hf : Measurable f) {A : Set Ω} (hA : MeasurableSet A) :
    Measurable (OrbitUpperFrequency f A) := by
  unfold OrbitUpperFrequency
  apply Measurable.limsup
  intro n
  simpa only [orbitVisitAverage_eq_frequency] using
    (measurable_orbitVisitAverage hf hA n)

/-- The shifted Birkhoff sum exceeds the unshifted one by at most one
indicator, without subtraction or cancellation in `ℝ≥0∞`. -/
lemma birkhoffSum_apply_le_add_one {Ω : Type*} (f : Ω → Ω) (A : Set Ω)
    (n : ℕ) (x : Ω) :
    birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n (f x) ≤
      birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n x + 1 := by
  calc
    birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n (f x)
        ≤ A.indicator (1 : Ω → ℝ≥0∞) x + birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n (f x) := by
          exact le_add_of_nonneg_left bot_le
    _ = birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) (n + 1) x := by
          exact congrFun (birkhoffSum_succ' f (A.indicator (1 : Ω → ℝ≥0∞)) n).symm x
    _ = birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n x + A.indicator (1 : Ω → ℝ≥0∞) (f^[n] x) := by
          exact congrFun (birkhoffSum_succ f (A.indicator (1 : Ω → ℝ≥0∞)) n) x
    _ ≤ birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n x + 1 := by
          gcongr
          exact Set.indicator_le (fun _ _ => le_rfl) _

/-- The reverse form of `birkhoffSum_apply_le_add_one`. -/
lemma birkhoffSum_le_apply_add_one {Ω : Type*} (f : Ω → Ω) (A : Set Ω)
    (n : ℕ) (x : Ω) :
    birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n x ≤
      birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n (f x) + 1 := by
  calc
    birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n x
        ≤ birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n x + A.indicator (1 : Ω → ℝ≥0∞) (f^[n] x) :=
          le_add_of_nonneg_right bot_le
    _ = birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) (n + 1) x := by
          exact congrFun (birkhoffSum_succ f (A.indicator (1 : Ω → ℝ≥0∞)) n).symm x
    _ = A.indicator (1 : Ω → ℝ≥0∞) x + birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n (f x) := by
          exact congrFun (birkhoffSum_succ' f (A.indicator (1 : Ω → ℝ≥0∞)) n) x
    _ ≤ 1 + birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n (f x) := by
          gcongr
          exact Set.indicator_le (fun _ _ => le_rfl) _
    _ = birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n (f x) + 1 := add_comm _ _

/-- Adjacent orbit averages differ by at most the reciprocal time. -/
lemma orbitVisitAverage_apply_le_add_inv {Ω : Type*} (f : Ω → Ω) (A : Set Ω)
    (n : ℕ) (x : Ω) :
    OrbitVisitAverage f A n (f x) ≤
      OrbitVisitAverage f A n x + (n : ℝ≥0∞)⁻¹ := by
  unfold OrbitVisitAverage
  calc
    (n : ℝ≥0∞)⁻¹ * birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n (f x)
        ≤ (n : ℝ≥0∞)⁻¹ * (birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n x + 1) := by
          gcongr
          exact birkhoffSum_apply_le_add_one f A n x
    _ = (n : ℝ≥0∞)⁻¹ * birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n x +
          (n : ℝ≥0∞)⁻¹ := by rw [mul_add, mul_one]

/-- The reverse adjacent-average bound. -/
lemma orbitVisitAverage_le_apply_add_inv {Ω : Type*} (f : Ω → Ω) (A : Set Ω)
    (n : ℕ) (x : Ω) :
    OrbitVisitAverage f A n x ≤
      OrbitVisitAverage f A n (f x) + (n : ℝ≥0∞)⁻¹ := by
  unfold OrbitVisitAverage
  calc
    (n : ℝ≥0∞)⁻¹ * birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n x
        ≤ (n : ℝ≥0∞)⁻¹ * (birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n (f x) + 1) := by
          gcongr
          exact birkhoffSum_le_apply_add_one f A n x
    _ = (n : ℝ≥0∞)⁻¹ * birkhoffSum f (A.indicator (1 : Ω → ℝ≥0∞)) n (f x) +
          (n : ℝ≥0∞)⁻¹ := by rw [mul_add, mul_one]

/-- Upper visit frequency is exactly invariant under one orbit step. -/
theorem orbitUpperFrequency_comp {Ω : Type*} (f : Ω → Ω) (A : Set Ω) (x : Ω) :
    OrbitUpperFrequency f A (f x) = OrbitUpperFrequency f A x := by
  have hforward :
      limsup (fun n => OrbitVisitAverage f A n (f x)) atTop ≤
        limsup (fun n => OrbitVisitAverage f A n x +
          (n : ℝ≥0∞)⁻¹) atTop := by
    apply limsup_le_limsup _ (hu := ⟨0, by simp⟩) (hv := ⟨⊤, by simp⟩)
    exact Eventually.of_forall (orbitVisitAverage_apply_le_add_inv f A · x)
  have hreverse :
      limsup (fun n => OrbitVisitAverage f A n x) atTop ≤
        limsup (fun n => OrbitVisitAverage f A n (f x) +
          (n : ℝ≥0∞)⁻¹) atTop := by
    apply limsup_le_limsup _ (hu := ⟨0, by simp⟩) (hv := ⟨⊤, by simp⟩)
    exact Eventually.of_forall (orbitVisitAverage_le_apply_add_inv f A · x)
  have hadd (u : ℕ → ℝ≥0∞) :
      limsup (fun n => u n + (n : ℝ≥0∞)⁻¹) atTop = limsup u atTop := by
    change limsup (u + (fun n : ℕ => (n : ℝ≥0∞)⁻¹)) atTop = limsup u atTop
    exact ENNReal.limsup_add_of_right_tendsto_zero
      ENNReal.tendsto_inv_nat_nhds_zero u
  rw [hadd] at hforward hreverse
  simpa only [OrbitUpperFrequency, ← orbitVisitAverage_eq_frequency] using
    le_antisymm hforward hreverse

/-- Stationarity makes every nonzero-time visit average have integral exactly
`μ A`. -/
lemma lintegral_orbitVisitAverage_succ {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → Ω} (hf : MeasurePreserving f μ μ)
    {A : Set Ω} (hA : MeasurableSet A) (n : ℕ) :
    ∫⁻ x, OrbitVisitAverage f A (n + 1) x ∂μ = μ A := by
  have hm (k : ℕ) : Measurable (fun x => A.indicator (1 : Ω → ℝ≥0∞) (f^[k] x)) :=
    measurable_one.indicator (hA.preimage (hf.measurable.iterate k))
  have hterm (k : ℕ) : ∫⁻ x, A.indicator (1 : Ω → ℝ≥0∞) (f^[k] x) ∂μ = μ A := by
    calc
      (∫⁻ x, A.indicator (1 : Ω → ℝ≥0∞) (f^[k] x) ∂μ) =
          ∫⁻ x, ((f^[k]) ⁻¹' A).indicator (1 : Ω → ℝ≥0∞) x ∂μ := by
        apply lintegral_congr
        intro x
        by_cases hx : f^[k] x ∈ A <;> simp [Set.indicator, hx]
      _ = μ ((f^[k]) ⁻¹' A) :=
        lintegral_indicator_one (hA.preimage (hf.measurable.iterate k))
      _ = μ A := (hf.iterate k).measure_preimage hA.nullMeasurableSet
  unfold OrbitVisitAverage birkhoffSum
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun k _ => hm k),
    lintegral_finsetSum _ fun k _ => hm k]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact ENNReal.inv_mul_cancel_left
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (ENNReal.natCast_ne_top (n + 1))

/-- The upper orbit frequency has finite integral bounded by one. -/
lemma lintegral_orbitUpperFrequency_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (f : Ω → Ω) (A : Set Ω) :
    ∫⁻ x, OrbitUpperFrequency f A x ∂μ ≤ 1 := by
  calc
    (∫⁻ x, OrbitUpperFrequency f A x ∂μ) ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro x
      apply limsup_le_of_le ⟨0, by simp⟩
      exact Eventually.of_forall fun n => by
        rw [← orbitVisitAverage_eq_frequency]
        exact orbitVisitAverage_le_one f A n x
    _ = 1 := by simp

/-- The `n+1` subsequence has the same upper frequency as the full sequence. -/
lemma limsup_orbitVisitAverage_succ {Ω : Type*} (f : Ω → Ω) (A : Set Ω) (x : Ω) :
    limsup (fun n => OrbitVisitAverage f A (n + 1) x) atTop =
      OrbitUpperFrequency f A x := by
  calc
    limsup (fun n => OrbitVisitAverage f A (n + 1) x) atTop =
        limsup (fun n => OrbitVisitAverage f A n x) atTop :=
      limsup_nat_add (fun n => OrbitVisitAverage f A n x) 1
    _ = OrbitUpperFrequency f A x := by
      simp only [OrbitUpperFrequency, orbitVisitAverage_eq_frequency]

/-- **Stationarity lower-bounds almost every upper visit frequency.**
Reverse Fatou supplies a positive-measure set where the frequency is at least
`μ A`; exact shift invariance and ergodicity make that set full.  No convergence
of the finite-time frequencies is asserted. -/
theorem ae_measure_le_orbitUpperFrequency_of_ergodic {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → Ω}
    (hf : MeasurePreserving f μ μ) (herg : Ergodic f μ)
    {A : Set Ω} (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ, μ A ≤ OrbitUpperFrequency f A x := by
  let L : Ω → ℝ≥0∞ := OrbitUpperFrequency f A
  let S : Set Ω := {x | μ A ≤ L x}
  have hLmeas : Measurable L := measurable_orbitUpperFrequency hf.measurable hA
  have hSmeas : MeasurableSet S := measurableSet_le measurable_const hLmeas
  have hSinv : f ⁻¹' S = S := by
    ext x
    change μ A ≤ OrbitUpperFrequency f A (f x) ↔ μ A ≤ OrbitUpperFrequency f A x
    rw [orbitUpperFrequency_comp]
  have hmean : μ A ≤ ∫⁻ x, L x ∂μ := by
    calc
      μ A = limsup (fun _n : ℕ => μ A) atTop := (limsup_const _).symm
      _ = limsup (fun n => ∫⁻ x, OrbitVisitAverage f A (n + 1) x ∂μ) atTop := by
        congr 1
        funext n
        exact (lintegral_orbitVisitAverage_succ hf hA n).symm
      _ ≤ ∫⁻ x, limsup (fun n => OrbitVisitAverage f A (n + 1) x) atTop ∂μ := by
        apply limsup_lintegral_le (fun _ => 1)
        · exact fun n => measurable_orbitVisitAverage hf.measurable hA (n + 1)
        · exact fun n => Eventually.of_forall fun x => orbitVisitAverage_le_one f A (n + 1) x
        · simp
      _ = ∫⁻ x, L x ∂μ := by
        apply lintegral_congr
        intro x
        exact limsup_orbitVisitAverage_succ f A x
  have hfin : ∫⁻ x, L x ∂μ ≠ ∞ := by
    exact ne_top_of_le_ne_top (by simp) (lintegral_orbitUpperFrequency_le_one f A)
  have hpos : 0 < μ {x | ⨍⁻ y, L y ∂μ ≤ L x} :=
    measure_laverage_le_pos (IsProbabilityMeasure.ne_zero μ) hfin
  have hsub : {x | ⨍⁻ y, L y ∂μ ≤ L x} ⊆ S := by
    intro x hx
    change μ A ≤ L x
    rw [laverage_eq_lintegral] at hx
    exact hmean.trans hx
  have hSpos : 0 < μ S := hpos.trans_le (measure_mono hsub)
  rcases herg.toPreErgodic.prob_eq_zero_or_one hSmeas.nullMeasurableSet
    (Eq.eventuallyEq hSinv) with hzero | hone
  · exact False.elim (ne_of_gt hSpos hzero)
  · exact (ae_mem_iff_measure_eq hSmeas.nullMeasurableSet).2 (by simpa using hone)

/-- A positive-measure event has almost-surely positive upper orbit-visit
frequency. -/
theorem ae_orbitUpperFrequency_pos_of_ergodic {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → Ω}
    (hf : MeasurePreserving f μ μ) (herg : Ergodic f μ)
    {A : Set Ω} (hA : MeasurableSet A) (hpos : 0 < μ A) :
    ∀ᵐ x ∂μ, 0 < OrbitUpperFrequency f A x := by
  filter_upwards [ae_measure_le_orbitUpperFrequency_of_ergodic hf herg hA] with x hx
  exact hpos.trans_le hx

variable {V : Type*} {G : SimpleGraph V}

/-- The upper frequency of a fixed anchored certificate is lower-bounded by
its own mass under any measure-preserving ergodic graph automorphism. -/
theorem ae_measure_le_fixedAnchoredBlockAt_upperFrequency [Countable V]
    (G : SimpleGraph V) (μ : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (φ : G ≃g G) (hmp : MeasurePreserving (permConfig φ) μ μ)
    (herg : Ergodic (permConfig φ) μ) (D s : Finset V) (k : ℕ)
    {a b : V} (hab : G.Adj a b) :
    ∀ᵐ ω ∂μ, μ (FixedAnchoredBlockAt G D s k hab) ≤
      OrbitUpperFrequency (permConfig φ) (FixedAnchoredBlockAt G D s k hab) ω :=
  ae_measure_le_orbitUpperFrequency_of_ergodic hmp herg
    (measurableSet_fixedAnchoredBlockAt G D s k hab)

/-- Positive-mass anchored certificates have positive upper translation
frequency almost surely. -/
theorem ae_fixedAnchoredBlockAt_upperFrequency_pos [Countable V]
    (G : SimpleGraph V) (μ : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (φ : G ≃g G) (hmp : MeasurePreserving (permConfig φ) μ μ)
    (herg : Ergodic (permConfig φ) μ) {D s : Finset V} {k : ℕ}
    {a b : V} {hab : G.Adj a b}
    (hpos : 0 < μ (FixedAnchoredBlockAt G D s k hab)) :
    ∀ᵐ ω ∂μ, 0 < OrbitUpperFrequency (permConfig φ)
      (FixedAnchoredBlockAt G D s k hab) ω :=
  ae_orbitUpperFrequency_pos_of_ergodic hmp herg
    (measurableSet_fixedAnchoredBlockAt G D s k hab) hpos

namespace SquareGrid

open FK.PlaneTopology.GridFrontier
open FK.BernoulliShift.SquareGrid

/-- Above the actual ordinary square-grid threshold, a deterministic
finite-scale anchored seed has, along every prescribed nonzero translation,
almost-sure upper visit frequency at least its positive Bernoulli mass.

Orbit visits are inverse-power translated certificates by
`fixedAnchoredBlockAt_of_iterate_permConfig_mem`.  Different infinite arms may
still overlap; no disjoint arms, joining, or coarse-grained percolation is
asserted. -/
theorem exists_fixedAnchoredBlockAt_positiveUpperFrequency_percolation
    (p : unitInterval)
    (hp : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (s U : ℕ → Finset GridV) (hs : Monotone s) (hscovers : ∀ x, ∃ n, x ∈ s n)
    (hU : Monotone U) (hUcovers : ∀ x, ∃ n, x ∈ U n) (k : ℕ)
    (v : GridV) (hv : v ≠ 0) :
    ∃ n : ℕ, ∃ D : Finset GridV, ∃ a : GridV, ∃ b : GridV,
      ∃ hab : gridGraph.Adj a b, D ⊆ U n ∧ a ∈ D ∧ b ∉ D ∧
        0 < percolation gridGraph p (FixedAnchoredBlockAt gridGraph D (s n) k hab) ∧
        ∀ᵐ ω ∂(percolation gridGraph p),
          percolation gridGraph p (FixedAnchoredBlockAt gridGraph D (s n) k hab) ≤
            OrbitUpperFrequency (permConfig (gridTranslationIso v))
              (FixedAnchoredBlockAt gridGraph D (s n) k hab) ω ∧
          0 < OrbitUpperFrequency (permConfig (gridTranslationIso v))
            (FixedAnchoredBlockAt gridGraph D (s n) k hab) ω := by
  obtain ⟨n, D, a, b, hab, hDU, haD, hbD, hfixed, _hrec⟩ :=
    FK.AnchoredBlockRecurrence.SquareGrid.exists_recurrent_fixedAnchoredBlockAt_percolation
      p hp s U hs hscovers
      hU hUcovers k v hv
  have hmp := measurePreserving_permConfig_percolation p (gridTranslationIso v)
  have herg := ergodic_translation_percolation p hv
  refine ⟨n, D, a, b, hab, hDU, haD, hbD, hfixed, ?_⟩
  filter_upwards [
    ae_measure_le_fixedAnchoredBlockAt_upperFrequency gridGraph
      (percolation gridGraph p) (gridTranslationIso v) hmp herg D (s n) k hab,
    ae_fixedAnchoredBlockAt_upperFrequency_pos gridGraph (percolation gridGraph p)
      (gridTranslationIso v) hmp herg hfixed] with ω hlower hpos
  exact ⟨hlower, hpos⟩

end SquareGrid

end

end FK.AnchoredBlockDensity

#print axioms FK.AnchoredBlockDensity.OrbitVisitCount
#print axioms FK.AnchoredBlockDensity.OrbitVisitFrequency
#print axioms FK.AnchoredBlockDensity.OrbitUpperFrequency
#print axioms FK.AnchoredBlockDensity.orbitUpperFrequency_comp
#print axioms FK.AnchoredBlockDensity.lintegral_orbitVisitAverage_succ
#print axioms FK.AnchoredBlockDensity.ae_measure_le_orbitUpperFrequency_of_ergodic
#print axioms FK.AnchoredBlockDensity.ae_orbitUpperFrequency_pos_of_ergodic
#print axioms FK.AnchoredBlockDensity.ae_measure_le_fixedAnchoredBlockAt_upperFrequency
#print axioms FK.AnchoredBlockDensity.ae_fixedAnchoredBlockAt_upperFrequency_pos
#print axioms FK.AnchoredBlockDensity.SquareGrid.exists_fixedAnchoredBlockAt_positiveUpperFrequency_percolation
