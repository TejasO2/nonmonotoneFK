import FK.ArbitraryFrontierTotal
import FK.JointStoppedKernel

/-!
# One-stage stopped replacement and quantitative frontier defects

This file contains two independent mechanisms for the general-source
uniqueness problem. The first is a tower-property form of the joint stopped
criterion: agreement at one sufficiently large stage is enough, with no
monotonicity or reverse-limit hypothesis. The second assigns a numerical
defect to an arbitrary upper law's random-region total and uses it to bound
the disagreement of all canonical region-DLR laws below it.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators

noncomputable section

namespace FKLimit.JointStoppedKernel

universe u

variable {E : Type u} [Countable E]

/-- Equality of the two actual joint stopped conditional expectations at one
stage identifies the two integrated cylinder masses. This is only the tower
property; in particular, no monotonicity, cofinal sequence, tail triviality or
reverse-martingale limit is used. -/
theorem measureReal_jointCylinder_eq_of_stoppedCondExp_eq_at
    (γ : ProbabilityMeasure (Triple E)) (T : ℕ → Configuration E → Finset E)
    (hT : ∀ n, Measurable (T n)) (n : ℕ)
    {A : Set (Configuration E)} (hA : MeasurableSet A)
    (hstage : ∀ᵐ z ∂(γ : Measure (Triple E)),
      (((γ : Measure (Triple E))⟦firstEvent A | stoppedSigma T n⟧) z) =
      (((γ : Measure (Triple E))⟦secondEvent A | stoppedSigma T n⟧) z)) :
    (γ : Measure (Triple E)).real (firstEvent A) =
      (γ : Measure (Triple E)).real (secondEvent A) := by
  have hfirst : MeasurableSet (firstEvent A) := hA.preimage measurable_fst
  have hsecond : MeasurableSet (secondEvent A) := hA.preimage measurable_snd.fst
  have hInt := integral_congr_ae hstage
  rw [integral_condExp (stoppedSigma_le T hT n),
    integral_condExp (stoppedSigma_le T hT n),
    integral_indicator_const (1 : ℝ) hfirst,
    integral_indicator_const (1 : ℝ) hsecond] at hInt
  simpa using hInt

/-- Selective one-stage joint stopped replacement. For each cylinder, it is
enough to have one deterministic stage index on whose actual joint stopped
history the two conditional probabilities agree. Support enclosure is a way to
establish this agreement in applications, not an additional analytic premise. -/
theorem probabilityMeasure_eq_of_selectiveJointStoppedAgreement
    (γ : ProbabilityMeasure (Triple E))
    (μ₁ μ₂ : ProbabilityMeasure (Configuration E))
    (hm₁ : γ.map (fun z => z.1) = μ₁) (hm₂ : γ.map (fun z => z.2.1) = μ₂)
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (hstage : ∀ (S : Finset E) (A : Set (Configuration E)),
      FKLimit.DependsOnCoordinates A S → ∃ n : ℕ,
        ∀ᵐ z ∂(γ : Measure (Triple E)),
          (((γ : Measure (Triple E))⟦firstEvent A | stoppedSigma T n⟧) z) =
          (((γ : Measure (Triple E))⟦secondEvent A | stoppedSigma T n⟧) z)) :
    μ₁ = μ₂ := by
  apply ProbabilityMeasure.toMeasure_injective
  apply FK.InfiniteVolume.measure_eq_of_forall_real_dependsOn
  intro S A hAS
  obtain ⟨n, hagree⟩ := hstage S A hAS
  have hA : MeasurableSet A := hAS.measurableSet
  have hm₁' : (γ : Measure (Triple E)).map (fun z => z.1) =
      (μ₁ : Measure (Configuration E)) := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg Subtype.val hm₁
  have hm₂' : (γ : Measure (Triple E)).map (fun z => z.2.1) =
      (μ₂ : Measure (Configuration E)) := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg Subtype.val hm₂
  have hevent := measureReal_jointCylinder_eq_of_stoppedCondExp_eq_at
    γ T hT n hA hagree
  have hmap₁ : (γ : Measure (Triple E)).real (firstEvent A) =
      (μ₁ : Measure (Configuration E)).real A := by
    unfold Measure.real
    rw [← Measure.map_apply measurable_fst hA, hm₁']
  have hmap₂ : (γ : Measure (Triple E)).real (secondEvent A) =
      (μ₂ : Measure (Configuration E)).real A := by
    unfold Measure.real
    rw [← Measure.map_apply measurable_snd.fst hA, hm₂']
  rw [← hmap₁, ← hmap₂]
  exact hevent

end FKLimit.JointStoppedKernel

namespace FK.ArbitraryFrontierDefect

open FK.InfiniteVolume FK.RandomClosedBoundary FK.SourceRegions
open FK.ComparableNonpercolating
open CurvatureVariance.Infra.Percolation

universe u

attribute [local instance] Classical.propDecidable

/-- Real-series comparison underlying the defect estimate.  Here `Z` is a
common minorant for the two event series `x` and `y`, while `X-Z` and `Y-Z`
bound their gaps from that reference. -/
theorem abs_tsum_sub_tsum_le_of_gap_bound {ι : Type*}
    {x y z X Y Z : ι → ℝ}
    (hzx : ∀ i, z i ≤ x i) (hzy : ∀ i, z i ≤ y i)
    (hgapx : ∀ i, x i - z i ≤ X i - Z i)
    (hgapy : ∀ i, y i - z i ≤ Y i - Z i)
    (hx : Summable x) (hy : Summable y) (hz : Summable z)
    (hX : Summable X) (hY : Summable Y) (hZ : Summable Z)
    (hsumX : ∑' i, X i = 1) (hsumY : ∑' i, Y i = 1) :
    |∑' i, x i - ∑' i, y i| ≤ 1 - ∑' i, Z i := by
  have hxz : Summable (fun i => x i - z i) :=
    Summable.of_nonneg_of_le (fun i => sub_nonneg.mpr (hzx i)) (fun i => hgapx i) (hX.sub hZ)
  have hyz : Summable (fun i => y i - z i) :=
    Summable.of_nonneg_of_le (fun i => sub_nonneg.mpr (hzy i)) (fun i => hgapy i) (hY.sub hZ)
  have hsumxz : ∑' i, (x i - z i) = ∑' i, x i - ∑' i, z i := hx.tsum_sub hz
  have hsumyz : ∑' i, (y i - z i) = ∑' i, y i - ∑' i, z i := hy.tsum_sub hz
  have hsumXZ : ∑' i, (X i - Z i) = 1 - ∑' i, Z i := by
    rw [hX.tsum_sub hZ, hsumX]
  have hsumYZ : ∑' i, (Y i - Z i) = 1 - ∑' i, Z i := by
    rw [hY.tsum_sub hZ, hsumY]
  have hxbound : ∑' i, x i - ∑' i, z i ≤ 1 - ∑' i, Z i := by
    rw [← hsumxz, ← hsumXZ]
    exact hxz.tsum_le_tsum (fun i => hgapx i) (hX.sub hZ)
  have hybound : ∑' i, y i - ∑' i, z i ≤ 1 - ∑' i, Z i := by
    rw [← hsumyz, ← hsumYZ]
    exact hyz.tsum_le_tsum (fun i => hgapy i) (hY.sub hZ)
  have hxnonneg : 0 ≤ ∑' i, x i - ∑' i, z i := by
    rw [← hsumxz]
    exact tsum_nonneg (fun i => sub_nonneg.mpr (hzx i))
  have hynonneg : 0 ≤ ∑' i, y i - ∑' i, z i := by
    rw [← hsumyz]
    exact tsum_nonneg (fun i => sub_nonneg.mpr (hzy i))
  rw [abs_le]
  constructor <;> linarith

variable {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]

/-- Exterior mass of the closed frontier of a finite vertex region. -/
noncomputable def frontierMass (μ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (s : Finset V) : ℝ≥0∞ :=
  ((regionBoxOf (G := G) (s : Set V) s.finite_toSet).exteriorMeasure μ :
    Measure (regionBoxOf (G := G) (s : Set V) s.finite_toSet).Exterior)
    (frontierExterior (G := G) (s : Set V) s.finite_toSet)

/-- Free FK mass of an interior event, cut down by the connection condition
for the random region. -/
noncomputable def eventFreeMass {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (T : Set V) (A : Set (FKLimit.Configuration G.edgeSet)) (s : Finset V) : ℝ≥0∞ :=
  regionFreeMeasure (G := G) (s : Set V) s.finite_toSet hq hp
    (((regionBoxOf (G := G) (s : Set V) s.finite_toSet).interiorRestriction '' A) ∩
      interiorConnectSet (G := G) (s : Set V) s.finite_toSet T)

/-- Free FK mass of the whole connection condition. -/
noncomputable def fullFreeMass {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (T : Set V) (s : Finset V) : ℝ≥0∞ :=
  regionFreeMeasure (G := G) (s : Set V) s.finite_toSet hq hp
    (interiorConnectSet (G := G) (s : Set V) s.finite_toSet T)

/-- Event-valued refinement of `ComparableNonpercolating.stratumTerm`. -/
noncomputable def eventTerm {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (T : Set V) (A : Set (FKLimit.Configuration G.edgeSet)) (s : Finset V) : ℝ≥0∞ :=
  if _h : T ⊆ (s : Set V) then frontierMass μ s * eventFreeMass (G := G) hq hp T A s else 0

lemma frontierMass_le_of_stochasticallyDominates
    {μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet)}
    (hdom : FKLimit.StochasticallyDominates ρ μ) (s : Finset V) :
    frontierMass ρ s ≤ frontierMass μ s :=
  exterior_frontier_le_of_stochasticallyDominates (G := G) hdom
    (s : Set V) s.finite_toSet

lemma frontierMass_ne_top (μ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (s : Finset V) : frontierMass μ s ≠ ∞ := by
  exact measure_ne_top _ _

lemma eventFreeMass_ne_top {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (T : Set V) (A : Set (FKLimit.Configuration G.edgeSet)) (s : Finset V) :
    eventFreeMass (G := G) hq hp T A s ≠ ∞ := by
  letI : IsProbabilityMeasure
      (regionFreeMeasure (G := G) (s : Set V) s.finite_toSet hq hp) :=
    FK.Finite.LabelledMultigraph.fkMeasure_isProbabilityMeasure
      (regionBoxOf (G := G) (s : Set V) s.finite_toSet).graph hq hp
      (regionBoxOf (G := G) (s : Set V) s.finite_toSet).graph.freeBoundary
  exact measure_ne_top _ _

lemma fullFreeMass_ne_top {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (T : Set V) (s : Finset V) : fullFreeMass (G := G) hq hp T s ≠ ∞ := by
  letI : IsProbabilityMeasure
      (regionFreeMeasure (G := G) (s : Set V) s.finite_toSet hq hp) :=
    FK.Finite.LabelledMultigraph.fkMeasure_isProbabilityMeasure
      (regionBoxOf (G := G) (s : Set V) s.finite_toSet).graph hq hp
      (regionBoxOf (G := G) (s : Set V) s.finite_toSet).graph.freeBoundary
  exact measure_ne_top _ _

lemma eventFreeMass_le_fullFreeMass {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (T : Set V) (A : Set (FKLimit.Configuration G.edgeSet)) (s : Finset V) :
    eventFreeMass (G := G) hq hp T A s ≤ fullFreeMass (G := G) hq hp T s := by
  exact measure_mono Set.inter_subset_right

lemma eventTerm_ne_top {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (T : Set V) (A : Set (FKLimit.Configuration G.edgeSet)) (s : Finset V) :
    eventTerm (G := G) hq hp μ T A s ≠ ∞ := by
  rw [eventTerm]
  split_ifs
  · exact ENNReal.mul_ne_top (frontierMass_ne_top μ s)
      (eventFreeMass_ne_top (G := G) hq hp T A s)
  · exact ENNReal.zero_ne_top

lemma fullTerm_ne_top {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (T : Set V) (s : Finset V) : stratumTerm (G := G) hq hp μ T s ≠ ∞ := by
  rw [stratumTerm]
  split_ifs
  · exact ENNReal.mul_ne_top (frontierMass_ne_top μ s)
      (fullFreeMass_ne_top (G := G) hq hp T s)
  · exact ENNReal.zero_ne_top

lemma eventTerm_le_fullTerm {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (T : Set V) (A : Set (FKLimit.Configuration G.edgeSet)) (s : Finset V) :
    eventTerm (G := G) hq hp μ T A s ≤ stratumTerm (G := G) hq hp μ T s := by
  rw [eventTerm, stratumTerm]
  split_ifs
  · exact mul_le_mul_of_nonneg_left
      (eventFreeMass_le_fullFreeMass (G := G) hq hp T A s) (by simp)
  · exact le_rfl

lemma eventTerm_le_eventTerm_of_stochasticallyDominates
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet)}
    (hdom : FKLimit.StochasticallyDominates ρ μ)
    (T : Set V) (A : Set (FKLimit.Configuration G.edgeSet)) (s : Finset V) :
    eventTerm (G := G) hq hp ρ T A s ≤ eventTerm (G := G) hq hp μ T A s := by
  rw [eventTerm, eventTerm]
  split_ifs
  · exact mul_le_mul_of_nonneg_right (frontierMass_le_of_stochasticallyDominates hdom s)
      (by simp)
  · exact le_rfl

lemma fullTerm_le_fullTerm_of_stochasticallyDominates
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet)}
    (hdom : FKLimit.StochasticallyDominates ρ μ) (T : Set V) (s : Finset V) :
    stratumTerm (G := G) hq hp ρ T s ≤ stratumTerm (G := G) hq hp μ T s := by
  rw [stratumTerm, stratumTerm]
  split_ifs
  · exact mul_le_mul_of_nonneg_right (frontierMass_le_of_stochasticallyDominates hdom s)
      (by simp)
  · exact le_rfl

/-- The upper law's full random-region total is at most one whenever it
stochastically dominates one finite-region canonical DLR law. -/
theorem tsum_fullTerm_le_one_of_stochasticallyDominates
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hdom : FKLimit.StochasticallyDominates ρ μ)
    {T : Set V} (hT : T.Finite) :
    ∑' s : Finset V, stratumTerm (G := G) hq hp ρ T s ≤ 1 := by
  calc
    (∑' s : Finset V, stratumTerm (G := G) hq hp ρ T s) ≤
        ∑' s : Finset V, stratumTerm (G := G) hq hp μ T s :=
      ENNReal.tsum_le_tsum fun s =>
        fullTerm_le_fullTerm_of_stochasticallyDominates (G := G) hq hp hdom T s
    _ = 1 := tsum_stratumTerm_eq_one (G := G) hq hp μ hμ hμfin hT


/-- Exact event-mass expansion over the finite random-region strata.  The
support hypothesis says precisely that every region containing the base `T`
contains the cylinder coordinates `F`. -/
theorem measure_eq_tsum_eventTerm {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {T : Set V} (hT : T.Finite)
    (μ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    {F : Finset G.edgeSet} {A : Set (FKLimit.Configuration G.edgeSet)}
    (hA : FKLimit.DependsOnCoordinates A F)
    (hsupport : ∀ s : Finset V, T ⊆ (s : Set V) →
      F ⊆ (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges) :
    (μ : Measure (FKLimit.Configuration G.edgeSet)) A =
      ∑' s : Finset V, eventTerm (G := G) hq hp μ T A s := by
  rw [FK.M3.apply_eq_tsum_stratum hq hp T μ (hμfin T hT) hA.measurableSet]
  apply tsum_congr
  intro s
  by_cases hTs : T ⊆ (s : Set V)
  · rw [eventTerm, dif_pos hTs]
    exact FK.M3.stratum_apply_eq hq hp s hTs μ (hμ s) (hA.mono (hsupport s hTs))
  · have hempty : A ∩ {ω : FKLimit.Configuration G.edgeSet |
        FK.RandomClosedBoundary.region G ω T = (s : Set V)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      apply hTs
      rw [← hω.2]
      exact subset_region (G := G) (ω := ω) T
    rw [eventTerm, dif_neg hTs, hempty, measure_empty]

/-- Real-valued form of the exact event expansion. -/
theorem measureReal_eq_tsum_eventTerm_toReal {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {T : Set V} (hT : T.Finite)
    (μ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    {F : Finset G.edgeSet} {A : Set (FKLimit.Configuration G.edgeSet)}
    (hA : FKLimit.DependsOnCoordinates A F)
    (hsupport : ∀ s : Finset V, T ⊆ (s : Set V) →
      F ⊆ (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges) :
    (μ : Measure (FKLimit.Configuration G.edgeSet)).real A =
      ∑' s : Finset V, (eventTerm (G := G) hq hp μ T A s).toReal := by
  rw [Measure.real_def, measure_eq_tsum_eventTerm (G := G) hq hp hT μ hμ hμfin hA hsupport,
    ENNReal.tsum_toReal_eq]
  exact fun s => eventTerm_ne_top (G := G) hq hp μ T A s

/-- The full lower stratum series, after `toReal`, is one. -/
theorem tsum_fullTerm_toReal_eq_one {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {T : Set V} (hT : T.Finite)
    (μ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ) :
    ∑' s : Finset V, (stratumTerm (G := G) hq hp μ T s).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun s => fullTerm_ne_top (G := G) hq hp μ T s),
    tsum_stratumTerm_eq_one (G := G) hq hp μ hμ hμfin hT, ENNReal.toReal_one]

/-- The full upper stratum series, after `toReal`, is at most one. -/
theorem tsum_fullTerm_toReal_le_one {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {T : Set V} (hT : T.Finite)
    (μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hdom : FKLimit.StochasticallyDominates ρ μ) :
    ∑' s : Finset V, (stratumTerm (G := G) hq hp ρ T s).toReal ≤ 1 := by
  have hle := tsum_fullTerm_le_one_of_stochasticallyDominates (G := G) hq hp
    μ ρ hμ hμfin hdom hT
  have htop : (∑' s : Finset V, stratumTerm (G := G) hq hp ρ T s) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hle
  rw [← ENNReal.tsum_toReal_eq (fun s => fullTerm_ne_top (G := G) hq hp ρ T s)]
  simpa using ENNReal.toReal_mono (by simp) hle

/-- Summability of a full lower or upper real stratum series. -/
theorem summable_fullTerm_toReal {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (T : Set V)
    (htop : (∑' s : Finset V, stratumTerm (G := G) hq hp μ T s) ≠ ∞) :
    Summable (fun s : Finset V => (stratumTerm (G := G) hq hp μ T s).toReal) :=
  ENNReal.summable_toReal htop

/-- Event terms are summable by comparison with their full connection terms. -/
theorem summable_eventTerm_toReal {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (T : Set V) (A : Set (FKLimit.Configuration G.edgeSet))
    (htop : (∑' s : Finset V, stratumTerm (G := G) hq hp μ T s) ≠ ∞) :
    Summable (fun s : Finset V => (eventTerm (G := G) hq hp μ T A s).toReal) := by
  apply Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
    (fun s => ENNReal.toReal_mono (fullTerm_ne_top (G := G) hq hp μ T s)
      (eventTerm_le_fullTerm (G := G) hq hp μ T A s))
  exact summable_fullTerm_toReal (G := G) hq hp μ T htop

/-- On each stratum, the event-mass gap between a lower DLR law and an upper
law is bounded by the corresponding full connection-mass gap. -/
theorem eventTerm_toReal_gap_le_fullTerm_toReal_gap
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet)}
    (hdom : FKLimit.StochasticallyDominates ρ μ)
    (T : Set V) (A : Set (FKLimit.Configuration G.edgeSet)) (s : Finset V) :
    (eventTerm (G := G) hq hp μ T A s).toReal -
        (eventTerm (G := G) hq hp ρ T A s).toReal ≤
      (stratumTerm (G := G) hq hp μ T s).toReal -
        (stratumTerm (G := G) hq hp ρ T s).toReal := by
  by_cases hTs : T ⊆ (s : Set V)
  · simp only [eventTerm, stratumTerm, dif_pos hTs]
    have hfront : frontierMass ρ s ≤ frontierMass μ s :=
      frontierMass_le_of_stochasticallyDominates hdom s
    have hfrontReal : (frontierMass ρ s).toReal ≤ (frontierMass μ s).toReal :=
      ENNReal.toReal_mono (frontierMass_ne_top μ s) hfront
    have hfree : (eventFreeMass (G := G) hq hp T A s).toReal ≤
        (fullFreeMass (G := G) hq hp T s).toReal :=
      ENNReal.toReal_mono (fullFreeMass_ne_top (G := G) hq hp T s)
        (eventFreeMass_le_fullFreeMass (G := G) hq hp T A s)
    simp only [ENNReal.toReal_mul]
    calc
      (frontierMass μ s).toReal * (eventFreeMass (G := G) hq hp T A s).toReal -
          (frontierMass ρ s).toReal * (eventFreeMass (G := G) hq hp T A s).toReal =
        ((frontierMass μ s).toReal - (frontierMass ρ s).toReal) *
          (eventFreeMass (G := G) hq hp T A s).toReal := by ring
      _ ≤ ((frontierMass μ s).toReal - (frontierMass ρ s).toReal) *
          (fullFreeMass (G := G) hq hp T s).toReal :=
        mul_le_mul_of_nonneg_left hfree (sub_nonneg.mpr hfrontReal)
      _ = (frontierMass μ s).toReal * (fullFreeMass (G := G) hq hp T s).toReal -
          (frontierMass ρ s).toReal * (fullFreeMass (G := G) hq hp T s).toReal := by ring
  · simp [eventTerm, stratumTerm, hTs]


/-- The numerical mass missing from an arbitrary upper law's full stratum
series at base `T`. Under one-sided domination it is nonnegative and at most
one, by `tsum_fullTerm_toReal_le_one`. -/
noncomputable def totalDefect {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (T : Set V) : ℝ :=
  1 - (∑' s : Finset V, stratumTerm (G := G) hq hp ρ T s).toReal

/-- One-sided domination makes the defect nonnegative. -/
theorem totalDefect_nonneg {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {T : Set V} (hT : T.Finite)
    (μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hdom : FKLimit.StochasticallyDominates ρ μ) :
    0 ≤ totalDefect (G := G) hq hp ρ T := by
  unfold totalDefect
  rw [ENNReal.tsum_toReal_eq (fun s => fullTerm_ne_top (G := G) hq hp ρ T s)]
  exact sub_nonneg.mpr
    (tsum_fullTerm_toReal_le_one (G := G) hq hp hT μ ρ hμ hμfin hdom)

/-- The full upper total is finite whenever the upper law dominates one
finite-region canonical DLR law. -/
theorem tsum_fullTerm_ne_top_of_stochasticallyDominates
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    {T : Set V} (hT : T.Finite)
    (μ ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hdom : FKLimit.StochasticallyDominates ρ μ) :
    (∑' s : Finset V, stratumTerm (G := G) hq hp ρ T s) ≠ ∞ := by
  exact ne_top_of_le_ne_top ENNReal.one_ne_top
    (tsum_fullTerm_le_one_of_stochasticallyDominates (G := G) hq hp
      μ ρ hμ hμfin hdom hT)

/-- **Quantitative common-upper replacement.** The defect of one arbitrary
common upper law bounds the disagreement of every two finite-region canonical
DLR laws below it on every cylinder covered by the same base. Neither the
upper law nor its conditional kernels are required to be DLR. -/
theorem abs_measureReal_sub_le_totalDefect
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ ν ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hν : CanonicalRegionDLR (G := G) hq hp ν)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hνfin : FiniteRegionOnFiniteBases (G := G) ν)
    (hρμ : FKLimit.StochasticallyDominates ρ μ)
    (hρν : FKLimit.StochasticallyDominates ρ ν)
    {T : Set V} (hT : T.Finite)
    {F : Finset G.edgeSet} {A : Set (FKLimit.Configuration G.edgeSet)}
    (hA : FKLimit.DependsOnCoordinates A F)
    (hsupport : ∀ s : Finset V, T ⊆ (s : Set V) →
      F ⊆ (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges) :
    |(μ : Measure (FKLimit.Configuration G.edgeSet)).real A -
      (ν : Measure (FKLimit.Configuration G.edgeSet)).real A| ≤
        totalDefect (G := G) hq hp ρ T := by
  have hμtop : (∑' s : Finset V, stratumTerm (G := G) hq hp μ T s) ≠ ∞ := by
    rw [tsum_stratumTerm_eq_one (G := G) hq hp μ hμ hμfin hT]
    exact ENNReal.one_ne_top
  have hνtop : (∑' s : Finset V, stratumTerm (G := G) hq hp ν T s) ≠ ∞ := by
    rw [tsum_stratumTerm_eq_one (G := G) hq hp ν hν hνfin hT]
    exact ENNReal.one_ne_top
  have hρtop : (∑' s : Finset V, stratumTerm (G := G) hq hp ρ T s) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (tsum_fullTerm_le_one_of_stochasticallyDominates (G := G) hq hp
        μ ρ hμ hμfin hρμ hT)
  rw [measureReal_eq_tsum_eventTerm_toReal (G := G) hq hp hT μ hμ hμfin hA hsupport,
    measureReal_eq_tsum_eventTerm_toReal (G := G) hq hp hT ν hν hνfin hA hsupport]
  unfold totalDefect
  rw [ENNReal.tsum_toReal_eq (fun s => fullTerm_ne_top (G := G) hq hp ρ T s)]
  refine abs_tsum_sub_tsum_le_of_gap_bound
    (z := fun s : Finset V => (eventTerm (G := G) hq hp ρ T A s).toReal)
    (X := fun s : Finset V => (stratumTerm (G := G) hq hp μ T s).toReal)
    (Y := fun s : Finset V => (stratumTerm (G := G) hq hp ν T s).toReal)
    (Z := fun s : Finset V => (stratumTerm (G := G) hq hp ρ T s).toReal)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    exact ENNReal.toReal_mono (eventTerm_ne_top (G := G) hq hp μ T A s)
      (eventTerm_le_eventTerm_of_stochasticallyDominates (G := G) hq hp hρμ T A s)
  · intro s
    exact ENNReal.toReal_mono (eventTerm_ne_top (G := G) hq hp ν T A s)
      (eventTerm_le_eventTerm_of_stochasticallyDominates (G := G) hq hp hρν T A s)
  · intro s
    exact eventTerm_toReal_gap_le_fullTerm_toReal_gap (G := G) hq hp hρμ T A s
  · intro s
    exact eventTerm_toReal_gap_le_fullTerm_toReal_gap (G := G) hq hp hρν T A s
  · exact summable_eventTerm_toReal (G := G) hq hp μ T A hμtop
  · exact summable_eventTerm_toReal (G := G) hq hp ν T A hνtop
  · exact summable_eventTerm_toReal (G := G) hq hp ρ T A hρtop
  · exact summable_fullTerm_toReal (G := G) hq hp μ T hμtop
  · exact summable_fullTerm_toReal (G := G) hq hp ν T hνtop
  · exact summable_fullTerm_toReal (G := G) hq hp ρ T hρtop
  · exact tsum_fullTerm_toReal_eq_one (G := G) hq hp hT μ hμ hμfin
  · exact tsum_fullTerm_toReal_eq_one (G := G) hq hp hT ν hν hνfin


/-- **Approximate upper replacement at one base.**  A sequence of common upper
laws whose defects tend to zero identifies the lower laws on each cylinder
covered by that base.  The upper laws need not be DLR and no defect is assumed
to vanish at a finite index. -/
theorem measureReal_eq_of_tendsto_totalDefect
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ ν : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (ρ : ℕ → ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hν : CanonicalRegionDLR (G := G) hq hp ν)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hνfin : FiniteRegionOnFiniteBases (G := G) ν)
    (hρμ : ∀ n, FKLimit.StochasticallyDominates (ρ n) μ)
    (hρν : ∀ n, FKLimit.StochasticallyDominates (ρ n) ν)
    {T : Set V} (hT : T.Finite)
    (hlim : Tendsto (fun n => totalDefect (G := G) hq hp (ρ n) T) atTop (𝓝 0))
    {F : Finset G.edgeSet} {A : Set (FKLimit.Configuration G.edgeSet)}
    (hA : FKLimit.DependsOnCoordinates A F)
    (hsupport : ∀ s : Finset V, T ⊆ (s : Set V) →
      F ⊆ (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges) :
    (μ : Measure (FKLimit.Configuration G.edgeSet)).real A =
      (ν : Measure (FKLimit.Configuration G.edgeSet)).real A := by
  have hbound : Tendsto
      (fun _ : ℕ => |(μ : Measure (FKLimit.Configuration G.edgeSet)).real A -
        (ν : Measure (FKLimit.Configuration G.edgeSet)).real A|) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _) (fun n =>
      abs_measureReal_sub_le_totalDefect (G := G) hq hp μ ν (ρ n) hμ hν
        hμfin hνfin (hρμ n) (hρν n) hT hA hsupport) hlim
  have hz : |(μ : Measure (FKLimit.Configuration G.edgeSet)).real A -
      (ν : Measure (FKLimit.Configuration G.edgeSet)).real A| = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hbound
  exact sub_eq_zero.mp (abs_eq_zero.mp hz)

/-- Zero defect at a base identifies the two lower laws on every cylinder
whose coordinates are enclosed by all regions containing that base. -/
theorem measureReal_eq_of_totalDefect_eq_zero
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ ν ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hν : CanonicalRegionDLR (G := G) hq hp ν)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hνfin : FiniteRegionOnFiniteBases (G := G) ν)
    (hρμ : FKLimit.StochasticallyDominates ρ μ)
    (hρν : FKLimit.StochasticallyDominates ρ ν)
    {T : Set V} (hT : T.Finite) (hzero : totalDefect (G := G) hq hp ρ T = 0)
    {F : Finset G.edgeSet} {A : Set (FKLimit.Configuration G.edgeSet)}
    (hA : FKLimit.DependsOnCoordinates A F)
    (hsupport : ∀ s : Finset V, T ⊆ (s : Set V) →
      F ⊆ (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges) :
    (μ : Measure (FKLimit.Configuration G.edgeSet)).real A =
      (ν : Measure (FKLimit.Configuration G.edgeSet)).real A := by
  have hbound := abs_measureReal_sub_le_totalDefect (G := G) hq hp μ ν ρ hμ hν
    hμfin hνfin hρμ hρν hT hA hsupport
  rw [hzero] at hbound
  have habs : |(μ : Measure (FKLimit.Configuration G.edgeSet)).real A -
      (ν : Measure (FKLimit.Configuration G.edgeSet)).real A| = 0 :=
    le_antisymm hbound (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp habs)

/-- Zero defect at every finite base gives equality of the two canonical
region-DLR laws. -/
theorem eq_of_totalDefect_eq_zero
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ ν ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    (hν : CanonicalRegionDLR (G := G) hq hp ν)
    (hμfin : FiniteRegionOnFiniteBases (G := G) μ)
    (hνfin : FiniteRegionOnFiniteBases (G := G) ν)
    (hρμ : FKLimit.StochasticallyDominates ρ μ)
    (hρν : FKLimit.StochasticallyDominates ρ ν)
    (hzero : ∀ (T : Set V), T.Finite → totalDefect (G := G) hq hp ρ T = 0) : μ = ν := by
  refine ProbabilityMeasure.toMeasure_injective
    (FK.InfiniteVolume.measure_eq_of_forall_real_dependsOn (fun F A hA => ?_))
  set T : Set V := {x : V | ∃ e ∈ F, x ∈ (e.1 : Sym2 V)} with hTdef
  have hTfin : T.Finite := by
    refine Set.Finite.subset (F.finite_toSet.biUnion fun e _ => FK.M3.finite_mem_sym2 (V := V) e.1) ?_
    rintro x ⟨e, he, hx⟩
    exact Set.mem_biUnion he hx
  have hFsub : ∀ e ∈ F, e ∈ interiorEdgeSet G T := by
    intro e he
    rw [mem_interiorEdgeSet_iff]
    exact fun x hx => ⟨e, he, hx⟩
  have hsupport : ∀ s : Finset V, T ⊆ (s : Set V) →
      F ⊆ (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges := by
    intro s hTs e he
    rw [mem_regionBox_edges_iff, mem_interiorEdgeSet_iff]
    exact fun x hx => hTs (hFsub e he x hx)
  exact measureReal_eq_of_totalDefect_eq_zero (G := G) hq hp μ ν ρ hμ hν
    hμfin hνfin hρμ hρν hTfin (hzero T hTfin) hA hsupport

/-- Geometric source-DLR form of the zero-defect uniqueness criterion. -/
theorem eq_of_sourceDLR_of_totalDefect_eq_zero
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (Φ : SourceConvention G hq hp) (hΦ : IsSourceGeometry Φ)
    (μ ν ρ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : μ ∈ SourceDLRMeasures Φ) (hν : ν ∈ SourceDLRMeasures Φ)
    (hμnp : ∀ᵐ ω ∂(μ : Measure (FKLimit.Configuration G.edgeSet)),
      ω ∈ FK.NonPercolating G)
    (hνnp : ∀ᵐ ω ∂(ν : Measure (FKLimit.Configuration G.edgeSet)),
      ω ∈ FK.NonPercolating G)
    (hρμ : FKLimit.StochasticallyDominates ρ μ)
    (hρν : FKLimit.StochasticallyDominates ρ ν)
    (hzero : ∀ (T : Set V), T.Finite → totalDefect (G := G) hq hp ρ T = 0) : μ = ν := by
  apply eq_of_totalDefect_eq_zero (G := G) hq hp μ ν ρ
  · exact canonicalRegionDLR_of_sourceDLR_of_ae_nonPercolating hq hp Φ hΦ μ hμ hμnp
  · exact canonicalRegionDLR_of_sourceDLR_of_ae_nonPercolating hq hp Φ hΦ ν hν hνnp
  · exact finiteRegionOnFiniteBases_of_ae_nonPercolating μ hμnp
  · exact finiteRegionOnFiniteBases_of_ae_nonPercolating ν hνnp
  · exact hρμ
  · exact hρν
  · exact hzero

end FK.ArbitraryFrontierDefect

#print axioms FKLimit.JointStoppedKernel.measureReal_jointCylinder_eq_of_stoppedCondExp_eq_at
#print axioms FKLimit.JointStoppedKernel.probabilityMeasure_eq_of_selectiveJointStoppedAgreement
#print axioms FK.ArbitraryFrontierDefect.abs_tsum_sub_tsum_le_of_gap_bound
#print axioms FK.ArbitraryFrontierDefect.frontierMass
#print axioms FK.ArbitraryFrontierDefect.eventFreeMass
#print axioms FK.ArbitraryFrontierDefect.fullFreeMass
#print axioms FK.ArbitraryFrontierDefect.eventTerm
#print axioms FK.ArbitraryFrontierDefect.frontierMass_le_of_stochasticallyDominates
#print axioms FK.ArbitraryFrontierDefect.frontierMass_ne_top
#print axioms FK.ArbitraryFrontierDefect.eventFreeMass_ne_top
#print axioms FK.ArbitraryFrontierDefect.fullFreeMass_ne_top
#print axioms FK.ArbitraryFrontierDefect.eventFreeMass_le_fullFreeMass
#print axioms FK.ArbitraryFrontierDefect.eventTerm_ne_top
#print axioms FK.ArbitraryFrontierDefect.fullTerm_ne_top
#print axioms FK.ArbitraryFrontierDefect.eventTerm_le_fullTerm
#print axioms FK.ArbitraryFrontierDefect.eventTerm_le_eventTerm_of_stochasticallyDominates
#print axioms FK.ArbitraryFrontierDefect.fullTerm_le_fullTerm_of_stochasticallyDominates
#print axioms FK.ArbitraryFrontierDefect.tsum_fullTerm_le_one_of_stochasticallyDominates
#print axioms FK.ArbitraryFrontierDefect.measure_eq_tsum_eventTerm
#print axioms FK.ArbitraryFrontierDefect.measureReal_eq_tsum_eventTerm_toReal
#print axioms FK.ArbitraryFrontierDefect.tsum_fullTerm_toReal_eq_one
#print axioms FK.ArbitraryFrontierDefect.tsum_fullTerm_toReal_le_one
#print axioms FK.ArbitraryFrontierDefect.summable_fullTerm_toReal
#print axioms FK.ArbitraryFrontierDefect.summable_eventTerm_toReal
#print axioms FK.ArbitraryFrontierDefect.eventTerm_toReal_gap_le_fullTerm_toReal_gap
#print axioms FK.ArbitraryFrontierDefect.totalDefect
#print axioms FK.ArbitraryFrontierDefect.totalDefect_nonneg
#print axioms FK.ArbitraryFrontierDefect.tsum_fullTerm_ne_top_of_stochasticallyDominates
#print axioms FK.ArbitraryFrontierDefect.abs_measureReal_sub_le_totalDefect
#print axioms FK.ArbitraryFrontierDefect.measureReal_eq_of_tendsto_totalDefect
#print axioms FK.ArbitraryFrontierDefect.measureReal_eq_of_totalDefect_eq_zero
#print axioms FK.ArbitraryFrontierDefect.eq_of_totalDefect_eq_zero
#print axioms FK.ArbitraryFrontierDefect.eq_of_sourceDLR_of_totalDefect_eq_zero
