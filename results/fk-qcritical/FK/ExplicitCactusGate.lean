import FK.CactusEnhancedUniqueness

/-!
# An explicit positive-rate gate in the enhanced cactus window

The existential cactus source window is instantiated at a completely explicit
pair `(q,p)`.  The ordinary upper (prime) rate is strictly above the critical
homogeneous cactus rate, while the exact cycle decrement on every direct bond
makes the effective triangle rate strictly subcritical.  Consequently the
actual source FK family is nonpercolating at this pair.  No uniqueness claim is
made here.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2 BigOperators

namespace FK.CactusExplicitGate

open CurvatureVariance.Infra.Percolation
open Ultra V
open Ultra.TriangleCactus
open FK.SourceWindow FK.AGShift
open FK.SourceUniqueness FK.SourceRegions
open FK.InfiniteVolume FK.InfiniteVolume.ConventionTransport

noncomputable section

/-- The explicit FK cluster parameter. -/
def gateQ : NNReal := 1 / 2

/-- The explicit original FK edge parameter. -/
def gateP : NNReal := 43 / 357

/-- Its exact prime rate `p / (p + q * (1-p))`. -/
def gatePrime : unitInterval := ⟨43 / 200, by norm_num, by norm_num⟩

/-- The exact cycle decrement, `(p' - p) * p^2`. -/
def gateEpsilon : unitInterval :=
  ⟨12482599 / 9099858600, by norm_num, by norm_num⟩

lemma gateQ_pos : 0 < gateQ := by norm_num [gateQ]
lemma gateQ_lt_one : gateQ < 1 := by norm_num [gateQ]
lemma gateP_pos : 0 < gateP := by norm_num [gateP]
lemma gateP_lt_one : gateP < 1 := by norm_num [gateP]
lemma gateP_le_one : gateP ≤ 1 := gateP_lt_one.le

lemma gate_fkPrime :
    FK.Enhancement.fkPrime (gateP : ℝ) (gateQ : ℝ) = (gatePrime : ℝ) := by
  norm_num [FK.Enhancement.fkPrime, gateP, gateQ, gatePrime]

lemma gate_prime_lt : (gateP : ℝ) < (gatePrime : ℝ) := by
  norm_num [gateP, gatePrime]

lemma gate_epsilon_le_prime : (gateEpsilon : ℝ) ≤ (gatePrime : ℝ) := by
  norm_num [gateEpsilon, gatePrime]

/-- The length-three cycle enhancement evaluates to the displayed rational. -/
lemma gate_pathEnhancement :
    FK.Enhancement.pathEnhancement (gateP : ℝ) (gateQ : ℝ) 2 =
      (gateEpsilon : ℝ) := by
  rw [FK.Enhancement.pathEnhancement, gate_fkPrime]
  rw [abs_of_pos (sub_pos.mpr gate_prime_lt), min_eq_left gate_prime_lt.le]
  norm_num [gateP, gatePrime, gateEpsilon]

/-- The explicit prime rate is genuinely above the ordinary critical rate. -/
lemma pc0_lt_gatePrime : (pc0 : ℝ) < (gatePrime : ℝ) := by
  by_contra hnot
  have hle : (gatePrime : ℝ) ≤ (pc0 : ℝ) := le_of_not_gt hnot
  rcases hle.eq_or_lt with heq | hlt
  · have h := tri_pc0
    rw [← heq] at h
    norm_num [tri, gatePrime] at h
  · have h := tri_strict_of_lt (x := (gatePrime : ℝ)) (y := (pc0 : ℝ))
      (by norm_num [gatePrime]) hlt pc0_lt_one.le
    rw [tri_pc0] at h
    norm_num [tri, gatePrime] at h

/-- The exact effective rate after the direct-bond decrement. -/
lemma gate_effectiveRate_value :
    (effectiveRate (penaltyRates gatePrime gateEpsilon) : ℝ) =
      8425063573 / 33703180000 := by
  rw [effectiveRate_penalty gatePrime gateEpsilon gate_epsilon_le_prime]
  norm_num [gatePrime, gateEpsilon]

/-- After the direct-bond decrement, the exact effective triangle rate is
still strictly below its critical value one quarter. -/
lemma gate_effectiveRate_lt_quarter :
    (effectiveRate (penaltyRates gatePrime gateEpsilon) : ℝ) < 1 / 4 := by
  rw [gate_effectiveRate_value]
  norm_num

/-- The whole literal upper weights on the triangle cactus are exactly the
homogeneous prime law with the direct bond decremented by `gateEpsilon`.
This is a pointwise finite-device identity, not just an event bound. -/
lemma gate_upperWeights_eq_penaltyProfile (Sstar : Set graph.edgeSet) (Delta : ℕ) :
    FK.Phases.upperWeights Sstar (Set.range baseEdge) (Delta - 1) (3 - 1)
      (by positivity : 0 ≤ (gateP : ℝ)) (by exact_mod_cast gateP_le_one)
      (by exact_mod_cast gateQ_pos) =
    profile (penaltyRates gatePrime gateEpsilon) := by
  have hbranch : (gateP : ℝ) ≤
      FK.Enhancement.fkPrime (gateP : ℝ) (gateQ : ℝ) := by
    rw [gate_fkPrime]
    exact gate_prime_lt.le
  funext e
  obtain ⟨⟨f, k⟩, rfl⟩ := bond_surjective e
  fin_cases k
  · apply Subtype.ext
    change FK.Phases.upperWeightsReal Sstar (Set.range baseEdge) (Delta - 1) (3 - 1)
      (gateP : ℝ) (gateQ : ℝ) (baseEdge f) =
        (profile (penaltyRates gatePrime gateEpsilon) (baseEdge f) : ℝ)
    rw [FK.Phases.upperWeightsReal_of_le hbranch, profile_baseEdge,
      penaltyRates_zero_coe gatePrime gateEpsilon gate_epsilon_le_prime]
    simp [gate_fkPrime, gate_pathEnhancement]
  · apply Subtype.ext
    change FK.Phases.upperWeightsReal Sstar (Set.range baseEdge) (Delta - 1) (3 - 1)
      (gateP : ℝ) (gateQ : ℝ) (leftSpoke f) =
        (profile (penaltyRates gatePrime gateEpsilon) (leftSpoke f) : ℝ)
    rw [FK.Phases.upperWeightsReal_of_le hbranch, profile_leftSpoke]
    have hnot : leftSpoke f ∉ Set.range baseEdge := by
      rintro ⟨g, hgf⟩
      exact baseEdge_ne_leftSpoke g f hgf
    simp [hnot, gate_fkPrime, penaltyRates]
  · apply Subtype.ext
    change FK.Phases.upperWeightsReal Sstar (Set.range baseEdge) (Delta - 1) (3 - 1)
      (gateP : ℝ) (gateQ : ℝ) (rightSpoke f) =
        (profile (penaltyRates gatePrime gateEpsilon) (rightSpoke f) : ℝ)
    rw [FK.Phases.upperWeightsReal_of_le hbranch, profile_rightSpoke]
    have hnot : rightSpoke f ∉ Set.range baseEdge := by
      rintro ⟨g, hgf⟩
      exact baseEdge_ne_rightSpoke g f hgf
    simp [hnot, gate_fkPrime, penaltyRates]

/-- The literal cactus upper law at the explicit parameters is the exact
three-rate product used in the finite triangle calculation. -/
theorem gate_upperLaw_eq_actualLaw (Sstar : Set graph.edgeSet) (Delta : ℕ) :
    (upperLaw Sstar (Set.range baseEdge) Delta 3 gateQ_pos gateP_le_one :
      Measure (graph.edgeSet → Bool)) =
    actualLaw (penaltyRates gatePrime gateEpsilon) := by
  rw [FK.CactusDeactivation.actualLaw_eq_bernoulliProduct]
  unfold upperLaw
  exact congrArg (fun r : graph.edgeSet → unitInterval =>
    (FKLimit.bernoulliProduct r : Measure (graph.edgeSet → Bool)))
    (gate_upperWeights_eq_penaltyProfile Sstar Delta)

/-- The explicit upper Bernoulli dominant has no infinite open cluster. -/
theorem gate_upperLaw_percolating_eq_zero (Sstar : Set graph.edgeSet) (Delta : ℕ) :
    (upperLaw Sstar (Set.range baseEdge) Delta 3 gateQ_pos gateP_le_one :
      Measure (graph.edgeSet → Bool))
      (FK.EssentialWindow.Percolating graph) = 0 := by
  rw [gate_upperLaw_eq_actualLaw, FK.CactusDeactivation.percolating_eq_actualPerc]
  exact FK.CactusDeactivation.actualLaw_eq_zero_of_actualPr_eq_zero
    ((actualPr_quarter _).1 gate_effectiveRate_lt_quarter)

/-- The canonical source package has cycle length three. -/
lemma cactusSourceDevices_L : cactusSourceDevices.L = 3 := rfl

/-- At the explicit parameters, every actual cactus source weak limit is
nonpercolating, even though its prime rate is above the ordinary critical
rate. -/
theorem gate_cactus_sourceWeakLimits_percolating_eq_zero
    {μ : ProbabilityMeasure (Configuration graph.edgeSet)}
    (hμ : μ ∈ SourceWeakLimits (G := graph) gateQ_pos gateP_le_one) :
    (μ : Measure (graph.edgeSet → Bool))
      (FK.EssentialWindow.Percolating graph) = 0 := by
  have hdom : FKLimit.StochasticallyDominates
      (upperLaw cactusSourceDevices.Sstar cactusSourceDevices.Scycle
        cactusSourceDevices.Delta cactusSourceDevices.L gateQ_pos gateP_le_one) μ :=
    upperLaw_dominates_q_lt_one gateQ_pos gateP_pos gateP_lt_one gateQ_lt_one
      cactusSourceDevices (baseEdge rootTreeEdge) hμ
  apply FK.EssentialWindow.measure_eq_zero_of_stochasticallyDominates hdom
    (FK.EssentialWindow.measurableSet_percolating graph graph_connected)
    (FK.EssentialWindow.isUpperSet_percolating graph)
  rw [cactusSourceDevices_Scycle, cactusSourceDevices_L]
  exact gate_upperLaw_percolating_eq_zero cactusSourceDevices.Sstar
    cactusSourceDevices.Delta

/-- The same explicit Bernoulli product dominates and controls the whole
source family, including geometric source-DLR laws.  The Choquet extension
and source Proposition 1.8(2) used here are the already verified public
results; no extra uniqueness hypothesis is introduced. -/
theorem gate_cactus_sourceFKMeasures_common_dominant :
    let ρ := upperLaw cactusSourceDevices.Sstar cactusSourceDevices.Scycle
      cactusSourceDevices.Delta cactusSourceDevices.L gateQ_pos gateP_le_one
    ∀ μ : ProbabilityMeasure (Configuration graph.edgeSet),
      μ ∈ SourceFKMeasures (G := graph) gateQ_pos gateP_le_one →
        FKLimit.StochasticallyDominates ρ μ ∧
        (∀ᵐ ω ∂(μ : Measure (graph.edgeSet → Bool)),
          ω ∈ FK.NonPercolating graph) ∧
        ∀ Φ : SourceConvention graph gateQ_pos gateP_le_one,
          IsSourceGeometry Φ → μ ∈ SourceDLRMeasures Φ := by
  intro ρ μ hμ
  have hμ0 := hμ
  have hρzero : (ρ : Measure (graph.edgeSet → Bool))
      (FK.EssentialWindow.Percolating graph) = 0 := by
    dsimp only [ρ]
    rw [cactusSourceDevices_Scycle, cactusSourceDevices_L]
    exact gate_upperLaw_percolating_eq_zero cactusSourceDevices.Sstar
      cactusSourceDevices.Delta
  have hρnp : ∀ᵐ ω ∂(ρ : Measure (graph.edgeSet → Bool)),
      ω ∈ FK.NonPercolating graph :=
    (FK.EssentialWindow.ae_nonPercolating_iff_measure_percolating_eq_zero graph
      (ρ : Measure (graph.edgeSet → Bool))).2 hρzero
  have hdomW : ∀ ν : ProbabilityMeasure (Configuration graph.edgeSet),
      ν ∈ SourceWeakLimits (G := graph) gateQ_pos gateP_le_one →
        FKLimit.StochasticallyDominates ρ ν := by
    intro ν hν
    exact upperLaw_dominates_q_lt_one gateQ_pos gateP_pos gateP_lt_one gateQ_lt_one
      cactusSourceDevices (baseEdge rootTreeEdge) hν
  have hdom : FKLimit.StochasticallyDominates ρ μ := by
    rcases hμ with hdlr | hweak
    · obtain ⟨Φ, hΦ, hμΦ⟩ := Set.mem_iUnion.mp hdlr
      let E : VertexExhaustion Vertex :=
        Classical.choice (VertexExhaustion.exists_vertexExhaustion (V := Vertex))
      exact stochasticallyDominates_sourceDLR_of_sourceWeakLimits
        gateQ_pos gateP_le_one E Φ hΦ ρ hdomW hμΦ
    · exact hdomW μ hweak
  have hnp : ∀ᵐ ω ∂(μ : Measure (graph.edgeSet → Bool)),
      ω ∈ FK.NonPercolating graph :=
    FKLimit.ae_nonPercolating_of_stochasticallyDominates graph hdom hρnp
  refine ⟨hdom, hnp, ?_⟩
  intro Φ hΦ
  exact mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_nonpercolating
    graph_connected (Sum.inl V.root) gateQ_pos gateP_le_one Φ hΦ hμ0 hnp

/-- The explicit upper endpoint of the original-parameter interval. -/
def intervalPUpper : NNReal := 21501 / 178499

/-- The corresponding upper endpoint of the prime-rate interval. -/
def intervalPrimeUpper : unitInterval :=
  ⟨21501 / 100000, by norm_num, by norm_num⟩

/-- An explicit nonempty interval of original FK parameters. -/
def IntervalParameter (p : NNReal) : Prop := gateP ≤ p ∧ p ≤ intervalPUpper

lemma intervalPUpper_lt_one : intervalPUpper < 1 := by
  norm_num [intervalPUpper]

lemma intervalParameter_pos {p : NNReal} (hp : IntervalParameter p) : 0 < p :=
  gateP_pos.trans_le hp.1

lemma intervalParameter_lt_one {p : NNReal} (hp : IntervalParameter p) : p < 1 :=
  hp.2.trans_lt intervalPUpper_lt_one

lemma intervalParameter_self : IntervalParameter gateP :=
  ⟨le_rfl, by
    rw [← NNReal.coe_le_coe]
    norm_num [gateP, intervalPUpper]⟩

lemma fkPrime_half {x : ℝ} (hx : 0 ≤ x) :
    FK.Enhancement.fkPrime x (1 / 2) = 2 * x / (1 + x) := by
  have hden : 1 + x ≠ 0 := by linarith
  have hden' : x + (1 / 2) * (1 - x) ≠ 0 := by
    apply ne_of_gt
    nlinarith
  unfold FK.Enhancement.fkPrime
  rw [div_eq_div_iff hden' hden]
  ring

lemma fkPrime_half_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    FK.Enhancement.fkPrime x (1 / 2) ≤
      FK.Enhancement.fkPrime y (1 / 2) := by
  have hy : 0 ≤ y := hx.trans hxy
  rw [fkPrime_half hx, fkPrime_half hy]
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith

lemma fkPrime_half_gap {x : ℝ} (hx : 0 ≤ x) :
    FK.Enhancement.fkPrime x (1 / 2) - x = x * (1 - x) / (1 + x) := by
  rw [fkPrime_half hx]
  have hden : 1 + x ≠ 0 := by linarith
  field_simp
  ring

/-- Monotonicity of the FK gap in the small explicit parameter range. -/
lemma fkPrime_half_gap_mono {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 4) :
    x * (1 - x) / (1 + x) ≤ y * (1 - y) / (1 + y) := by
  have hy0 : 0 ≤ y := hx.trans hxy
  have hxyprod : x * y ≤ 1 / 16 := by
    have hxx : x * y ≤ y * y := mul_le_mul_of_nonneg_right hxy hy0
    have hyy : y * y ≤ 1 / 16 := by
      nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hy)]
    exact hxx.trans hyy
  have hfac : 0 ≤ 1 - x * y - x - y := by
    have hsum : x + y ≤ 1 / 2 := by linarith
    linarith
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  have hid : y * (1 - y) * (1 + x) - x * (1 - x) * (1 + y) =
      (y - x) * (1 - x * y - x - y) := by ring
  have hprod : 0 ≤ (y - x) * (1 - x * y - x - y) :=
    mul_nonneg (sub_nonneg.mpr hxy) hfac
  nlinarith

lemma interval_epsilon_le_primeUpper :
    (gateEpsilon : ℝ) ≤ (intervalPrimeUpper : ℝ) := by
  norm_num [gateEpsilon, intervalPrimeUpper]

/-- The fixed three-rate comparator at the upper interval endpoint remains
strictly subcritical. -/
lemma interval_effectiveRate_lt_quarter :
    (effectiveRate (penaltyRates intervalPrimeUpper gateEpsilon) : ℝ) < 1 / 4 := by
  rw [effectiveRate_penalty intervalPrimeUpper gateEpsilon
    interval_epsilon_le_primeUpper]
  norm_num [intervalPrimeUpper, gateEpsilon]

/-- Exact comparison of every literal upper law in the explicit original-p
interval to one fixed subcritical three-rate product. -/
lemma interval_upperWeights_le_penaltyProfile
    {p : NNReal} (hp : IntervalParameter p)
    (Sstar : Set graph.edgeSet) (Delta : ℕ) :
    FK.Phases.upperWeights Sstar (Set.range baseEdge) (Delta - 1) (3 - 1)
      (by positivity : 0 ≤ (p : ℝ))
      (by exact_mod_cast (intervalParameter_lt_one hp).le)
      (by exact_mod_cast gateQ_pos) ≤
    profile (penaltyRates intervalPrimeUpper gateEpsilon) := by
  have hp0 : 0 < p := intervalParameter_pos hp
  have hp1 : p < 1 := intervalParameter_lt_one hp
  have hpR0 : 0 ≤ (p : ℝ) := by positivity
  have hpR1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp1.le
  have hpQ : (gateQ : ℝ) = 1 / 2 := by norm_num [gateQ]
  have hpr : (p : ℝ) < FK.Enhancement.fkPrime (p : ℝ) (gateQ : ℝ) := by
    rw [hpQ]
    have hden : 0 < 1 + (p : ℝ) := by positivity
    have hgap : 0 < (p : ℝ) * (1 - (p : ℝ)) / (1 + (p : ℝ)) := by
      apply div_pos _ hden
      exact mul_pos (by exact_mod_cast hp0) (by linarith)
    have heq := fkPrime_half_gap (x := (p : ℝ)) hpR0
    linarith
  have hpr_le : (p : ℝ) ≤ FK.Enhancement.fkPrime (p : ℝ) (gateQ : ℝ) := hpr.le
  have hpQuarter : (p : ℝ) ≤ 1 / 4 := by
    have h := hp.2
    rw [← NNReal.coe_le_coe] at h
    have hu : (intervalPUpper : ℝ) < 1 / 4 := by norm_num [intervalPUpper]
    exact h.trans hu.le
  have hgap : (gatePrime : ℝ) - (gateP : ℝ) ≤
      FK.Enhancement.fkPrime (p : ℝ) (gateQ : ℝ) - (p : ℝ) := by
    rw [← gate_fkPrime, hpQ, fkPrime_half_gap hpR0,
      fkPrime_half_gap (by positivity : 0 ≤ (gateP : ℝ))]
    exact fkPrime_half_gap_mono (by positivity : 0 ≤ (gateP : ℝ)) hp.1 hpQuarter
  have hsq : (gateP : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by
    have h := hp.1
    rw [← NNReal.coe_le_coe] at h
    nlinarith [unitInterval.nonneg gatePrime]
  have hgap0 : 0 ≤ (gatePrime : ℝ) - (gateP : ℝ) := sub_nonneg.mpr gate_prime_lt.le
  have heps : (gateEpsilon : ℝ) ≤
      |(FK.Enhancement.fkPrime (p : ℝ) (gateQ : ℝ) - (p : ℝ))| *
        min (p : ℝ) (FK.Enhancement.fkPrime (p : ℝ) (gateQ : ℝ)) ^ 2 := by
    rw [abs_of_pos (sub_pos.mpr hpr), min_eq_left hpr_le]
    rw [← gate_pathEnhancement, FK.Enhancement.pathEnhancement, gate_fkPrime,
      abs_of_pos (sub_pos.mpr gate_prime_lt), min_eq_left gate_prime_lt.le]
    exact mul_le_mul hgap hsq (sq_nonneg _) (sub_nonneg.mpr hpr_le)
  have hprUpper : FK.Enhancement.fkPrime (p : ℝ) (gateQ : ℝ) ≤
      (intervalPrimeUpper : ℝ) := by
    rw [hpQ]
    have hmono := fkPrime_half_mono (x := (p : ℝ)) (y := (intervalPUpper : ℝ))
      hpR0 (by exact_mod_cast hp.2)
    have hupper : (2 * (intervalPUpper : ℝ) / (1 + (intervalPUpper : ℝ))) =
        (intervalPrimeUpper : ℝ) := by
      norm_num [intervalPUpper, intervalPrimeUpper]
    calc
      FK.Enhancement.fkPrime (p : ℝ) (1 / 2) ≤
          FK.Enhancement.fkPrime (intervalPUpper : ℝ) (1 / 2) := hmono
      _ = 2 * (intervalPUpper : ℝ) / (1 + (intervalPUpper : ℝ)) :=
        fkPrime_half (by positivity)
      _ = (intervalPrimeUpper : ℝ) := hupper
  intro e
  obtain ⟨⟨f, k⟩, rfl⟩ := bond_surjective e
  fin_cases k
  · rw [Subtype.mk_le_mk]
    change FK.Phases.upperWeightsReal Sstar (Set.range baseEdge) (Delta - 1) (3 - 1)
      (p : ℝ) (gateQ : ℝ) (baseEdge f) ≤
        (profile (penaltyRates intervalPrimeUpper gateEpsilon) (baseEdge f) : ℝ)
    rw [FK.Phases.upperWeightsReal_of_le hpr_le, profile_baseEdge,
      penaltyRates_zero_coe intervalPrimeUpper gateEpsilon interval_epsilon_le_primeUpper]
    simp only [Set.mem_range_self, if_pos, FK.Enhancement.pathEnhancement]
    norm_num only [Nat.reduceSub]
    linarith
  · rw [Subtype.mk_le_mk]
    change FK.Phases.upperWeightsReal Sstar (Set.range baseEdge) (Delta - 1) (3 - 1)
      (p : ℝ) (gateQ : ℝ) (leftSpoke f) ≤
        (profile (penaltyRates intervalPrimeUpper gateEpsilon) (leftSpoke f) : ℝ)
    rw [FK.Phases.upperWeightsReal_of_le hpr_le, profile_leftSpoke]
    have hnot : leftSpoke f ∉ Set.range baseEdge := by
      rintro ⟨g, hgf⟩
      exact baseEdge_ne_leftSpoke g f hgf
    simp [hnot, penaltyRates]
    exact hprUpper
  · rw [Subtype.mk_le_mk]
    change FK.Phases.upperWeightsReal Sstar (Set.range baseEdge) (Delta - 1) (3 - 1)
      (p : ℝ) (gateQ : ℝ) (rightSpoke f) ≤
        (profile (penaltyRates intervalPrimeUpper gateEpsilon) (rightSpoke f) : ℝ)
    rw [FK.Phases.upperWeightsReal_of_le hpr_le, profile_rightSpoke]
    have hnot : rightSpoke f ∉ Set.range baseEdge := by
      rintro ⟨g, hgf⟩
      exact baseEdge_ne_rightSpoke g f hgf
    simp [hnot, penaltyRates]
    exact hprUpper

lemma gateP_lt_intervalPUpper : gateP < intervalPUpper := by
  rw [← NNReal.coe_lt_coe]
  norm_num [gateP, intervalPUpper]

lemma intervalParameter_upper : IntervalParameter intervalPUpper :=
  ⟨gateP_lt_intervalPUpper.le, le_rfl⟩

/-- Every prime rate in the explicit interval is strictly above ordinary
criticality; the interval theorem below is therefore an enhanced-phase
statement, not a repetition of the closed ordinary subcritical comparison. -/
lemma pc0_lt_prime_of_interval {p : NNReal} (hp : IntervalParameter p) :
    (pc0 : ℝ) < FK.Enhancement.fkPrime (p : ℝ) (gateQ : ℝ) := by
  rw [show (gateQ : ℝ) = 1 / 2 by norm_num [gateQ]]
  calc
    (pc0 : ℝ) < (gatePrime : ℝ) := pc0_lt_gatePrime
    _ = FK.Enhancement.fkPrime (gateP : ℝ) (1 / 2) := by
      rw [← show (gateQ : ℝ) = 1 / 2 by norm_num [gateQ], ← gate_fkPrime]
    _ ≤ FK.Enhancement.fkPrime (p : ℝ) (1 / 2) := by
      apply fkPrime_half_mono (by positivity)
      exact_mod_cast hp.1

/-- One fixed ordinary subcritical product dominates the upper enhanced law
at every parameter in the explicit interval.  Hence all these upper laws have
zero percolation probability. -/
theorem interval_upperLaw_percolating_eq_zero
    {p : NNReal} (hp : IntervalParameter p)
    (Sstar : Set graph.edgeSet) (Delta : ℕ) :
    (upperLaw Sstar (Set.range baseEdge) Delta 3 gateQ_pos
      (intervalParameter_lt_one hp).le : Measure (graph.edgeSet → Bool))
      (FK.EssentialWindow.Percolating graph) = 0 := by
  have hdom := FK.EssentialWindow.stochasticallyDominates_bernoulliProduct_of_le
    (interval_upperWeights_le_penaltyProfile hp Sstar Delta)
  have hzero : (FKLimit.bernoulliProduct
      (profile (penaltyRates intervalPrimeUpper gateEpsilon)) :
      Measure (graph.edgeSet → Bool)) (FK.EssentialWindow.Percolating graph) = 0 := by
    rw [← FK.CactusDeactivation.actualLaw_eq_bernoulliProduct,
      FK.CactusDeactivation.percolating_eq_actualPerc]
    exact FK.CactusDeactivation.actualLaw_eq_zero_of_actualPr_eq_zero
      ((actualPr_quarter _).1 interval_effectiveRate_lt_quarter)
  exact FK.EssentialWindow.measure_eq_zero_of_stochasticallyDominates hdom
    (FK.EssentialWindow.measurableSet_percolating graph graph_connected)
    (FK.EssentialWindow.isUpperSet_percolating graph) hzero

/-- **Explicit enhanced nonpercolation interval for the actual FK source
family.**  For every original parameter in `[43/357,21501/178499]` at `q=1/2`,
the literal upper product dominates every source FK law, every such law is
almost surely nonpercolating, and it belongs to every compatible geometric
source-DLR class.  This does not assert uniqueness or unit stratum totals. -/
theorem interval_cactus_sourceFKMeasures_common_dominant
    {p : NNReal} (hp : IntervalParameter p) :
    let ρ := upperLaw cactusSourceDevices.Sstar cactusSourceDevices.Scycle
      cactusSourceDevices.Delta cactusSourceDevices.L gateQ_pos
      (intervalParameter_lt_one hp).le
    ∀ μ : ProbabilityMeasure (Configuration graph.edgeSet),
      μ ∈ SourceFKMeasures (G := graph) gateQ_pos (intervalParameter_lt_one hp).le →
        FKLimit.StochasticallyDominates ρ μ ∧
        (∀ᵐ ω ∂(μ : Measure (graph.edgeSet → Bool)),
          ω ∈ FK.NonPercolating graph) ∧
        ∀ Φ : SourceConvention graph gateQ_pos (intervalParameter_lt_one hp).le,
          IsSourceGeometry Φ → μ ∈ SourceDLRMeasures Φ := by
  intro ρ μ hμ
  have hμ0 := hμ
  have hρzero : (ρ : Measure (graph.edgeSet → Bool))
      (FK.EssentialWindow.Percolating graph) = 0 := by
    dsimp only [ρ]
    rw [cactusSourceDevices_Scycle, cactusSourceDevices_L]
    exact interval_upperLaw_percolating_eq_zero hp cactusSourceDevices.Sstar
      cactusSourceDevices.Delta
  have hρnp : ∀ᵐ ω ∂(ρ : Measure (graph.edgeSet → Bool)),
      ω ∈ FK.NonPercolating graph :=
    (FK.EssentialWindow.ae_nonPercolating_iff_measure_percolating_eq_zero graph
      (ρ : Measure (graph.edgeSet → Bool))).2 hρzero
  have hdomW : ∀ ν : ProbabilityMeasure (Configuration graph.edgeSet),
      ν ∈ SourceWeakLimits (G := graph) gateQ_pos (intervalParameter_lt_one hp).le →
        FKLimit.StochasticallyDominates ρ ν := by
    intro ν hν
    exact upperLaw_dominates_q_lt_one gateQ_pos (intervalParameter_pos hp)
      (intervalParameter_lt_one hp) gateQ_lt_one cactusSourceDevices
      (baseEdge rootTreeEdge) hν
  have hdom : FKLimit.StochasticallyDominates ρ μ := by
    rcases hμ with hdlr | hweak
    · obtain ⟨Φ, hΦ, hμΦ⟩ := Set.mem_iUnion.mp hdlr
      let E : VertexExhaustion Vertex :=
        Classical.choice (VertexExhaustion.exists_vertexExhaustion (V := Vertex))
      exact stochasticallyDominates_sourceDLR_of_sourceWeakLimits gateQ_pos
        (intervalParameter_lt_one hp).le E Φ hΦ ρ hdomW hμΦ
    · exact hdomW μ hweak
  have hnp : ∀ᵐ ω ∂(μ : Measure (graph.edgeSet → Bool)),
      ω ∈ FK.NonPercolating graph :=
    FKLimit.ae_nonPercolating_of_stochasticallyDominates graph hdom hρnp
  refine ⟨hdom, hnp, ?_⟩
  intro Φ hΦ
  exact mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_nonpercolating
    graph_connected (Sum.inl V.root) gateQ_pos (intervalParameter_lt_one hp).le
    Φ hΦ hμ0 hnp

end

end FK.CactusExplicitGate

#print axioms FK.CactusExplicitGate.gate_fkPrime
#print axioms FK.CactusExplicitGate.gate_pathEnhancement
#print axioms FK.CactusExplicitGate.pc0_lt_gatePrime
#print axioms FK.CactusExplicitGate.gate_effectiveRate_lt_quarter
#print axioms FK.CactusExplicitGate.gate_upperWeights_eq_penaltyProfile
#print axioms FK.CactusExplicitGate.gate_upperLaw_eq_actualLaw
#print axioms FK.CactusExplicitGate.gate_upperLaw_percolating_eq_zero
#print axioms FK.CactusExplicitGate.gate_cactus_sourceWeakLimits_percolating_eq_zero
#print axioms FK.CactusExplicitGate.gate_effectiveRate_value
#print axioms FK.CactusExplicitGate.gate_cactus_sourceFKMeasures_common_dominant
#print axioms FK.CactusExplicitGate.intervalParameter_self
#print axioms FK.CactusExplicitGate.interval_effectiveRate_lt_quarter
#print axioms FK.CactusExplicitGate.interval_upperWeights_le_penaltyProfile
#print axioms FK.CactusExplicitGate.pc0_lt_prime_of_interval
#print axioms FK.CactusExplicitGate.interval_upperLaw_percolating_eq_zero
#print axioms FK.CactusExplicitGate.interval_cactus_sourceFKMeasures_common_dominant
