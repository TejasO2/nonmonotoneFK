import FK.CactusMidpointDefect
import FK.PhasesCoordinate

/-!
# No strengthening of the upper law repairs the cactus midpoint defect

The literal enhanced upper product is not a special bad choice.  On the
explicit cactus interval, every Bernoulli product whose left and right
midpoint-spoke rates are at least `p'` has strictly sub-unit stratum totals
whenever it dominates a finite-region canonical DLR law.  The exact product
closed-frontier mass is `(1-rL)(1-rR)`.

More generally, no probability law stochastically dominating the literal upper
law can repair the normalization, even with arbitrary dependence.  Closed
frontiers decrease in the open-edge order, so such a law still has midpoint
closed-frontier mass at most `(1-p')^2`, while every canonical DLR law has
strictly larger mass.  Consequently no upper-dominant common source dominant
has unit stratum totals on the explicit interval.

A replacement therefore cannot merely strengthen the upper law, whether by
independent rates or by correlations.  It must retain source domination while
giving up domination of the upper law itself.  No such global replacement,
source uniqueness, or source nonuniqueness is asserted here.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2 BigOperators

namespace FK.CactusProductDominantObstruction

open FK.InfiniteVolume FK.RandomClosedBoundary FK.ComparableNonpercolating
open FK.ArbitraryFrontierTotal FK.NestedMixture FK.SourceRegions FK.RandomRegionKernel
open CurvatureVariance.Infra.Percolation
open Ultra V Ultra.TriangleCactus FK.CactusTriangleBlock
open FK.CactusMidpointDefect.CactusProbability
open FK.CactusMidpointDefect.CactusProbability.EnhancedUpper
open FK.CactusExplicitGate

noncomputable section

/-- Domination between two Bernoulli products is detected coordinatewise by
open singleton events. -/
theorem rate_le_of_stochasticallyDominates_bernoulliProduct
    {E : Type*} {r s : E → unitInterval}
    (hdom : FKLimit.StochasticallyDominates
      (FKLimit.bernoulliProduct s) (FKLimit.bernoulliProduct r)) (e : E) :
    r e ≤ s e := by
  have hupper : IsUpperSet {ω : FKLimit.Configuration E | ω e = true} := by
    intro ω η hωη hω
    change η e = true
    have he := hωη e
    change ω e = true at hω
    rw [hω] at he
    exact top_unique he
  have h := hdom {ω : FKLimit.Configuration E | ω e = true}
    ((measurableSet_singleton true).preimage (measurable_pi_apply e)) hupper
  have hm : ((FKLimit.bernoulliProduct r : Measure (FKLimit.Configuration E))
      {ω | ω e = true}) ≤ ((FKLimit.bernoulliProduct s : Measure (FKLimit.Configuration E))
      {ω | ω e = true}) :=
    (ENNReal.toNNReal_le_toNNReal (measure_ne_top _ _) (measure_ne_top _ _)).mp h
  have hopen (t : E → unitInterval) :
      ((FKLimit.bernoulliProduct t : Measure (FKLimit.Configuration E))
        {ω | ω e = true}) = ENNReal.ofReal (t e : ℝ) := by
    change (Measure.infinitePi (fun f : E => bernoulliMeasure true false (t f)))
      {ω | ω e = true} = _
    have heval := congrArg (fun μ : Measure Bool => μ {true})
      (Measure.infinitePi_map_eval (fun f : E => bernoulliMeasure true false (t f)) e)
    rw [Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton true),
      CurvatureVariance.Infra.Percolation.bernoulliMeasure_true] at heval
    exact heval
  rw [hopen, hopen] at hm
  have hreal : (r e : ℝ) ≤ (s e : ℝ) := by
    have ht := ENNReal.toReal_mono (by finiteness) hm
    simpa [ENNReal.toReal_ofReal, unitInterval.nonneg] using ht
  exact hreal

/-- Exact independent closed-frontier mass at a singleton midpoint. -/
theorem bernoulliProduct_ambientFrontier_midpoint_toReal
    (r : graph.edgeSet → unitInterval) (e : G.edgeSet) :
    (((FKLimit.bernoulliProduct r : ProbabilityMeasure (Configuration graph.edgeSet)) :
      Measure (Configuration graph.edgeSet))
      (ambientFrontier (G := graph) (midpointBase e : Set Vertex)
        ((midpointBase e).finite_toSet))).toReal =
      (1 - (r (leftSpoke e) : ℝ)) * (1 - (r (rightSpoke e) : ℝ)) := by
  have hset : {ω : Configuration graph.edgeSet |
      ω (leftSpoke e) = false ∧ ω (rightSpoke e) = false} =
      (({leftSpoke e, rightSpoke e} : Finset graph.edgeSet) : Set graph.edgeSet).pi
        (fun _ => {false}) := by
    ext ω
    simp
  unfold FKLimit.bernoulliProduct
  change ((Measure.infinitePi (fun f : graph.edgeSet => bernoulliMeasure true false (r f)))
      (ambientFrontier (G := graph) (midpointBase e : Set Vertex)
        ((midpointBase e).finite_toSet))).toReal = _
  rw [ambientFrontier_singleton_midpoint, hset,
    Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete), ENNReal.toReal_prod]
  have hprod (t : graph.edgeSet → unitInterval) :
      (∏ f ∈ ({leftSpoke e, rightSpoke e} : Finset graph.edgeSet),
        (bernoulliMeasure true false (t f) ({false} : Set Bool)).toReal) =
        ∏ f ∈ ({leftSpoke e, rightSpoke e} : Finset graph.edgeSet), (1 - (t f : ℝ)) := by
    apply Finset.prod_congr rfl
    intro f hf
    rw [bernoulliMeasure_false, ENNReal.toReal_ofReal]
    exact sub_nonneg.mpr (unitInterval.le_one _)
  classical
  rw [hprod, Finset.prod_insert (by simp [leftSpoke_ne_rightSpoke e e]),
    Finset.prod_singleton]

/-- Every product with prime-or-larger midpoint rates has at most the closed
mass that was proved strictly too small for a canonical DLR law. -/
theorem bernoulliProduct_midpoint_closed_toReal_le
    {p : NNReal} (_hp : IntervalParameter p) (r : graph.edgeSet → unitInterval)
    {e : G.edgeSet}
    (hl : FK.prime (gateQ : ℝ) (p : ℝ) ≤ (r (leftSpoke e) : ℝ))
    (hr : FK.prime (gateQ : ℝ) (p : ℝ) ≤ (r (rightSpoke e) : ℝ)) :
    (((FKLimit.bernoulliProduct r : ProbabilityMeasure (Configuration graph.edgeSet)) :
      Measure (Configuration graph.edgeSet))
      (ambientFrontier (G := graph) (midpointBase e : Set Vertex)
        ((midpointBase e).finite_toSet))).toReal ≤
        (1 - FK.prime (gateQ : ℝ) (p : ℝ)) ^ 2 := by
  rw [bernoulliProduct_ambientFrontier_midpoint_toReal]
  have hpl : 0 ≤ 1 - (r (leftSpoke e) : ℝ) :=
    sub_nonneg.mpr (unitInterval.le_one _)
  have hpr : 0 ≤ 1 - (r (rightSpoke e) : ℝ) :=
    sub_nonneg.mpr (unitInterval.le_one _)
  have hcl : 1 - (r (leftSpoke e) : ℝ) ≤ 1 - FK.prime (gateQ : ℝ) (p : ℝ) :=
    sub_le_sub_left hl _
  have hcr : 1 - (r (rightSpoke e) : ℝ) ≤ 1 - FK.prime (gateQ : ℝ) (p : ℝ) :=
    sub_le_sub_left hr _
  have hcp : 0 ≤ 1 - FK.prime (gateQ : ℝ) (p : ℝ) := hpl.trans hcl
  nlinarith [mul_le_mul hcl hcr hpr hcp]

/-- The singleton midpoint stratum is strictly deficient for every product
with prime-or-larger spoke rates. -/
theorem midpoint_stratumTerm_lt_bernoulliProduct
    {p : NNReal} (hp : IntervalParameter p) (r : graph.edgeSet → unitInterval)
    {e : G.edgeSet}
    (hl : FK.prime (gateQ : ℝ) (p : ℝ) ≤ (r (leftSpoke e) : ℝ))
    (hr : FK.prime (gateQ : ℝ) (p : ℝ) ≤ (r (rightSpoke e) : ℝ))
    (μ : ProbabilityMeasure (Configuration graph.edgeSet))
    (hμ : CanonicalRegionDLR (G := graph) gateQ_pos (intervalParameter_lt_one hp).le μ) :
    stratumTerm (G := graph) gateQ_pos (intervalParameter_lt_one hp).le
      (FKLimit.bernoulliProduct r) (midpointBase e : Set Vertex) (midpointBase e) <
    stratumTerm (G := graph) gateQ_pos (intervalParameter_lt_one hp).le μ
      (midpointBase e : Set Vertex) (midpointBase e) := by
  have hreal := one_sub_prime_sq_lt_measureReal_both_spokes_closed
    gateQ_pos (intervalParameter_pos hp) (intervalParameter_lt_one hp) gateQ_lt_one μ hμ e
  have hup := bernoulliProduct_midpoint_closed_toReal_le hp r hl hr (e := e)
  apply (ENNReal.toReal_lt_toReal
    (ArbitraryFrontierDefect.fullTerm_ne_top (G := graph) gateQ_pos
      (intervalParameter_lt_one hp).le _ (midpointBase e : Set Vertex) (midpointBase e))
    (ArbitraryFrontierDefect.fullTerm_ne_top (G := graph) gateQ_pos
      (intervalParameter_lt_one hp).le μ (midpointBase e : Set Vertex) (midpointBase e))).1
  rw [stratumTerm_base_self, stratumTerm_base_self,
    exteriorMeasure_frontierExterior_apply, exteriorMeasure_frontierExterior_apply]
  rw [ambientFrontier_singleton_midpoint]
  rw [ambientFrontier_singleton_midpoint] at hup
  exact hup.trans_lt hreal

/-- The complete midpoint-base stratum series is strictly below one for the
same general class of products. -/
theorem tsum_midpoint_stratumTerm_lt_one_bernoulliProduct
    {p : NNReal} (hp : IntervalParameter p) (r : graph.edgeSet → unitInterval)
    {e : G.edgeSet}
    (hl : FK.prime (gateQ : ℝ) (p : ℝ) ≤ (r (leftSpoke e) : ℝ))
    (hr : FK.prime (gateQ : ℝ) (p : ℝ) ≤ (r (rightSpoke e) : ℝ))
    (μ : ProbabilityMeasure (Configuration graph.edgeSet))
    (hμ : CanonicalRegionDLR (G := graph) gateQ_pos (intervalParameter_lt_one hp).le μ)
    (hμfin : FiniteRegionOnFiniteBases (G := graph) μ)
    (hdom : FKLimit.StochasticallyDominates (FKLimit.bernoulliProduct r) μ) :
    (∑' s : Finset Vertex, stratumTerm (G := graph) gateQ_pos
      (intervalParameter_lt_one hp).le (FKLimit.bernoulliProduct r)
      (midpointBase e : Set Vertex) s) < 1 := by
  have hstrict := midpoint_stratumTerm_lt_bernoulliProduct hp r hl hr μ hμ (e := e)
  have htop := ArbitraryFrontierDefect.tsum_fullTerm_ne_top_of_stochasticallyDominates
    (G := graph) gateQ_pos (intervalParameter_lt_one hp).le
    (T := (midpointBase e : Set Vertex)) (by simp : (midpointBase e : Set Vertex).Finite)
    μ (FKLimit.bernoulliProduct r) hμ hμfin hdom
  have hlt := ENNReal.tsum_lt_tsum (i := midpointBase e) htop
    (fun s => ArbitraryFrontierDefect.fullTerm_le_fullTerm_of_stochasticallyDominates
      (G := graph) gateQ_pos (intervalParameter_lt_one hp).le hdom
      (midpointBase e : Set Vertex) s) hstrict
  rw [tsum_stratumTerm_eq_one (G := graph) gateQ_pos (intervalParameter_lt_one hp).le
    μ hμ hμfin (T := (midpointBase e : Set Vertex)) (by simp)] at hlt
  exact hlt

/-- No such independent product can meet `HasUnitStratumTotals`. -/
theorem not_hasUnitStratumTotals_bernoulliProduct
    {p : NNReal} (hp : IntervalParameter p) (r : graph.edgeSet → unitInterval)
    {e : G.edgeSet}
    (hl : FK.prime (gateQ : ℝ) (p : ℝ) ≤ (r (leftSpoke e) : ℝ))
    (hr : FK.prime (gateQ : ℝ) (p : ℝ) ≤ (r (rightSpoke e) : ℝ))
    (μ : ProbabilityMeasure (Configuration graph.edgeSet))
    (hμ : CanonicalRegionDLR (G := graph) gateQ_pos (intervalParameter_lt_one hp).le μ)
    (hμfin : FiniteRegionOnFiniteBases (G := graph) μ)
    (hdom : FKLimit.StochasticallyDominates (FKLimit.bernoulliProduct r) μ) :
    ¬ HasUnitStratumTotals (G := graph) gateQ_pos (intervalParameter_lt_one hp).le
      (FKLimit.bernoulliProduct r) := by
  intro hunits
  exact (ne_of_lt (tsum_midpoint_stratumTerm_lt_one_bernoulliProduct
    hp r hl hr μ hμ hμfin hdom (e := e)))
    (hunits (midpointBase e : Set Vertex) (by simp : (midpointBase e : Set Vertex).Finite))

/-- On the actual enhanced gate, an independent common dominant which also
stochastically dominates the literal upper law cannot have unit stratum totals.
Thus independent rate increases do not repair the failed normalization input. -/
theorem interval_bernoulliProduct_dominating_upper_not_hasUnitStratumTotals
    {p : NNReal} (hp : IntervalParameter p) (r : graph.edgeSet → unitInterval)
    (hupper : FKLimit.StochasticallyDominates (FKLimit.bernoulliProduct r)
      (FK.SourceWindow.upperLaw cactusSourceDevices.Sstar cactusSourceDevices.Scycle
        cactusSourceDevices.Delta cactusSourceDevices.L gateQ_pos
        (intervalParameter_lt_one hp).le))
    (hdom : ∀ μ : ProbabilityMeasure (Configuration graph.edgeSet),
      μ ∈ FK.SourceUniqueness.SourceFKMeasures (G := graph) gateQ_pos
        (intervalParameter_lt_one hp).le →
      FKLimit.StochasticallyDominates (FKLimit.bernoulliProduct r) μ) :
    ¬ HasUnitStratumTotals (G := graph) gateQ_pos (intervalParameter_lt_one hp).le
      (FKLimit.bernoulliProduct r) := by
  unfold FK.SourceWindow.upperLaw at hupper
  have hlU := rate_le_of_stochasticallyDominates_bernoulliProduct hupper
    (leftSpoke rootTreeEdge)
  have hrU := rate_le_of_stochasticallyDominates_bernoulliProduct hupper
    (rightSpoke rootTreeEdge)
  change (FK.Phases.upperWeights cactusSourceDevices.Sstar cactusSourceDevices.Scycle
      (cactusSourceDevices.Delta - 1) (cactusSourceDevices.L - 1)
      (by positivity : 0 ≤ (p : ℝ))
      (by exact_mod_cast (intervalParameter_lt_one hp).le)
      (by exact_mod_cast gateQ_pos) (leftSpoke rootTreeEdge) : ℝ) ≤
    (r (leftSpoke rootTreeEdge) : ℝ) at hlU
  change (FK.Phases.upperWeights cactusSourceDevices.Sstar cactusSourceDevices.Scycle
      (cactusSourceDevices.Delta - 1) (cactusSourceDevices.L - 1)
      (by positivity : 0 ≤ (p : ℝ))
      (by exact_mod_cast (intervalParameter_lt_one hp).le)
      (by exact_mod_cast gateQ_pos) (rightSpoke rootTreeEdge) : ℝ) ≤
    (r (rightSpoke rootTreeEdge) : ℝ) at hrU
  have hl : FK.prime (gateQ : ℝ) (p : ℝ) ≤ (r (leftSpoke rootTreeEdge) : ℝ) := by
    rw [← interval_upperWeight_leftSpoke_coe hp cactusSourceDevices.Sstar
      (cactusSourceDevices.Delta - 1) rootTreeEdge]
    exact hlU
  have hr : FK.prime (gateQ : ℝ) (p : ℝ) ≤ (r (rightSpoke rootTreeEdge) : ℝ) := by
    rw [← interval_upperWeight_rightSpoke_coe hp cactusSourceDevices.Sstar
      (cactusSourceDevices.Delta - 1) rootTreeEdge]
    exact hrU
  let _ : Nonempty Vertex := ⟨midpoint rootTreeEdge⟩
  obtain ⟨μ, hμW⟩ := FK.SourceUniqueness.sourceWeakLimits_nonempty
    (G := graph) gateQ_pos (intervalParameter_lt_one hp).le
  have hμsrc : μ ∈ FK.SourceUniqueness.SourceFKMeasures
      (G := graph) gateQ_pos (intervalParameter_lt_one hp).le :=
    FK.SourceUniqueness.mem_sourceFKMeasures_of_weak gateQ_pos
      (intervalParameter_lt_one hp).le hμW
  obtain ⟨-, hμnp, hmem⟩ := interval_cactus_sourceFKMeasures_common_dominant hp μ hμsrc
  let Φ := FK.CactusMidpointDefect.FreeSourceConvention.convention (G := graph) gateQ_pos
    (intervalParameter_pos hp) (intervalParameter_lt_one hp)
  have hΦ := FK.CactusMidpointDefect.FreeSourceConvention.convention_isSourceGeometry
    (G := graph) gateQ_pos (intervalParameter_pos hp) (intervalParameter_lt_one hp)
  have hμdlr : μ ∈ SourceDLRMeasures Φ := hmem Φ hΦ
  have hμcanon : CanonicalRegionDLR (G := graph) gateQ_pos
      (intervalParameter_lt_one hp).le μ :=
    FK.CactusMidpointDefect.FreeSourceConvention.canonicalRegionDLR_of_convention
      gateQ_pos (intervalParameter_pos hp) (intervalParameter_lt_one hp) hμdlr
  have hμfin : FiniteRegionOnFiniteBases (G := graph) μ :=
    finiteRegionOnFiniteBases_of_ae_nonPercolating μ hμnp
  exact not_hasUnitStratumTotals_bernoulliProduct hp r hl hr μ hμcanon hμfin
    (hdom μ hμsrc) (e := rootTreeEdge)

/-- Arbitrary upper-dominant dependence cannot repair the midpoint either.
Closed-frontier events decrease in the open-edge order, so the upper-product
closed mass is an upper bound for every law stochastically dominating it. -/
theorem midpoint_stratumTerm_lt_of_dominates_upper
    {p : NNReal} (hp : IntervalParameter p)
    (ρ : ProbabilityMeasure (Configuration graph.edgeSet))
    (Sstar : Set graph.edgeSet) (Delta : ℕ)
    (hupper : FKLimit.StochasticallyDominates ρ
      (FK.SourceWindow.upperLaw Sstar cactusSourceDevices.Scycle Delta cactusSourceDevices.L
        gateQ_pos (intervalParameter_lt_one hp).le))
    (μ : ProbabilityMeasure (Configuration graph.edgeSet))
    (hμ : CanonicalRegionDLR (G := graph) gateQ_pos (intervalParameter_lt_one hp).le μ)
    (e : G.edgeSet) :
    stratumTerm (G := graph) gateQ_pos (intervalParameter_lt_one hp).le ρ
      (midpointBase e : Set Vertex) (midpointBase e) <
    stratumTerm (G := graph) gateQ_pos (intervalParameter_lt_one hp).le μ
      (midpointBase e : Set Vertex) (midpointBase e) := by
  have hfront := exterior_frontier_le_of_stochasticallyDominates (G := graph) hupper
    (midpointBase e : Set Vertex) (midpointBase e).finite_toSet
  rw [exteriorMeasure_frontierExterior_apply, exteriorMeasure_frontierExterior_apply] at hfront
  have hle : ((ρ : Measure (Configuration graph.edgeSet))
      (ambientFrontier (G := graph) (midpointBase e : Set Vertex)
        ((midpointBase e).finite_toSet))).toReal ≤
      (((FK.SourceWindow.upperLaw Sstar cactusSourceDevices.Scycle Delta cactusSourceDevices.L
        gateQ_pos (intervalParameter_lt_one hp).le : ProbabilityMeasure
          (Configuration graph.edgeSet)) : Measure _)
      (ambientFrontier (G := graph) (midpointBase e : Set Vertex)
        ((midpointBase e).finite_toSet))).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) hfront
  have hup := upperLaw_ambientFrontier_midpoint_toReal hp Sstar Delta e
  rw [ambientFrontier_singleton_midpoint] at hup
  have hreal := one_sub_prime_sq_lt_measureReal_both_spokes_closed
    gateQ_pos (intervalParameter_pos hp) (intervalParameter_lt_one hp) gateQ_lt_one μ hμ e
  rw [ambientFrontier_singleton_midpoint] at hle
  apply (ENNReal.toReal_lt_toReal
    (ArbitraryFrontierDefect.fullTerm_ne_top (G := graph) gateQ_pos
      (intervalParameter_lt_one hp).le _ (midpointBase e : Set Vertex) (midpointBase e))
    (ArbitraryFrontierDefect.fullTerm_ne_top (G := graph) gateQ_pos
      (intervalParameter_lt_one hp).le μ (midpointBase e : Set Vertex) (midpointBase e))).1
  rw [stratumTerm_base_self, stratumTerm_base_self,
    exteriorMeasure_frontierExterior_apply, exteriorMeasure_frontierExterior_apply]
  rw [ambientFrontier_singleton_midpoint]
  exact (hle.trans_eq hup).trans_lt hreal

/-- The whole midpoint series is defective for every probability law stronger
than the literal upper product; independence is not used. -/
theorem tsum_midpoint_stratumTerm_lt_one_of_dominates_upper
    {p : NNReal} (hp : IntervalParameter p)
    (ρ : ProbabilityMeasure (Configuration graph.edgeSet))
    (Sstar : Set graph.edgeSet) (Delta : ℕ)
    (hupper : FKLimit.StochasticallyDominates ρ
      (FK.SourceWindow.upperLaw Sstar cactusSourceDevices.Scycle Delta cactusSourceDevices.L
        gateQ_pos (intervalParameter_lt_one hp).le))
    (μ : ProbabilityMeasure (Configuration graph.edgeSet))
    (hμ : CanonicalRegionDLR (G := graph) gateQ_pos (intervalParameter_lt_one hp).le μ)
    (hμfin : FiniteRegionOnFiniteBases (G := graph) μ)
    (hdom : FKLimit.StochasticallyDominates ρ μ) (e : G.edgeSet) :
    (∑' s : Finset Vertex, stratumTerm (G := graph) gateQ_pos
      (intervalParameter_lt_one hp).le ρ (midpointBase e : Set Vertex) s) < 1 := by
  have hstrict := midpoint_stratumTerm_lt_of_dominates_upper hp ρ Sstar Delta hupper μ hμ e
  have htop := ArbitraryFrontierDefect.tsum_fullTerm_ne_top_of_stochasticallyDominates
    (G := graph) gateQ_pos (intervalParameter_lt_one hp).le
    (T := (midpointBase e : Set Vertex)) (by simp : (midpointBase e : Set Vertex).Finite)
    μ ρ hμ hμfin hdom
  have hlt := ENNReal.tsum_lt_tsum (i := midpointBase e) htop
    (fun s => ArbitraryFrontierDefect.fullTerm_le_fullTerm_of_stochasticallyDominates
      (G := graph) gateQ_pos (intervalParameter_lt_one hp).le hdom
      (midpointBase e : Set Vertex) s) hstrict
  rw [tsum_stratumTerm_eq_one (G := graph) gateQ_pos (intervalParameter_lt_one hp).le
    μ hμ hμfin (T := (midpointBase e : Set Vertex)) (by simp)] at hlt
  exact hlt

/-- No probability measure dominating both the literal upper law and a
finite-region canonical DLR law can have unit stratum totals. -/
theorem not_hasUnitStratumTotals_of_dominates_upper
    {p : NNReal} (hp : IntervalParameter p)
    (ρ : ProbabilityMeasure (Configuration graph.edgeSet))
    (Sstar : Set graph.edgeSet) (Delta : ℕ)
    (hupper : FKLimit.StochasticallyDominates ρ
      (FK.SourceWindow.upperLaw Sstar cactusSourceDevices.Scycle Delta cactusSourceDevices.L
        gateQ_pos (intervalParameter_lt_one hp).le))
    (μ : ProbabilityMeasure (Configuration graph.edgeSet))
    (hμ : CanonicalRegionDLR (G := graph) gateQ_pos (intervalParameter_lt_one hp).le μ)
    (hμfin : FiniteRegionOnFiniteBases (G := graph) μ)
    (hdom : FKLimit.StochasticallyDominates ρ μ) (e : G.edgeSet) :
    ¬ HasUnitStratumTotals (G := graph) gateQ_pos (intervalParameter_lt_one hp).le ρ := by
  intro hunits
  exact (ne_of_lt (tsum_midpoint_stratumTerm_lt_one_of_dominates_upper
    hp ρ Sstar Delta hupper μ hμ hμfin hdom e))
    (hunits (midpointBase e : Set Vertex) (by simp : (midpointBase e : Set Vertex).Finite))

/-- On the actual enhanced gate there is no unit-stratum-total common source
dominant which is stronger than the literal upper law.  This rules out all
dependent as well as independent strengthenings of that law. -/
theorem interval_no_unitStratumTotals_dominating_upper
    {p : NNReal} (hp : IntervalParameter p)
    (ρ : ProbabilityMeasure (Configuration graph.edgeSet))
    (hupper : FKLimit.StochasticallyDominates ρ
      (FK.SourceWindow.upperLaw cactusSourceDevices.Sstar cactusSourceDevices.Scycle
        cactusSourceDevices.Delta cactusSourceDevices.L gateQ_pos
        (intervalParameter_lt_one hp).le))
    (hdom : ∀ μ : ProbabilityMeasure (Configuration graph.edgeSet),
      μ ∈ FK.SourceUniqueness.SourceFKMeasures (G := graph) gateQ_pos
        (intervalParameter_lt_one hp).le → FKLimit.StochasticallyDominates ρ μ) :
    ¬ HasUnitStratumTotals (G := graph) gateQ_pos (intervalParameter_lt_one hp).le ρ := by
  let _ : Nonempty Vertex := ⟨midpoint rootTreeEdge⟩
  obtain ⟨μ, hμW⟩ := FK.SourceUniqueness.sourceWeakLimits_nonempty
    (G := graph) gateQ_pos (intervalParameter_lt_one hp).le
  have hμsrc : μ ∈ FK.SourceUniqueness.SourceFKMeasures
      (G := graph) gateQ_pos (intervalParameter_lt_one hp).le :=
    FK.SourceUniqueness.mem_sourceFKMeasures_of_weak gateQ_pos
      (intervalParameter_lt_one hp).le hμW
  obtain ⟨-, hμnp, hmem⟩ := interval_cactus_sourceFKMeasures_common_dominant hp μ hμsrc
  let Φ := FK.CactusMidpointDefect.FreeSourceConvention.convention (G := graph) gateQ_pos
    (intervalParameter_pos hp) (intervalParameter_lt_one hp)
  have hΦ := FK.CactusMidpointDefect.FreeSourceConvention.convention_isSourceGeometry
    (G := graph) gateQ_pos (intervalParameter_pos hp) (intervalParameter_lt_one hp)
  have hμdlr : μ ∈ SourceDLRMeasures Φ := hmem Φ hΦ
  have hμcanon : CanonicalRegionDLR (G := graph) gateQ_pos
      (intervalParameter_lt_one hp).le μ :=
    FK.CactusMidpointDefect.FreeSourceConvention.canonicalRegionDLR_of_convention
      gateQ_pos (intervalParameter_pos hp) (intervalParameter_lt_one hp) hμdlr
  have hμfin : FiniteRegionOnFiniteBases (G := graph) μ :=
    finiteRegionOnFiniteBases_of_ae_nonPercolating μ hμnp
  exact not_hasUnitStratumTotals_of_dominates_upper hp ρ cactusSourceDevices.Sstar
    cactusSourceDevices.Delta hupper μ hμcanon hμfin (hdom μ hμsrc) rootTreeEdge

end

end FK.CactusProductDominantObstruction

#check @FK.CactusProductDominantObstruction.rate_le_of_stochasticallyDominates_bernoulliProduct
#print axioms FK.CactusProductDominantObstruction.rate_le_of_stochasticallyDominates_bernoulliProduct
#check @FK.CactusProductDominantObstruction.bernoulliProduct_ambientFrontier_midpoint_toReal
#print axioms FK.CactusProductDominantObstruction.bernoulliProduct_ambientFrontier_midpoint_toReal
#check @FK.CactusProductDominantObstruction.bernoulliProduct_midpoint_closed_toReal_le
#print axioms FK.CactusProductDominantObstruction.bernoulliProduct_midpoint_closed_toReal_le
#check @FK.CactusProductDominantObstruction.midpoint_stratumTerm_lt_bernoulliProduct
#print axioms FK.CactusProductDominantObstruction.midpoint_stratumTerm_lt_bernoulliProduct
#check @FK.CactusProductDominantObstruction.tsum_midpoint_stratumTerm_lt_one_bernoulliProduct
#print axioms FK.CactusProductDominantObstruction.tsum_midpoint_stratumTerm_lt_one_bernoulliProduct
#check @FK.CactusProductDominantObstruction.not_hasUnitStratumTotals_bernoulliProduct
#print axioms FK.CactusProductDominantObstruction.not_hasUnitStratumTotals_bernoulliProduct
#check @FK.CactusProductDominantObstruction.interval_bernoulliProduct_dominating_upper_not_hasUnitStratumTotals
#print axioms FK.CactusProductDominantObstruction.interval_bernoulliProduct_dominating_upper_not_hasUnitStratumTotals

#check @FK.CactusProductDominantObstruction.midpoint_stratumTerm_lt_of_dominates_upper
#print axioms FK.CactusProductDominantObstruction.midpoint_stratumTerm_lt_of_dominates_upper
#check @FK.CactusProductDominantObstruction.tsum_midpoint_stratumTerm_lt_one_of_dominates_upper
#print axioms FK.CactusProductDominantObstruction.tsum_midpoint_stratumTerm_lt_one_of_dominates_upper
#check @FK.CactusProductDominantObstruction.not_hasUnitStratumTotals_of_dominates_upper
#print axioms FK.CactusProductDominantObstruction.not_hasUnitStratumTotals_of_dominates_upper
#check @FK.CactusProductDominantObstruction.interval_no_unitStratumTotals_dominating_upper
#print axioms FK.CactusProductDominantObstruction.interval_no_unitStratumTotals_dominating_upper
