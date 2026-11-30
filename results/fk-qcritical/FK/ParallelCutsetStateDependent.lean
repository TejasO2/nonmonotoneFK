import FK.MaxRateRefreshObstruction
import FK.CanonicalDynamics

/-!
# Exact state-dependent enhancement on the two-edge FK model

This module computes, rather than merely bounds, the closed-cutset enhancement
on the two-vertex graph with two parallel edges. Only the first edge is
enhanced, so the second edge is its unique possible auxiliary. At
`q = p = 1/2`, the certificate is exactly the closed state of that auxiliary,
its reference mass is `1/3`, and the lower enhanced rate is `5/9`. This is
strictly below the actual FK marginal `4/7`.

The stationary lower ordered product is then instantiated on the same model.
Its enhanced block uses the certificate-dependent rates `p'` and `p`, while the
ordinary FK heat bath retains its two off-edge rates `1/2` and `2/3`. Thus the
construction repairs the constant-`p'` refresh in `MaxRateRefreshObstruction`
without changing the FK normalization.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal unitInterval Classical

namespace FK.ParallelCutsetStateDependent

open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.Conditional
open Glauber OpenPath FKEnhancement
open FK.MaxRateRefreshObstruction

noncomputable section

attribute [-instance] FK.Finite.LabelledMultigraph.instFintypeConfiguration

local instance edgeDecEq : DecidableEq parallelGraph.Edge := Classical.decEq _

/-- The actual graph connection predicate used by the finite FK conditionals. -/
abbrev K : parallelGraph.Edge → FKEnhancement.Configuration parallelGraph.Edge → Prop :=
  graphConnectionEvent parallelGraph parallelGraph.freeBoundary

/-- Only the first (`false`-labelled) edge is enhanced. -/
def enhanced : Set parallelGraph.Edge := {false}

/-- The base unit-interval parameter `1/2`. -/
def pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The FK prime parameter at `q = p = 1/2`, namely `2/3`. -/
def primeHalf : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩

lemma pHalf_le_primeHalf : pHalf ≤ primeHalf := by
  change (1 / 2 : ℝ) ≤ 2 / 3
  norm_num

@[simp] lemma coe_pHalf : (pHalf : ℝ) = 1 / 2 := rfl
@[simp] lemma coe_primeHalf : (primeHalf : ℝ) = 2 / 3 := rfl
@[simp] lemma max_pHalf_primeHalf : max pHalf primeHalf = primeHalf :=
  max_eq_right pHalf_le_primeHalf

/-- The singleton containing the auxiliary parallel edge is a permitted
closed cutset for the enhanced first edge. -/
theorem singleton_aux_mem_cutset :
    ({true} : Set parallelGraph.Edge) ∈ CutsetFamily K enhanced false := by
  constructor
  · intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst a
    simp [enhanced]
  · intro ω hclosed hconn
    have haux : ω true = false := hclosed true rfl
    have hall : @FK.FiniteFiber.withEdge parallelGraph.Edge
        (fun _ _ => Classical.propDecidable _) false false ω = parallelGraph.allClosed := by
      funext a
      cases a
      · simp [FK.FiniteFiber.withEdge, LabelledMultigraph.allClosed]
      · simpa [FK.FiniteFiber.withEdge, LabelledMultigraph.allClosed] using haux
    unfold K graphConnectionEvent FK.Finite.Conditional.endpointsConnectedWithout at hconn
    rw [hall, connectionGraph_free_allClosed] at hconn
    have h := SimpleGraph.reachable_bot.mp hconn
    simp at h

/-- On a configuration with the auxiliary edge open, no permitted cutset is
closed: the only possible nonempty certificate is the singleton above, while
the empty set does not cut the open parallel connection. -/
theorem not_hasClosedCutset_of_aux_open {ω : parallelGraph.Configuration}
    (hω : ω true = true) : ¬ HasClosedCutset K enhanced false ω := by
  rintro ⟨χ, hχ, hclosed⟩
  have hconn : K false ω := by
    unfold K graphConnectionEvent FK.Finite.Conditional.endpointsConnectedWithout
    apply SimpleGraph.Adj.reachable
    refine ⟨Bool.false_ne_true, Or.inr ⟨true, ?_, Or.inl ⟨rfl, rfl⟩⟩⟩
    simpa [FK.FiniteFiber.withEdge] using hω
  exact hχ.2 ω hclosed hconn

/-- The certificate event is exactly closure of the auxiliary edge. -/
theorem hasClosedCutset_iff_aux_closed (ω : parallelGraph.Configuration) :
    HasClosedCutset K enhanced false ω ↔ ω true = false := by
  constructor
  · intro h
    cases hω : ω true with
    | false => rfl
    | true => exact (not_hasClosedCutset_of_aux_open hω h).elim
  · intro hω
    exact ⟨{true}, singleton_aux_mem_cutset, by simpa using hω⟩

theorem certificateEvent_eq_closedCylinder :
    certificateEvent K enhanced false = closedCylinder {true} := by
  ext ω
  change HasClosedCutset K enhanced false ω ↔
    ∀ a ∈ ({true} : Finset parallelGraph.Edge), ω a = false
  rw [hasClosedCutset_iff_aux_closed]
  simp

/-- For any product reference law, the exact certificate probability is the
closed probability of the auxiliary coordinate. -/
theorem certificateProbability_eq_aux_closed (r : parallelGraph.Edge → unitInterval) :
    certificateProbability K enhanced false r = 1 - (r true : ℝ) := by
  unfold certificateProbability
  rw [certificateEvent_eq_closedCylinder, bernoulliProduct_closedCylinder]
  simp [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

/-- At the actual reference rate `p' = 2/3`, the cutset mass is `1/3`. -/
theorem cutsetWeight_half :
    cutsetWeight K enhanced pHalf primeHalf false = 1 / 3 := by
  rw [cutsetWeight, max_pHalf_primeHalf, certificateProbability_eq_aux_closed,
    coe_primeHalf]
  norm_num

/-- The closed-cutset increment is exactly `1/18`. -/
theorem cutsetEpsilon_half :
    cutsetEpsilon K enhanced pHalf primeHalf false = 1 / 18 := by
  rw [cutsetEpsilon, closedCutsetEnhancement_of_le pHalf_le_primeHalf,
    cutsetWeight_half, coe_pHalf, coe_primeHalf]
  norm_num

/-- The exact enhanced lower-product rate is `5/9`, not the constant maximum
refresh rate `2/3`. -/
theorem lowerEnhancedRate_false :
    lowerEnhancedRate K enhanced pHalf primeHalf false = 5 / 9 := by
  classical
  rw [lowerEnhancedRate, if_pos (show false ∈ enhanced by simp [enhanced]),
    cutsetEpsilon, cutsetWeight_half, closedCutsetEnhancement_of_le pHalf_le_primeHalf,
    coe_pHalf, coe_primeHalf]
  norm_num

/-- The unenhanced auxiliary coordinate retains the base rate `1/2`. -/
theorem lowerEnhancedRate_true :
    lowerEnhancedRate K enhanced pHalf primeHalf true = 1 / 2 := by
  classical
  rw [lowerEnhancedRate, if_neg (show true ∉ enhanced by simp [enhanced]), coe_pHalf]

/-- For every ordered pair of parameters, the exact selected lower rate is
`p + (p' - p)(1 - p')`. -/
theorem lowerEnhancedRate_formula (p p' : unitInterval) (hp : p ≤ p') :
    lowerEnhancedRate K enhanced p p' false =
      (p : ℝ) + ((p' : ℝ) - p) * (1 - (p' : ℝ)) := by
  classical
  rw [lowerEnhancedRate, if_pos (show false ∈ enhanced by simp [enhanced]),
    cutsetEpsilon, cutsetWeight, max_eq_right hp, certificateProbability_eq_aux_closed,
    closedCutsetEnhancement_of_le hp]

/-- On the strict parameter interval `p < p' < 1`, the selected enhanced rate
improves the base rate strictly but remains strictly below the constant maximum
rate. -/
theorem base_lt_lowerEnhancedRate_lt_prime {p p' : unitInterval}
    (hp : p ≤ p') (hpp' : p < p') (hp'0 : 0 < p') (hp'1 : p' < 1) :
    (p : ℝ) < lowerEnhancedRate K enhanced p p' false ∧
      lowerEnhancedRate K enhanced p p' false < (p' : ℝ) := by
  rw [lowerEnhancedRate_formula p p' hp]
  have hdiff : 0 < (p' : ℝ) - p := sub_pos.mpr hpp'
  have hclosed : 0 < 1 - (p' : ℝ) := sub_pos.mpr hp'1
  have hpositive : 0 < ((p' : ℝ) - p) * (1 - (p' : ℝ)) := mul_pos hdiff hclosed
  have hback : 0 < ((p' : ℝ) - p) * (p' : ℝ) := mul_pos hdiff hp'0
  constructor <;> nlinarith

/-- The ordered lower-product marginal at the enhanced edge is exactly `5/9`. -/
theorem lowerLaw_enhanced_open :
    lowerEnhancedLaw K enhanced pHalf_le_primeHalf {ω | ω false = true} =
      ENNReal.ofReal (5 / 9) := by
  rw [lowerEnhancedLaw, bernoulliProduct_apply_open]
  have h := lowerEnhancedRate_false
  change ((lowerEnhancedRates K enhanced pHalf_le_primeHalf false : unitInterval) : ℝ)
    = 5 / 9 at h
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1

/-- The lower product is not merely qualitatively enhanced: its selected open
marginal differs from the maximum rate by `1/9`. -/
theorem lowerLaw_enhanced_open_lt_prime :
    (lowerEnhancedLaw K enhanced pHalf_le_primeHalf {ω | ω false = true}).toReal <
      (primeHalf : ℝ) := by
  rw [lowerLaw_enhanced_open, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 5 / 9),
    coe_primeHalf]
  norm_num

/-- The same normalized FK PMF as `MaxRateRefreshObstruction.parallelLaw`,
with this module's local configuration instances. -/
def normalizedLaw : FinProb parallelGraph.Configuration :=
  Glauber.ofPMF (parallelGraph.fkPMF
    (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal))
    (by norm_num) (by norm_num) parallelGraph.freeBoundary)

/-- The genuine state-dependent FK refresh leaves the same normalized FK law
invariant. This is the positive counterpart of `primeRefresh_not_invariant`. -/
theorem actualFKRefresh_invariant :
    Invariant normalizedLaw
      (edgeUpdate (Glauber.FKBridge.edgeConditionals parallelGraph
        (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal)) (by norm_num) (by norm_num)
        parallelGraph.freeBoundary) false) := by
  apply edgeUpdate_invariant
  exact Glauber.FKBridge.fk_hasEdgeConditional parallelGraph
    (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal)) (by norm_num) (by norm_num)
    parallelGraph.freeBoundary false

/-- The exact IID ordered lower law is stationary for the certificate-dependent
modified jump. No constant-max auxiliary refresh is used. -/
theorem stationary_lowerPair_modifiedJump :
    Invariant (lowerCutsetPairLaw K enhanced pHalf_le_primeHalf)
      (Glauber.modifiedJump
        (CanonicalDynamics.uniformClock parallelGraph.Edge)
        (lowerCutsetPairConditionals K enhanced pHalf_le_primeHalf)
        enhanced.toFinset
        (CanonicalDynamics.auxiliaryList enhanced.toFinset)) := by
  exact lowerCutsetPairLaw_modifiedJump_invariant K enhanced pHalf_le_primeHalf
    (CanonicalDynamics.uniformClock parallelGraph.Edge)
    (CanonicalDynamics.auxiliaryList enhanced.toFinset)
    (CanonicalDynamics.auxiliaryList_spec enhanced.toFinset)


/-- Open-cylinder probabilities of the lower finite law are its exact rates. -/
lemma lowerFinProb_event_open (e : parallelGraph.Edge) :
    (lowerEnhancedFinProb K enhanced pHalf_le_primeHalf).event {ω | ω e = true} =
      ((lowerEnhancedRates K enhanced pHalf_le_primeHalf e : unitInterval) : ℝ) := by
  rw [← OpenPath.FinProb.toPMF_toMeasure_toReal, lowerEnhancedFinProb_toMeasure,
    lowerEnhancedLaw, bernoulliProduct_apply_open]
  simp [unitInterval.coe_toNNReal]

/-- The enhanced coordinate of the actual IID lower law has probability `5/9`. -/
theorem lowerFinProb_enhanced_open :
    (lowerEnhancedFinProb K enhanced pHalf_le_primeHalf).event {ω | ω false = true} =
      5 / 9 := by
  rw [lowerFinProb_event_open]
  exact lowerEnhancedRate_false

/-- The auxiliary coordinate of the lower law has probability `1/2`. -/
theorem lowerFinProb_aux_open :
    (lowerEnhancedFinProb K enhanced pHalf_le_primeHalf).event {ω | ω true = true} =
      1 / 2 := by
  rw [lowerFinProb_event_open]
  exact lowerEnhancedRate_true

/-- Open-cylinder probabilities of a finite Boolean product are its rates. -/
lemma comparison_boolProduct_event_open {E : Type*} [Fintype E] [DecidableEq E]
    (r : E → unitInterval) (e : E) :
    (FK.Finite.Comparison.boolProduct (fun a => (r a : ℝ)) (fun a => (r a).2)).event
      {ω | ω e = true} = (r e : ℝ) := by
  rw [← OpenPath.FinProb.toPMF_toMeasure_toReal, toPMF_boolProduct_toMeasure,
    bernoulliProduct_apply_open]
  simp [unitInterval.coe_toNNReal]

/-- The reference coordinate of the stationary ordered pair has probability `2/3`. -/
theorem stationaryPair_reference_open :
    ((lowerCutsetPairLaw K enhanced pHalf_le_primeHalf).map pairUpper).event
      {ω | ω false = true} = 2 / 3 := by
  change ((lowerCutsetPairLaw K enhanced pHalf_le_primeHalf).map
    (fun ω e => (ω e).2)).event {ω | ω false = true} = 2 / 3
  rw [lowerCutsetPairLaw_map_snd, max_pHalf_primeHalf]
  exact comparison_boolProduct_event_open (fun _ => primeHalf) false

/-- The enhanced coordinate of the stationary ordered pair has probability `5/9`. -/
theorem stationaryPair_lower_open :
    ((lowerCutsetPairLaw K enhanced pHalf_le_primeHalf).map pairLower).event
      {ω | ω false = true} = 5 / 9 := by
  change ((lowerCutsetPairLaw K enhanced pHalf_le_primeHalf).map
    (fun ω e => (ω e).1)).event {ω | ω false = true} = 5 / 9
  rw [lowerCutsetPairLaw_map_fst]
  exact lowerFinProb_enhanced_open

/-- Exact point masses of the normalized FK law. -/
lemma normalizedLaw_mass (ω : parallelGraph.Configuration) :
    normalizedLaw.mass ω =
      ((parallelGraph.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal)
        parallelGraph.freeBoundary ω /
        parallelGraph.partitionFunction (1 / 2 : NNReal) (1 / 2 : NNReal)
        parallelGraph.freeBoundary : NNReal) : ℝ) := by
  rw [normalizedLaw, Glauber.ofPMF_mass, fkPMF_apply]
  simp

/-- Expand any finite sum over the four configurations in the local instance. -/
lemma sum_config_two {M : Type*} [AddCommMonoid M]
    (f : parallelGraph.Configuration → M) :
    (∑ ω, f ω) = f (cfg true true) + f (cfg true false) +
      (f (cfg false true) + f (cfg false false)) := by
  rw [Fintype.sum_equiv (Equiv.boolArrowEquivProd Bool) f
    (fun z => f (cfg z.1 z.2)) (fun x => by
      simpa [cfg] using congrArg f
        ((Equiv.boolArrowEquivProd Bool).symm_apply_apply x).symm)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]

/-- The selected open marginal of the actual normalized FK law is `4/7`. -/
theorem normalizedLaw_open_false :
    normalizedLaw.event {ω | ω false = true} = 4 / 7 := by
  unfold OpenPath.FinProb.event
  rw [sum_config_two]
  simp only [normalizedLaw_mass, cfg_false, Bool.false_eq_true,
    Set.mem_ofPred_eq, ↓reduceIte, fkWeight_cfg_tf, fkWeight_cfg_tt,
    partitionFunction_half]
  norm_num [NNReal.coe_div]

/-- The lower enhancement is strictly below the true FK marginal at the selected
coordinate. In particular, the enhancement does not replace FK by its upper
reference product. -/
theorem enhanced_rate_strictly_lt_fk : (5 / 9 : ℝ) < 4 / 7 := by norm_num

/-- The unit-interval parameters are exactly the actual FK parameters at half. -/
lemma actualLowerParameter_half :
    actualLowerParameter (1 / 2 : NNReal) (by norm_num) = pHalf := rfl

lemma actualPrimeParameter_half :
    actualPrimeParameter (q := (1 / 2 : NNReal)) (r := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) = primeHalf := by
  apply Subtype.ext
  norm_num [actualPrimeParameter, FK.prime]

/-- The two explicit independent factors of the stationary ordered law. -/
def explicitLocalPair (e : parallelGraph.Edge) : FinProb (Bool × Bool) :=
  if e = false then
    FK.Finite.Comparison.boolPair (5 / 9) (2 / 3) (by norm_num) (by norm_num) (by norm_num)
  else
    FK.Finite.Comparison.boolPair (1 / 2) (2 / 3) (by norm_num) (by norm_num) (by norm_num)

/-- The fully explicit IID stationary density: independent ordered pairs with
lower/reference rates `(5/9,2/3)` on the enhanced edge and `(1/2,2/3)` on the
auxiliary edge. -/
def explicitStationaryPairLaw : FinProb (parallelGraph.Edge → Bool × Bool) :=
  FinProb.pi explicitLocalPair

/-- The generic cutset stationary density is exactly the explicit two-factor
product above. -/
theorem stationaryPair_eq_explicit :
    lowerCutsetPairLaw K enhanced pHalf_le_primeHalf = explicitStationaryPairLaw := by
  rw [lowerCutsetPairLaw_eq_pi]
  unfold explicitStationaryPairLaw
  congr 1
  funext e
  cases e
  · apply FinProb.ext
    rintro ⟨a, b⟩
    cases a <;> cases b <;>
      simp [explicitLocalPair, lowerCutsetLocalPair, FK.Finite.Comparison.boolPair,
        max_pHalf_primeHalf] <;>
      exact lowerEnhancedRate_false
  · apply FinProb.ext
    rintro ⟨a, b⟩
    cases a <;> cases b <;>
      simp [explicitLocalPair, lowerCutsetLocalPair, FK.Finite.Comparison.boolPair,
        max_pHalf_primeHalf] <;>
      simpa only [one_div] using lowerEnhancedRate_true

/-- Invariance stated directly for the explicit IID density. -/
theorem explicitStationaryPair_modifiedJump :
    Invariant explicitStationaryPairLaw
      (Glauber.modifiedJump
        (CanonicalDynamics.uniformClock parallelGraph.Edge)
        (lowerCutsetPairConditionals K enhanced pHalf_le_primeHalf)
        enhanced.toFinset
        (CanonicalDynamics.auxiliaryList enhanced.toFinset)) := by
  rw [← stationaryPair_eq_explicit]
  exact stationary_lowerPair_modifiedJump

/-- Correct `q < 1` comparison direction on the actual two-edge model: the
closed-cutset enhanced product is stochastically below the normalized FK law. -/
theorem lowerLaw_stochasticallyDominates_fk :
    StochasticallyDominates (lowerEnhancedLaw K enhanced pHalf_le_primeHalf)
      (parallelGraph.fkMeasure (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal))
        (by norm_num) (by norm_num) parallelGraph.freeBoundary) := by
  letI : Nonempty parallelGraph.Edge := ⟨false⟩
  have h := graphConnectionEvent_lower_comparison_canonical parallelGraph
    (q := (1 / 2 : NNReal)) (r := (1 / 2 : NNReal))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    parallelGraph.freeBoundary enhanced (by exact ⟨false⟩)
  simpa only [actualLowerParameter_half, actualPrimeParameter_half] using h

end

end FK.ParallelCutsetStateDependent

#print axioms FK.ParallelCutsetStateDependent.pHalf_le_primeHalf
#print axioms FK.ParallelCutsetStateDependent.singleton_aux_mem_cutset
#print axioms FK.ParallelCutsetStateDependent.not_hasClosedCutset_of_aux_open
#print axioms FK.ParallelCutsetStateDependent.hasClosedCutset_iff_aux_closed
#print axioms FK.ParallelCutsetStateDependent.certificateEvent_eq_closedCylinder
#print axioms FK.ParallelCutsetStateDependent.certificateProbability_eq_aux_closed
#print axioms FK.ParallelCutsetStateDependent.cutsetWeight_half
#print axioms FK.ParallelCutsetStateDependent.cutsetEpsilon_half
#print axioms FK.ParallelCutsetStateDependent.lowerEnhancedRate_formula
#print axioms FK.ParallelCutsetStateDependent.base_lt_lowerEnhancedRate_lt_prime
#print axioms FK.ParallelCutsetStateDependent.lowerEnhancedRate_false
#print axioms FK.ParallelCutsetStateDependent.lowerEnhancedRate_true
#print axioms FK.ParallelCutsetStateDependent.lowerLaw_enhanced_open
#print axioms FK.ParallelCutsetStateDependent.lowerLaw_enhanced_open_lt_prime
#print axioms FK.ParallelCutsetStateDependent.actualFKRefresh_invariant
#print axioms FK.ParallelCutsetStateDependent.stationary_lowerPair_modifiedJump
#print axioms FK.ParallelCutsetStateDependent.lowerFinProb_event_open
#print axioms FK.ParallelCutsetStateDependent.lowerFinProb_enhanced_open
#print axioms FK.ParallelCutsetStateDependent.lowerFinProb_aux_open
#print axioms FK.ParallelCutsetStateDependent.comparison_boolProduct_event_open
#print axioms FK.ParallelCutsetStateDependent.stationaryPair_reference_open
#print axioms FK.ParallelCutsetStateDependent.stationaryPair_lower_open
#print axioms FK.ParallelCutsetStateDependent.normalizedLaw_mass
#print axioms FK.ParallelCutsetStateDependent.sum_config_two
#print axioms FK.ParallelCutsetStateDependent.normalizedLaw_open_false
#print axioms FK.ParallelCutsetStateDependent.actualPrimeParameter_half
#print axioms FK.ParallelCutsetStateDependent.stationaryPair_eq_explicit
#print axioms FK.ParallelCutsetStateDependent.explicitStationaryPair_modifiedJump
#print axioms FK.ParallelCutsetStateDependent.lowerLaw_stochasticallyDominates_fk
