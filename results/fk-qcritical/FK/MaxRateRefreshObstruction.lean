import FK.FKGlauber
import FK.WiredFKG

/-!
# A constant maximum-rate refresh is not FK Glauber dynamics

On two vertices joined by two parallel edges with free boundary, the exact FK
conditional rate for one edge is `p` when the other edge is open and `p'` when
it is closed. Refreshing unconditionally at the maximum rate `p'` is therefore
not the FK heat bath.

At `q = p = 1/2` this file computes the actual normalized FK open marginal as
`4/7`, the marginal after one constant-`p'` refresh as `2/3`, and hence the
exact discrepancy `2/21`. The calculation uses the literal finite FK PMF and
the library `Glauber.edgeUpdate`; it is a finite obstruction to a naive
stationary enhanced-dynamics construction, not a claim about the proved
state-dependent FK Glauber invariance theorem and not an infinite-volume phase
statement.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Classical

namespace FK.MaxRateRefreshObstruction

open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.Conditional Glauber OpenPath

noncomputable section

-- Use the basic function-space instance locally. The original PMF declarations
-- carry their own configuration instance, which is supplied explicitly below.
attribute [-instance] FK.Finite.LabelledMultigraph.instFintypeConfiguration

/-- The four Boolean configurations on the two parallel labelled edges. -/
def cfg (a b : Bool) : parallelGraph.Configuration :=
  (Equiv.boolArrowEquivProd Bool).symm (a, b)

@[simp] lemma cfg_false (a b : Bool) : cfg a b false = a := rfl
@[simp] lemma cfg_true (a b : Bool) : cfg a b true = b := rfl

lemma cfg_ff_eq_allClosed : cfg false false = parallelGraph.allClosed := by
  funext e
  cases e <;> rfl

/-- Both edges closed has weight `(1-p)² q²`. -/
lemma fkWeight_cfg_ff (q p : NNReal) :
    parallelGraph.fkWeight q p parallelGraph.freeBoundary (cfg false false) =
      (1 - p) ^ 2 * q ^ 2 := by
  rw [fkWeight, cfg_ff_eq_allClosed,
    parallelGraph_componentCount_of_allClosed]
  simp [edgeWeight, LabelledMultigraph.allClosed]

/-- Only the second labelled edge open has weight `p(1-p)q`. -/
lemma fkWeight_cfg_ft (q p : NNReal) :
    parallelGraph.fkWeight q p parallelGraph.freeBoundary (cfg false true) =
      p * (1 - p) * q := by
  rw [fkWeight, parallelGraph_componentCount_of_open
    ⟨true, by simp [cfg]⟩]
  simp [edgeWeight, cfg, mul_comm]

/-- Only the first labelled edge open has weight `p(1-p)q`. -/
lemma fkWeight_cfg_tf (q p : NNReal) :
    parallelGraph.fkWeight q p parallelGraph.freeBoundary (cfg true false) =
      p * (1 - p) * q := by
  rw [fkWeight, parallelGraph_componentCount_of_open
    ⟨false, by simp [cfg]⟩]
  simp [edgeWeight, cfg, mul_comm]

/-- Both edges open has weight `p²q`. -/
lemma fkWeight_cfg_tt (q p : NNReal) :
    parallelGraph.fkWeight q p parallelGraph.freeBoundary (cfg true true) =
      p ^ 2 * q := by
  rw [fkWeight, parallelGraph_componentCount_of_open
    ⟨false, by simp [cfg]⟩]
  simp [edgeWeight, cfg, mul_comm]

/-- Expand any finite sum over the four configurations as the explicit four
terms, ordered `(true,true)`, `(true,false)`, `(false,true)`,
`(false,false)`. -/
lemma sum_config {M : Type*} [AddCommMonoid M]
    (f : parallelGraph.Configuration → M) :
    (∑ ω, f ω) = f (cfg true true) + f (cfg true false) +
      (f (cfg false true) + f (cfg false false)) := by
  rw [Fintype.sum_equiv (Equiv.boolArrowEquivProd Bool) f
    (fun z => f (cfg z.1 z.2)) (fun x => by
      simpa [cfg] using congrArg f
        ((Equiv.boolArrowEquivProd Bool).symm_apply_apply x).symm)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]

/-- The exact partition function at `q = p = 1/2` is `7/16`. -/
lemma partitionFunction_half :
    parallelGraph.partitionFunction (1 / 2 : NNReal) (1 / 2 : NNReal)
      parallelGraph.freeBoundary = 7 / 16 := by
  unfold partitionFunction
  rw [@Fintype.sum_equiv parallelGraph.Configuration (Bool × Bool) NNReal
    (parallelGraph.instFintypeConfiguration) inferInstance inferInstance
    (Equiv.boolArrowEquivProd Bool)
    (parallelGraph.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal)
      parallelGraph.freeBoundary)
    (fun z => parallelGraph.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal)
      parallelGraph.freeBoundary (cfg z.1 z.2)) (fun x => by simp [cfg])]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool,
    fkWeight_cfg_ff, fkWeight_cfg_ft, fkWeight_cfg_tf, fkWeight_cfg_tt]
  apply NNReal.eq
  norm_num [NNReal.coe_sub, NNReal.coe_div, pow_two]

/-- The actual finite FK law as a real-mass finite probability law. -/
noncomputable def parallelLaw :
    FinProb parallelGraph.Configuration :=
  Glauber.ofPMF (parallelGraph.fkPMF
    (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal))
    (by norm_num) (by norm_num) parallelGraph.freeBoundary)

lemma parallelLaw_mass (ω : parallelGraph.Configuration) :
    parallelLaw.mass ω =
      ((parallelGraph.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal)
        parallelGraph.freeBoundary ω /
        parallelGraph.partitionFunction (1 / 2 : NNReal) (1 / 2 : NNReal)
        parallelGraph.freeBoundary : NNReal) : ℝ) := by
  rw [parallelLaw, Glauber.ofPMF_mass, fkPMF_apply]
  simp

/-- The literal finite FK open marginal at the first edge is `4/7`. -/
theorem parallelLaw_open_false :
    parallelLaw.event {ω | ω false = true} = 4 / 7 := by
  unfold OpenPath.FinProb.event
  rw [sum_config]
  simp only [parallelLaw_mass, cfg_false, Bool.false_eq_true,
    Set.mem_ofPred_eq, ↓reduceIte, fkWeight_cfg_tf, fkWeight_cfg_tt,
    partitionFunction_half]
  norm_num [NNReal.coe_div]

/-- Event probability under a bind, written fibre by fibre. -/
lemma event_bind {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinProb α) (κ : α → FinProb β) (A : Set β) :
    (μ.bind κ).event A = ∑ a, μ.mass a * (κ a).event A := by
  simp only [FinProb.event, FinProb.mass_bind]
  calc
    (∑ b, if b ∈ A then (∑ a, μ.mass a * (κ a).mass b) else 0) =
        ∑ b, ∑ a, if b ∈ A then μ.mass a * (κ a).mass b else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : b ∈ A <;> simp [hb]
    _ = ∑ a, ∑ b, if b ∈ A then μ.mass a * (κ a).mass b else 0 :=
      Finset.sum_comm
    _ = ∑ a, μ.mass a * (∑ b, if b ∈ A then (κ a).mass b else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : b ∈ A <;> simp [hb]

/-- A one-coordinate refresh has the stated open probability, determined only
by its new-bit law and independent of the old configuration. -/
lemma edgeUpdate_open_event {E : Type*} [Fintype E] [DecidableEq E]
    (c : EdgeConditionals Bool E) (e : E) (ω : E → Bool) :
    (edgeUpdate c e ω).event {η | η e = true} =
      (c e (fun f => ω f.1)).mass true := by
  rw [edgeUpdate_eq_map, FinProb.event_map]
  simp

/-- View a full configuration as the off-edge restriction at the first edge. -/
noncomputable def offFalse (ω : parallelGraph.Configuration) :
    OffConfig Bool parallelGraph.Edge false :=
  fun f => ω f.1

/-- With the parallel auxiliary edge open, its endpoints are connected without
the distinguished first edge. -/
lemma endpointsConnectedWithout_other_open :
    endpointsConnectedWithout parallelGraph parallelGraph.freeBoundary false
      (Glauber.FKBridge.offConfiguration parallelGraph parallelGraph.freeBoundary
        false (offFalse (cfg false true))) := by
  unfold endpointsConnectedWithout
  apply SimpleGraph.Adj.reachable
  refine ⟨Bool.false_ne_true, Or.inr ⟨true, ?_, Or.inl ⟨rfl, rfl⟩⟩⟩
  simp [Glauber.FKBridge.offConfiguration, offFalse, FK.FiniteFiber.withEdge,
    Glauber.configSplit, Equiv.funSplitAt_symm_apply, cfg]

/-- The actual FK conditional rate is `p = 1/2` on the connected off-edge state. -/
theorem openRate_other_open :
    Glauber.FKBridge.openRate parallelGraph
      (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal))
      parallelGraph.freeBoundary false (offFalse (cfg false true)) = 1 / 2 := by
  simp [Glauber.FKBridge.openRate, endpointsConnectedWithout_other_open]

/-- With the parallel auxiliary edge closed, the off-edge connection fails. -/
lemma not_endpointsConnectedWithout_other_closed :
    ¬ endpointsConnectedWithout parallelGraph parallelGraph.freeBoundary false
      (Glauber.FKBridge.offConfiguration parallelGraph parallelGraph.freeBoundary
        false (offFalse (cfg false false))) := by
  intro hconn
  unfold endpointsConnectedWithout at hconn
  have hclosed : @FK.FiniteFiber.withEdge parallelGraph.Edge
      (fun _ _ => Classical.propDecidable _) false false
      (Glauber.FKBridge.offConfiguration parallelGraph parallelGraph.freeBoundary
        false (offFalse (cfg false false))) = parallelGraph.allClosed := by
    funext e
    cases e <;> simp [Glauber.FKBridge.offConfiguration, offFalse,
      FK.FiniteFiber.withEdge, Glauber.configSplit, Equiv.funSplitAt_symm_apply,
      cfg, LabelledMultigraph.allClosed]
  rw [hclosed, connectionGraph_free_allClosed] at hconn
  have h := SimpleGraph.reachable_bot.mp hconn
  simp at h

/-- On the disconnected off-edge state the actual FK rate is the larger
`p' = 2/3`; this is exactly the state discarded by a constant refresh. -/
theorem openRate_other_closed :
    Glauber.FKBridge.openRate parallelGraph
      (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal))
      parallelGraph.freeBoundary false (offFalse (cfg false false)) = 2 / 3 := by
  norm_num [Glauber.FKBridge.openRate, not_endpointsConnectedWithout_other_closed,
    FK.prime]

/-- The same edge-refreshing conditionals at every coordinate, with common
rate `r`. This deliberately discards the other-edge FK connection state. -/
noncomputable def constantConditionals {E : Type*} [Fintype E] [DecidableEq E]
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : EdgeConditionals Bool E :=
  fun _ _ => Glauber.FKBridge.boolLaw r hr

/-- One refresh at every coordinate with the common maximum FK rate `p'`. -/
noncomputable def primeConditionals : EdgeConditionals Bool parallelGraph.Edge :=
  constantConditionals (FK.prime (1 / 2 : ℝ) (1 / 2 : ℝ))
    (FK.prime_mem_Icc (by norm_num) (by norm_num) (by norm_num))

/-- The post-refresh open marginal is exactly `2/3`. -/
theorem refreshed_open_false :
    (parallelLaw.bind (edgeUpdate primeConditionals false)).event
      {ω | ω false = true} = 2 / 3 := by
  rw [event_bind]
  simp only [edgeUpdate_open_event, primeConditionals, constantConditionals,
    Glauber.FKBridge.boolLaw_true]
  rw [← Finset.sum_mul, parallelLaw.sum_mass, one_mul]
  norm_num [FK.prime]

/-- The max-rate refresh changes the open marginal by exactly `2/21`. -/
theorem refresh_discrepancy :
    (parallelLaw.bind (edgeUpdate primeConditionals false)).event
        {ω | ω false = true} - parallelLaw.event {ω | ω false = true} =
      2 / 21 := by
  rw [refreshed_open_false, parallelLaw_open_false]
  norm_num

/-- Consequently the constant maximum-rate update is not stationary for the
actual normalized FK law. -/
theorem primeRefresh_not_invariant :
    ¬ Invariant parallelLaw (edgeUpdate primeConditionals false) := by
  intro h
  have he := congrArg (fun μ : FinProb parallelGraph.Configuration =>
    μ.event {ω | ω false = true}) h
  rw [refreshed_open_false, parallelLaw_open_false] at he
  norm_num at he

end

end FK.MaxRateRefreshObstruction

#print axioms FK.MaxRateRefreshObstruction.partitionFunction_half
#print axioms FK.MaxRateRefreshObstruction.parallelLaw_open_false
#print axioms FK.MaxRateRefreshObstruction.endpointsConnectedWithout_other_open
#print axioms FK.MaxRateRefreshObstruction.openRate_other_open
#print axioms FK.MaxRateRefreshObstruction.not_endpointsConnectedWithout_other_closed
#print axioms FK.MaxRateRefreshObstruction.openRate_other_closed
#print axioms FK.MaxRateRefreshObstruction.refreshed_open_false
#print axioms FK.MaxRateRefreshObstruction.refresh_discrepancy
#print axioms FK.MaxRateRefreshObstruction.primeRefresh_not_invariant
