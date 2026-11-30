import FK.ParallelCutsetStateDependent
import FK.MarkovFactorization
import FK.DeviceBounds

/-!
# State-dependent enhancement on disjoint parallel-pair devices

This module extends the exact two-parallel-edge closed-cutset construction to an
arbitrary finite disjoint family of such devices.  One edge in each component
is enhanced.  The actual sigma-disjoint labelled multigraph and its free
boundary are used throughout.

For a selected edge, connection without that edge is equivalent to openness of
the auxiliary in the same component.  The singleton auxiliary is therefore a
permitted cutset and the certificate has probability `1 - r_aux`.  Consequently
its lower enhanced rate is `p + (p' - p) (1 - p')`, while all auxiliary rates
remain `p`.  The same statement is proved simultaneously in every component;
there are no cross-component detours.

The genuine certificate-dependent ordered lower product is invariant for the
actual modified jump for every `p ≤ p'` on a nonempty finite family.  Genuine
FK singleton refresh preserves the normalized FK law at arbitrary admissible
parameters, and currying identifies that law with the product of the component
FK laws.  The actual `q < 1` comparison is included for all interior parameters.

At `q = p = 1/2`, every selected enhanced rate is `5/9` and every actual FK
component marginal is `4/7`.  All selected edges are simultaneously open with
mass `(5/9)^|C|` in the lower product and `(4/7)^|C|` under actual FK; on two
devices these are `25/81 < 16/49`.  The enhanced product is not called FK.

Scope: this is a finite disconnected-device result.  It does not construct an
infinite-volume limit, a DLR singleton, an AG critical shift, or a theorem for
devices coupled by additional edges or boundary wiring.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal unitInterval Classical

namespace FK.DisjointParallelStateDependent

open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.Conditional
open Glauber OpenPath FKEnhancement
open FK.MaxRateRefreshObstruction
open FK.ParallelCutsetStateDependent
open FK.Finite.MarkovFactorization

noncomputable section

attribute [-instance] FK.Finite.LabelledMultigraph.instFintypeConfiguration

/-- Any witnessed closed cutset rules out the connection event on the
current configuration. -/
theorem not_event_of_hasClosedCutset {E : Type*} [Fintype E]
    {K : E → Configuration E → Prop} {enhanced : Set E} {e : E}
    {ω : Configuration E} (h : HasClosedCutset K enhanced e ω) : ¬ K e ω := by
  rcases h with ⟨χ, hχ, hclosed⟩
  exact hχ.2 ω hclosed

lemma withEdge_sigma_uncurry {C : Type*} [Fintype C]
    (G : C → LabelledMultigraph) (c : C) (a : (G c).Edge)
    (ω : ∀ d, (G d).Configuration) :
    @FK.FiniteFiber.withEdge (Sigma fun d => (G d).Edge)
        (fun _ _ => Classical.propDecidable _) ⟨c, a⟩ false (Sigma.uncurry ω) =
      Sigma.uncurry (Function.update ω c
        (@FK.FiniteFiber.withEdge (G c).Edge (fun _ _ => Classical.propDecidable _)
          a false (ω c))) := by
  letI rawDec : DecidableEq (Sigma fun d => (G d).Edge) :=
    fun _ _ => Classical.propDecidable _
  letI fibreDec (d : C) : DecidableEq (G d).Edge :=
    fun _ _ => Classical.propDecidable _
  unfold FK.FiniteFiber.withEdge
  funext ⟨d, b⟩
  unfold Sigma.uncurry
  by_cases hdc : d = c
  · subst d
    by_cases hba : b = a
    · subst b
      rw [Function.update_self]
      dsimp only
      rw [Function.update_self, Function.update_self]
    · have hs : (⟨c, b⟩ : Sigma fun d => (G d).Edge) ≠ ⟨c, a⟩ := by
        intro h
        apply hba
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
      rw [Function.update_of_ne hs]
      dsimp only
      rw [Function.update_self, Function.update_of_ne hba]
  · have hs : (⟨d, b⟩ : Sigma fun d => (G d).Edge) ≠ ⟨c, a⟩ := by
      intro h
      exact hdc (congrArg Sigma.fst h)
    rw [Function.update_of_ne hs]
    change ω d b = (Function.update ω c
      (@FK.FiniteFiber.withEdge (G c).Edge (fun _ _ => Classical.propDecidable _)
        a false (ω c)) d) b
    rw [Function.update_of_ne hdc]


/-- Connecting the endpoints of an edge in a disjoint family is exactly the
corresponding connection event in its own fibre. -/
theorem graphConnectionEvent_sigmaDisjointSum_free {C : Type*} [Fintype C]
    (G : C → LabelledMultigraph) (c : C) (a : (G c).Edge)
    (ω : ∀ d, (G d).Configuration) :
    graphConnectionEvent (sigmaDisjointSum G) (sigmaDisjointSum G).freeBoundary
        ⟨c, a⟩ (joinPiConfig ω) ↔
      graphConnectionEvent (G c) (G c).freeBoundary a (ω c) := by
  let ω' : ∀ d, (G d).Configuration := Function.update ω c
    (@FK.FiniteFiber.withEdge (G c).Edge (fun _ _ => Classical.propDecidable _)
      a false (ω c))
  have hwith : @FK.FiniteFiber.withEdge (sigmaDisjointSum G).Edge
      (fun _ _ => Classical.propDecidable _) ⟨c, a⟩ false (joinPiConfig ω) =
      joinPiConfig ω' := by
    exact withEdge_sigma_uncurry G c a ω
  unfold graphConnectionEvent endpointsConnectedWithout
  erw [hwith, connectionGraph_sigmaDisjointSum_free]
  change (SimpleGraph.sigmaFamily (fun d =>
    (G d).connectionGraph (G d).freeBoundary (ω' d))).Reachable
      (⟨c, (G c).source a⟩ : Sigma fun d => (G d).Vertex)
      ⟨c, (G c).target a⟩ ↔ _
  have hωc : ω' c = @FK.FiniteFiber.withEdge (G c).Edge
      (fun _ _ => Classical.propDecidable _) a false (ω c) := by
    simp [ω']
  constructor
  · intro h
    obtain ⟨d, u, v, hu, hv, huv⟩ :=
      SimpleGraph.exists_fibre_of_sigmaFamily_reachable h
    have hdc : c = d := congrArg Sigma.fst hu
    subst d
    cases hu
    cases hv
    rwa [hωc] at huv
  · intro h
    apply SimpleGraph.reachable_sigmaFamily_of_fibre
    rwa [hωc]


/-- On one parallel pair, the endpoints of the first edge are connected
without it exactly when the second edge is open. -/
lemma parallel_connection_iff_aux_open (ω : parallelGraph.Configuration) :
    graphConnectionEvent parallelGraph parallelGraph.freeBoundary false ω ↔
      ω true = true := by
  constructor
  · intro hconn
    cases hω : ω true with
    | false =>
        have hcert := (ParallelCutsetStateDependent.hasClosedCutset_iff_aux_closed ω).2 hω
        exact (not_event_of_hasClosedCutset hcert hconn).elim
    | true => rfl
  · intro hω
    unfold graphConnectionEvent endpointsConnectedWithout
    apply SimpleGraph.Adj.reachable
    refine ⟨Bool.false_ne_true, Or.inr ⟨true, ?_, Or.inl ⟨rfl, rfl⟩⟩⟩
    simpa [FK.FiniteFiber.withEdge] using hω

/-- An arbitrary finite disjoint family of two-parallel-edge devices. -/
abbrev parallelFamily (C : Type*) [Fintype C] : LabelledMultigraph :=
  sigmaDisjointSum (fun _ : C => parallelGraph)

/-- The enhanced edge of device `c`. -/
def selectedEdge {C : Type*} [Fintype C] (c : C) : (parallelFamily C).Edge := ⟨c, false⟩

/-- The unique auxiliary edge of device `c`. -/
def auxiliaryEdge {C : Type*} [Fintype C] (c : C) : (parallelFamily C).Edge := ⟨c, true⟩

/-- One enhanced edge in every device. -/
def enhancedEdges (C : Type*) [Fintype C] : Set (parallelFamily C).Edge :=
  Set.range selectedEdge

/-- The actual finite-graph connection event on the family. -/
abbrev familyK (C : Type*) [Fintype C] :
    (parallelFamily C).Edge → Configuration (parallelFamily C).Edge → Prop :=
  graphConnectionEvent (parallelFamily C) (parallelFamily C).freeBoundary

/-- The connection event of a selected edge depends only on its own auxiliary;
in particular, no other device can supply a detour. -/
theorem family_selected_connection_iff_aux_open {C : Type*} [Fintype C]
    (c : C) (ρ : (parallelFamily C).Configuration) :
    familyK C (selectedEdge c) ρ ↔ ρ (auxiliaryEdge c) = true := by
  let ω : ∀ _ : C, parallelGraph.Configuration := splitPiConfig (fun _ : C => parallelGraph) ρ
  have hρ : joinPiConfig ω = ρ := by
    exact (splitPiConfig (fun _ : C => parallelGraph)).symm_apply_apply ρ
  change graphConnectionEvent (parallelFamily C) (parallelFamily C).freeBoundary
    (selectedEdge c) ρ ↔ _
  rw [← hρ]
  change graphConnectionEvent (sigmaDisjointSum (fun _ : C => parallelGraph))
    (sigmaDisjointSum (fun _ : C => parallelGraph)).freeBoundary
    (⟨c, false⟩ : Sigma fun _ : C => Bool) (joinPiConfig ω) ↔ ω c true = true
  rw [graphConnectionEvent_sigmaDisjointSum_free]
  exact parallel_connection_iff_aux_open (ω c)

/-- The singleton containing a device's own auxiliary is an allowed closed
cutset for its selected edge. -/
theorem singleton_own_aux_mem_cutset {C : Type*} [Fintype C] (c : C) :
    ({auxiliaryEdge c} : Set (parallelFamily C).Edge) ∈
      CutsetFamily (familyK C) (enhancedEdges C) (selectedEdge c) := by
  constructor
  · intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst a
    constructor
    · rintro ⟨d, hd⟩
      have h := congrArg (fun e : (parallelFamily C).Edge => e.2) hd
      simp [selectedEdge, auxiliaryEdge] at h
    · intro heq
      have h := congrArg (fun e : (parallelFamily C).Edge => e.2) heq
      simp [selectedEdge, auxiliaryEdge] at h
  · intro ρ hclosed hconn
    have haux : ρ (auxiliaryEdge c) = false := hclosed (auxiliaryEdge c) rfl
    have hopen := (family_selected_connection_iff_aux_open c ρ).1 hconn
    rw [haux] at hopen
    contradiction

/-- On a configuration with the own auxiliary open, there is no permitted
closed cutset for the selected edge. -/
theorem not_family_hasClosedCutset_of_aux_open {C : Type*} [Fintype C]
    {c : C} {ρ : (parallelFamily C).Configuration}
    (hρ : ρ (auxiliaryEdge c) = true) :
    ¬ HasClosedCutset (familyK C) (enhancedEdges C) (selectedEdge c) ρ := by
  intro hcert
  exact not_event_of_hasClosedCutset hcert
    ((family_selected_connection_iff_aux_open c ρ).2 hρ)

/-- The exact certificate event in each device is closure of its own auxiliary. -/
theorem family_hasClosedCutset_iff_aux_closed {C : Type*} [Fintype C]
    (c : C) (ρ : (parallelFamily C).Configuration) :
    HasClosedCutset (familyK C) (enhancedEdges C) (selectedEdge c) ρ ↔
      ρ (auxiliaryEdge c) = false := by
  constructor
  · intro h
    cases hρ : ρ (auxiliaryEdge c) with
    | false => rfl
    | true => exact (not_family_hasClosedCutset_of_aux_open hρ h).elim
  · intro hρ
    exact ⟨{auxiliaryEdge c}, singleton_own_aux_mem_cutset c, by simpa using hρ⟩

theorem family_certificateEvent_eq_closedCylinder {C : Type*} [Fintype C] (c : C) :
    certificateEvent (familyK C) (enhancedEdges C) (selectedEdge c) =
      closedCylinder {auxiliaryEdge c} := by
  ext ρ
  change HasClosedCutset (familyK C) (enhancedEdges C) (selectedEdge c) ρ ↔
    ∀ a ∈ ({auxiliaryEdge c} : Finset (parallelFamily C).Edge), ρ a = false
  rw [family_hasClosedCutset_iff_aux_closed]
  simp

/-- The reference-law certificate mass remains `1-r_aux` in an arbitrary
finite disjoint family. -/
theorem family_certificateProbability_eq_aux_closed {C : Type*} [Fintype C]
    (c : C) (r : (parallelFamily C).Edge → unitInterval) :
    certificateProbability (familyK C) (enhancedEdges C) (selectedEdge c) r =
      1 - (r (auxiliaryEdge c) : ℝ) := by
  unfold certificateProbability
  rw [family_certificateEvent_eq_closedCylinder, bernoulliProduct_closedCylinder]
  simp [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

/-- Every selected edge has the same genuinely state-dependent lower enhanced
rate as the original two-edge device. -/
theorem family_lowerEnhancedRate_selected {C : Type*} [Fintype C]
    (p p' : unitInterval) (hp : p ≤ p') (c : C) :
    lowerEnhancedRate (familyK C) (enhancedEdges C) p p' (selectedEdge c) =
      (p : ℝ) + ((p' : ℝ) - p) * (1 - (p' : ℝ)) := by
  classical
  rw [lowerEnhancedRate, if_pos (show selectedEdge c ∈ enhancedEdges C by
    exact ⟨c, rfl⟩), cutsetEpsilon, cutsetWeight, max_eq_right hp,
    family_certificateProbability_eq_aux_closed, closedCutsetEnhancement_of_le hp]

/-- Auxiliary coordinates retain the base rate. -/
theorem family_lowerEnhancedRate_aux {C : Type*} [Fintype C]
    (p p' : unitInterval) (c : C) :
    lowerEnhancedRate (familyK C) (enhancedEdges C) p p' (auxiliaryEdge c) =
      (p : ℝ) := by
  classical
  rw [lowerEnhancedRate, if_neg]
  rintro ⟨d, hd⟩
  have h := congrArg (fun e : (parallelFamily C).Edge => e.2) hd
  simp [selectedEdge, auxiliaryEdge] at h


/-- The finite set containing exactly one selected edge per device. -/
noncomputable def selectedEdgeFinset (C : Type*) [Fintype C] :
    Finset (parallelFamily C).Edge :=
  Finset.univ.image selectedEdge

lemma selectedEdge_injective {C : Type*} [Fintype C] :
    Function.Injective (@selectedEdge C inferInstance) := by
  intro c d h
  exact congrArg Sigma.fst h

@[simp] lemma card_selectedEdgeFinset (C : Type*) [Fintype C] :
    (selectedEdgeFinset C).card = Fintype.card C := by
  rw [selectedEdgeFinset, Finset.card_image_of_injective _ selectedEdge_injective,
    Finset.card_univ]

/-- At the original half parameters, every selected edge has exact rate `5/9`. -/
theorem family_lowerEnhancedRate_selected_half {C : Type*} [Fintype C] (c : C) :
    lowerEnhancedRate (familyK C) (enhancedEdges C)
      pHalf primeHalf (selectedEdge c) = 5 / 9 := by
  rw [family_lowerEnhancedRate_selected pHalf primeHalf pHalf_le_primeHalf]
  norm_num [coe_pHalf, coe_primeHalf]

/-- At the original half parameters, every auxiliary edge has exact rate `1/2`. -/
theorem family_lowerEnhancedRate_aux_half {C : Type*} [Fintype C] (c : C) :
    lowerEnhancedRate (familyK C) (enhancedEdges C)
      pHalf primeHalf (auxiliaryEdge c) = 1 / 2 := by
  exact family_lowerEnhancedRate_aux pHalf primeHalf c

/-- A nonempty device family has a nonempty global edge type. -/
noncomputable instance parallelFamily_nonemptyEdge (C : Type*) [Fintype C] [Nonempty C] :
    Nonempty (parallelFamily C).Edge :=
  ⟨selectedEdge (Classical.choice (inferInstance : Nonempty C))⟩

/-- For every ordered pair of parameters, the actual certificate-dependent IID
ordered lower law is invariant for the modified jump on the whole family. -/
theorem family_stationary_lowerPair_modifiedJump_parameters
    (C : Type*) [Fintype C] [Nonempty C] (p p' : unitInterval) (hp : p ≤ p') :
    Invariant (lowerCutsetPairLaw (familyK C) (enhancedEdges C) hp)
      (Glauber.modifiedJump
        (CanonicalDynamics.uniformClock (parallelFamily C).Edge)
        (lowerCutsetPairConditionals (familyK C) (enhancedEdges C) hp)
        (enhancedEdges C).toFinset
        (CanonicalDynamics.auxiliaryList (enhancedEdges C).toFinset)) := by
  exact lowerCutsetPairLaw_modifiedJump_invariant (familyK C) (enhancedEdges C)
    hp (CanonicalDynamics.uniformClock (parallelFamily C).Edge)
    (CanonicalDynamics.auxiliaryList (enhancedEdges C).toFinset)
    (CanonicalDynamics.auxiliaryList_spec (enhancedEdges C).toFinset)

/-- The original half-parameter stationary law is the corresponding instance
of the general state-dependent modified-jump invariance. -/
theorem family_stationary_lowerPair_modifiedJump (C : Type*) [Fintype C] [Nonempty C] :
    Invariant (lowerCutsetPairLaw (familyK C) (enhancedEdges C) pHalf_le_primeHalf)
      (Glauber.modifiedJump
        (CanonicalDynamics.uniformClock (parallelFamily C).Edge)
        (lowerCutsetPairConditionals (familyK C) (enhancedEdges C) pHalf_le_primeHalf)
        (enhancedEdges C).toFinset
        (CanonicalDynamics.auxiliaryList (enhancedEdges C).toFinset)) := by
  exact family_stationary_lowerPair_modifiedJump_parameters C pHalf primeHalf
    pHalf_le_primeHalf

/-- The simultaneous all-selected-open event has the exact product mass in
an arbitrary finite disjoint family. -/
theorem family_lowerLaw_allSelectedOpen_toReal {C : Type*} [Fintype C]
    (p p' : unitInterval) (hp : p ≤ p') :
    (lowerEnhancedLaw (familyK C) (enhancedEdges C) hp
      (EnhancedTransport.openCylinder (selectedEdgeFinset C))).toReal =
      ((p : ℝ) + ((p' : ℝ) - p) * (1 - (p' : ℝ))) ^ Fintype.card C := by
  rw [lowerEnhancedLaw, EnhancedTransport.bernoulliProduct_openCylinder,
    ENNReal.toReal_prod]
  have hrate : ∀ a ∈ selectedEdgeFinset C,
      (bernoulliMeasure true false (lowerEnhancedRates (familyK C)
        (enhancedEdges C) hp a) ({true} : Set Bool)).toReal =
        (p : ℝ) + ((p' : ℝ) - p) * (1 - (p' : ℝ)) := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    simpa [unitInterval.coe_toNNReal, lowerEnhancedRates] using
      family_lowerEnhancedRate_selected p p' hp c
  rw [Finset.prod_congr rfl (fun a ha => hrate a ha)]
  simp [card_selectedEdgeFinset]

/-- At `q=p=1/2`, all selected edges are simultaneously open in the enhanced
product with probability `(5/9)^|C|`. -/
theorem family_lowerLaw_allSelectedOpen_half (C : Type*) [Fintype C] :
    (lowerEnhancedLaw (familyK C) (enhancedEdges C) pHalf_le_primeHalf
      (EnhancedTransport.openCylinder (selectedEdgeFinset C))).toReal =
      (5 / 9 : ℝ) ^ Fintype.card C := by
  rw [family_lowerLaw_allSelectedOpen_toReal pHalf primeHalf pHalf_le_primeHalf]
  norm_num [coe_pHalf, coe_primeHalf]


/-- The actual normalized free FK measure on the disjoint family at the
original `q=p=1/2` parameters. -/
noncomputable def familyFKMeasure (C : Type*) [Fintype C] :
    Measure (parallelFamily C).Configuration :=
  (parallelFamily C).fkMeasure (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal))
    (by norm_num) (by norm_num) (parallelFamily C).freeBoundary

/-- Splitting the actual FK configuration gives exactly the independent
product of the normalized FK laws of all devices. -/
theorem family_fk_split (C : Type*) [Fintype C] :
    Measure.map (splitPiConfig (fun _ : C => parallelGraph)) (familyFKMeasure C) =
      Measure.pi (fun _ : C => parallelGraph.fkMeasure
        (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal))
        (by norm_num) (by norm_num) parallelGraph.freeBoundary) := by
  exact map_splitPiConfig_fkMeasure_sigmaDisjointSum (fun _ : C => parallelGraph)
    (by norm_num) (by norm_num)

/-- Every genuine FK singleton refresh leaves the actual normalized family FK
law invariant.  No constant-prime refresh is substituted. -/
theorem family_actualFKRefresh_invariant (C : Type*) [Fintype C]
    (e : (parallelFamily C).Edge) :
    Invariant (Glauber.ofPMF ((parallelFamily C).fkPMF
      (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) (parallelFamily C).freeBoundary))
      (edgeUpdate (Glauber.FKBridge.edgeConditionals (parallelFamily C)
        (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal))
        (by norm_num) (by norm_num) (parallelFamily C).freeBoundary) e) := by
  apply edgeUpdate_invariant
  exact Glauber.FKBridge.fk_hasEdgeConditional (parallelFamily C)
    (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal))
    (by norm_num) (by norm_num) (parallelFamily C).freeBoundary e

/-- The real open mass of one normalized parallel-pair FK law is `4/7`. -/
lemma parallel_fkMeasure_open_false_toReal :
    (parallelGraph.fkMeasure (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) parallelGraph.freeBoundary
      {ω | ω false = true}).toReal = 4 / 7 := by
  have hmeasure : MaxRateRefreshObstruction.parallelLaw.toPMF.toMeasure =
      parallelGraph.fkMeasure (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal))
        (by norm_num) (by norm_num) parallelGraph.freeBoundary := by
    unfold MaxRateRefreshObstruction.parallelLaw
    rw [OpenPath.FinProb.toPMF_Glauber_ofPMF]
    rfl
  rw [← hmeasure, OpenPath.FinProb.toPMF_toMeasure_toReal]
  exact MaxRateRefreshObstruction.parallelLaw_open_false

/-- The all-selected cylinder correctorresponds under currying to the full
product of the one-device selected-open events. -/
lemma splitPiConfig_preimage_allSelected (C : Type*) [Fintype C] :
    (splitPiConfig (fun _ : C => parallelGraph)) ⁻¹'
      (Set.univ.pi (fun _ : C => {ω : parallelGraph.Configuration | ω false = true})) =
      EnhancedTransport.openCylinder (selectedEdgeFinset C) := by
  ext ρ
  rw [EnhancedTransport.mem_openCylinder]
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq,
    forall_const, splitPiConfig]
  constructor
  · intro h a ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    exact h c
  · intro h c
    exact h (selectedEdge c) (by
      exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩)

/-- The actual normalized FK probability that every selected edge is open is
`(4/7)^|C|`, by exact product factorization rather than a prime-rate model. -/
theorem family_fk_allSelectedOpen_half (C : Type*) [Fintype C] :
    (familyFKMeasure C (EnhancedTransport.openCylinder (selectedEdgeFinset C))).toReal =
      (4 / 7 : ℝ) ^ Fintype.card C := by
  letI (c : C) : IsProbabilityMeasure (parallelGraph.fkMeasure
      (q := (1 / 2 : NNReal)) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) parallelGraph.freeBoundary) :=
    FK.Finite.LabelledMultigraph.fkMeasure_isProbabilityMeasure parallelGraph
      (by norm_num) (by norm_num) parallelGraph.freeBoundary
  rw [← splitPiConfig_preimage_allSelected]
  rw [← Measure.map_apply (by fun_prop) (MeasurableSet.of_discrete)]
  rw [family_fk_split, Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [parallel_fkMeasure_open_false_toReal]
  simp [div_pow]


/-- On the strict parameter interval, every selected edge in the family has a
strict improvement over the base rate and remains strictly below `p'`. -/
theorem family_base_lt_lowerEnhancedRate_lt_prime {C : Type*} [Fintype C]
    {p p' : unitInterval} (hp : p ≤ p') (hpp' : p < p')
    (hp'0 : 0 < p') (hp'1 : p' < 1) (c : C) :
    (p : ℝ) < lowerEnhancedRate (familyK C) (enhancedEdges C) p p' (selectedEdge c) ∧
      lowerEnhancedRate (familyK C) (enhancedEdges C) p p' (selectedEdge c) <
        (p' : ℝ) := by
  rw [family_lowerEnhancedRate_selected p p' hp c]
  have hdiff : 0 < (p' : ℝ) - p := sub_pos.mpr hpp'
  have hclosed : 0 < 1 - (p' : ℝ) := sub_pos.mpr hp'1
  have hpositive : 0 < ((p' : ℝ) - p) * (1 - (p' : ℝ)) := mul_pos hdiff hclosed
  have hback : 0 < ((p' : ℝ) - p) * (p' : ℝ) := mul_pos hdiff hp'0
  constructor <;> nlinarith

/-- The actual `q<1` closed-cutset comparison holds on the entire disjoint
family against its normalized FK measure. -/
theorem family_lowerLaw_stochasticallyDominates_fk (C : Type*) [Fintype C] [Nonempty C] :
    StochasticallyDominates
      (lowerEnhancedLaw (familyK C) (enhancedEdges C) pHalf_le_primeHalf)
      (familyFKMeasure C) := by
  have h := graphConnectionEvent_lower_comparison_canonical (parallelFamily C)
    (q := (1 / 2 : NNReal)) (r := (1 / 2 : NNReal))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (parallelFamily C).freeBoundary (enhancedEdges C) (inferInstance)
  simpa only [ParallelCutsetStateDependent.actualLowerParameter_half,
    ParallelCutsetStateDependent.actualPrimeParameter_half, familyFKMeasure] using h

/-- For every nonempty finite family, the simultaneous selected-open mass is
strictly smaller in the enhanced lower product than under actual FK. -/
theorem family_lower_allSelected_lt_fk (C : Type*) [Fintype C] [Nonempty C] :
    (lowerEnhancedLaw (familyK C) (enhancedEdges C) pHalf_le_primeHalf
      (EnhancedTransport.openCylinder (selectedEdgeFinset C))).toReal <
    (familyFKMeasure C (EnhancedTransport.openCylinder (selectedEdgeFinset C))).toReal := by
  rw [family_lowerLaw_allSelectedOpen_half, family_fk_allSelectedOpen_half]
  exact pow_lt_pow_left₀ ParallelCutsetStateDependent.enhanced_rate_strictly_lt_fk
    (by norm_num) Fintype.card_ne_zero

/-- Explicit two-device enhanced simultaneous-open mass. -/
theorem twoDevices_lower_allSelectedOpen :
    (lowerEnhancedLaw (familyK (Fin 2)) (enhancedEdges (Fin 2)) pHalf_le_primeHalf
      (EnhancedTransport.openCylinder (selectedEdgeFinset (Fin 2)))).toReal = 25 / 81 := by
  rw [family_lowerLaw_allSelectedOpen_half]
  norm_num

/-- Explicit two-device actual-FK simultaneous-open mass. -/
theorem twoDevices_fk_allSelectedOpen :
    (familyFKMeasure (Fin 2)
      (EnhancedTransport.openCylinder (selectedEdgeFinset (Fin 2)))).toReal = 16 / 49 := by
  rw [family_fk_allSelectedOpen_half]
  norm_num

/-- The two disjoint devices give the exact strict separation `25/81 < 16/49`. -/
theorem twoDevices_allSelectedOpen_lt :
    (lowerEnhancedLaw (familyK (Fin 2)) (enhancedEdges (Fin 2)) pHalf_le_primeHalf
      (EnhancedTransport.openCylinder (selectedEdgeFinset (Fin 2)))).toReal <
    (familyFKMeasure (Fin 2)
      (EnhancedTransport.openCylinder (selectedEdgeFinset (Fin 2)))).toReal := by
  rw [twoDevices_lower_allSelectedOpen, twoDevices_fk_allSelectedOpen]
  norm_num


/-- Exact normalized FK factorization at every admissible finite parameter
pair, not only at the numerical example. -/
theorem family_fk_split_parameters (C : Type*) [Fintype C]
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) :
    Measure.map (splitPiConfig (fun _ : C => parallelGraph))
      ((parallelFamily C).fkMeasure hq hp (parallelFamily C).freeBoundary) =
      Measure.pi (fun _ : C => parallelGraph.fkMeasure hq hp
        parallelGraph.freeBoundary) := by
  exact map_splitPiConfig_fkMeasure_sigmaDisjointSum (fun _ : C => parallelGraph) hq hp

/-- Every genuine FK singleton refresh preserves the normalized family law at
arbitrary admissible parameters. -/
theorem family_actualFKRefresh_invariant_parameters (C : Type*) [Fintype C]
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) (e : (parallelFamily C).Edge) :
    Invariant (Glauber.ofPMF ((parallelFamily C).fkPMF hq hp
      (parallelFamily C).freeBoundary))
      (edgeUpdate (Glauber.FKBridge.edgeConditionals (parallelFamily C)
        hq hp (parallelFamily C).freeBoundary) e) := by
  apply edgeUpdate_invariant
  exact Glauber.FKBridge.fk_hasEdgeConditional (parallelFamily C)
    hq hp (parallelFamily C).freeBoundary e

/-- The genuine `q<1` enhanced lower comparison on every nonempty finite
family, with the actual lower and prime parameters. -/
theorem family_lower_comparison_interior (C : Type*) [Fintype C] [Nonempty C]
    {q r : NNReal} (hq : 0 < q) (hr0 : 0 < r) (hr1 : r < 1) (hq1 : q < 1) :
    StochasticallyDominates
      (lowerEnhancedLaw (familyK C) (enhancedEdges C)
        (actualLower_le_prime hq hr0 hr1 hq1))
      ((parallelFamily C).fkMeasure hq hr1.le (parallelFamily C).freeBoundary) := by
  exact graphConnectionEvent_lower_comparison_canonical (parallelFamily C)
    hq hr0 hr1 hq1 (parallelFamily C).freeBoundary (enhancedEdges C) inferInstance

end

end FK.DisjointParallelStateDependent

#print axioms FK.DisjointParallelStateDependent.not_event_of_hasClosedCutset
#print axioms FK.DisjointParallelStateDependent.withEdge_sigma_uncurry
#print axioms FK.DisjointParallelStateDependent.graphConnectionEvent_sigmaDisjointSum_free
#print axioms FK.DisjointParallelStateDependent.parallel_connection_iff_aux_open
#print axioms FK.DisjointParallelStateDependent.family_selected_connection_iff_aux_open
#print axioms FK.DisjointParallelStateDependent.singleton_own_aux_mem_cutset
#print axioms FK.DisjointParallelStateDependent.not_family_hasClosedCutset_of_aux_open
#print axioms FK.DisjointParallelStateDependent.family_hasClosedCutset_iff_aux_closed
#print axioms FK.DisjointParallelStateDependent.family_certificateEvent_eq_closedCylinder
#print axioms FK.DisjointParallelStateDependent.family_certificateProbability_eq_aux_closed
#print axioms FK.DisjointParallelStateDependent.family_lowerEnhancedRate_selected
#print axioms FK.DisjointParallelStateDependent.family_lowerEnhancedRate_aux
#print axioms FK.DisjointParallelStateDependent.selectedEdge_injective
#print axioms FK.DisjointParallelStateDependent.card_selectedEdgeFinset
#print axioms FK.DisjointParallelStateDependent.family_lowerEnhancedRate_selected_half
#print axioms FK.DisjointParallelStateDependent.family_lowerEnhancedRate_aux_half
#print axioms FK.DisjointParallelStateDependent.family_stationary_lowerPair_modifiedJump
#print axioms FK.DisjointParallelStateDependent.family_lowerLaw_allSelectedOpen_toReal
#print axioms FK.DisjointParallelStateDependent.family_lowerLaw_allSelectedOpen_half
#print axioms FK.DisjointParallelStateDependent.family_fk_split
#print axioms FK.DisjointParallelStateDependent.family_actualFKRefresh_invariant
#print axioms FK.DisjointParallelStateDependent.parallel_fkMeasure_open_false_toReal
#print axioms FK.DisjointParallelStateDependent.splitPiConfig_preimage_allSelected
#print axioms FK.DisjointParallelStateDependent.family_fk_allSelectedOpen_half
#print axioms FK.DisjointParallelStateDependent.family_base_lt_lowerEnhancedRate_lt_prime
#print axioms FK.DisjointParallelStateDependent.family_lowerLaw_stochasticallyDominates_fk
#print axioms FK.DisjointParallelStateDependent.family_lower_allSelected_lt_fk
#print axioms FK.DisjointParallelStateDependent.twoDevices_lower_allSelectedOpen
#print axioms FK.DisjointParallelStateDependent.twoDevices_fk_allSelectedOpen
#print axioms FK.DisjointParallelStateDependent.twoDevices_allSelectedOpen_lt
#print axioms FK.DisjointParallelStateDependent.family_stationary_lowerPair_modifiedJump_parameters
#print axioms FK.DisjointParallelStateDependent.family_fk_split_parameters
#print axioms FK.DisjointParallelStateDependent.family_actualFKRefresh_invariant_parameters
#print axioms FK.DisjointParallelStateDependent.family_lower_comparison_interior
#print axioms FK.DisjointParallelStateDependent.parallelFamily
#print axioms FK.DisjointParallelStateDependent.selectedEdge
#print axioms FK.DisjointParallelStateDependent.auxiliaryEdge
#print axioms FK.DisjointParallelStateDependent.enhancedEdges
#print axioms FK.DisjointParallelStateDependent.familyK
#print axioms FK.DisjointParallelStateDependent.selectedEdgeFinset
#print axioms FK.DisjointParallelStateDependent.parallelFamily_nonemptyEdge
#print axioms FK.DisjointParallelStateDependent.familyFKMeasure
