import FK.ParallelMultiEnhancementObstruction
import FK.CyclicLiteralUpper

/-!
# Positive multi-edge enhancement on a nonparallel triangle device

The shared-bank collapse does not extend to a set of two adjacent enhanced
edges on a simple triangle.  Each enhanced edge has a two-edge bypass.  One
edge of that bypass is enhanced, but the other is the same unenhanced edge;
closing the latter is therefore an allowed cutset certificate for both.
This file proves the general two-edge-bypass certificate criterion and then
computes the exact lower-product and genuine normalized FK open masses at
`q = p = 1/2`.

This is a finite-device result, not an infinite-volume or general
Aizenman--Grimmett theorem.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal unitInterval Classical

namespace FK.NonparallelMultiEnhancement

open FK.Finite FK.Finite.LabelledMultigraph FK.Finite.Conditional
open Glauber OpenPath FKEnhancement
open FK.DependentParallelBank
open FK.ParallelCutsetStateDependent
open FK.CyclicLiteralUpper

noncomputable section

attribute [-instance] FK.Finite.LabelledMultigraph.instFintypeConfiguration

/-- If the connection event at `e` is exactly the conjunction of two open
edges `f,g`, with `f` enhanced and `g` unenhanced, then a closed certificate
exists exactly when `g` is closed.  In contrast with the sole-open parallel
bank, opening `f` alone does not make the connection. -/
theorem hasClosedCutset_iff_closed_of_connection_pair
    {E : Type*} [DecidableEq E] {K : E → Configuration E → Prop}
    {A : Set E} {e f g : E}
    (hf : f ∈ A) (hg : g ∉ A) (hge : g ≠ e)
    (hK : ∀ η, K e η ↔ η f = true ∧ η g = true) (ω : Configuration E) :
    HasClosedCutset K A e ω ↔ ω g = false := by
  constructor
  · intro h
    cases hω : ω g with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨χ, hχ, hclosed⟩ := h
      let η : Configuration E := fun a => decide (a = f ∨ a = g)
      have hηclosed : ∀ a ∈ χ, η a = false := by
        intro a ha
        have haf : a ≠ f := by
          intro haf
          subst a
          exact (hχ.1 ha).1 hf
        have hag : a ≠ g := by
          intro hag
          subst a
          have hc := hclosed g ha
          rw [hω] at hc
          contradiction
        simp [η, haf, hag]
      exact hχ.2 η hηclosed ((hK η).2 (by simp [η]))
  · intro hω
    refine ⟨{g}, ⟨?_, ?_⟩, ?_⟩
    · intro a ha
      rw [Set.mem_singleton_iff] at ha
      subst a
      exact ⟨hg, hge⟩
    · intro η hclosed hconn
      have hgo := ((hK η).1 hconn).2
      have hgc := hclosed g (Set.mem_singleton g)
      rw [hgo] at hgc
      contradiction
    · intro a ha
      rw [Set.mem_singleton_iff] at ha
      subst a
      exact hω

/-- Set-theoretic certificate form of the two-edge-bypass criterion. -/
theorem certificateEvent_eq_closed_of_connection_pair
    {E : Type*} [DecidableEq E] {K : E → Configuration E → Prop}
    {A : Set E} {e f g : E}
    (hf : f ∈ A) (hg : g ∉ A) (hge : g ≠ e)
    (hK : ∀ η, K e η ↔ η f = true ∧ η g = true) :
    certificateEvent K A e = closedCylinder {g} := by
  ext ω
  change HasClosedCutset K A e ω ↔ ∀ a ∈ ({g} : Finset E), ω a = false
  rw [hasClosedCutset_iff_closed_of_connection_pair hf hg hge hK]
  simp

/-- Exact reference mass of the common unenhanced bypass edge. -/
theorem certificateProbability_eq_one_sub_of_connection_pair
    {E : Type*} [Fintype E] [DecidableEq E] {K : E → Configuration E → Prop}
    {A : Set E} {e f g : E}
    (hf : f ∈ A) (hg : g ∉ A) (hge : g ≠ e)
    (hK : ∀ η, K e η ↔ η f = true ∧ η g = true) (r : E → unitInterval) :
    certificateProbability K A e r = 1 - (r g : ℝ) := by
  unfold certificateProbability
  rw [certificateEvent_eq_closed_of_connection_pair hf hg hge hK,
    bernoulliProduct_closedCylinder]
  simp [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

/-- Exact enhanced lower rate for an edge with a two-edge bypass of the above
form. -/
theorem lowerEnhancedRate_of_connection_pair
    {E : Type*} [Fintype E] [DecidableEq E] {K : E → Configuration E → Prop}
    {A : Set E} {e f g : E}
    (he : e ∈ A) (hf : f ∈ A) (hg : g ∉ A) (hge : g ≠ e)
    (hK : ∀ η, K e η ↔ η f = true ∧ η g = true)
    (p p' : unitInterval) (hp : p ≤ p') :
    lowerEnhancedRate K A p p' e =
      (p : ℝ) + ((p' : ℝ) - p) * (1 - (p' : ℝ)) := by
  classical
  simp only [lowerEnhancedRate, he, ite_true]
  rw [cutsetEpsilon, cutsetWeight,
    max_eq_right hp, certificateProbability_eq_one_sub_of_connection_pair hf hg hge hK,
    closedCutsetEnhancement_of_le hp]

/-- Enhancing everything except one distinguished edge. -/
def allEnhancedExcept {E : Type*} (g : E) : Set E := {g}ᶜ

/-- A general non-collapse mechanism for any number of enhanced edges.  If
`g` is mandatory for connection at `e`, and the fully open configuration
connects its endpoints, then under enhancement of every other edge the only
possible closed certificate is closure of `g`.  Unlike the parallel-bank
argument, opening one enhanced partner need not connect anything. -/
theorem hasClosedCutset_iff_closed_of_mandatory
    {E : Type*} [DecidableEq E] {K : E → Configuration E → Prop} {e g : E}
    (hge : g ≠ e) (hKg : ∀ η, η g = false → ¬ K e η)
    (hKall : K e (fun _ => true)) (ω : Configuration E) :
    HasClosedCutset K (allEnhancedExcept g) e ω ↔ ω g = false := by
  constructor
  · intro h
    cases hω : ω g with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨χ, hχ, hclosed⟩ := h
      have hsub : χ ⊆ ({g} : Set E) := by
        intro a ha
        by_contra hag
        exact (hχ.1 ha).1 (by simp [allEnhancedExcept, hag])
      have hgχ : g ∉ χ := by
        intro hgχ
        have hc := hclosed g hgχ
        rw [hω] at hc
        contradiction
      have hempty : χ = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro a ha
        have hag : a = g := by simpa using hsub ha
        subst a
        exact hgχ ha
      apply hχ.2 (fun _ => true) (fun a ha => by
        rw [hempty] at ha
        exact ha.elim)
      exact hKall
  · intro hω
    refine ⟨{g}, ⟨?_, ?_⟩, ?_⟩
    · intro a ha
      rw [Set.mem_singleton_iff] at ha
      subst a
      exact ⟨by simp [allEnhancedExcept], hge⟩
    · intro η hclosed hconn
      exact hKg η (hclosed g (Set.mem_singleton g)) hconn
    · intro a ha
      rw [Set.mem_singleton_iff] at ha
      subst a
      exact hω

/-- Certificate-event form of the mandatory-edge mechanism. -/
theorem certificateEvent_eq_closed_of_mandatory
    {E : Type*} [DecidableEq E] {K : E → Configuration E → Prop} {e g : E}
    (hge : g ≠ e) (hKg : ∀ η, η g = false → ¬ K e η)
    (hKall : K e (fun _ => true)) :
    certificateEvent K (allEnhancedExcept g) e = closedCylinder {g} := by
  ext ω
  change HasClosedCutset K (allEnhancedExcept g) e ω ↔
    ∀ a ∈ ({g} : Finset E), ω a = false
  rw [hasClosedCutset_iff_closed_of_mandatory hge hKg hKall]
  simp

/-- The mandatory unenhanced edge has its exact closed reference mass. -/
theorem certificateProbability_eq_one_sub_of_mandatory
    {E : Type*} [Fintype E] [DecidableEq E] {K : E → Configuration E → Prop}
    {e g : E} (hge : g ≠ e) (hKg : ∀ η, η g = false → ¬ K e η)
    (hKall : K e (fun _ => true)) (r : E → unitInterval) :
    certificateProbability K (allEnhancedExcept g) e r = 1 - (r g : ℝ) := by
  unfold certificateProbability
  rw [certificateEvent_eq_closed_of_mandatory hge hKg hKall,
    bernoulliProduct_closedCylinder]
  simp [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

/-- Consequently every edge of a fully enhanced mandatory-bypass family has
strict positive increment when `p < p' < 1`, however large that family is. -/
theorem lowerEnhancedRate_of_mandatory
    {E : Type*} [Fintype E] [DecidableEq E] {K : E → Configuration E → Prop}
    {e g : E} (he : e ∈ allEnhancedExcept g)
    (hge : g ≠ e) (hKg : ∀ η, η g = false → ¬ K e η)
    (hKall : K e (fun _ => true)) (p p' : unitInterval) (hp : p ≤ p') :
    lowerEnhancedRate K (allEnhancedExcept g) p p' e =
      (p : ℝ) + ((p' : ℝ) - p) * (1 - (p' : ℝ)) := by
  classical
  simp only [lowerEnhancedRate, he, ite_true]
  rw [cutsetEpsilon, cutsetWeight,
    max_eq_right hp, certificateProbability_eq_one_sub_of_mandatory hge hKg hKall,
    closedCutsetEnhancement_of_le hp]

/-- The two adjacent triangle edges are enhanced.  The remaining edge is a
shared, but unenhanced, cutset coordinate. -/
def enhancedPair : Set (Fin 3) := {0, 1}

/-- The actual triangle singleton connection predicate. -/
abbrev triK : Fin 3 → Configuration (Fin 3) → Prop :=
  graphConnectionEvent tri tri.freeBoundary

lemma withEdge_zero_cfg (ω : Configuration (Fin 3)) :
    @FK.FiniteFiber.withEdge (Fin 3) (fun _ _ => Classical.propDecidable _)
      0 false ω = cfg false (ω 1) (ω 2) := by
  funext i
  fin_cases i <;> simp [FK.FiniteFiber.withEdge, cfg]

lemma withEdge_one_cfg (ω : Configuration (Fin 3)) :
    @FK.FiniteFiber.withEdge (Fin 3) (fun _ _ => Classical.propDecidable _)
      1 false ω = cfg (ω 0) false (ω 2) := by
  funext i
  fin_cases i <;> simp [FK.FiniteFiber.withEdge, cfg]

lemma triK_zero (ω : Configuration (Fin 3)) :
    triK 0 ω ↔ ω 1 = true ∧ ω 2 = true := by
  unfold triK graphConnectionEvent endpointsConnectedWithout
  rw [withEdge_zero_cfg]
  simpa using reachable_cfg_zero_one false (ω 1) (ω 2)

lemma reachable_cfg_zero_two (a b c : Bool) :
    (tri.connectionGraph tri.freeBoundary (cfg a b c)).Reachable 0 2 ↔
      b = true ∨ (a = true ∧ c = true) := by
  constructor
  · intro h
    cases a <;> cases b <;> cases c
    · exfalso
      have hm := reachable_mem_of_adj_closed (S := ({0} : Set (Fin 3)))
        (by simp) (u := 0) (v := 2) (by
          intro x hx y hxy
          simp only [Set.mem_singleton_iff] at hx ⊢
          subst x
          fin_cases y <;>
            simp [connectionGraph, cfg, tri, Joins, Fin.exists_fin_succ] at hxy ⊢) h
      simp at hm
    · exfalso
      have hm := reachable_mem_of_adj_closed (S := ({0} : Set (Fin 3)))
        (by simp) (u := 0) (v := 2) (by
          intro x hx y hxy
          simp only [Set.mem_singleton_iff] at hx ⊢
          subst x
          fin_cases y <;>
            simp [connectionGraph, cfg, tri, Joins, Fin.exists_fin_succ] at hxy ⊢) h
      simp at hm
    · simp
    · simp
    · exfalso
      have hm := reachable_mem_of_adj_closed (S := ({0, 1} : Set (Fin 3)))
        (by simp) (u := 0) (v := 2) (by
          intro x hx y hxy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
          rcases hx with rfl | rfl <;>
            fin_cases y <;>
              simp [connectionGraph, cfg, tri, Joins, Fin.exists_fin_succ] at hxy ⊢) h
      simp at hm
    · simp
    · simp
    · simp
  · rintro (hb | ⟨ha, hc⟩)
    · exact (adj_cfg_zero_two a b c hb).reachable
    · exact (adj_cfg_zero_one a b c ha).reachable.trans
        (adj_cfg_one_two a b c hc).reachable

lemma triK_one (ω : Configuration (Fin 3)) :
    triK 1 ω ↔ ω 0 = true ∧ ω 2 = true := by
  unfold triK graphConnectionEvent endpointsConnectedWithout
  rw [withEdge_one_cfg]
  simpa using reachable_cfg_zero_two (ω 0) false (ω 2)

lemma enhancedPair_eq_allExceptTwo :
    enhancedPair = allEnhancedExcept (2 : Fin 3) := by
  ext e
  fin_cases e <;> simp [enhancedPair, allEnhancedExcept]

/-- The triangle is an instance of the arbitrary-size mandatory-edge
mechanism, with every edge except edge two enhanced. -/
theorem certificateProbability_triangle_mandatory
    (e : Fin 3) (he : e ≠ 2) (r : Fin 3 → unitInterval) :
    certificateProbability triK (allEnhancedExcept 2) e r = 1 - (r 2 : ℝ) := by
  have hKg : ∀ η, η 2 = false → ¬ triK e η := by
    intro η hη
    fin_cases e
    · change ¬ triK 0 η
      rw [triK_zero]
      rintro ⟨_, h2⟩
      rw [hη] at h2
      contradiction
    · change ¬ triK 1 η
      rw [triK_one]
      rintro ⟨_, h2⟩
      rw [hη] at h2
      contradiction
    · exact (he rfl).elim
  have hKall : triK e (fun _ => true) := by
    fin_cases e
    · change triK 0 (fun _ => true)
      exact (triK_zero _).2 ⟨rfl, rfl⟩
    · change triK 1 (fun _ => true)
      exact (triK_one _).2 ⟨rfl, rfl⟩
    · exact (he rfl).elim
  exact certificateProbability_eq_one_sub_of_mandatory
    (Ne.symm he) hKg hKall r

lemma enhancedPair_has_two : (0 : Fin 3) ∈ enhancedPair ∧ (1 : Fin 3) ∈ enhancedPair ∧
    (2 : Fin 3) ∉ enhancedPair := by
  simp [enhancedPair]

lemma enhancedPair_not_subsingleton : ¬ enhancedPair.Subsingleton := by
  intro h
  have : (0 : Fin 3) = 1 := h (by simp [enhancedPair]) (by simp [enhancedPair])
  contradiction

lemma zero_ne_two : (0 : Fin 3) ≠ 2 := by decide
lemma one_ne_two : (1 : Fin 3) ≠ 2 := by decide

lemma certificateEvent_zero :
    certificateEvent triK enhancedPair 0 = closedCylinder {2} :=
  certificateEvent_eq_closed_of_connection_pair
    (by simp [enhancedPair]) (by simp [enhancedPair]) (Ne.symm zero_ne_two) triK_zero

lemma certificateEvent_one :
    certificateEvent triK enhancedPair 1 = closedCylinder {2} :=
  certificateEvent_eq_closed_of_connection_pair
    (by simp [enhancedPair]) (by simp [enhancedPair]) (Ne.symm one_ne_two) triK_one

lemma certificateProbability_both (e : Fin 3) (he : e = 0 ∨ e = 1)
    (r : Fin 3 → unitInterval) :
    certificateProbability triK enhancedPair e r = 1 - (r 2 : ℝ) := by
  rcases he with rfl | rfl
  · exact certificateProbability_eq_one_sub_of_connection_pair
      (by simp [enhancedPair]) (by simp [enhancedPair]) (Ne.symm zero_ne_two) triK_zero r
  · exact certificateProbability_eq_one_sub_of_connection_pair
      (by simp [enhancedPair]) (by simp [enhancedPair]) (Ne.symm one_ne_two) triK_one r

lemma lowerEnhancedRate_pair (e : Fin 3) (he : e = 0 ∨ e = 1)
    (p p' : unitInterval) (hp : p ≤ p') :
    lowerEnhancedRate triK enhancedPair p p' e =
      (p : ℝ) + ((p' : ℝ) - p) * (1 - (p' : ℝ)) := by
  rcases he with rfl | rfl
  · exact lowerEnhancedRate_of_connection_pair (by simp [enhancedPair])
      (by simp [enhancedPair]) (by simp [enhancedPair]) (Ne.symm zero_ne_two)
      triK_zero p p' hp
  · exact lowerEnhancedRate_of_connection_pair (by simp [enhancedPair])
      (by simp [enhancedPair]) (by simp [enhancedPair]) (Ne.symm one_ne_two)
      triK_one p p' hp

lemma certificateProbability_both_half (e : Fin 3) (he : e = 0 ∨ e = 1) :
    certificateProbability triK enhancedPair e (fun _ => primeHalf) = 1 / 3 := by
  rw [certificateProbability_both e he]
  norm_num [coe_primeHalf]

lemma lowerEnhancedRate_both_half (e : Fin 3) (he : e = 0 ∨ e = 1) :
    lowerEnhancedRate triK enhancedPair pHalf primeHalf e = 5 / 9 := by
  rw [lowerEnhancedRate_pair e he pHalf primeHalf pHalf_le_primeHalf]
  norm_num [coe_pHalf, coe_primeHalf]

/-- Strict local enhancement at either member of the non-subsingleton pair. -/
theorem base_lt_lowerEnhancedRate_pair (e : Fin 3) (he : e = 0 ∨ e = 1)
    {p p' : unitInterval} (hp : p ≤ p') (hpp' : p < p') (hp' : p' < 1) :
    (p : ℝ) < lowerEnhancedRate triK enhancedPair p p' e := by
  rw [lowerEnhancedRate_pair e he p p' hp]
  have hdiff : (0 : ℝ) < (p' : ℝ) - p := sub_pos.mpr hpp'
  have hclosed : (0 : ℝ) < 1 - (p' : ℝ) := sub_pos.mpr hp'
  have hpos : 0 < ((p' : ℝ) - p) * (1 - (p' : ℝ)) := mul_pos hdiff hclosed
  linarith

/-- The two enhanced labels are not parallel: their unordered endpoint pairs
are different. -/
lemma enhancedPair_nonparallel :
    s(tri.source 0, tri.target 0) ≠ s(tri.source 1, tri.target 1) := by
  change s((0 : Fin 3), 1) ≠ s(0, 2)
  intro h
  rcases Sym2.eq_iff.mp h with h' | h' <;> norm_num at h'

/-! ### Genuine normalized FK open masses -/

local instance triConfigurationFintype' : Fintype tri.Configuration :=
  tri.instFintypeConfiguration

def openZero : Set tri.Configuration := {ω | ω 0 = true}
def openOne : Set tri.Configuration := {ω | ω 1 = true}

/-- At `q=p=1/2`, the genuine free-triangle FK mass of edge zero being open
is `14/23`. -/
theorem tri_free_openZero_mass :
    tri.fkMeasure (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) tri.freeBoundary openZero = 14 / 23 := by
  rw [LabelledMultigraph.fkMeasure, PMF.toMeasure_apply_fintype]
  let f : tri.Configuration → ℝ≥0∞ := fun ω =>
    if ω ∈ openZero then
      tri.fkPMF (q := 1 / 2) (p := (1 / 2 : NNReal))
        (by norm_num) (by norm_num) tri.freeBoundary ω else 0
  change (∑ ω, f ω) = 14 / 23
  rw [← Equiv.sum_comp configEquiv.symm f]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, f]
  simp [openZero, configEquiv_symm_apply, cfg]
  norm_num [LabelledMultigraph.fkPMF_apply, tri_free_partitionFunction, fkWeight_cfg,
    div_eq_mul_inv]
  ring

/-- Edge one has the same exact normalized FK mass. -/
theorem tri_free_openOne_mass :
    tri.fkMeasure (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) tri.freeBoundary openOne = 14 / 23 := by
  rw [LabelledMultigraph.fkMeasure, PMF.toMeasure_apply_fintype]
  let f : tri.Configuration → ℝ≥0∞ := fun ω =>
    if ω ∈ openOne then
      tri.fkPMF (q := 1 / 2) (p := (1 / 2 : NNReal))
        (by norm_num) (by norm_num) tri.freeBoundary ω else 0
  change (∑ ω, f ω) = 14 / 23
  rw [← Equiv.sum_comp configEquiv.symm f]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, f]
  simp [openOne, configEquiv_symm_apply, cfg]
  norm_num [LabelledMultigraph.fkPMF_apply, tri_free_partitionFunction, fkWeight_cfg,
    div_eq_mul_inv]
  ring

/-- The actual lower-product open marginal at either enhanced edge. -/
theorem lowerLaw_open_half_toReal (e : Fin 3) (he : e = 0 ∨ e = 1) :
    (lowerEnhancedLaw triK enhancedPair pHalf_le_primeHalf
      {ω | ω e = true}).toReal = 5 / 9 := by
  rw [lowerEnhancedLaw, bernoulliProduct_apply_open]
  simpa [unitInterval.coe_toNNReal, lowerEnhancedRates] using
    lowerEnhancedRate_both_half e he

/-- The actual normalized FK open marginal at either enhanced edge. -/
theorem fk_open_half_toReal (e : Fin 3) (he : e = 0 ∨ e = 1) :
    (tri.fkMeasure (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) tri.freeBoundary {ω | ω e = true}).toReal =
      14 / 23 := by
  rcases he with rfl | rfl
  · rw [show {ω : tri.Configuration | ω 0 = true} = openZero from rfl,
      tri_free_openZero_mass]
    norm_num [ENNReal.toReal_div]
  · rw [show {ω : tri.Configuration | ω 1 = true} = openOne from rfl,
      tri_free_openOne_mass]
    norm_num [ENNReal.toReal_div]

/-- A non-subsingleton, nonparallel enhanced pair need not collapse: both
lower enhanced open masses are strictly below the genuine normalized FK
masses. -/
theorem lowerLaw_open_lt_fk_of_mem_pair (e : Fin 3) (he : e = 0 ∨ e = 1) :
    (lowerEnhancedLaw triK enhancedPair pHalf_le_primeHalf
      {ω | ω e = true}).toReal <
    (tri.fkMeasure (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) tri.freeBoundary {ω | ω e = true}).toReal := by
  rw [lowerLaw_open_half_toReal e he, fk_open_half_toReal e he]
  norm_num

/-- The lower-product law and genuine normalized FK law are distinct on the
same configuration space. -/
theorem lowerLaw_ne_fk :
    lowerEnhancedLaw triK enhancedPair pHalf_le_primeHalf ≠
      tri.fkMeasure (q := 1 / 2) (p := (1 / 2 : NNReal))
        (by norm_num) (by norm_num) tri.freeBoundary := by
  intro h
  have hlt := lowerLaw_open_lt_fk_of_mem_pair 0 (Or.inl rfl)
  rw [h] at hlt
  exact (lt_irrefl _ hlt)

end
end FK.NonparallelMultiEnhancement

#print axioms FK.NonparallelMultiEnhancement.hasClosedCutset_iff_closed_of_connection_pair
#print axioms FK.NonparallelMultiEnhancement.certificateEvent_eq_closed_of_connection_pair
#print axioms FK.NonparallelMultiEnhancement.certificateProbability_eq_one_sub_of_connection_pair
#print axioms FK.NonparallelMultiEnhancement.lowerEnhancedRate_of_connection_pair
#print axioms FK.NonparallelMultiEnhancement.hasClosedCutset_iff_closed_of_mandatory
#print axioms FK.NonparallelMultiEnhancement.certificateEvent_eq_closed_of_mandatory
#print axioms FK.NonparallelMultiEnhancement.certificateProbability_eq_one_sub_of_mandatory
#print axioms FK.NonparallelMultiEnhancement.lowerEnhancedRate_of_mandatory
#print axioms FK.NonparallelMultiEnhancement.allEnhancedExcept
#print axioms FK.NonparallelMultiEnhancement.enhancedPair
#print axioms FK.NonparallelMultiEnhancement.triK
#print axioms FK.NonparallelMultiEnhancement.withEdge_zero_cfg
#print axioms FK.NonparallelMultiEnhancement.withEdge_one_cfg
#print axioms FK.NonparallelMultiEnhancement.reachable_cfg_zero_two
#print axioms FK.NonparallelMultiEnhancement.triK_zero
#print axioms FK.NonparallelMultiEnhancement.triK_one
#print axioms FK.NonparallelMultiEnhancement.enhancedPair_eq_allExceptTwo
#print axioms FK.NonparallelMultiEnhancement.certificateProbability_triangle_mandatory
#print axioms FK.NonparallelMultiEnhancement.enhancedPair_has_two
#print axioms FK.NonparallelMultiEnhancement.enhancedPair_not_subsingleton
#print axioms FK.NonparallelMultiEnhancement.zero_ne_two
#print axioms FK.NonparallelMultiEnhancement.one_ne_two
#print axioms FK.NonparallelMultiEnhancement.certificateEvent_zero
#print axioms FK.NonparallelMultiEnhancement.certificateEvent_one
#print axioms FK.NonparallelMultiEnhancement.certificateProbability_both
#print axioms FK.NonparallelMultiEnhancement.lowerEnhancedRate_pair
#print axioms FK.NonparallelMultiEnhancement.certificateProbability_both_half
#print axioms FK.NonparallelMultiEnhancement.lowerEnhancedRate_both_half
#print axioms FK.NonparallelMultiEnhancement.base_lt_lowerEnhancedRate_pair
#print axioms FK.NonparallelMultiEnhancement.enhancedPair_nonparallel
#print axioms FK.NonparallelMultiEnhancement.openZero
#print axioms FK.NonparallelMultiEnhancement.openOne
#print axioms FK.NonparallelMultiEnhancement.tri_free_openZero_mass
#print axioms FK.NonparallelMultiEnhancement.tri_free_openOne_mass
#print axioms FK.NonparallelMultiEnhancement.lowerLaw_open_half_toReal
#print axioms FK.NonparallelMultiEnhancement.fk_open_half_toReal
#print axioms FK.NonparallelMultiEnhancement.lowerLaw_open_lt_fk_of_mem_pair
#print axioms FK.NonparallelMultiEnhancement.lowerLaw_ne_fk
