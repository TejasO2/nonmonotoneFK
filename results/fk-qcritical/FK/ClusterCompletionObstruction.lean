import FK.CyclicLiteralUpper
import FK.CactusProductDominantObstruction

/-!
# Cluster completion does not change FK frontier strata

Completing every open cluster inside the ambient graph opens an edge exactly
when its endpoints are already joined by an open path.  This is a measurable,
idempotent stochastic strengthening.  It preserves all open vertex clusters,
all explored regions, nonpercolation, and every closed-frontier mass.  It
therefore preserves every `stratumTerm` and the predicate
`HasUnitStratumTotals`, although it can strictly change the edge law.

Consequently nonpivotal/cluster-saturating replacements cannot repair a
strictly defective stratum total.  The construction is not a source-DLR or
source-uniqueness theorem.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2 BigOperators

namespace FK.ClusterCompletion

open FK.InfiniteVolume FK.RandomClosedBoundary FK.ComparableNonpercolating
open FK.ArbitraryFrontierTotal
open CurvatureVariance.Infra.Percolation

noncomputable section

universe u

attribute [local instance] Classical.propDecidable

variable {V : Type u} [Countable V] {G : SimpleGraph V}

/-- Open precisely those ambient edges whose endpoints are already connected
by an open path.  Existing open edges are included by their one-edge path. -/
def complete (ω : G.edgeSet → Bool) : G.edgeSet → Bool := fun e =>
  if OpenConnected G ω Set.univ (edgeFst e) (edgeSnd e) then true else false

lemma measurable_complete : Measurable (complete (G := G)) := by
  apply measurable_pi_lambda
  intro e
  exact Measurable.ite
    (measurableSet_openConnected (G := G) Set.univ (edgeFst e) (edgeSnd e))
    measurable_const measurable_const

lemma openConnected_of_mem_complete {ω : G.edgeSet → Bool} {e : G.edgeSet}
    (he : complete (G := G) ω e = true) :
    OpenConnected G ω Set.univ (edgeFst e) (edgeSnd e) := by
  by_contra h
  simp [complete, h] at he

lemma openConnected_endpoints (ω : G.edgeSet → Bool) (e : G.edgeSet) :
    complete (G := G) ω e = true ↔
      OpenConnected G ω Set.univ (edgeFst e) (edgeSnd e) := by
  constructor
  · exact openConnected_of_mem_complete
  · intro h
    simp [complete, h]

lemma le_complete (ω : G.edgeSet → Bool) : ω ≤ complete (G := G) ω := by
  intro e
  cases h : ω e with
  | false => exact bot_le
  | true =>
    have hc : complete (G := G) ω e = true := (openConnected_endpoints ω e).2 <|
      OpenConnected.of_adj (edgeFst_adj_edgeSnd e) (Set.mem_univ _)
        (by simpa only [edgeFst_edgeSnd_eq e] using h)
    rw [hc]

lemma openConnected_complete_iff {ω : G.edgeSet → Bool} (x y : V) :
    OpenConnected G (complete (G := G) ω) Set.univ x y ↔
      OpenConnected G ω Set.univ x y := by
  constructor
  · rintro ⟨p, hp⟩
    induction p with
    | nil => exact OpenConnected.refl _ _ _
    | @cons a b c hab p ih =>
      rw [isOpenIn_cons] at hp
      have hstep : OpenConnected G ω Set.univ a b := by
        have he := openConnected_of_mem_complete hp.1.2
        have hval : s(edgeFst (⟨s(a, b), hab⟩ : G.edgeSet),
            edgeSnd (⟨s(a, b), hab⟩ : G.edgeSet)) = s(a, b) :=
          edgeFst_edgeSnd_eq _
        rw [Sym2.eq_iff] at hval
        rcases hval with h | h
        · rw [h.1, h.2] at he
          exact he
        · rw [h.1, h.2] at he
          exact openConnected_symm he
      exact hstep.trans (ih hp.2)
  · intro h
    exact OpenConnected.mono_config h (le_complete (G := G) ω)

lemma complete_idempotent (ω : G.edgeSet → Bool) :
    complete (G := G) (complete (G := G) ω) = complete (G := G) ω := by
  funext e
  simp only [complete, openConnected_complete_iff]

lemma region_complete (ω : G.edgeSet → Bool) (T : Set V) :
    region G (complete (G := G) ω) T = region G ω T := by
  ext x
  rw [mem_region_iff, mem_region_iff]
  constructor
  · rintro ⟨b, hb, hbx⟩
    exact ⟨b, hb, (openConnected_complete_iff b x).mp hbx⟩
  · rintro ⟨b, hb, hbx⟩
    exact ⟨b, hb, (openConnected_complete_iff b x).mpr hbx⟩

lemma ambientFrontier_complete (ω : G.edgeSet → Bool) (R : Set V) (hR : R.Finite) :
    complete (G := G) ω ∈ ambientFrontier (G := G) R hR ↔
      ω ∈ ambientFrontier (G := G) R hR := by
  change ClosedBoundary G (openSubgraph G (complete (G := G) ω)) R ↔
    ClosedBoundary G (openSubgraph G ω) R
  constructor
  · intro h
    exact ClosedBoundary.mono (openSubgraph_mono (le_complete (G := G) ω)) h
  · intro h
    have hrω : region G ω R = R := region_eq_self_of_closed h
    have hrc : region G (complete (G := G) ω) R = R := by
      rw [region_complete, hrω]
    rw [← hrc]
    exact region_closedBoundary R

lemma nonPercolating_complete_iff (ω : G.edgeSet → Bool) :
    complete (G := G) ω ∈ FK.NonPercolating G ↔ ω ∈ FK.NonPercolating G := by
  constructor
  · intro h x
    apply (h x).subset
    intro y hy
    exact (openConnected_complete_iff x y).mpr hy
  · intro h x
    apply (h x).subset
    intro y hy
    exact (openConnected_complete_iff x y).mp hy

/-- Pushforward of a law under cluster completion. -/
noncomputable def law (μ : ProbabilityMeasure (G.edgeSet → Bool)) :
    ProbabilityMeasure (G.edgeSet → Bool) := μ.map (complete (G := G))

lemma coe_law (μ : ProbabilityMeasure (G.edgeSet → Bool)) :
    (law (G := G) μ : Measure (G.edgeSet → Bool)) =
      Measure.map (complete (G := G)) (μ : Measure _) := by
  exact ProbabilityMeasure.toMeasure_map μ

lemma law_apply (μ : ProbabilityMeasure (G.edgeSet → Bool))
    (A : Set (G.edgeSet → Bool)) (hA : MeasurableSet A) :
    (law (G := G) μ : Measure (G.edgeSet → Bool)) A =
      (μ : Measure _) (complete (G := G) ⁻¹' A) := by
  rw [coe_law, Measure.map_apply (measurable_complete (G := G)) hA]

lemma law_idempotent (μ : ProbabilityMeasure (G.edgeSet → Bool)) :
    law (G := G) (law (G := G) μ) = law (G := G) μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_law, coe_law,
    Measure.map_map (measurable_complete (G := G)) (measurable_complete (G := G))]
  have h : (complete (G := G)) ∘ (complete (G := G)) = complete (G := G) := by
    funext ω
    exact complete_idempotent ω
  rw [h]

/-- The actual mass of every fixed random-region stratum is unchanged, not
only its formal FK-weighted summand. -/
lemma law_region_eq (μ : ProbabilityMeasure (G.edgeSet → Bool)) (T R : Set V) :
    (law (G := G) μ : Measure (G.edgeSet → Bool)) {ω | region G ω T = R} =
      (μ : Measure (G.edgeSet → Bool)) {ω | region G ω T = R} := by
  rw [law_apply μ _ (measurableSet_region_eq T R)]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_setOf_eq, region_complete]

lemma stochasticallyDominates_law (μ : ProbabilityMeasure (G.edgeSet → Bool)) :
    FKLimit.StochasticallyDominates (law (G := G) μ) μ := by
  intro A hA hAupper
  change ((μ : Measure _) A).toNNReal ≤
    ((law (G := G) μ : Measure (G.edgeSet → Bool)) A).toNNReal
  apply (ENNReal.toNNReal_le_toNNReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
  rw [law_apply μ A hA]
  apply measure_mono
  intro ω hω
  exact hAupper (le_complete (G := G) ω) hω

lemma law_ambientFrontier [G.LocallyFinite] (μ : ProbabilityMeasure (G.edgeSet → Bool))
    (R : Set V) (hR : R.Finite) :
    (law (G := G) μ : Measure (G.edgeSet → Bool))
      (ambientFrontier (G := G) R hR) =
    (μ : Measure (G.edgeSet → Bool)) (ambientFrontier (G := G) R hR) := by
  rw [law_apply μ _ (measurableSet_ambientFrontier (G := G) R hR)]
  congr 1
  ext ω
  exact ambientFrontier_complete ω R hR

lemma law_nonPercolating (hG : G.Connected) [G.LocallyFinite]
    (μ : ProbabilityMeasure (G.edgeSet → Bool)) :
    (∀ᵐ ω ∂(law (G := G) μ : Measure (G.edgeSet → Bool)),
      ω ∈ FK.NonPercolating G) ↔
    (∀ᵐ ω ∂(μ : Measure (G.edgeSet → Bool)), ω ∈ FK.NonPercolating G) := by
  let P : (G.edgeSet → Bool) → Prop := fun ω => ω ∈ FK.NonPercolating G
  change (∀ᵐ ω ∂Measure.map (complete (G := G)) (μ : Measure _), P ω) ↔
    ∀ᵐ ω ∂(μ : Measure _), P ω
  calc
    _ ↔ ∀ᵐ ω ∂(μ : Measure _), P (complete (G := G) ω) :=
      ae_map_iff (measurable_complete (G := G)).aemeasurable
        (measurableSet_nonPercolating G hG)
    _ ↔ _ := by
      apply eventually_congr
      filter_upwards with ω
      exact nonPercolating_complete_iff ω

lemma law_stratumTerm [G.LocallyFinite] {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (μ : ProbabilityMeasure (G.edgeSet → Bool)) (T : Set V) (s : Finset V) :
    stratumTerm (G := G) hq hp (law (G := G) μ) T s =
      stratumTerm (G := G) hq hp μ T s := by
  by_cases hTs : T ⊆ (s : Set V)
  · rw [stratumTerm, stratumTerm, dif_pos hTs, dif_pos hTs,
      exteriorMeasure_frontierExterior_apply, exteriorMeasure_frontierExterior_apply,
      law_ambientFrontier]
  · rw [stratumTerm, stratumTerm, dif_neg hTs, dif_neg hTs]

lemma law_hasUnitStratumTotals_iff [G.LocallyFinite] {q p : NNReal}
    (hq : 0 < q) (hp : p ≤ 1) (μ : ProbabilityMeasure (G.edgeSet → Bool)) :
    HasUnitStratumTotals (G := G) hq hp (law (G := G) μ) ↔
      HasUnitStratumTotals (G := G) hq hp μ := by
  unfold HasUnitStratumTotals
  apply forall_congr'
  intro T
  apply forall_congr'
  intro hT
  rw [tsum_congr fun s => law_stratumTerm (G := G) hq hp μ T s]

/-- A completion cannot change a strict stratum defect or repair it. -/
lemma law_tsum_stratumTerm [G.LocallyFinite] {q p : NNReal}
    (hq : 0 < q) (hp : p ≤ 1) (μ : ProbabilityMeasure (G.edgeSet → Bool))
    (T : Set V) :
    (∑' s : Finset V, stratumTerm (G := G) hq hp (law (G := G) μ) T s) =
      ∑' s : Finset V, stratumTerm (G := G) hq hp μ T s := by
  exact tsum_congr fun s => law_stratumTerm (G := G) hq hp μ T s

end

end FK.ClusterCompletion


namespace FK.ClusterCompletion

open FK.InfiniteVolume FK.RandomClosedBoundary FK.ComparableNonpercolating
open FK.ArbitraryFrontierTotal
open CurvatureVariance.Infra.Percolation

universe u

/-- Completion of any upper law remains an upper law for the same lower law. -/
theorem stochasticallyDominates_law_of {V : Type u} [Countable V]
    {G : SimpleGraph V} {μ ρ : ProbabilityMeasure (G.edgeSet → Bool)}
    (hdom : FKLimit.StochasticallyDominates ρ μ) :
    FKLimit.StochasticallyDominates (law (G := G) ρ) μ := by
  intro A hA hAupper
  exact (hdom A hA hAupper).trans (stochasticallyDominates_law ρ A hA hAupper)

end FK.ClusterCompletion

namespace FK.ClusterCompletion.FiniteTriangle

open FK.CyclicLiteralUpper.FiniteTriangle
open CurvatureVariance.Infra.Percolation
open FK.RandomClosedBoundary

/-- The path `1--0--2`, with only the third triangle edge closed. -/
def twoEdgePath : G.edgeSet → Bool := fun e => if e = e12 then false else true

@[simp] lemma twoEdgePath_e12 : twoEdgePath e12 = false := by
  simp [twoEdgePath]

@[simp] lemma twoEdgePath_e01 : twoEdgePath e01 = true := by
  simp [twoEdgePath, e01, e12]

@[simp] lemma twoEdgePath_e02 : twoEdgePath e02 = true := by
  simp [twoEdgePath, e02, e12]

lemma connected_twoEdgePath (x y : Fin 3) :
    OpenConnected G twoEdgePath Set.univ x y := by
  have h01 : OpenConnected G twoEdgePath Set.univ 0 1 := by
    apply OpenConnected.of_adj (by simp [G]) (Set.mem_univ _)
    exact twoEdgePath_e01
  have h02 : OpenConnected G twoEdgePath Set.univ 0 2 := by
    apply OpenConnected.of_adj (by simp [G]) (Set.mem_univ _)
    exact twoEdgePath_e02
  fin_cases x <;> fin_cases y
  · exact OpenConnected.refl _ _ _
  · exact h01
  · exact h02
  · exact openConnected_symm h01
  · exact OpenConnected.refl _ _ _
  · exact (openConnected_symm h01).trans h02
  · exact openConnected_symm h02
  · exact openConnected_symm ((openConnected_symm h01).trans h02)
  · exact OpenConnected.refl _ _ _

/-- Completion strictly opens the missing edge and hence changes the path
configuration, while preserving its connectivity. -/
theorem complete_twoEdgePath : complete (G := G) twoEdgePath = fun _ => true := by
  funext e
  rw [openConnected_endpoints]
  exact connected_twoEdgePath _ _

theorem complete_twoEdgePath_ne : complete (G := G) twoEdgePath ≠ twoEdgePath := by
  intro h
  have he := congrFun h e12
  rw [complete_twoEdgePath, twoEdgePath_e12] at he
  simp at he

end FK.ClusterCompletion.FiniteTriangle

namespace FK.ClusterCompletion.Cactus

open FK.InfiniteVolume FK.RandomClosedBoundary FK.ComparableNonpercolating
open FK.ArbitraryFrontierTotal FK.SourceRegions
open CurvatureVariance.Infra.Percolation
open Ultra V Ultra.TriangleCactus FK.CactusTriangleBlock
open FK.CactusExplicitGate
open FK.CactusProductDominantObstruction

noncomputable section

/-- On the explicit enhanced cactus interval, cluster completion produces a
nonpercolating common dominant of every actual source-FK law.  It nevertheless
has exactly the original, false unit-total status. -/
theorem interval_completedUpper_commonDominant_nonPercolating_not_unit
    {p : NNReal} (hp : IntervalParameter p) :
    let ρ := FK.SourceWindow.upperLaw cactusSourceDevices.Sstar
      cactusSourceDevices.Scycle cactusSourceDevices.Delta cactusSourceDevices.L
      gateQ_pos (intervalParameter_lt_one hp).le
    (∀ μ : ProbabilityMeasure (Configuration graph.edgeSet),
      μ ∈ FK.SourceUniqueness.SourceFKMeasures (G := graph) gateQ_pos
        (intervalParameter_lt_one hp).le →
      FKLimit.StochasticallyDominates (law (G := graph) ρ) μ) ∧
    (∀ᵐ ω ∂(law (G := graph) ρ : Measure (Configuration graph.edgeSet)),
      ω ∈ FK.NonPercolating graph) ∧
    ¬ HasUnitStratumTotals (G := graph) gateQ_pos (intervalParameter_lt_one hp).le
      (law (G := graph) ρ) := by
  intro ρ
  have hρzero : (ρ : Measure (Configuration graph.edgeSet))
      (FK.EssentialWindow.Percolating graph) = 0 := by
    dsimp only [ρ]
    rw [cactusSourceDevices_Scycle, cactusSourceDevices_L]
    exact interval_upperLaw_percolating_eq_zero hp cactusSourceDevices.Sstar
      cactusSourceDevices.Delta
  have hρnp : ∀ᵐ ω ∂(ρ : Measure (Configuration graph.edgeSet)),
      ω ∈ FK.NonPercolating graph :=
    (FK.EssentialWindow.ae_nonPercolating_iff_measure_percolating_eq_zero graph
      (ρ : Measure (Configuration graph.edgeSet))).2 hρzero
  refine ⟨?_, (law_nonPercolating graph_connected ρ).2 hρnp, ?_⟩
  · intro μ hμ
    exact stochasticallyDominates_law_of
      ((interval_cactus_sourceFKMeasures_common_dominant hp μ hμ).1)
  · rw [law_hasUnitStratumTotals_iff]
    exact FK.CactusMidpointDefect.CactusProbability.EnhancedUpper.interval_actualUpperLaw_not_hasUnitStratumTotals hp

end

end FK.ClusterCompletion.Cactus

#check @FK.ClusterCompletion.measurable_complete
#print axioms FK.ClusterCompletion.measurable_complete
#check @FK.ClusterCompletion.openConnected_complete_iff
#print axioms FK.ClusterCompletion.openConnected_complete_iff
#check @FK.ClusterCompletion.complete_idempotent
#print axioms FK.ClusterCompletion.complete_idempotent
#check @FK.ClusterCompletion.ambientFrontier_complete
#print axioms FK.ClusterCompletion.ambientFrontier_complete
#check @FK.ClusterCompletion.stochasticallyDominates_law
#print axioms FK.ClusterCompletion.stochasticallyDominates_law
#check @FK.ClusterCompletion.law_nonPercolating
#print axioms FK.ClusterCompletion.law_nonPercolating
#check @FK.ClusterCompletion.law_stratumTerm
#print axioms FK.ClusterCompletion.law_stratumTerm
#check @FK.ClusterCompletion.law_hasUnitStratumTotals_iff
#print axioms FK.ClusterCompletion.law_hasUnitStratumTotals_iff
#check @FK.ClusterCompletion.stochasticallyDominates_law_of
#print axioms FK.ClusterCompletion.stochasticallyDominates_law_of
#check @FK.ClusterCompletion.FiniteTriangle.complete_twoEdgePath
#print axioms FK.ClusterCompletion.FiniteTriangle.complete_twoEdgePath
#check @FK.ClusterCompletion.FiniteTriangle.complete_twoEdgePath_ne
#print axioms FK.ClusterCompletion.FiniteTriangle.complete_twoEdgePath_ne
#check @FK.ClusterCompletion.Cactus.interval_completedUpper_commonDominant_nonPercolating_not_unit
#print axioms FK.ClusterCompletion.Cactus.interval_completedUpper_commonDominant_nonPercolating_not_unit

#print axioms FK.ClusterCompletion.complete
#print axioms FK.ClusterCompletion.openConnected_of_mem_complete
#print axioms FK.ClusterCompletion.openConnected_endpoints
#print axioms FK.ClusterCompletion.le_complete
#print axioms FK.ClusterCompletion.region_complete
#print axioms FK.ClusterCompletion.nonPercolating_complete_iff
#print axioms FK.ClusterCompletion.law
#print axioms FK.ClusterCompletion.coe_law
#print axioms FK.ClusterCompletion.law_apply
#print axioms FK.ClusterCompletion.law_idempotent
#print axioms FK.ClusterCompletion.law_region_eq
#print axioms FK.ClusterCompletion.law_ambientFrontier
#print axioms FK.ClusterCompletion.law_tsum_stratumTerm
#print axioms FK.ClusterCompletion.FiniteTriangle.twoEdgePath
#print axioms FK.ClusterCompletion.FiniteTriangle.twoEdgePath_e12
#print axioms FK.ClusterCompletion.FiniteTriangle.twoEdgePath_e01
#print axioms FK.ClusterCompletion.FiniteTriangle.twoEdgePath_e02
#print axioms FK.ClusterCompletion.FiniteTriangle.connected_twoEdgePath
