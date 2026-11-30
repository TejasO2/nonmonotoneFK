import FK.ActualDLRComparisons
import FK.SubcriticalPercolation
import FK.ForestBernoulli
import FK.AGWindow
import FK.NestedMetricGeometry
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import FK.TreeDeactivationShift
import FK.QOneLine

/-!
# Exact enhanced products from empty closed-cutset certificates

An empty permitted closed cutset has probability one. Thus, on a graph/boundary
model where every edge has such a certificate, the closed-cutset enhancement is
the whole FK gap, not merely a positive lower bound. This file records the
resulting exact finite and infinite-volume one-sided comparisons and their
subcritical nonpercolation consequence. The geometric certificate hypothesis
is kept explicit; it is not inferred from acyclicity for arbitrary boundary
partitions.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical BigOperators Topology SimpleGraph Sym2

namespace FK.EmptyCutset

open FKEnhancement
open FK.InfiniteVolume
open FK.EnhancedTransport

noncomputable section

/-- Every edge has the empty permitted closed cutset, even when every edge is
enhanced. This says precisely that deleting an edge makes its endpoints
disconnected for the specified connection event. -/
def AllEmptyCertificates {E : Type*} [Fintype E]
    (K : E → FKEnhancement.Configuration E → Prop) : Prop :=
  ∀ e : E, (∅ : Set E) ∈ CutsetFamily K Set.univ e

lemma certificateEvent_eq_univ {E : Type*} [Fintype E]
    (K : E → FKEnhancement.Configuration E → Prop) (e : E)
    (h : (∅ : Set E) ∈ CutsetFamily K Set.univ e) :
    certificateEvent K Set.univ e = Set.univ := by
  ext ω
  simp only [Set.mem_univ, iff_true]
  exact ⟨∅, h, by simp⟩

lemma cutsetWeight_eq_one {E : Type*} [Fintype E]
    (K : E → FKEnhancement.Configuration E → Prop) (p p' : I) (e : E)
    (h : (∅ : Set E) ∈ CutsetFamily K Set.univ e) :
    cutsetWeight K Set.univ p p' e = 1 := by
  rw [cutsetWeight, certificateProbability, certificateEvent_eq_univ K e h,
    measure_univ, ENNReal.toReal_one]

lemma lowerEnhancedRate_eq_of_empty {E : Type*} [Fintype E]
    (K : E → FKEnhancement.Configuration E → Prop) {p p' : I} (hp : p ≤ p') (e : E)
    (h : (∅ : Set E) ∈ CutsetFamily K Set.univ e) :
    lowerEnhancedRate K Set.univ p p' e = (p' : ℝ) := by
  simp only [lowerEnhancedRate, Set.mem_univ, ite_true, cutsetEpsilon,
    cutsetWeight_eq_one K p p' e h, closedCutsetEnhancement_of_le hp]
  ring

lemma upperEnhancedRate_eq_of_empty {E : Type*} [Fintype E]
    (K : E → FKEnhancement.Configuration E → Prop) {p p' : I} (hp : p' ≤ p) (e : E)
    (h : (∅ : Set E) ∈ CutsetFamily K Set.univ e) :
    upperEnhancedRate K Set.univ p p' e = (p' : ℝ) := by
  simp only [upperEnhancedRate, Set.mem_univ, ite_true, cutsetEpsilon,
    cutsetWeight_eq_one K p p' e h, closedCutsetEnhancement_of_ge hp]
  ring

lemma lowerEnhancedRates_eq_const {E : Type*} [Fintype E]
    (K : E → FKEnhancement.Configuration E → Prop) {p p' : I} (hp : p ≤ p')
    (hK : AllEmptyCertificates K) :
    lowerEnhancedRates K Set.univ hp = fun _ => p' := by
  funext e
  apply Subtype.ext
  exact lowerEnhancedRate_eq_of_empty K hp e (hK e)

lemma upperEnhancedRates_eq_const {E : Type*} [Fintype E]
    (K : E → FKEnhancement.Configuration E → Prop) {p p' : I} (hp : p' ≤ p)
    (hK : AllEmptyCertificates K) :
    upperEnhancedRates K Set.univ hp = fun _ => p' := by
  funext e
  apply Subtype.ext
  exact upperEnhancedRate_eq_of_empty K hp e (hK e)

lemma lowerEnhancedLaw_eq_const {E : Type*} [Fintype E]
    (K : E → FKEnhancement.Configuration E → Prop) {p p' : I} (hp : p ≤ p')
    (hK : AllEmptyCertificates K) :
    lowerEnhancedLaw K Set.univ hp = bernoulliProduct (fun _ => p') := by
  rw [lowerEnhancedLaw, lowerEnhancedRates_eq_const K hp hK]

lemma upperEnhancedLaw_eq_const {E : Type*} [Fintype E]
    (K : E → FKEnhancement.Configuration E → Prop) {p p' : I} (hp : p' ≤ p)
    (hK : AllEmptyCertificates K) :
    upperEnhancedLaw K Set.univ hp = bernoulliProduct (fun _ => p') := by
  rw [upperEnhancedLaw, upperEnhancedRates_eq_const K hp hK]

/-- Actual finite `q < 1` FK law dominates the full prime-rate product when all
empty certificates are available. -/
theorem finite_lower_comparison_prime {G : FK.Finite.LabelledMultigraph}
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1)
    (ξ : G.BoundaryPartition) (hne : Nonempty G.Edge)
    (hG : AllEmptyCertificates (graphConnectionEvent G ξ)) :
    StochasticallyDominates
      (bernoulliProduct (fun _ => actualPrimeParameter hq hp1.le))
      (G.fkMeasure hq hp1.le ξ) := by
  have h := graphConnectionEvent_lower_comparison_canonical
    G hq hp0 hp1 hq1 ξ Set.univ hne
  rw [lowerEnhancedLaw_eq_const _ (actualLower_le_prime hq hp0 hp1 hq1) hG] at h
  exact h

/-- Actual finite `q > 1` FK law is dominated by the full prime-rate product
when all empty certificates are available. -/
theorem finite_upper_comparison_prime {G : FK.Finite.LabelledMultigraph}
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : 1 < q)
    (ξ : G.BoundaryPartition) (hne : Nonempty G.Edge)
    (hG : AllEmptyCertificates (graphConnectionEvent G ξ)) :
    StochasticallyDominates (G.fkMeasure hq hp1.le ξ)
      (bernoulliProduct (fun _ => actualPrimeParameter hq hp1.le)) := by
  have h := graphConnectionEvent_upper_comparison_canonical
    G hq hp0 hp1 hq1 ξ Set.univ hne
  rw [upperEnhancedLaw_eq_const _ (actualPrime_le_lower hq hp0 hp1 hq1) hG] at h
  exact h

/-- Infinite-volume DLR lower comparison at the full prime rate, `q < 1`. -/
theorem dlr_lower_comparison_prime
    {E : Type*} [Countable E] (exh : BoxExhaustion E)
    (Φ : BoundaryAssignment exh.box)
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1)
    {μ : ProbabilityMeasure (FKEnhancement.Configuration E)}
    (hμ : μ ∈ DLRMeasures exh Φ hq hp1.le)
    (hne : ∀ n, Nonempty (exh.box n).edges)
    (hcut : ∀ n η, AllEmptyCertificates
      (graphConnectionEvent (exh.box n).graph (Φ.partition n η))) :
    FKLimit.StochasticallyDominates μ
      (FKLimit.bernoulliProduct (fun _ => actualPrimeParameter hq hp1.le)) := by
  apply dlr_lower_cutset_comparison_of_rate_bound exh Φ hq hp0 hp1 hq1 hμ
    (fun _ _ => actualPrimeParameter hq hp1.le)
    (fun _ => actualPrimeParameter hq hp1.le) (by simp) hne
    (fun _ _ => Set.univ)
  intro n η
  rw [lowerEnhancedRates_eq_const _ (actualLower_le_prime hq hp0 hp1 hq1) (hcut n η)]

/-- Infinite-volume DLR upper comparison at the full prime rate, `q > 1`. -/
theorem dlr_upper_comparison_prime
    {E : Type*} [Countable E] (exh : BoxExhaustion E)
    (Φ : BoundaryAssignment exh.box)
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : 1 < q)
    {μ : ProbabilityMeasure (FKEnhancement.Configuration E)}
    (hμ : μ ∈ DLRMeasures exh Φ hq hp1.le)
    (hne : ∀ n, Nonempty (exh.box n).edges)
    (hcut : ∀ n η, AllEmptyCertificates
      (graphConnectionEvent (exh.box n).graph (Φ.partition n η))) :
    FKLimit.StochasticallyDominates
      (FKLimit.bernoulliProduct (fun _ => actualPrimeParameter hq hp1.le)) μ := by
  apply dlr_upper_cutset_comparison_of_rate_bound exh Φ hq hp0 hp1 hq1 hμ
    (fun _ _ => actualPrimeParameter hq hp1.le)
    (fun _ => actualPrimeParameter hq hp1.le) (by simp) hne
    (fun _ _ => Set.univ)
  intro n η
  rw [upperEnhancedRates_eq_const _ (actualPrime_le_lower hq hp0 hp1 hq1) (hcut n η)]

/-- Every `q > 1` DLR law with the empty-certificate geometry is nonpercolating
whenever its exact prime-rate dominant is below the ordinary critical
probability at every root. -/
theorem ae_nonPercolating_dlr_of_prime_subcritical
    {V : Type*} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (exh : BoxExhaustion G.edgeSet)
    (Φ : BoundaryAssignment exh.box)
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : 1 < q)
    {μ : ProbabilityMeasure (FKEnhancement.Configuration G.edgeSet)}
    (hμ : μ ∈ DLRMeasures exh Φ hq hp1.le)
    (hne : ∀ n, Nonempty (exh.box n).edges)
    (hcut : ∀ n η, AllEmptyCertificates
      (graphConnectionEvent (exh.box n).graph (Φ.partition n η)))
    (hs : ∀ x : V, ((actualPrimeParameter hq hp1.le : I) : ℝ) <
      CurvatureVariance.Infra.Percolation.criticalProb G x) :
    ∀ᵐ ω ∂(μ : Measure (FKEnhancement.Configuration G.edgeSet)), ω ∈ FK.NonPercolating G := by
  let r : G.edgeSet → I := fun _ => actualPrimeParameter hq hp1.le
  have hdom := dlr_upper_comparison_prime exh Φ hq hp0 hp1 hq1 hμ hne hcut
  have href : (CurvatureVariance.Infra.Percolation.percolation G
      (actualPrimeParameter hq hp1.le) : Measure (G.edgeSet → Bool))
      (FK.EssentialWindow.Percolating G) = 0 := by
    rw [← FK.EssentialWindow.ae_nonPercolating_iff_measure_percolating_eq_zero]
    exact FK.ae_nonPercolating_percolation_of_lt_criticalProb hG hs
  change FKLimit.StochasticallyDominates (FKLimit.bernoulliProduct r) μ at hdom
  have hzero : (μ : Measure (G.edgeSet → Bool))
      (FK.EssentialWindow.Percolating G) = 0 := by
    apply FK.EssentialWindow.measure_eq_zero_of_stochasticallyDominates
      hdom (FK.EssentialWindow.measurableSet_percolating G hG)
      (FK.EssentialWindow.isUpperSet_percolating G)
    exact href
  exact (FK.EssentialWindow.ae_nonPercolating_iff_measure_percolating_eq_zero G μ).2 hzero


/-- On a finite labelled box embedded in an acyclic simple graph, every edge
has the empty closed cutset under the constant free boundary.  A path in the
finite connection graph maps to a path avoiding the deleted global edge. -/
theorem allEmptyCertificates_of_isAcyclic_free
    {V : Type*} {G : SimpleGraph V} {box : FiniteBox G.edgeSet}
    (vertex : box.Vertex → V)
    (endpoint : ∀ e : box.edges,
      s(vertex (box.source e), vertex (box.target e)) = e.1.1)
    (hacyclic : G.IsAcyclic) :
    AllEmptyCertificates (graphConnectionEvent box.graph box.graph.freeBoundary) := by
  intro e
  constructor
  · intro a ha
    simp at ha
  · intro ω _ hconn
    unfold graphConnectionEvent FK.Finite.Conditional.endpointsConnectedWithout at hconn
    let vs : V := vertex (box.source e)
    let vt : V := vertex (box.target e)
    have hadj : G.Adj vs vt := by
      rw [← SimpleGraph.mem_edgeSet]
      exact (endpoint e).symm ▸ e.1.2
    have hbridge : G.IsBridge s(vs, vt) :=
      SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hacyclic hadj
    let φ : box.graph.connectionGraph box.graph.freeBoundary
          (@FK.FiniteFiber.withEdge box.graph.Edge
          (fun a b => Classical.propDecidable (a = b)) e false ω) →g
        G.deleteEdges {s(vs, vt)} := {
      toFun := vertex
      map_rel' := by
        intro u v huv
        rcases huv.2 with hwire | ⟨f, hfopen, hjoin⟩
        · exact (huv.1 hwire).elim
        · have hfe : f ≠ e := by
            intro hfe
            subst f
            simp [FK.FiniteFiber.withEdge] at hfopen
          have hne : (f.1.1 : Sym2 V) ≠ s(vs, vt) := by
            intro hs
            apply hfe
            apply Subtype.ext
            apply Subtype.ext
            exact hs.trans (endpoint e)
          apply SimpleGraph.deleteEdges_adj.mpr
          have hAdj : G.Adj (vertex (box.source f)) (vertex (box.target f)) := by
            rw [← SimpleGraph.mem_edgeSet]
            exact (endpoint f).symm ▸ f.1.2
          rcases hjoin with ⟨hs, ht⟩ | ⟨hs, ht⟩
          · subst u
            subst v
            refine ⟨hAdj, ?_⟩
            simpa only [Set.mem_singleton_iff, endpoint f] using hne
          · subst u
            subst v
            refine ⟨hAdj.symm, ?_⟩
            rw [Set.mem_singleton_iff, Sym2.eq_swap, endpoint f]
            exact hne }
    have hreach : (G.deleteEdges {s(vs, vt)}).Reachable vs vt :=
      SimpleGraph.Reachable.map φ hconn
    exact SimpleGraph.isBridge_iff.mp hbridge hreach


/-- The metric-box exhaustion shifted by one radius step.  This retains the
same finite graph geometry while including the root's incident edges at every
stage on the explicit reduced-word tree. -/
noncomputable def succMetricBoxExhaustion
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (o : V) : BoxExhaustion G.edgeSet where
  box n := NestedMetricGeometry.metricBox hG o (n + 1)
  monotone := by
    intro m n hmn
    exact NestedMetricGeometry.monotone_metricEdges hG o (by omega)
  covers e := by
    obtain ⟨n, hn⟩ := (NestedMetricGeometry.metricBoxExhaustion hG o).covers e
    exact ⟨n, (NestedMetricGeometry.metricBoxExhaustion hG o).monotone
      (Nat.le_succ n) hn⟩

/-- Acyclicity discharges every empty-certificate premise for the shifted
metric exhaustion and the constant free DLR convention. -/
theorem ae_nonPercolating_dlr_acyclic_succMetricFree
    {V : Type*} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (hacyclic : G.IsAcyclic) (o : V)
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : 1 < q)
    {μ : ProbabilityMeasure (FKEnhancement.Configuration G.edgeSet)}
    (hμ : μ ∈ DLRMeasures (succMetricBoxExhaustion hG o)
      (FK.InfiniteVolume.freeAssignment (succMetricBoxExhaustion hG o)) hq hp1.le)
    (hne : ∀ n, Nonempty ((succMetricBoxExhaustion hG o).box n).edges)
    (hs : ∀ x : V, ((actualPrimeParameter hq hp1.le : I) : ℝ) <
      CurvatureVariance.Infra.Percolation.criticalProb G x) :
    ∀ᵐ ω ∂(μ : Measure (FKEnhancement.Configuration G.edgeSet)), ω ∈ FK.NonPercolating G := by
  apply ae_nonPercolating_dlr_of_prime_subcritical hG
    (succMetricBoxExhaustion hG o)
    (FK.InfiniteVolume.freeAssignment (succMetricBoxExhaustion hG o))
    hq hp0 hp1 hq1 hμ hne
  · intro n η
    exact allEmptyCertificates_of_isAcyclic_free
      ((NestedMetricGeometry.metricBoxData hG o).vertex (n + 1))
      ((NestedMetricGeometry.metricBoxData hG o).endpoint (n + 1)) hacyclic
  · exact hs


/-- The exterior marginal of any inhomogeneous Bernoulli product is the
corresponding product on complementary edge coordinates. -/
lemma exteriorMeasure_bernoulliProduct {E : Type*} [Countable E]
    (B : FiniteBox E) (r : E → I) :
    (B.exteriorMeasure (FKLimit.bernoulliProduct r) : Measure B.Exterior) =
      Measure.infinitePi (fun e : {e : E // e ∉ B.edges} =>
        bernoulliMeasure true false (r e.1)) := by
  have hcoe : (B.exteriorMeasure (FKLimit.bernoulliProduct r) : Measure B.Exterior) =
      Measure.map Prod.fst (Measure.map B.splitEquiv
        (FKLimit.bernoulliProduct r : Measure (FKEnhancement.Configuration E))) := by
    rw [FiniteBox.exteriorMeasure, ProbabilityMeasure.toMeasure_map, Measure.map_map]
    · rfl
    · exact measurable_fst
    · exact B.splitEquiv.measurable
  rw [hcoe, B.map_splitEquiv_bernoulliProduct, Measure.map_fst_prod]
  simp

/-- The forest `fkMod` rate is exactly the prime rate used by the closed-cutset
comparison, in both `NNReal` and unit-interval packaging. -/
lemma unitOfNN_fkMod_eq_actualPrime {q p : NNReal}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) :
    InfiniteVolume.NestedFiniteAssembly.unitOfNN (ForestBernoulli.fkMod q p)
      (ForestBernoulli.fkMod_le_one hq hp0 hp1) = actualPrimeParameter hq hp1.le := by
  apply Subtype.ext
  change ((ForestBernoulli.fkMod q p : NNReal) : ℝ) =
    (p : ℝ) / ((p : ℝ) + (q : ℝ) * (1 - (p : ℝ)))
  exact ForestBernoulli.fkMod_coe_real hq hp0 hp1

/-- On every exhaustion of labelled forests, the prime-rate Bernoulli product
is a genuine member of the constant-free DLR class. -/
theorem mem_dlrMeasures_bernoulli_prime_of_labelledForest
    {E : Type*} [Countable E] (exh : BoxExhaustion E)
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hforest : ∀ n, (exh.box n).graph.IsLabelledForest) :
    FKLimit.bernoulliProduct (fun _ => actualPrimeParameter hq hp1.le) ∈
      DLRMeasures exh (FK.InfiniteVolume.freeAssignment exh) hq hp1.le := by
  intro n
  set B := exh.box n with hB
  have hker : B.fkKernel hq hp1.le
      ((FK.InfiniteVolume.freeAssignment exh).partition n)
      ((FK.InfiniteVolume.freeAssignment exh).measurable_partition n) =
      ProbabilityTheory.Kernel.const B.Exterior
        (Measure.pi (fun _ : B.edges => bernoulliMeasure true false
          (actualPrimeParameter hq hp1.le))) := by
    apply ProbabilityTheory.Kernel.ext
    intro η
    rw [FiniteBox.fkKernel_apply]
    change (B.graph.fkPMF hq hp1.le B.graph.freeBoundary).toMeasure = _
    rw [ForestBernoulli.fkPMF_eq_bernoulliProductPMF_of_labelledForest
      B.graph (hforest n) hq hp0 hp1]
    rw [InfiniteVolume.NestedFiniteAssembly.bernoulliProductPMF_toMeasure]
    rw [unitOfNN_fkMod_eq_actualPrime hq hp0 hp1]
    rfl
  rw [FiniteBox.IsDLR, hker, Measure.compProd_const,
    B.map_splitEquiv_bernoulliProduct
      (fun _ : E => actualPrimeParameter hq hp1.le),
    exteriorMeasure_bernoulliProduct B]

/-- The empty-certificate theorem at free boundary includes precisely the
labelled-forest premise needed by the Bernoulli DLR construction. -/
lemma isLabelledForest_of_allEmptyCertificates_free
    {E : Type*} (B : FiniteBox E)
    (h : AllEmptyCertificates (graphConnectionEvent B.graph B.graph.freeBoundary)) :
    B.graph.IsLabelledForest := by
  intro e _
  exact (h e).2 B.graph.allOpen (by simp)

lemma isLabelledForest_succMetricBox_acyclic
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (hacyclic : G.IsAcyclic) (o : V) (n : ℕ) :
    ((succMetricBoxExhaustion hG o).box n).graph.IsLabelledForest := by
  apply isLabelledForest_of_allEmptyCertificates_free
  exact allEmptyCertificates_of_isAcyclic_free
    ((NestedMetricGeometry.metricBoxData hG o).vertex (n + 1))
    ((NestedMetricGeometry.metricBoxData hG o).endpoint (n + 1)) hacyclic

/-- The prime-rate product is an actual DLR member on every acyclic shifted
metric exhaustion with the constant-free convention. -/
theorem mem_dlrMeasures_bernoulli_prime_acyclic_succMetricFree
    {V : Type*} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (hacyclic : G.IsAcyclic) (o : V)
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) :
    FKLimit.bernoulliProduct (fun _ => actualPrimeParameter hq hp1.le) ∈
      DLRMeasures (succMetricBoxExhaustion hG o)
        (FK.InfiniteVolume.freeAssignment (succMetricBoxExhaustion hG o)) hq hp1.le := by
  apply mem_dlrMeasures_bernoulli_prime_of_labelledForest
    (succMetricBoxExhaustion hG o) hq hp0 hp1
  exact isLabelledForest_succMetricBox_acyclic hG hacyclic o

/-- The prime rate is below `1/4` throughout the explicit strict interval
`p < q / (q + 3)` when `q > 1`. -/
lemma actualPrime_lt_quarter_of_lt_ratio
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : 1 < q)
    (hp : (p : ℝ) < (q : ℝ) / ((q : ℝ) + 3)) :
    ((actualPrimeParameter hq hp1.le : I) : ℝ) < 1 / 4 := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqR1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hpR0 : 0 ≤ (p : ℝ) := by positivity
  have hpR1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp1.le
  have hden : 0 < (p : ℝ) + (q : ℝ) * (1 - (p : ℝ)) :=
    FK.Enhancement.denominator_pos hpR0 hpR1 hqR
  rw [coe_actualPrimeParameter]
  change (p : ℝ) / ((p : ℝ) + (q : ℝ) * (1 - (p : ℝ))) < 1 / 4
  rw [div_lt_iff₀ hden]
  have hq3 : 0 < (q : ℝ) + 3 := by positivity
  rw [lt_div_iff₀ hq3] at hp
  nlinarith

lemma quarter_lt_ratio_of_one_lt_q {q : NNReal} (hq : 0 < q) (hq1 : 1 < q) :
    (1 / 4 : ℝ) < (q : ℝ) / ((q : ℝ) + 3) := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqR1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq3 : 0 < (q : ℝ) + 3 := by positivity
  rw [lt_div_iff₀ hq3]
  nlinarith

lemma ratio_lt_one {q : NNReal} (hq : 0 < q) :
    (q : ℝ) / ((q : ℝ) + 3) < 1 := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq3 : 0 < (q : ℝ) + 3 := by positivity
  rw [div_lt_one hq3]
  linarith

end

end FK.EmptyCutset


namespace Ultra.ReducedWordTree

open V Set
open scoped SimpleGraph Sym2

/-- A walk crossing a set cut uses the unique crossing edge. -/
theorem mem_edges_of_cut_walk {V : Type*} {G : SimpleGraph V}
    (S : Set V) (e : Sym2 V)
    (hcross : ∀ {a b : V}, G.Adj a b → a ∈ S → b ∉ S → s(a,b) = e) :
    ∀ {u v : V} (p : G.Walk u v), u ∈ S → v ∉ S → e ∈ p.edges := by
  intro u v p
  induction p with
  | nil => intro hu hv; exact (hv hu).elim
  | @cons a b c hab p ih =>
      intro hu hv
      by_cases hb : b ∈ S
      · exact List.mem_cons_of_mem _ (ih hb hv)
      · have he := hcross hab hu hb
        simp only [SimpleGraph.Walk.edges_cons, he, List.mem_cons, true_or]

/-- A cut with one crossing edge identifies a bridge. -/
theorem isBridge_of_cut {V : Type*} {G : SimpleGraph V} {u v : V}
    (S : Set V) (hu : u ∈ S) (hv : v ∉ S)
    (hcross : ∀ {a b : V}, G.Adj a b → a ∈ S → b ∉ S → s(a,b) = s(u,v)) :
    G.IsBridge s(u,v) := by
  rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
  intro p
  exact mem_edges_of_cut_walk S s(u,v) hcross p hu hv

lemma isBridge_adj_snoc {v : V} {a : A} (hv : v.Valid a) :
    G.IsBridge s(v, v.snoc a hv) := by
  let c := v.snoc a hv
  have hmain : G.IsBridge s(c, v) := by
    apply isBridge_of_cut {x | c.w <+: x.w}
    · exact List.prefix_refl _
    · intro hprefix
      have hl := hprefix.length_le
      simp only [c, V.snoc_w, List.length_append, List.length_singleton] at hl
      omega
    · intro x y hxy hx hy
      change c.w <+: x.w at hx
      change ¬ c.w <+: y.w at hy
      rcases (adj_iff' (v := x) (w := y)).1 hxy with ⟨b, hb, hyx⟩ | ⟨b, hb, hxy'⟩
      · subst y
        exact (hy (hx.trans (List.prefix_append _ _))).elim
      · have hxprefix : c.w <+: y.w ++ [b] := by
          simpa only [hxy', V.snoc_w] using hx
        by_cases hlen : c.w.length ≤ y.w.length
        · exact (hy ((List.isPrefix_append_of_length hlen).1 hxprefix)).elim
        · have hcxlen : c.w.length = x.w.length := by
            have hlx := hx.length_le
            have hxylen : x.w.length = y.w.length + 1 := by
              rw [hxy', V.snoc_w]
              simp
            omega
          have hcwx : c.w = x.w := hx.eq_of_length hcxlen
          have hxc : c = x := V.ext hcwx
          have hylen : x.w.length = y.w.length + 1 := by
            rw [hxy', V.snoc_w]
            simp
          have hclen : c.w.length = v.w.length + 1 := by
            simp [c]
          have hw : v.w ++ [a] = y.w ++ [b] := by
            calc
              v.w ++ [a] = c.w := rfl
              _ = x.w := hcwx
              _ = y.w ++ [b] := by rw [hxy', V.snoc_w]
          have hvy : v.w.length = y.w.length := by omega
          have hyv : y = v := V.ext ((List.append_inj hw hvy).1).symm
          subst y
          exact congrArg (fun z => s(z, v)) hxc.symm
  rw [Sym2.eq_swap]
  exact hmain

/-- The reduced-word graph is acyclic: every child edge is the unique crossing
of the cut below that child. -/
theorem G_isAcyclic : G.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro v w hvw
  rcases (adj_iff' (v := v) (w := w)).1 hvw with ⟨a, hv, rfl⟩ | ⟨a, hw, rfl⟩
  · exact isBridge_adj_snoc hv
  · rw [Sym2.eq_swap]
    exact isBridge_adj_snoc hw

end Ultra.ReducedWordTree

namespace FK.EmptyCutset

open FKEnhancement FK.InfiniteVolume FK.EnhancedTransport

noncomputable section

/-- Every shifted metric box centred at the reduced-word root contains the
root edge associated with the first base letter. -/
lemma nonempty_succMetricBox_ultra (n : ℕ) :
    Nonempty ((succMetricBoxExhaustion Ultra.G_connected Ultra.V.root).box n).edges := by
  let a : Ultra.A := Sum.inl 0
  let e : Ultra.G.edgeSet := Ultra.childE
    (⟨(Ultra.V.root, a), Ultra.root_valid a⟩ : Ultra.Echild)
  have he : e ∈ NestedMetricGeometry.metricEdges Ultra.G_connected Ultra.V.root (n + 1) := by
    apply (NestedMetricGeometry.mem_metricEdges Ultra.G_connected Ultra.V.root (n + 1) e).2
    refine ⟨Ultra.V.root, ?_, by simp⟩
    simp [e, Ultra.childE]
  exact ⟨⟨e, he⟩⟩

/-- **Actual strict subcritical FK window on the reduced-word tree.**  Every
DLR law for the constant free convention on the shifted metric exhaustion is
almost surely nonpercolating whenever `1/4 < p < q/(q+3)`.  Thus the result
covers a nonempty parameter interval strictly above the ordinary threshold;
no empty-certificate, strict-shift, stationary-FK, or averaged-mass hypothesis
remains. -/
theorem ultra_dlr_nonpercolating_of_strict_window
    {q p : NNReal} (hq : 0 < q) (hp1 : p < 1) (hq1 : 1 < q)
    (hpquarter : (1 / 4 : ℝ) < (p : ℝ))
    (hp : (p : ℝ) < (q : ℝ) / ((q : ℝ) + 3))
    (μ : ProbabilityMeasure (FKEnhancement.Configuration Ultra.G.edgeSet))
    (hμ : μ ∈ DLRMeasures (succMetricBoxExhaustion Ultra.G_connected Ultra.V.root)
      (FK.InfiniteVolume.freeAssignment
        (succMetricBoxExhaustion Ultra.G_connected Ultra.V.root)) hq hp1.le) :
    ∀ᵐ ω ∂(μ : Measure (FKEnhancement.Configuration Ultra.G.edgeSet)),
      ω ∈ FK.NonPercolating Ultra.G := by
  have hp0 : 0 < p := by exact_mod_cast (show (0 : ℝ) < (p : ℝ) by linarith)
  apply ae_nonPercolating_dlr_acyclic_succMetricFree Ultra.G_connected
    Ultra.ReducedWordTree.G_isAcyclic Ultra.V.root hq hp0 hp1 hq1 hμ
    nonempty_succMetricBox_ultra
  intro x
  rw [Ultra.TreeDeactivation.criticalProb_eq_quarter]
  exact actualPrime_lt_quarter_of_lt_ratio hq hp0 hp1 hq1 hp

/-- Nonvacuous form of the strict-window theorem: the prime-rate Bernoulli
product is a DLR member and is nonpercolating at the same parameters. -/
theorem ultra_strict_window_exists_dlr_nonpercolating
    {q p : NNReal} (hq : 0 < q) (hp1 : p < 1) (hq1 : 1 < q)
    (hpquarter : (1 / 4 : ℝ) < (p : ℝ))
    (hp : (p : ℝ) < (q : ℝ) / ((q : ℝ) + 3)) :
    ∃ μ : ProbabilityMeasure (FKEnhancement.Configuration Ultra.G.edgeSet),
      μ ∈ DLRMeasures (succMetricBoxExhaustion Ultra.G_connected Ultra.V.root)
        (FK.InfiniteVolume.freeAssignment
          (succMetricBoxExhaustion Ultra.G_connected Ultra.V.root)) hq hp1.le ∧
      ∀ᵐ ω ∂(μ : Measure (FKEnhancement.Configuration Ultra.G.edgeSet)),
        ω ∈ FK.NonPercolating Ultra.G := by
  have hp0 : 0 < p := by exact_mod_cast (show (0 : ℝ) < (p : ℝ) by linarith)
  let μ := FKLimit.bernoulliProduct (fun _ : Ultra.G.edgeSet =>
    actualPrimeParameter hq hp1.le)
  have hμ : μ ∈ DLRMeasures (succMetricBoxExhaustion Ultra.G_connected Ultra.V.root)
      (FK.InfiniteVolume.freeAssignment
        (succMetricBoxExhaustion Ultra.G_connected Ultra.V.root)) hq hp1.le :=
    mem_dlrMeasures_bernoulli_prime_acyclic_succMetricFree Ultra.G_connected
      Ultra.ReducedWordTree.G_isAcyclic Ultra.V.root hq hp0 hp1
  exact ⟨μ, hμ, ultra_dlr_nonpercolating_of_strict_window
    hq hp1 hq1 hpquarter hp μ hμ⟩

end

end FK.EmptyCutset

namespace FK.EmptyCutset

open FKEnhancement FK.InfiniteVolume FK.EnhancedTransport

noncomputable section

/-- The exact one-sided dominant on the explicit reduced-word tree, before
imposing any subcritical parameter bound. -/
theorem ultra_dlr_upper_comparison_prime
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : 1 < q)
    (μ : ProbabilityMeasure (FKEnhancement.Configuration Ultra.G.edgeSet))
    (hμ : μ ∈ DLRMeasures (succMetricBoxExhaustion Ultra.G_connected Ultra.V.root)
      (FK.InfiniteVolume.freeAssignment
        (succMetricBoxExhaustion Ultra.G_connected Ultra.V.root)) hq hp1.le) :
    FKLimit.StochasticallyDominates
      (FKLimit.bernoulliProduct (fun _ => actualPrimeParameter hq hp1.le)) μ := by
  apply dlr_upper_comparison_prime (succMetricBoxExhaustion Ultra.G_connected Ultra.V.root)
    (FK.InfiniteVolume.freeAssignment
      (succMetricBoxExhaustion Ultra.G_connected Ultra.V.root))
    hq hp0 hp1 hq1 hμ nonempty_succMetricBox_ultra
  intro n η
  exact allEmptyCertificates_of_isAcyclic_free
    ((NestedMetricGeometry.metricBoxData Ultra.G_connected Ultra.V.root).vertex (n + 1))
    ((NestedMetricGeometry.metricBoxData Ultra.G_connected Ultra.V.root).endpoint (n + 1))
    Ultra.ReducedWordTree.G_isAcyclic

/-- Packaged positive-width phase interval.  The only parameter premises are
`1/4 < p < q/(q+3)`; positivity and `p < 1` are derived internally. -/
theorem ultra_strict_parameter_window {q : NNReal} (hq : 0 < q) (hq1 : 1 < q) :
    ∃ π : ℝ, (1 / 4 : ℝ) < π ∧ π < 1 ∧
      ∀ p : NNReal, (1 / 4 : ℝ) < (p : ℝ) → (p : ℝ) < π →
        ∃ (hp1 : p < 1) (μ : ProbabilityMeasure (FKEnhancement.Configuration Ultra.G.edgeSet)),
          μ ∈ DLRMeasures (succMetricBoxExhaustion Ultra.G_connected Ultra.V.root)
            (FK.InfiniteVolume.freeAssignment
              (succMetricBoxExhaustion Ultra.G_connected Ultra.V.root)) hq hp1.le ∧
          ∀ᵐ ω ∂(μ : Measure (FKEnhancement.Configuration Ultra.G.edgeSet)),
            ω ∈ FK.NonPercolating Ultra.G := by
  refine ⟨(q : ℝ) / ((q : ℝ) + 3), quarter_lt_ratio_of_one_lt_q hq hq1,
    ratio_lt_one hq, ?_⟩
  intro p hpquarter hpμ
  have hp1 : p < 1 := by
    exact_mod_cast (show (p : ℝ) < 1 from hpμ.trans (ratio_lt_one hq))
  exact ⟨hp1, ultra_strict_window_exists_dlr_nonpercolating
    hq hp1 hq1 hpquarter hpμ⟩

end

end FK.EmptyCutset

#print axioms FK.EmptyCutset.cutsetWeight_eq_one
#print axioms FK.EmptyCutset.lowerEnhancedRates_eq_const
#print axioms FK.EmptyCutset.upperEnhancedRates_eq_const
#print axioms FK.EmptyCutset.finite_lower_comparison_prime
#print axioms FK.EmptyCutset.finite_upper_comparison_prime
#print axioms FK.EmptyCutset.dlr_lower_comparison_prime
#print axioms FK.EmptyCutset.dlr_upper_comparison_prime
#print axioms FK.EmptyCutset.ae_nonPercolating_dlr_of_prime_subcritical

#print axioms FK.EmptyCutset.allEmptyCertificates_of_isAcyclic_free
#print axioms FK.EmptyCutset.succMetricBoxExhaustion
#print axioms Ultra.ReducedWordTree.G_isAcyclic
#print axioms FK.EmptyCutset.actualPrime_lt_quarter_of_lt_ratio
#print axioms FK.EmptyCutset.nonempty_succMetricBox_ultra
#print axioms FK.EmptyCutset.ultra_dlr_nonpercolating_of_strict_window
#print axioms FK.EmptyCutset.mem_dlrMeasures_bernoulli_prime_acyclic_succMetricFree
#print axioms FK.EmptyCutset.ultra_strict_window_exists_dlr_nonpercolating
#print axioms FK.EmptyCutset.ultra_dlr_upper_comparison_prime
#print axioms FK.EmptyCutset.ultra_strict_parameter_window
