import FK.AdaptiveFrontierDefect
import FK.EmptyCutsetWindow
import FK.ClassicalSubcritical

/-!
# Exact zero adaptive-frontier defect for the prime product on forests

On an acyclic ambient graph, every finite region box is a labelled forest.
Its free FK law at `(q,p)` is therefore ordinary percolation at the prime rate
`p' = p / (p + q(1-p))`.  Together with exact product splitting, this identifies
an upper prime-product stratum term with its actual probability of the region
stratum.  Hence the unit total, and zero `AdaptiveFrontierDefect.totalDefect`,
follow from almost-sure finite regions, supplied here by nonpercolation.

No DLR property of the upper product at arbitrary exterior boundary partitions
is assumed or proved.  The argument is the direct fibre computation, which does
not extend to graphs with cycles without the missing FK likelihood identity.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators unitInterval

noncomputable section

namespace FK.ForestUpperDefect

open FK.InfiniteVolume FK.RandomClosedBoundary FK.SourceRegions
open FK.ComparableNonpercolating FK.ArbitraryFrontierTotal
open FK.ArbitraryFrontierDefect

universe u

/-- The constant Bernoulli product at the actual FK prime parameter. -/
noncomputable def primeLaw {E : Type u} [Countable E] {q p : NNReal}
    (hq : 0 < q) (hp : p ≤ 1) : ProbabilityMeasure (Configuration E) :=
  FKLimit.bernoulliProduct (fun _ : E => FKEnhancement.actualPrimeParameter hq hp)

/-- In the interior antiferromagnetic regime this is exactly the project's
ordinary constant upper product, not merely another independent reference. -/
theorem primeLaw_eq_globalBernoulli_upperRate_q_lt_one
    {E : Type u} [Countable E] {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p)
    (hp1 : p < 1) (hq1 : q < 1) :
    primeLaw (E := E) hq hp1.le =
      FK.Adaptive.NestedSumGeometry.globalBernoulli E
        (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le) := by
  unfold primeLaw FK.Adaptive.NestedSumGeometry.globalBernoulli
  congr 1
  funext e
  apply Subtype.ext
  change FK.prime (q : ℝ) (p : ℝ) = (FK.Exploration.FKCoupling.upperRateNN q p : ℝ)
  rw [FK.ClassicalSubcritical.upperRateNN_eq_primeNN_of_q_lt_one hq hp0 hp1 hq1,
    FK.Exploration.FKCoupling.coe_primeNN q p hq hp1.le]

/-- The literal prime product is a common upper law for the entire actual
source-FK family. -/
theorem primeLaw_dominates_sourceFKMeasure_q_lt_one
    {V : Type u} [Countable V] [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1)
    (e₀ : G.edgeSet) {μ : ProbabilityMeasure (Configuration G.edgeSet)}
    (hμ : μ ∈ FK.SourceUniqueness.SourceFKMeasures (G := G) hq hp1.le) :
    FKLimit.StochasticallyDominates (primeLaw (E := G.edgeSet) hq hp1.le) μ := by
  rw [primeLaw_eq_globalBernoulli_upperRate_q_lt_one hq hp0 hp1 hq1]
  exact FK.ClassicalSubcritical.globalBernoulli_dominates_sourceFKMeasure_q_lt_one
    hq hp0 hp1 hq1 e₀ hμ

/-- Every finite vertex region of an acyclic simple graph gives a labelled
forest box. -/
lemma isLabelledForest_regionBox
    {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]
    (hacyclic : G.IsAcyclic) (s : Finset V) :
    (regionBoxOf (G := G) (s : Set V) s.finite_toSet).graph.IsLabelledForest := by
  apply FK.EmptyCutset.isLabelledForest_of_allEmptyCertificates_free
  exact FK.EmptyCutset.allEmptyCertificates_of_isAcyclic_free
    (fun x : (regionBoxOf (G := G) (s : Set V) s.finite_toSet).Vertex => x.1)
    (fun e => FK.RandomClosedBoundary.edgeFst_edgeSnd_eq (e : G.edgeSet)) hacyclic

/-- The free finite-region FK factor is exactly the interior factor of the
prime product. -/
lemma regionFreeMeasure_primeLaw
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hacyclic : G.IsAcyclic) {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p)
    (hp1 : p < 1) (s : Finset V) :
    regionFreeMeasure (G := G) (s : Set V) s.finite_toSet hq hp1.le =
      Measure.pi (fun _ : (regionBoxOf (G := G)
        (s : Set V) s.finite_toSet).edges =>
          bernoulliMeasure true false
            (FKEnhancement.actualPrimeParameter hq hp1.le)) := by
  let B := regionBoxOf (G := G) (s : Set V) s.finite_toSet
  have hforest : B.graph.IsLabelledForest := isLabelledForest_regionBox hacyclic s
  change B.graph.fkMeasure hq hp1.le B.graph.freeBoundary = _
  change (B.graph.fkPMF hq hp1.le B.graph.freeBoundary).toMeasure = _
  rw [FK.ForestBernoulli.fkPMF_eq_bernoulliProductPMF_of_labelledForest
    B.graph hforest hq hp0 hp1]
  rw [FK.InfiniteVolume.NestedFiniteAssembly.bernoulliProductPMF_toMeasure]
  simp_rw [FK.EmptyCutset.unitOfNN_fkMod_eq_actualPrime hq hp0 hp1]
  congr 1

/-- On an acyclic graph the prime product's arbitrary-frontier summand is not
merely an approximation: it is exactly its mass of the corresponding actual
random-region stratum. -/
theorem stratumTerm_primeLaw_eq_region
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hacyclic : G.IsAcyclic) {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p)
    (hp1 : p < 1) (T : Set V) (s : Finset V) :
    stratumTerm (G := G) hq hp1.le (primeLaw (E := G.edgeSet) hq hp1.le) T s =
      (primeLaw (E := G.edgeSet) hq hp1.le : Measure (Configuration G.edgeSet))
        {ω | region G ω T = (s : Set V)} := by
  classical
  by_cases hTs : T ⊆ (s : Set V)
  · let B := regionBoxOf (G := G) (s : Set V) s.finite_toSet
    have hpre : {ω : Configuration G.edgeSet | region G ω T = (s : Set V)} =
        B.splitEquiv ⁻¹'
          (frontierExterior (G := G) (s : Set V) s.finite_toSet ×ˢ
            interiorConnectSet (G := G) (s : Set V) s.finite_toSet T) := by
      ext ω
      change (region G ω T = (s : Set V)) ↔
        frontierSet (G := G) (s : Set V) s.finite_toSet (B.splitEquiv ω).1 ∧
          interiorConnects (G := G) (s : Set V) s.finite_toSet T (B.splitEquiv ω).2
      have hreg := FK.RandomClosedBoundary.region_eq_iff (G := G)
        (B.splitEquiv ω) hTs
      rw [B.splitEquiv_apply, B.glue_split] at hreg
      exact hreg
    have hm : MeasurableSet
        (frontierExterior (G := G) (s : Set V) s.finite_toSet ×ˢ
          interiorConnectSet (G := G) (s : Set V) s.finite_toSet T) :=
      (measurableSet_frontierSet (G := G) (s : Set V) s.finite_toSet).prod
        (MeasurableSet.of_discrete)
    rw [stratumTerm, dif_pos hTs, primeLaw, hpre,
      ← Measure.map_apply B.splitEquiv.measurable hm,
      B.map_splitEquiv_bernoulliProduct, Measure.prod_prod]
    rw [FK.EmptyCutset.exteriorMeasure_bernoulliProduct,
      regionFreeMeasure_primeLaw hacyclic hq hp0 hp1]
  · rw [stratumTerm, dif_neg hTs]
    have hempty : {ω : Configuration G.edgeSet |
        region G ω T = (s : Set V)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      apply hTs
      rw [← hω]
      exact subset_region (G := G) (ω := ω) T
    rw [hempty, measure_empty]

/-- **Positive-parameter exact unit totals.**  The only probabilistic input
is nonpercolation of the literal prime product itself. -/
theorem hasUnitStratumTotals_primeLaw
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hacyclic : G.IsAcyclic) {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p)
    (hp1 : p < 1)
    (hnp : ∀ᵐ ω ∂(primeLaw (E := G.edgeSet) hq hp1.le :
      Measure (Configuration G.edgeSet)), ω ∈ FK.NonPercolating G) :
    HasUnitStratumTotals (G := G) hq hp1.le (primeLaw (E := G.edgeSet) hq hp1.le) := by
  intro T hT
  calc
    (∑' s : Finset V, stratumTerm (G := G) hq hp1.le (primeLaw (E := G.edgeSet) hq hp1.le) T s) =
        ∑' s : Finset V, (primeLaw (E := G.edgeSet) hq hp1.le : Measure (Configuration G.edgeSet))
          {ω | region G ω T = (s : Set V)} := by
      apply tsum_congr
      exact stratumTerm_primeLaw_eq_region hacyclic hq hp0 hp1 T
    _ = (primeLaw (E := G.edgeSet) hq hp1.le : Measure (Configuration G.edgeSet)) Set.univ := by
      have h := FK.M3.apply_eq_tsum_stratum hq hp1.le T (primeLaw (E := G.edgeSet) hq hp1.le)
        ((finiteRegionOnFiniteBases_of_ae_nonPercolating _ hnp) T hT)
        (A := Set.univ) MeasurableSet.univ
      simpa only [Set.univ_inter] using h.symm
    _ = 1 := measure_univ

/-- The numerical adaptive-frontier defect is exactly zero, at every finite
base, for the positive prime product on a nonpercolating forest. -/
theorem totalDefect_primeLaw_eq_zero
    {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hacyclic : G.IsAcyclic) {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p)
    (hp1 : p < 1)
    (hnp : ∀ᵐ ω ∂(primeLaw (E := G.edgeSet) hq hp1.le :
      Measure (Configuration G.edgeSet)), ω ∈ FK.NonPercolating G)
    {T : Set V} (hT : T.Finite) :
    totalDefect (G := G) hq hp1.le (primeLaw (E := G.edgeSet) hq hp1.le) T = 0 := by
  unfold totalDefect
  rw [hasUnitStratumTotals_primeLaw hacyclic hq hp0 hp1 hnp T hT]
  simp

/-! A nonvacuous positive `q < 1` instance: the prime rate at `q = 1/2`,
`p = 1/8` is `2/9`, below the reduced-word tree's proved threshold `1/4`. -/
namespace UltraExample

def q0 : NNReal := 1 / 2
def p0 : NNReal := 1 / 8

lemma hq : 0 < q0 := by norm_num [q0]
lemma hq1 : q0 < 1 := by norm_num [q0]
lemma hp0 : 0 < p0 := by norm_num [p0]
lemma hp1 : p0 < 1 := by norm_num [p0]

lemma prime_lt_critical (x : Ultra.V) :
    (FKEnhancement.actualPrimeParameter hq hp1.le : ℝ) <
      CurvatureVariance.Infra.Percolation.criticalProb Ultra.G x := by
  rw [Ultra.TreeDeactivation.criticalProb_eq_quarter]
  norm_num [FKEnhancement.actualPrimeParameter, FK.prime, q0, p0]

/-- The literal prime product is nonpercolating on the infinite reduced-word
tree at the displayed strictly interior parameters. -/
theorem primeLaw_nonPercolating :
    ∀ᵐ ω ∂(primeLaw (E := Ultra.G.edgeSet) hq hp1.le :
      Measure (Configuration Ultra.G.edgeSet)), ω ∈ FK.NonPercolating Ultra.G := by
  exact FK.ae_nonPercolating_percolation_of_lt_criticalProb
    Ultra.G_connected prime_lt_critical

/-- All finite-base defects vanish at `q = 1/2`, `p = 1/8` on the reduced-word
tree.  No zero-rate or `q = 1` special case is involved. -/
theorem totalDefect_zero {T : Set Ultra.V} (hT : T.Finite) :
    totalDefect (G := Ultra.G) hq hp1.le (primeLaw (E := Ultra.G.edgeSet) hq hp1.le) T = 0 := by
  exact totalDefect_primeLaw_eq_zero Ultra.ReducedWordTree.G_isAcyclic
    hq hp0 hp1 primeLaw_nonPercolating hT

/-- Exact unit totals for the same nonvacuous positive-parameter law. -/
theorem unitTotals :
    HasUnitStratumTotals (G := Ultra.G) hq hp1.le (primeLaw (E := Ultra.G.edgeSet) hq hp1.le) := by
  exact hasUnitStratumTotals_primeLaw Ultra.ReducedWordTree.G_isAcyclic
    hq hp0 hp1 primeLaw_nonPercolating

/-- A nonvacuous actual source upper pair at the same parameters. -/
theorem exists_sourceFK_dominating_pair :
    ∃ μ : ProbabilityMeasure (Configuration Ultra.G.edgeSet),
      μ ∈ FK.SourceUniqueness.SourceFKMeasures (G := Ultra.G) hq hp1.le ∧
      FKLimit.StochasticallyDominates (primeLaw (E := Ultra.G.edgeSet) hq hp1.le) μ := by
  let _ : Nonempty Ultra.V := ⟨Ultra.V.root⟩
  obtain ⟨μ, hμ⟩ := FK.SourceUniqueness.sourceWeakLimits_nonempty
    (G := Ultra.G) hq hp1.le
  have hμsource : μ ∈ FK.SourceUniqueness.SourceFKMeasures (G := Ultra.G) hq hp1.le :=
    FK.SourceUniqueness.mem_sourceFKMeasures_of_weak hq hp1.le hμ
  let a : Ultra.A := Sum.inl 0
  let e₀ : Ultra.G.edgeSet := Ultra.childE
    (⟨(Ultra.V.root, a), Ultra.root_valid a⟩ : Ultra.Echild)
  exact ⟨μ, hμsource, primeLaw_dominates_sourceFKMeasure_q_lt_one
    hq hp0 hp1 hq1 e₀ hμsource⟩

end UltraExample

end FK.ForestUpperDefect

#print axioms FK.ForestUpperDefect.primeLaw_eq_globalBernoulli_upperRate_q_lt_one
#print axioms FK.ForestUpperDefect.primeLaw_dominates_sourceFKMeasure_q_lt_one
#print axioms FK.ForestUpperDefect.isLabelledForest_regionBox
#print axioms FK.ForestUpperDefect.regionFreeMeasure_primeLaw
#print axioms FK.ForestUpperDefect.stratumTerm_primeLaw_eq_region
#print axioms FK.ForestUpperDefect.hasUnitStratumTotals_primeLaw
#print axioms FK.ForestUpperDefect.totalDefect_primeLaw_eq_zero
#print axioms FK.ForestUpperDefect.UltraExample.prime_lt_critical
#print axioms FK.ForestUpperDefect.UltraExample.primeLaw_nonPercolating
#print axioms FK.ForestUpperDefect.UltraExample.totalDefect_zero
#print axioms FK.ForestUpperDefect.UltraExample.unitTotals
#print axioms FK.ForestUpperDefect.UltraExample.exists_sourceFK_dominating_pair
