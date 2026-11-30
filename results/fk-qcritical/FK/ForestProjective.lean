import FK.ForestUpperZeroDefect
import FK.TreeDeactivationShift
import FK.ClassicalSubcriticalAllParameters

/-!
# Projective free FK limits on forests and the sharp tree phase

On a labelled forest with free boundary the normalized FK law is Bernoulli at
`p' = p / (p + q * (1-p))`.  This module turns that finite identity into an
actual weak limit along every finite-box exhaustion by forests.  For an
acyclic simple graph this gives an actual source FK measure along every
induced vertex exhaustion, not just a stochastic upper bound or a DLR member
for one specially chosen exhaustion.

On the explicit reduced-word five-regular tree, the resulting law is the
homogeneous product whose sharp critical rate is `1/4`.  In the original FK
parameters its threshold is `p = q / (q+3)`, including nonpercolation at
criticality.  For `0 < q ≤ 1` and `p' ≤ 1/4`, the whole source family is the
corresponding singleton by the existing classical source-uniqueness theorem.
No such arbitrary-source uniqueness is asserted for `q > 1` or above the
critical point.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical BigOperators Topology

noncomputable section

namespace FK.ForestProjective

open FK.InfiniteVolume
open FK.InfiniteVolume.FiniteBox
open FK.InfiniteVolume.NestedFiniteAssembly
open FK.SourceUniqueness

universe u v

/-- The homogeneous product law with the exact finite free-forest rate. -/
noncomputable def freeForestLaw {E : Type u} [Countable E] {q p : NNReal}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) :
    ProbabilityMeasure (Configuration E) :=
  FKLimit.bernoulliProduct (fun _ : E =>
    unitOfNN (FK.ForestBernoulli.fkMod q p)
      (FK.ForestBernoulli.fkMod_le_one hq hp0 hp1))

lemma freeForestLaw_eq_primeLaw {E : Type u} [Countable E] {q p : NNReal}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) :
    freeForestLaw (E := E) hq hp0 hp1 =
      FK.ForestUpperDefect.primeLaw hq hp1.le := by
  unfold freeForestLaw FK.ForestUpperDefect.primeLaw
  congr 1
  funext e
  exact FK.EmptyCutset.unitOfNN_fkMod_eq_actualPrime hq hp0 hp1

/-- A finite free-forest volume law and the homogeneous prime product have the
same mass on every cylinder supported in the box. -/
theorem finiteVolumeLaw_free_forest_real_cylinder {E : Type u} [Countable E]
    (B : FiniteBox E) (hforest : B.graph.IsLabelledForest)
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (J : Finset E) (S : Set (J → Bool)) (hJ : J ⊆ B.edges) :
    (B.finiteVolumeLaw hq hp1.le B.graph.freeBoundary :
      Measure (Configuration E)).real (cylinder J S) =
    (freeForestLaw (E := E) hq hp0 hp1 : Measure (Configuration E)).real (cylinder J S) := by
  rw [B.finiteVolumeLaw_real_boxCylinder hq hp1.le B.graph.freeBoundary J S hJ]
  rw [FK.ForestBernoulli.fkPMF_eq_bernoulliProductPMF_of_labelledForest
    B.graph hforest hq hp0 hp1]
  have h := NestedFiniteAssembly.bernoulliProduct_real_interior_preimage B
    (FK.ForestBernoulli.fkMod_le_one hq hp0 hp1) (B.boxCylinder J S hJ)
  rw [B.preimage_interiorRestriction_boxCylinder J S hJ] at h
  exact h.symm

/-- The constant free-boundary schedule on any exhaustion of labelled forests
converges weakly to the exact prime-rate product. -/
theorem isFKLimit_free_forest {E : Type u} [Countable E]
    (exh : BoxExhaustion E) {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hforest : ∀ n, (exh.box n).graph.IsLabelledForest) :
    IsFKLimit exh hq hp1.le (fun n => (exh.box n).graph.freeBoundary)
      (freeForestLaw hq hp0 hp1) := by
  rw [IsFKLimit]
  refine (tendsto_probabilityMeasure_iff_cylinder_real_tendsto _ _).mpr ?_
  intro J S
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [exh.eventually_subset J] with n hn
  exact (finiteVolumeLaw_free_forest_real_cylinder (exh.box n) (hforest n)
    hq hp0 hp1 J S hn).symm

/-- Every induced finite box of an acyclic simple graph is a labelled forest. -/
lemma isLabelledForest_vertexBox {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]
    (hacyclic : G.IsAcyclic) (E : VertexExhaustion V) (n : ℕ) :
    (E.box (G := G) n).graph.IsLabelledForest := by
  exact FK.ForestUpperDefect.isLabelledForest_regionBox hacyclic (E.region n)

/-- On an acyclic graph, the prime product is the actual free source weak limit
along every induced vertex exhaustion. -/
theorem isSourceFKLimit_freeForest {V : Type u} [Countable V]
    {G : SimpleGraph V} [G.LocallyFinite] (hacyclic : G.IsAcyclic)
    (E : VertexExhaustion V) {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) :
    IsSourceFKLimit (G := G) hq hp1.le E (freeForestLaw hq hp0 hp1) := by
  refine ⟨fun n => (E.box n).graph.freeBoundary, ?_, ?_⟩
  · intro n c hc
    exact (E.box n).graph.hasSingletonBoundaryClass_free c
  · exact isFKLimit_free_forest (E.exhaustion (G := G)) hq hp0 hp1
      (isLabelledForest_vertexBox hacyclic E)

/-- The prime product belongs to the full actual source family of every
acyclic graph, via a genuine free finite-volume weak limit. -/
theorem freeForestLaw_mem_sourceFKMeasures {V : Type u} [Countable V]
    {G : SimpleGraph V} [G.LocallyFinite] (hacyclic : G.IsAcyclic)
    [Nonempty V] {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) :
    freeForestLaw (E := G.edgeSet) hq hp0 hp1 ∈
      SourceFKMeasures (G := G) hq hp1.le := by
  let E : VertexExhaustion V := Classical.choice (VertexExhaustion.exists_vertexExhaustion (V := V))
  exact mem_sourceFKMeasures_of_weak hq hp1.le
    ⟨E, isSourceFKLimit_freeForest hacyclic E hq hp0 hp1⟩


/-- The exact free forest law on the reduced-word tree is the homogeneous
product used by its sharp branching theorem. -/
lemma freeForestLaw_ultra_eq_law {q p : NNReal}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) :
    (freeForestLaw (E := Ultra.G.edgeSet) hq hp0 hp1 :
      Measure (Ultra.G.edgeSet → Bool)) =
    Ultra.law (Ultra.TreeDeactivation.homogeneousRates
      (FKEnhancement.actualPrimeParameter hq hp1.le)) := by
  rw [freeForestLaw_eq_primeLaw hq hp0 hp1]
  rfl

/-- The homogeneous percolating event has zero mass below and at the exact
prime-rate critical point `1/4`. -/
theorem freeForestLaw_ultra_percolating_eq_zero {q p : NNReal}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hcrit : ((FKEnhancement.actualPrimeParameter hq hp1.le : unitInterval) : ℝ) ≤ 1 / 4) :
    (freeForestLaw (E := Ultra.G.edgeSet) hq hp0 hp1 :
      Measure (Ultra.G.edgeSet → Bool)) (FK.EssentialWindow.Percolating Ultra.G) = 0 := by
  rw [freeForestLaw_ultra_eq_law hq hp0 hp1,
    Ultra.TreeDeactivation.percolating_eq_Perc]
  apply Ultra.measure_eq_zero_of_pr_eq_zero
  rcases hcrit.eq_or_lt with heq | hlt
  · exact (Ultra.TreeDeactivation.homogeneous_criticality _).2.2 heq
  · exact (Ultra.TreeDeactivation.homogeneous_criticality _).1 hlt

/-- Above prime rate `1/4`, the actual free FK source law percolates with
positive probability on the reduced-word tree. -/
theorem freeForestLaw_ultra_percolating_pos {q p : NNReal}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hcrit : (1 / 4 : ℝ) <
      ((FKEnhancement.actualPrimeParameter hq hp1.le : unitInterval) : ℝ)) :
    0 < (freeForestLaw (E := Ultra.G.edgeSet) hq hp0 hp1 :
      Measure (Ultra.G.edgeSet → Bool)).real (FK.EssentialWindow.Percolating Ultra.G) := by
  have hpos := (Ultra.TreeDeactivation.homogeneous_criticality
    (FKEnhancement.actualPrimeParameter hq hp1.le)).2.1 hcrit
  rw [freeForestLaw_ultra_eq_law hq hp0 hp1,
    Ultra.TreeDeactivation.percolating_eq_Perc]
  exact hpos

/-- The free FK source law on the reduced-word tree is nonpercolating below
and at prime-rate criticality. -/
theorem ae_nonPercolating_freeForestLaw_ultra {q p : NNReal}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hcrit : ((FKEnhancement.actualPrimeParameter hq hp1.le : unitInterval) : ℝ) ≤ 1 / 4) :
    ∀ᵐ ω ∂(freeForestLaw (E := Ultra.G.edgeSet) hq hp0 hp1 :
      Measure (Ultra.G.edgeSet → Bool)), ω ∈ FK.NonPercolating Ultra.G := by
  exact (FK.EssentialWindow.ae_nonPercolating_iff_measure_percolating_eq_zero
    Ultra.G (freeForestLaw (E := Ultra.G.edgeSet) hq hp0 hp1 :
      Measure (Ultra.G.edgeSet → Bool))).2
    (freeForestLaw_ultra_percolating_eq_zero hq hp0 hp1 hcrit)

/-- Original-parameter form of `p' < 1/4`: `p < q/(q+3)`. -/
lemma actualPrime_lt_quarter_iff {q p : NNReal}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) :
    ((FKEnhancement.actualPrimeParameter hq hp1.le : unitInterval) : ℝ) < 1 / 4 ↔
      (p : ℝ) < (q : ℝ) / ((q : ℝ) + 3) := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpR0 : 0 < (p : ℝ) := by exact_mod_cast hp0
  have hpR1 : (p : ℝ) < 1 := by exact_mod_cast hp1
  have hden : 0 < (p : ℝ) + (q : ℝ) * (1 - (p : ℝ)) :=
    FK.Enhancement.denominator_pos hpR0.le hpR1.le hqR
  have hq3 : 0 < (q : ℝ) + 3 := by positivity
  rw [FKEnhancement.coe_actualPrimeParameter]
  change (p : ℝ) / ((p : ℝ) + (q : ℝ) * (1 - (p : ℝ))) < 1 / 4 ↔ _
  rw [div_lt_iff₀ hden, lt_div_iff₀ hq3]
  constructor <;> intro h <;> nlinarith

/-- Original-parameter form of `p' = 1/4`: `p = q/(q+3)`. -/
lemma actualPrime_eq_quarter_iff {q p : NNReal}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) :
    ((FKEnhancement.actualPrimeParameter hq hp1.le : unitInterval) : ℝ) = 1 / 4 ↔
      (p : ℝ) = (q : ℝ) / ((q : ℝ) + 3) := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpR0 : 0 < (p : ℝ) := by exact_mod_cast hp0
  have hpR1 : (p : ℝ) < 1 := by exact_mod_cast hp1
  have hden : 0 < (p : ℝ) + (q : ℝ) * (1 - (p : ℝ)) :=
    FK.Enhancement.denominator_pos hpR0.le hpR1.le hqR
  have hq3 : 0 < (q : ℝ) + 3 := by positivity
  rw [FKEnhancement.coe_actualPrimeParameter]
  change (p : ℝ) / ((p : ℝ) + (q : ℝ) * (1 - (p : ℝ))) = 1 / 4 ↔ _
  rw [div_eq_iff hden.ne', eq_div_iff hq3.ne']
  constructor <;> intro h <;> nlinarith

/-- Original-parameter form of `1/4 < p'`: `q/(q+3) < p`. -/
lemma quarter_lt_actualPrime_iff {q p : NNReal}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) :
    (1 / 4 : ℝ) <
      ((FKEnhancement.actualPrimeParameter hq hp1.le : unitInterval) : ℝ) ↔
      (q : ℝ) / ((q : ℝ) + 3) < (p : ℝ) := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpR0 : 0 < (p : ℝ) := by exact_mod_cast hp0
  have hpR1 : (p : ℝ) < 1 := by exact_mod_cast hp1
  have hden : 0 < (p : ℝ) + (q : ℝ) * (1 - (p : ℝ)) :=
    FK.Enhancement.denominator_pos hpR0.le hpR1.le hqR
  have hq3 : 0 < (q : ℝ) + 3 := by positivity
  rw [FKEnhancement.coe_actualPrimeParameter]
  change (1 / 4 : ℝ) <
    (p : ℝ) / ((p : ℝ) + (q : ℝ) * (1 - (p : ℝ))) ↔ _
  rw [lt_div_iff₀ hden, div_lt_iff₀ hq3]
  constructor <;> intro h <;> nlinarith

/-- The sharp free-FK phase in the original parameters.  The nonpercolation
statement includes equality; above `q/(q+3)` the same source law percolates. -/
theorem ultra_freeFK_phase {q p : NNReal}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) :
    ((p : ℝ) ≤ (q : ℝ) / ((q : ℝ) + 3) →
      ∀ᵐ ω ∂(freeForestLaw (E := Ultra.G.edgeSet) hq hp0 hp1 :
        Measure (Ultra.G.edgeSet → Bool)), ω ∈ FK.NonPercolating Ultra.G) ∧
    ((q : ℝ) / ((q : ℝ) + 3) < (p : ℝ) →
      0 < (freeForestLaw (E := Ultra.G.edgeSet) hq hp0 hp1 :
        Measure (Ultra.G.edgeSet → Bool)).real
          (FK.EssentialWindow.Percolating Ultra.G)) := by
  constructor
  · intro hp
    apply ae_nonPercolating_freeForestLaw_ultra hq hp0 hp1
    rcases hp.eq_or_lt with heq | hlt
    · exact (actualPrime_eq_quarter_iff hq hp0 hp1).2 heq |>.le
    · exact ((actualPrime_lt_quarter_iff hq hp0 hp1).2 hlt).le
  · intro hp
    exact freeForestLaw_ultra_percolating_pos hq hp0 hp1
      ((quarter_lt_actualPrime_iff hq hp0 hp1).2 hp)


/-- Original-parameter non-supercritical form `p' ≤ 1/4`. -/
lemma actualPrime_le_quarter_iff {q p : NNReal}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) :
    ((FKEnhancement.actualPrimeParameter hq hp1.le : unitInterval) : ℝ) ≤ 1 / 4 ↔
      (p : ℝ) ≤ (q : ℝ) / ((q : ℝ) + 3) := by
  rw [le_iff_eq_or_lt, le_iff_eq_or_lt,
    actualPrime_eq_quarter_iff hq hp0 hp1, actualPrime_lt_quarter_iff hq hp0 hp1]

/-- For `q ≤ 1`, the classical ordinary upper rate is exactly the forest
rate, in the unit-interval packaging used by the source theorem. -/
lemma unitOfNN_upperRate_eq_actualPrime_of_q_le_one {q p : NNReal}
    (hq : 0 < q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    unitOfNN (FK.Exploration.FKCoupling.upperRateNN q p)
      (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le) =
      FKEnhancement.actualPrimeParameter hq hp1.le := by
  apply Subtype.ext
  rw [FKEnhancement.coe_actualPrimeParameter]
  change ((FK.Exploration.FKCoupling.upperRateNN q p : NNReal) : ℝ) =
    FK.prime (q : ℝ) (p : ℝ)
  rcases hq1.lt_or_eq with hqlt | hqeq
  · rw [FK.ClassicalSubcritical.upperRateNN_eq_primeNN_of_q_lt_one
      hq hp0 hp1 hqlt]
    exact FK.Exploration.FKCoupling.coe_primeNN q p hq hp1.le
  · subst q
    rw [FK.ClassicalSubcritical.upperRateNN_q_one hp1.le]
    norm_num [FK.prime]

/-- On the reduced-word tree every homogeneous product at rate at most `1/4`
is nonpercolating, including the critical rate itself. -/
lemma ae_nonPercolating_globalBernoulli_ultra {r : NNReal} (hr : r ≤ 1)
    (hcrit : ((unitOfNN r hr : unitInterval) : ℝ) ≤ 1 / 4) :
    ∀ᵐ ω ∂(FK.Adaptive.NestedSumGeometry.globalBernoulli Ultra.G.edgeSet hr :
      Measure (Ultra.G.edgeSet → Bool)), ω ∈ FK.NonPercolating Ultra.G := by
  apply (FK.EssentialWindow.ae_nonPercolating_iff_measure_percolating_eq_zero
    Ultra.G (FK.Adaptive.NestedSumGeometry.globalBernoulli Ultra.G.edgeSet hr :
      Measure (Ultra.G.edgeSet → Bool))).2
  change (Ultra.law (Ultra.TreeDeactivation.homogeneousRates (unitOfNN r hr)))
    (FK.EssentialWindow.Percolating Ultra.G) = 0
  rw [Ultra.TreeDeactivation.percolating_eq_Perc]
  apply Ultra.measure_eq_zero_of_pr_eq_zero
  rcases hcrit.eq_or_lt with heq | hlt
  · exact (Ultra.TreeDeactivation.homogeneous_criticality _).2.2 heq
  · exact (Ultra.TreeDeactivation.homogeneous_criticality _).1 hlt

/-- In the classical/negative-association regime `0 < q ≤ 1`, non-supercritical
prime rate identifies the entire actual source family on the reduced-word
tree, including at the critical point. -/
theorem ultra_sourceFKMeasures_eq_freeForestLaw {q p : NNReal}
    (hq : 0 < q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hcrit : ((FKEnhancement.actualPrimeParameter hq hp1.le : unitInterval) : ℝ) ≤ 1 / 4) :
    SourceFKMeasures (G := Ultra.G) hq hp1.le =
      {freeForestLaw (E := Ultra.G.edgeSet) hq hp0 hp1} := by
  let _ : Nonempty Ultra.V := ⟨Ultra.V.root⟩
  have hrate := unitOfNN_upperRate_eq_actualPrime_of_q_le_one hq hq1 hp0 hp1
  have hρ := ae_nonPercolating_globalBernoulli_ultra
    (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le)
    (show ((unitOfNN (FK.Exploration.FKCoupling.upperRateNN q p)
      (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp1.le) : unitInterval) : ℝ) ≤
        1 / 4 by rw [hrate]; exact hcrit)
  obtain ⟨w, hw, huniq⟩ :=
    FK.ClassicalSubcritical.sourceFKMeasures_existsUnique_of_nonpercolating_upper_all
      (G := Ultra.G) hq hp1.le hρ
  have hfree := freeForestLaw_mem_sourceFKMeasures
    (G := Ultra.G) Ultra.ReducedWordTree.G_isAcyclic hq hp0 hp1
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨hfree, fun ν hν => ?_⟩
  exact (huniq ν hν).trans (huniq _ hfree).symm

/-- Original-parameter form of the source singleton theorem on the tree. -/
theorem ultra_sourceFKMeasures_eq_freeForestLaw_of_le_ratio {q p : NNReal}
    (hq : 0 < q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : (p : ℝ) ≤ (q : ℝ) / ((q : ℝ) + 3)) :
    SourceFKMeasures (G := Ultra.G) hq hp1.le =
      {freeForestLaw (E := Ultra.G.edgeSet) hq hp0 hp1} := by
  exact ultra_sourceFKMeasures_eq_freeForestLaw hq hq1 hp0 hp1
    ((actualPrime_le_quarter_iff hq hp0 hp1).2 hp)

end FK.ForestProjective

#print axioms FK.ForestProjective.freeForestLaw
#print axioms FK.ForestProjective.freeForestLaw_eq_primeLaw
#print axioms FK.ForestProjective.finiteVolumeLaw_free_forest_real_cylinder
#print axioms FK.ForestProjective.isFKLimit_free_forest
#print axioms FK.ForestProjective.isLabelledForest_vertexBox
#print axioms FK.ForestProjective.isSourceFKLimit_freeForest
#print axioms FK.ForestProjective.freeForestLaw_mem_sourceFKMeasures

#print axioms FK.ForestProjective.freeForestLaw_ultra_eq_law
#print axioms FK.ForestProjective.freeForestLaw_ultra_percolating_eq_zero
#print axioms FK.ForestProjective.freeForestLaw_ultra_percolating_pos
#print axioms FK.ForestProjective.ae_nonPercolating_freeForestLaw_ultra
#print axioms FK.ForestProjective.actualPrime_lt_quarter_iff
#print axioms FK.ForestProjective.actualPrime_eq_quarter_iff
#print axioms FK.ForestProjective.quarter_lt_actualPrime_iff
#print axioms FK.ForestProjective.ultra_freeFK_phase

#print axioms FK.ForestProjective.actualPrime_le_quarter_iff
#print axioms FK.ForestProjective.unitOfNN_upperRate_eq_actualPrime_of_q_le_one
#print axioms FK.ForestProjective.ae_nonPercolating_globalBernoulli_ultra
#print axioms FK.ForestProjective.ultra_sourceFKMeasures_eq_freeForestLaw
#print axioms FK.ForestProjective.ultra_sourceFKMeasures_eq_freeForestLaw_of_le_ratio
