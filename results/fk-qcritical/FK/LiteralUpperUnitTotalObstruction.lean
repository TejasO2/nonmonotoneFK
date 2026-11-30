import FK.CactusEnhancedUnitTotal
import FK.Theorem110Scope
import FK.PhasesCoordinate
import FK.NestedMixture.Transport

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2 BigOperators

namespace FK.EnhancedUnitTotal.Obstruction

open FK.InfiniteVolume
open FK.SourceRegions
open FK.SourceUniqueness
open FK.ComparableNonpercolating
open FK.ArbitraryFrontierTotal
open FK.RandomClosedBoundary
open FK.InfiniteVolume.NoncoherentCounterexample
open CurvatureVariance.Infra.Percolation

noncomputable section

abbrev G : SimpleGraph Bool := TwoVertexGraph

abbrev e : G.edgeSet := twoVertexEdge

/-!
# A positive-parameter failure of unit stratum totals for the literal upper product

On the two-vertex graph, compute the random-region total for the actual
`SourceWindow.upperLaw` at `q = p = 1/2`, with empty star family, universal
cycle family and zero auxiliary path length.  The singleton root stratum has
mass `1/2`; the full region contributes the free one-edge FK all-open mass
`2/3`.  Hence the total is `7/6`, not one.

This is a nonvacuous counterexample to a universal positive-parameter
unit-total assertion for the literal enhanced product.  It is a finite
obstruction certificate only: it does not decide the separate hypothesis for
the infinite triangle-cactus law in `CactusEnhancedUnitTotal`, and it proves no
source-measure uniqueness theorem.
-/

lemma tsum_root_strata {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (ρ : ProbabilityMeasure (Configuration G.edgeSet)) :
    (∑' s : Finset Bool, stratumTerm (G := G) hq hp ρ
        (({false} : Finset Bool) : Set Bool) s) =
      stratumTerm (G := G) hq hp ρ (({false} : Finset Bool) : Set Bool) {false} +
      stratumTerm (G := G) hq hp ρ (({false} : Finset Bool) : Set Bool) {false,true} := by
  classical
  rw [tsum_fintype]
  rw [show (Finset.univ : Finset (Finset Bool)) = {∅, {false}, {true}, {false,true}} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [stratumTerm]

namespace SingletonRegion

abbrev R : Set Bool := (({false} : Finset Bool) : Set Bool)

lemma hR : R.Finite := by simp [R]

abbrev B : FK.InfiniteVolume.FiniteBox G.edgeSet := regionBoxOf (G := G) R hR

lemma edge_not_mem_box (f : G.edgeSet) : f ∉ B.edges := by
  rw [mem_regionBox_edges_iff]
  intro hf
  have hef : f = e := Subsingleton.elim _ _
  subst f
  have ht := hf true (by simp [e, twoVertexEdge])
  simp at ht

lemma false_mem_edge : false ∈ (e.1 : Sym2 Bool) := by
  simp [e, twoVertexEdge]

lemma true_mem_edge : true ∈ (e.1 : Sym2 Bool) := by
  simp [e, twoVertexEdge]

lemma frontier_iff (η : B.Exterior) :
    frontierSet (G := G) R hR η ↔ η ⟨e, edge_not_mem_box e⟩ = false := by
  constructor
  · intro h
    have he := h e ⟨false, false_mem_edge, by simp [R]⟩
      ⟨true, true_mem_edge, by simp [R]⟩
    simpa only [extendExterior, dif_neg (edge_not_mem_box e)] using he
  · intro h f hin hout
    have hef : f = e := Subsingleton.elim _ _
    subst f
    simpa only [extendExterior, dif_neg (edge_not_mem_box e)] using h

lemma exterior_preimage_frontier :
    (fun ω => (B.splitEquiv ω).1) ⁻¹' {η : B.Exterior | frontierSet (G := G) R hR η} =
      {ω : Configuration G.edgeSet | ω e = false} := by
  ext ω
  change frontierSet (G := G) R hR ((B.splitEquiv ω).1) ↔ ω e = false
  rw [frontier_iff]
  rfl

lemma stratumTerm_singleton {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (ρ : ProbabilityMeasure (Configuration G.edgeSet)) :
    stratumTerm (G := G) hq hp ρ R {false} =
      (ρ : Measure (Configuration G.edgeSet))
        {ω : Configuration G.edgeSet | ω e = false} := by
  rw [stratumTerm_base_self]
  change (Measure.map (fun ω => (B.splitEquiv ω).1)
      (ρ : Measure (Configuration G.edgeSet)))
    (frontierExterior (G := G) R hR) = _
  have hm : Measurable (fun ω => (B.splitEquiv ω).1) :=
    measurable_fst.comp B.splitEquiv.measurable
  change (Measure.map (fun ω => (B.splitEquiv ω).1)
      (ρ : Measure (Configuration G.edgeSet)))
    {η : B.Exterior | frontierSet (G := G) R hR η} = _
  rw [Measure.map_apply hm (measurableSet_frontierSet (G := G) R hR)]
  rw [exterior_preimage_frontier]

end SingletonRegion

namespace FullRegion

abbrev R : Set Bool := (({false,true} : Finset Bool) : Set Bool)

lemma hR : R.Finite := by simp [R]

abbrev B : FK.InfiniteVolume.FiniteBox G.edgeSet := regionBoxOf (G := G) R hR

noncomputable def i0 : B.edges := by
  refine ⟨e, ?_⟩
  rw [mem_regionBox_edges_iff]
  intro x hx
  simp [R]

lemma edge_mem_box (f : G.edgeSet) : f ∈ B.edges := by
  have hef : f = e := Subsingleton.elim _ _
  subst f
  exact i0.2

instance : Unique B.edges where
  default := i0
  uniq f := by
    apply Subtype.ext
    exact Subsingleton.elim f.1 e

lemma exterior_frontier : frontierExterior (G := G) R hR = Set.univ := by
  ext η
  simp only [frontierExterior, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro f hin hout
  obtain ⟨x, hx, hxR⟩ := hout
  exact (hxR (by simp [R])).elim

lemma interior_connect_iff (i : B.Interior) :
    interiorConnects (G := G) R hR SingletonRegion.R i ↔ i i0 = true := by
  constructor
  · intro h
    obtain ⟨t, ht, hconn⟩ := h true (by simp [R])
    have htf : t = false := by simpa [SingletonRegion.R] using ht
    subst t
    obtain ⟨w, hw⟩ := hconn
    cases w with
    | @cons a b c hab w =>
        have hopen := (isOpenIn_cons.mp hw).1.2
        have he : (⟨s(true, b), hab⟩ : G.edgeSet) = e := Subsingleton.elim _ _
        rw [he] at hopen
        exact (extendInterior_apply_of_mem (G := G) R hR (i := i) i0.2).symm.trans hopen
  · intro hi x hx
    refine ⟨false, by simp [SingletonRegion.R], ?_⟩
    cases x with
    | false => exact OpenConnected.refl _ _ _
    | true =>
        have hadj : G.Adj true false := by simp [G, TwoVertexGraph]
        have hmem : e ∈ interiorEdgeSet G R :=
          (mem_interiorEdgeSet_iff (G := G) (R := R)).2 (fun y hy => by simp [R])
        have hmem' : s(true, false) ∈ (interiorEdgeSet G R : Set (Sym2 Bool)) :=
          ⟨e, hmem, Sym2.eq_swap⟩
        apply OpenConnected.of_adj hadj hmem'
        have he : (⟨s(true, false), hadj⟩ : G.edgeSet) = e := Subsingleton.elim _ _
        rw [he]
        exact (extendInterior_apply_of_mem (G := G) R hR (i := i) i0.2).trans hi

lemma interiorConnectSet_eq_allOpen :
    interiorConnectSet (G := G) R hR SingletonRegion.R = {fun _ => true} := by
  ext i
  change interiorConnects (G := G) R hR SingletonRegion.R i ↔ i = (fun _ => true)
  rw [interior_connect_iff]
  constructor
  · intro hi
    funext j
    rw [Subsingleton.elim j i0, hi]
  · intro hi
    rw [hi]

lemma source_target_cases :
    ((B.source i0).1 = false ∧ (B.target i0).1 = true) ∨
      ((B.source i0).1 = true ∧ (B.target i0).1 = false) := by
  have h := edgeFst_edgeSnd_eq (G := G) e
  rcases Sym2.eq_iff.mp h with h | h
  · exact Or.inl ⟨h.1, h.2⟩
  · exact Or.inr ⟨h.1, h.2⟩

lemma source_ne_target : B.source i0 ≠ B.target i0 := by
  intro heq
  have hv := congrArg Subtype.val heq
  rcases source_target_cases with h | h
  · rw [h.1, h.2] at hv
    contradiction
  · rw [h.1, h.2] at hv
    contradiction

lemma vertex_cases (x : B.Vertex) : x = B.source i0 ∨ x = B.target i0 := by
  rcases source_target_cases with h | h
  · cases hx : x.1
    · exact Or.inl (Subtype.ext (hx.trans h.1.symm))
    · exact Or.inr (Subtype.ext (hx.trans h.2.symm))
  · cases hx : x.1
    · exact Or.inr (Subtype.ext (hx.trans h.2.symm))
    · exact Or.inl (Subtype.ext (hx.trans h.1.symm))

noncomputable def vertexEquiv : B.graph.Vertex ≃ Bool where
  toFun x := if x = B.source i0 then false else true
  invFun b := if b then B.target i0 else B.source i0
  left_inv x := by
    by_cases hx : x = B.source i0
    · simp [hx]
    · have hxt : x = B.target i0 := (vertex_cases x).resolve_left hx
      simp [hxt, Ne.symm source_ne_target]
  right_inv b := by
    cases b <;> simp [Ne.symm source_ne_target]

noncomputable def edgeEquiv : B.graph.Edge ≃ oneEdgeBox.graph.Edge where
  toFun _ := default
  invFun _ := default
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

lemma transport_source_eq (a : B.edges) :
    (oneEdgeBox.graph.transport vertexEquiv edgeEquiv).source a = B.source a := by
  have ha : a = i0 := Subsingleton.elim _ _
  subst a
  change vertexEquiv.symm false = B.source i0
  rfl

lemma transport_target_eq (a : B.edges) :
    (oneEdgeBox.graph.transport vertexEquiv edgeEquiv).target a = B.target a := by
  have ha : a = i0 := Subsingleton.elim _ _
  subst a
  change vertexEquiv.symm true = B.target i0
  rfl

lemma transport_graph_eq : oneEdgeBox.graph.transport vertexEquiv edgeEquiv = B.graph := by
  unfold FK.Finite.LabelledMultigraph.transport
  congr
  · funext a
    exact transport_source_eq a
  · funext a
    exact transport_target_eq a

lemma free_allOpen_mass_half :
    B.graph.fkMeasure (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) B.graph.freeBoundary {fun _ => true} =
        ((2 / 3 : NNReal) : ℝ≥0∞) := by
  rw [FK.Finite.LabelledMultigraph.fkMeasure_apply_singleton]
  have htr := FK.NestedMixture.fkPMF_free_transport oneEdgeBox.graph
    vertexEquiv edgeEquiv (by norm_num : (0 : NNReal) < 1 / 2)
    (by norm_num : (0 : NNReal) < 1 / 2) (by norm_num : (1 / 2 : NNReal) < 1)
    (fun _ : B.graph.Edge => true)
  change oneEdgeBox.graph.fkPMF (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) oneEdgeBox.graph.freeBoundary
        oneEdgeBox.graph.allOpen = _ at htr
  rw [FK.InfiniteVolume.Scope.oneEdge_free_allOpen_mass_half] at htr
  rw [← transport_graph_eq]
  exact htr.symm

lemma exterior_frontier_mass (ρ : ProbabilityMeasure (Configuration G.edgeSet)) :
    ((regionBoxOf (G := G) R hR).exteriorMeasure ρ : Measure B.Exterior)
      (frontierExterior (G := G) R hR) = 1 := by
  rw [exterior_frontier, measure_univ]

lemma stratumTerm_full_half (ρ : ProbabilityMeasure (Configuration G.edgeSet)) :
    stratumTerm (G := G) (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) ρ SingletonRegion.R {false,true} =
        ((2 / 3 : NNReal) : ℝ≥0∞) := by
  rw [stratumTerm, dif_pos (by intro x hx; simp)]
  rw [interiorConnectSet_eq_allOpen, free_allOpen_mass_half,
    exterior_frontier_mass, one_mul]

end FullRegion

/-- The literal Proposition 4.2 upper product at `q = p = 1/2`, with
zero auxiliary path length and every edge in the cycle family. -/
noncomputable def enhancedUpperLaw : ProbabilityMeasure (Configuration G.edgeSet) :=
  FK.SourceWindow.upperLaw (∅ : Set G.edgeSet) Set.univ 0 1
    (by norm_num : (0 : NNReal) < 1 / 2) (by norm_num : (1 / 2 : NNReal) ≤ 1)

noncomputable def halfRate : G.edgeSet → unitInterval := fun _ =>
  ⟨1 / 2, by norm_num⟩

lemma enhancedUpperLaw_eq_product :
    enhancedUpperLaw = FKLimit.bernoulliProduct halfRate := by
  unfold enhancedUpperLaw FK.SourceWindow.upperLaw
  congr 1
  funext f
  apply Subtype.ext
  change FK.Phases.upperWeightsReal (∅ : Set G.edgeSet) Set.univ 0 0
    (1 / 2 : ℝ) (1 / 2 : ℝ) f = 1 / 2
  rw [FK.Phases.upperWeightsReal_of_le (by norm_num [FK.Enhancement.fkPrime])]
  norm_num [FK.Enhancement.pathEnhancement, FK.Enhancement.fkPrime]

lemma enhancedUpperLaw_closed_mass :
    (enhancedUpperLaw : Measure (Configuration G.edgeSet))
      {ω : Configuration G.edgeSet | ω e = false} = 1 / 2 := by
  rw [enhancedUpperLaw_eq_product, ← FK.MainIntegration.phases_bernoulliProduct_eq_fkLimit,
    FK.Phases.bernoulliProduct_apply_closed]
  norm_num [halfRate]
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

lemma enhancedUpperLaw_total :
    (∑' s : Finset Bool, stratumTerm (G := G) (q := 1 / 2)
      (p := (1 / 2 : NNReal)) (by norm_num) (by norm_num)
      enhancedUpperLaw SingletonRegion.R s) = 7 / 6 := by
  rw [tsum_root_strata, SingletonRegion.stratumTerm_singleton,
    FullRegion.stratumTerm_full_half, enhancedUpperLaw_closed_mass]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]

/-- **Positive-parameter obstruction for the literal enhanced product.**  At
`q = p = 1/2`, every edge has upper rate `1/2`, while the free FK rate needed
on the full two-vertex region is `2/3`.  The root stratum total is exactly
`1/2 + 2/3 = 7/6`, not one. -/
theorem not_hasUnitStratumTotals_enhancedUpperLaw :
    ¬ HasUnitStratumTotals (G := G) (q := 1 / 2) (p := (1 / 2 : NNReal))
      (by norm_num) (by norm_num) enhancedUpperLaw := by
  intro h
  have htotal := h SingletonRegion.R (by simp [SingletonRegion.R])
  rw [enhancedUpperLaw_total] at htotal
  have hreal := congrArg ENNReal.toReal htotal
  norm_num [ENNReal.toReal_div, ENNReal.toReal_inv] at hreal

end
end FK.EnhancedUnitTotal.Obstruction

#print axioms FK.EnhancedUnitTotal.Obstruction.SingletonRegion.stratumTerm_singleton
#print axioms FK.EnhancedUnitTotal.Obstruction.FullRegion.free_allOpen_mass_half
#print axioms FK.EnhancedUnitTotal.Obstruction.FullRegion.stratumTerm_full_half
#print axioms FK.EnhancedUnitTotal.Obstruction.enhancedUpperLaw_eq_product
#print axioms FK.EnhancedUnitTotal.Obstruction.enhancedUpperLaw_closed_mass
#print axioms FK.EnhancedUnitTotal.Obstruction.enhancedUpperLaw_total
#print axioms FK.EnhancedUnitTotal.Obstruction.not_hasUnitStratumTotals_enhancedUpperLaw
