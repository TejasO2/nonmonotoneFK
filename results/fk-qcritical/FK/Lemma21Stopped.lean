import FK.ArbitrarySourceNestedWindow
import FK.ArbitraryNestedEquationNine

/-!
# Lemma 2.1: explicit stopped fibres of the nested adaptive triple

The stopped upper history is the maximal closed-frontier stratum.  This file
exposes the actual resumed joint law on each such stratum and proves that both
of its small-interior marginal laws are the free FK law.  No comparison or
intersection equality is assumed.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical BigOperators SimpleGraph Sym2

namespace FK.Adaptive.NestedSumGeometry

open FK.Finite FK.Finite.LabelledMultigraph FK.Exploration.FKCoupling
open FK.Exploration.Sequential FK.RegionSeal
open FK.InfiniteVolume FK.InfiniteVolume.NestedMetricGeometry
open FK.InfiniteVolume.NestedMetricGeometry.OrdinaryGluing
open FK.SourceUniqueness FK.Prop42Source FK.NestedMixture

universe uV

variable {V : Type*} [Fintype V] {D O : LabelledMultigraph}
  (X : NestedSumGeometry V D O)

/-- The free FK law on the small edges internal to a stopped interior. -/
noncomputable abbrev freeInteriorFK (U : Set V)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) :
    PMF (RegionSeal.Internal D (smallInterior X U) → Bool) :=
  (regionGraph D (smallInterior X U)).fkPMF hq hp
    (regionGraph D (smallInterior X U)).freeBoundary

/-- The finite maximal closed cutset encoded by an upper stopped history. -/
def stoppedCutset (B : Set V) (k : Assignment X.graph.Edge) : Set X.graph.Edge :=
  X.graph.frontier X.graph.freeBoundary B (decodeOption k)

lemma stoppedCutset_finite (B : Set V) (k : Assignment X.graph.Edge) :
    (stoppedCutset X B k).Finite := Set.toFinite _

lemma stoppedCutset_isClosed (B : Set V) (k : Assignment X.graph.Edge)
    {e : X.graph.Edge} (he : e ∈ stoppedCutset X B k) : decodeOption k e = false :=
  X.graph.frontier_isClosed X.graph.freeBoundary B (decodeOption k) he

/-- Resuming the hidden upper bits does not change the maximal stopped
frontier: the stopped cutset is exactly the canonical frontier of every
supported resumed upper configuration. -/
theorem stoppedCutset_eq_frontier_of_resume (τ : D.BoundaryPartition)
    (ξO : O.BoundaryPartition) (ξ : X.graph.BoundaryPartition)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (B : Set V) (e₀ : D.Edge ⊕ O.Edge)
    {z : Assignment X.graph.Edge × Assignment X.graph.Edge × Assignment X.graph.Edge}
    (hz : z ∈ (windowStopLaw X τ ξO ξ hq hp₀ hp₁ B e₀).support)
    {w : Assignment X.graph.Edge × Assignment X.graph.Edge × Assignment X.graph.Edge}
    (hw : w ∈ (windowResume X τ ξO ξ hq hp₀ hp₁ B e₀ z).support) :
    stoppedCutset X B z.2.2 =
      X.graph.frontier X.graph.freeBoundary B (decodeOption w.2.2) := by
  have hs := (X.window_invariants τ ξO ξ hq hp₀ hp₁ B e₀ hz).2.2.2.2.2
  have hf := X.windowResume_upper_fiber τ ξO ξ hq hp₀ hp₁ B e₀ hz hw
  have ho := outer_eq_of_fiber_frontierExhausted (L := X.graph) B
    (k := z.2.2) (ω := decodeOption w.2.2) hs hf
  unfold stoppedCutset FK.Finite.LabelledMultigraph.frontier
  rw [← ho]
  rfl

/-- Every resumed coordinate is the corresponding original law conditioned
on its revealed partial history.  This is the marginal form of the exact
stop/resume disintegration. -/
theorem windowResume_cond (τ : D.BoundaryPartition)
    (ξO : O.BoundaryPartition) (ξ : X.graph.BoundaryPartition)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (B : Set V) (e₀ : D.Edge ⊕ O.Edge)
    {z : Assignment X.graph.Edge × Assignment X.graph.Edge × Assignment X.graph.Edge}
    (hz : z ∈ (windowStopLaw X τ ξO ξ hq hp₀ hp₁ B e₀).support)
    (s : Side) :
    (windowResume X τ ξO ξ hq hp₀ hp₁ B e₀ z).map
        (fun w => decodeOption (pick s w.1 w.2.1 w.2.2)) =
      cond (nestedSideLaw (G := X.graph) (eV := Equiv.refl V) (Equiv.refl _)
          τ ξ hq hp₀ hp₁ s)
        (nestedSideLaw_pos (G := X.graph) (eV := Equiv.refl V) (Equiv.refl _)
          τ ξO ξ hq hp₀ hp₁ s) (pick s z.1 z.2.1 z.2.2) := by
  have hi := X.window_invariants τ ξO ξ hq hp₀ hp₁ B e₀ hz
  dsimp only [windowResume]
  exact @runTriple_map_side X.graph.Edge _ (Classical.decEq _)
    (nestedSideLaw (G := X.graph) (eV := Equiv.refl V) (Equiv.refl _)
      τ ξ hq hp₀ hp₁)
    (nestedSideLaw_pos (G := X.graph) (eV := Equiv.refl V) (Equiv.refl _)
      τ ξO ξ hq hp₀ hp₁)
    (windowStep X τ ξO ξ hq hp₀ hp₁)
    (frontierNext (G := X.graph) B e₀)
    (fun s h₁ h₂ k a ha => nestedTripleStep_map_side
      (G := X.graph) (eV := Equiv.refl V) (Equiv.refl _)
      τ ξO ξ hq hp₀ hp₁ s h₁ h₂ k ha)
    (fun k hk => frontierNext_unrevealed (G := X.graph) B e₀ (k := k) hk)
    s z.1 z.2.1 z.2.2 hi.1 hi.2.1 (unrevealed z.2.2).card rfl

/-- The two resumed small-interior marginals on a supported maximal-frontier
fibre are exactly the same free-region FK law. -/
theorem windowResume_free_interiors (τ : D.BoundaryPartition)
    (ξO : O.BoundaryPartition) (ξ : X.graph.BoundaryPartition)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (B : Set V) (e₀ : D.Edge ⊕ O.Edge)
    (hcore : ∀ k : Assignment X.graph.Edge, ∀ d : D.Vertex,
      X.vertex d ∈ interior (G := X.graph) B k → d ∈ X.core)
    (hwireξ : ∀ k : Assignment X.graph.Edge, ∀ v : X.graph.Vertex,
      v ∈ interior (G := X.graph) B k → ∀ w : X.graph.Vertex, ξ.r v w → v = w)
    (hwireτ : ∀ k : Assignment X.graph.Edge, ∀ d : D.Vertex,
      X.vertex d ∈ interior (G := X.graph) B k → ∀ w : D.Vertex, τ.r d w → d = w)
    {z : Assignment X.graph.Edge × Assignment X.graph.Edge × Assignment X.graph.Edge}
    (hz : z ∈ (windowStopLaw X τ ξO ξ hq hp₀ hp₁ B e₀).support) :
    (windowResume X τ ξO ξ hq hp₀ hp₁ B e₀ z).map
        (fun w => readSmall X (interior (G := X.graph) B z.2.2) (decodeOption w.1)) =
      (regionGraph D (smallInterior X (interior (G := X.graph) B z.2.2))).fkPMF
        hq hp₁.le (regionGraph D
          (smallInterior X (interior (G := X.graph) B z.2.2))).freeBoundary ∧
    (windowResume X τ ξO ξ hq hp₀ hp₁ B e₀ z).map
        (fun w => readSmallJoin X (interior (G := X.graph) B z.2.2) (decodeOption w.2.1)) =
      (regionGraph D (smallInterior X (interior (G := X.graph) B z.2.2))).fkPMF
        hq hp₁.le (regionGraph D
          (smallInterior X (interior (G := X.graph) B z.2.2))).freeBoundary := by
  have hfree := X.window_small_free_interiors τ ξO ξ hq hp₀ hp₁ B e₀
    hcore hwireξ hwireτ hz
  have hL := X.windowResume_cond τ ξO ξ hq hp₀ hp₁ B e₀ hz Side.left
  have hR := X.windowResume_cond τ ξO ξ hq hp₀ hp₁ B e₀ hz Side.right
  have hL' : (windowResume X τ ξO ξ hq hp₀ hp₁ B e₀ z).map
      (fun w => decodeOption w.1) =
      cond (X.graph.fkPMF hq hp₁.le ξ)
        (fun ω => fkPMF_ne_zero X.graph hq hp₀ hp₁ ξ ω) z.1 := by
    simp only [nestedSideLaw, pick] at hL
    with_unfolding_all exact hL
  have hR' : (windowResume X τ ξO ξ hq hp₀ hp₁ B e₀ z).map
      (fun w => decodeOption w.2.1) =
      cond (productJoinLaw (D.fkPMF hq hp₁.le τ)
        (O.bernoulliProductPMF (upperRateNN_lt_one hq hp₀ hp₁).le))
        (productJoinLaw_ne_zero
          (fun ω => fkPMF_ne_zero D hq hp₀ hp₁ τ ω)
          (bernoulliProductPMF_ne_zero O ξO (upperRateNN_pos hp₀)
            (upperRateNN_lt_one hq hp₀ hp₁))) z.2.1 := by
    simpa only [nestedSideLaw, pick] using hR
  constructor
  · refine (PMF.map_comp (fun w => decodeOption w.1)
      (windowResume X τ ξO ξ hq hp₀ hp₁ B e₀ z)
      (readSmall X (interior (G := X.graph) B z.2.2))).symm.trans ?_
    exact (congrArg (PMF.map
      (readSmall X (interior (G := X.graph) B z.2.2))) hL').trans hfree.1
  · refine (PMF.map_comp (fun w => decodeOption w.2.1)
      (windowResume X τ ξO ξ hq hp₀ hp₁ B e₀ z)
      (readSmallJoin X (interior (G := X.graph) B z.2.2))).symm.trans ?_
    exact (congrArg (PMF.map
      (readSmallJoin X (interior (G := X.graph) B z.2.2))) hR').trans hfree.2

/-- The same free-interior laws after copying the outside coordinates of the
middle configuration.  The copying operation is definitionally invisible on
all small coordinates. -/
theorem windowCopyResume_free_interiors (τ : D.BoundaryPartition)
    (ξO : O.BoundaryPartition) (ξ : X.graph.BoundaryPartition)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (B : Set V) (e₀ : D.Edge ⊕ O.Edge)
    (hcore : ∀ k : Assignment X.graph.Edge, ∀ d : D.Vertex,
      X.vertex d ∈ interior (G := X.graph) B k → d ∈ X.core)
    (hwireξ : ∀ k : Assignment X.graph.Edge, ∀ v : X.graph.Vertex,
      v ∈ interior (G := X.graph) B k → ∀ w : X.graph.Vertex, ξ.r v w → v = w)
    (hwireτ : ∀ k : Assignment X.graph.Edge, ∀ d : D.Vertex,
      X.vertex d ∈ interior (G := X.graph) B k → ∀ w : D.Vertex, τ.r d w → d = w)
    {z : Assignment X.graph.Edge × Assignment X.graph.Edge × Assignment X.graph.Edge}
    (hz : z ∈ (windowStopLaw X τ ξO ξ hq hp₀ hp₁ B e₀).support) :
    (windowResume X τ ξO ξ hq hp₀ hp₁ B e₀ z).map
        (fun w => readSmall X (interior (G := X.graph) B z.2.2)
          ((copyPoint X (decodePoint X w)).1)) =
      (regionGraph D (smallInterior X (interior (G := X.graph) B z.2.2))).fkPMF
        hq hp₁.le (regionGraph D
          (smallInterior X (interior (G := X.graph) B z.2.2))).freeBoundary ∧
    (windowResume X τ ξO ξ hq hp₀ hp₁ B e₀ z).map
        (fun w => readSmallJoin X (interior (G := X.graph) B z.2.2)
          ((copyPoint X (decodePoint X w)).2.1)) =
      (regionGraph D (smallInterior X (interior (G := X.graph) B z.2.2))).fkPMF
        hq hp₁.le (regionGraph D
          (smallInterior X (interior (G := X.graph) B z.2.2))).freeBoundary := by
  have h := X.windowResume_free_interiors τ ξO ξ hq hp₀ hp₁ B e₀
    hcore hwireξ hwireτ hz
  have hfun :
      (fun w => readSmallJoin X (interior (G := X.graph) B z.2.2)
        ((copyPoint X (decodePoint X w)).2.1)) =
      (fun w => readSmallJoin X (interior (G := X.graph) B z.2.2)
        (decodeOption w.2.1)) := by
    funext w i
    rfl
  exact ⟨h.1, by rw [hfun]; exact h.2⟩

/-- The copied triple factors through its maximal-frontier stopped law and
its resumed hidden coordinates. -/
theorem windowCopyTriple_eq_joint_map (τ : D.BoundaryPartition)
    (ξO : O.BoundaryPartition) (ξ : X.graph.BoundaryPartition)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (B : Set V) (e₀ : D.Edge ⊕ O.Edge) :
    let stopLaw := windowStopLaw X τ ξO ξ hq hp₀ hp₁ B e₀
    let resume := windowResume X τ ξO ξ hq hp₀ hp₁ B e₀
    let joint := stopLaw.bind (fun z => (resume z).map (fun w => (z, w)))
    (windowCopyTriple X τ ξO ξ hq hp₀ hp₁ B e₀).dist =
      joint.map (copyPoint X ∘ decodeResumePoint X) := by
  intro stopLaw resume joint
  change (windowTriple X τ ξO ξ hq hp₀ hp₁ B e₀).dist.map (copyPoint X) = _
  rw [X.windowTriple_eq_joint_map τ ξO ξ hq hp₀ hp₁ B e₀]
  exact PMF.map_comp (decodeResumePoint X) joint (copyPoint X)

/-- **Source-scope Lemma 2.1, arbitrary abstract nesting.**  The displayed
probability measure is the actual adaptive triple.  It has both requested
order relations and exact large/small/upper marginals; it factors through the
maximal closed-frontier stop; and on every supported stopped fibre both
small-interior marginal laws are the identical free FK law. -/
theorem arbitrarySource_lemma21 {V : Type uV} {Gph : SimpleGraph V}
    [Gph.LocallyFinite] (D E : VertexExhaustion V) (m n : ℕ)
    (N : NestedBox (D.box (G := Gph) m) (E.box (G := Gph) n))
    (α : (E.box (G := Gph) n).BoundaryPartition)
    (β : (D.box (G := Gph) m).BoundaryPartition)
    (hα : HasSourceBoundaryClass (E.data (G := Gph)) α)
    (hβ : HasSourceBoundaryClass (D.data (G := Gph)) β)
    (ξO : (outsideGraph (E.box (G := Gph) n) (D.box (G := Gph) m)).BoundaryPartition)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (e₀ : ((D.box (G := Gph) m).indexedGraph (edgeIndex _)).Edge ⊕
      (outsideGraph (E.box (G := Gph) n) (D.box (G := Gph) m)).Edge) :
    let X := arbitrarySourceNestedGeometry D E m n N
    let T := X.windowCopyTriple
      ((D.box (G := Gph) m).indexedBoundary (edgeIndex _) β) ξO
      ((E.box (G := Gph) n).indexedBoundary (edgeIndex _) α) hq hp₀ hp₁
      (nestedSourceRoots D E m n N) e₀
    let stop := X.windowStopLaw
      ((D.box (G := Gph) m).indexedBoundary (edgeIndex _) β) ξO
      ((E.box (G := Gph) n).indexedBoundary (edgeIndex _) α) hq hp₀ hp₁
      (nestedSourceRoots D E m n N) e₀
    let resume := X.windowResume
      ((D.box (G := Gph) m).indexedBoundary (edgeIndex _) β) ξO
      ((E.box (G := Gph) n).indexedBoundary (edgeIndex _) α) hq hp₀ hp₁
      (nestedSourceRoots D E m n N) e₀
    let joint := stop.bind (fun z => (resume z).map (fun w => (z, w)))
    T.dist.map (fun z => z.1) = X.graph.fkPMF hq hp₁.le
        ((E.box (G := Gph) n).indexedBoundary (edgeIndex _) α) ∧
    T.dist.map (fun z => z.2.1 ∘ (Sum.inl :
      ((D.box (G := Gph) m).indexedGraph (edgeIndex _)).Edge → X.graph.Edge)) =
      ((D.box (G := Gph) m).indexedGraph (edgeIndex _)).fkPMF hq hp₁.le
        ((D.box (G := Gph) m).indexedBoundary (edgeIndex _) β) ∧
    T.dist.map (fun z => z.2.2) = X.graph.bernoulliProductPMF
        (upperRateNN_lt_one hq hp₀ hp₁).le ∧
    (∀ z ∈ T.dist.support, z.1 ≤ z.2.2 ∧ z.2.1 ≤ z.2.2) ∧
    T.dist = joint.map (copyPoint X ∘ decodeResumePoint X) ∧
    (∀ z : Assignment X.graph.Edge × Assignment X.graph.Edge × Assignment X.graph.Edge,
      z ∈ stop.support →
      let U := interior (G := X.graph) (nestedSourceRoots D E m n N) z.2.2
      (resume z).map
          (fun w => readSmall X U ((copyPoint X (decodePoint X w)).1)) =
        freeInteriorFK X U hq hp₁.le ∧
      (resume z).map
          (fun w => readSmallJoin X U ((copyPoint X (decodePoint X w)).2.1)) =
        freeInteriorFK X U hq hp₁.le) := by
  intro X T stop resume joint
  refine ⟨X.windowCopyTriple_map_fst _ _ _ _ _ _ _ _,
    X.windowCopyTriple_map_snd_restrict_left _ _ _ _ _ _ _ _,
    T.map_thd, ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨T.rel_fst z hz, T.rel_snd z hz⟩
  · exact X.windowCopyTriple_eq_joint_map _ _ _ _ _ _ _ _
  · intro z hz
    exact X.windowCopyResume_free_interiors _ _ _ _ _ _ _ _
      (nested_small_mem_core D E m n N)
      (nested_large_hwire D E m n N α hα)
      (nested_small_hwire D E m n N β hβ) hz

/-- The same three marginal laws in the original, unindexed finite-box
coordinates.  In particular the larger outer law is not merely a graph with
similar parameters, and the upper law is the actual upper Bernoulli product. -/
theorem arbitrarySource_lemma21_original_marginals {V : Type uV}
    {Gph : SimpleGraph V} [Gph.LocallyFinite]
    (D E : VertexExhaustion V) (m n : ℕ)
    (N : NestedBox (D.box (G := Gph) m) (E.box (G := Gph) n))
    (α : (E.box (G := Gph) n).BoundaryPartition)
    (β : (D.box (G := Gph) m).BoundaryPartition)
    (ξO : (outsideGraph (E.box (G := Gph) n) (D.box (G := Gph) m)).BoundaryPartition)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (e₀ : ((D.box (G := Gph) m).indexedGraph (edgeIndex _)).Edge ⊕
      (outsideGraph (E.box (G := Gph) n) (D.box (G := Gph) m)).Edge) :
    let X := arbitrarySourceNestedGeometry D E m n N
    let T := X.windowCopyTriple
      ((D.box (G := Gph) m).indexedBoundary (edgeIndex _) β) ξO
      ((E.box (G := Gph) n).indexedBoundary (edgeIndex _) α) hq hp₀ hp₁
      (nestedSourceRoots D E m n N) e₀
    T.dist.map (fun z => splitToInterior (E.box (G := Gph) n) (D.box (G := Gph) m)
        (edgeIndex _) (edgeIndex _) N.edge_sub z.1) =
      (E.box (G := Gph) n).graph.fkPMF hq hp₁.le α ∧
    T.dist.map (fun z => (D.box (G := Gph) m).reindex (edgeIndex _)
        (z.2.1 ∘ (Sum.inl :
          ((D.box (G := Gph) m).indexedGraph (edgeIndex _)).Edge → X.graph.Edge))) =
      (D.box (G := Gph) m).graph.fkPMF hq hp₁.le β ∧
    T.dist.map (fun z => splitToInterior (E.box (G := Gph) n) (D.box (G := Gph) m)
        (edgeIndex _) (edgeIndex _) N.edge_sub z.2.2) =
      (E.box (G := Gph) n).graph.bernoulliProductPMF
        (upperRateNN_lt_one hq hp₀ hp₁).le := by
  intro X T
  have hf := X.windowCopyTriple_map_fst
    ((D.box (G := Gph) m).indexedBoundary (edgeIndex _) β) ξO
    ((E.box (G := Gph) n).indexedBoundary (edgeIndex _) α) hq hp₀ hp₁
    (nestedSourceRoots D E m n N) e₀
  have hs := X.windowCopyTriple_map_snd_restrict_left
    ((D.box (G := Gph) m).indexedBoundary (edgeIndex _) β) ξO
    ((E.box (G := Gph) n).indexedBoundary (edgeIndex _) α) hq hp₀ hp₁
    (nestedSourceRoots D E m n N) e₀
  have ht := T.map_thd
  refine ⟨?_, ?_, ?_⟩
  · refine (PMF.map_comp (fun z => z.1) T.dist
      (splitToInterior (E.box (G := Gph) n) (D.box (G := Gph) m)
        (edgeIndex _) (edgeIndex _) N.edge_sub)).symm.trans ?_
    exact (congrArg (PMF.map (splitToInterior (E.box (G := Gph) n)
      (D.box (G := Gph) m) (edgeIndex _) (edgeIndex _) N.edge_sub)) hf).trans
      (map_splitToInterior_fkPMF (E.box (G := Gph) n) (D.box (G := Gph) m)
        (edgeIndex _) (edgeIndex _) N.edge_sub α hq hp₀ hp₁)
  · refine (PMF.map_comp
      (fun z => z.2.1 ∘ (Sum.inl :
        ((D.box (G := Gph) m).indexedGraph (edgeIndex _)).Edge → X.graph.Edge))
      T.dist ((D.box (G := Gph) m).reindex (edgeIndex _))).symm.trans ?_
    exact (congrArg (PMF.map ((D.box (G := Gph) m).reindex (edgeIndex _))) hs).trans
      ((D.box (G := Gph) m).map_reindex_fkPMF (edgeIndex _) β hq hp₀ hp₁)
  · refine (PMF.map_comp (fun z => z.2.2) T.dist
      (splitToInterior (E.box (G := Gph) n) (D.box (G := Gph) m)
        (edgeIndex _) (edgeIndex _) N.edge_sub)).symm.trans ?_
    exact (congrArg (PMF.map (splitToInterior (E.box (G := Gph) n)
      (D.box (G := Gph) m) (edgeIndex _) (edgeIndex _) N.edge_sub)) ht).trans
      (map_splitToInterior_bernoulliProductPMF (E.box (G := Gph) n)
        (D.box (G := Gph) m) (edgeIndex _) (edgeIndex _) N.edge_sub
        (upperRateNN_lt_one hq hp₀ hp₁).le)

end FK.Adaptive.NestedSumGeometry

#print axioms FK.Adaptive.NestedSumGeometry.stoppedCutset_finite
#print axioms FK.Adaptive.NestedSumGeometry.stoppedCutset_isClosed
#print axioms FK.Adaptive.NestedSumGeometry.stoppedCutset_eq_frontier_of_resume
#print axioms FK.Adaptive.NestedSumGeometry.windowResume_cond
#print axioms FK.Adaptive.NestedSumGeometry.windowResume_free_interiors
#print axioms FK.Adaptive.NestedSumGeometry.windowCopyResume_free_interiors
#print axioms FK.Adaptive.NestedSumGeometry.windowCopyTriple_eq_joint_map
#print axioms FK.Adaptive.NestedSumGeometry.arbitrarySource_lemma21
#print axioms FK.Adaptive.NestedSumGeometry.arbitrarySource_lemma21_original_marginals

-- Existing equation-(9) conclusions used by this package; not new aliases.
#print axioms FK.Adaptive.NestedSumGeometry.arbitraryNested_abs_sub_le_arm
#print axioms FK.SourceUniqueness.nestedEquationNine_upperBernoulli
