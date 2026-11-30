import FK.WideRectangleGeometry
import FK.ArbitraryGridTranslation
import FK.CyclicLiteralUpper

/-!
# Isometric images of the wide free-limit exhaustion

Exact transport of arbitrary-exterior conditional FK laws through a global
edge relabelling, applied to translations of the actual wide rectangular
exhaustion.  The transported limit is not silently identified with the
untransported law.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology

namespace FK.InfiniteVolume.EdgeRelabel

open FK.Finite FK.Finite.LabelledMultigraph
open FK.Configuration

universe u v

/-- Relabel an exterior configuration along a finite-box edge equivalence. -/
noncomputable def outsideEquiv {E : Type u} {F : Type v}
    (B : FiniteBox E) (e : E ≃ F) : B.Exterior ≃ (box B e).Exterior where
  toFun η f := η ⟨e.symm f.1, by
    intro hf
    exact f.2 (Finset.mem_map_equiv.mpr hf)⟩
  invFun ζ f := ζ ⟨e f.1, by
    intro hf
    exact f.2 (by simpa using Finset.mem_map_equiv.mp hf)⟩
  left_inv η := by
    funext f
    exact congrArg η (Subtype.ext (e.symm_apply_apply f.1))
  right_inv ζ := by
    funext f
    exact congrArg ζ (Subtype.ext (e.apply_symm_apply f.1))

@[simp] lemma outsideEquiv_apply {E : Type u} {F : Type v}
    (B : FiniteBox E) (e : E ≃ F) (η : B.Exterior)
    (f : {x : F // x ∉ (box B e).edges}) :
    outsideEquiv B e η f = η ⟨e.symm f.1, by
      intro hf
      exact f.2 (Finset.mem_map_equiv.mpr hf)⟩ := rfl

/-- Arbitrary-exterior conditional FK laws push forward exactly under global
edge relabelling. -/
theorem map_conditionalLaw {E : Type u} {F : Type v}
    (B : FiniteBox E) (e : E ≃ F) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (α : B.Exterior → B.BoundaryPartition) (η : B.Exterior) :
    ProbabilityMeasure.map (B.conditionalLaw hq hp α η) (config e) =
      (box B e).conditionalLaw hq hp
        (fun ζ => α ((outsideEquiv B e).symm ζ)) (outsideEquiv B e η) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (config e)
      (Measure.map (fun ω : B.Interior => B.glue (η, ω))
        (B.graph.fkMeasure hq hp (α η))) =
    Measure.map (fun ω : (box B e).Interior => (box B e).glue
      (outsideEquiv B e η, ω))
      ((box B e).graph.fkMeasure hq hp
        ((fun ζ => α ((outsideEquiv B e).symm ζ)) (outsideEquiv B e η)))
  have hα : (fun ζ => α ((outsideEquiv B e).symm ζ)) (outsideEquiv B e η) = α η := by
    exact congrArg α ((outsideEquiv B e).symm_apply_apply η)
  rw [hα]
  rw [Measure.map_map (config e).measurable (B.measurable_glue_const_left _)]
  rw [← map_local_fkMeasure B e hq hp (α η)]
  rw [Measure.map_map ((box B e).measurable_glue_const_left _)
    (measurable_of_finite _)]
  have hfun : (config e) ∘ (fun ω : B.Interior => B.glue (η, ω)) =
      (fun ω : (box B e).Interior => (box B e).glue
        (outsideEquiv B e η, ω)) ∘ (localConfig B e).symm := by
    funext ω
    rw [Function.comp_apply, Function.comp_apply, config_glue]
    rfl
  rw [hfun]

/-- Transport a convergent arbitrary-exterior schedule exactly. -/
theorem tendsto_conditionalLaw_map {E : Type u} {F : Type v}
    [Countable E] [Countable F]
    (exh : BoxExhaustion E) (e : E ≃ F) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (α : ∀ n, (exh.box n).Exterior → (exh.box n).BoundaryPartition)
    (η : ∀ n, (exh.box n).Exterior)
    (μ : ProbabilityMeasure (Configuration E))
    (hμ : Tendsto (fun n => (exh.box n).conditionalLaw hq hp (α n) (η n))
      atTop (𝓝 μ)) :
    Tendsto (fun n => ((exhaustion exh e).box n).conditionalLaw hq hp
      (fun ζ => α n ((outsideEquiv (exh.box n) e).symm ζ))
      (outsideEquiv (exh.box n) e (η n))) atTop
      (𝓝 (ProbabilityMeasure.map μ (config e))) := by
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ _ hμ (continuous_config e)
  apply ht.congr'
  filter_upwards with n
  exact map_conditionalLaw (exh.box n) e hq hp (α n) (η n)

end FK.InfiniteVolume.EdgeRelabel

namespace FK.PlaneTopology.TranslatedWideGeometry

open FK.InfiniteVolume FK.Finite FK.FinitePlane FK.Configuration
open FK.InfiniteVolume.EdgeRelabel
open FK.PlaneTopology.GridRectangleDualLimit
open FK.PlaneTopology.WideRectangleDualLimit
open FK.BernoulliShift.SquareGrid
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridRectangleCellRepair

noncomputable section

/-- Fixed actual lattice translation of every wide finite box. -/
noncomputable def translatedWideExhaustion (a : GridV) :
    BoxExhaustion gridGraph.edgeSet :=
  exhaustion wideExhaustion (edgeTranslation a)

/-- Any exterior schedule on the translated wide exhaustion pulls back to an
exterior schedule on the original wide exhaustion. -/
noncomputable def translatedPullbackExterior (a : GridV)
    (η : ∀ k, ((translatedWideExhaustion a).box k).Exterior) (k : ℕ) :
    (wideExhaustion.box k).Exterior :=
  (outsideEquiv (wideExhaustion.box k) (edgeTranslation a)).symm (η k)

/-- Full-sequence arbitrary-exterior convergence on every fixed translated
wide exhaustion, to the explicitly transported high-primal law. -/
theorem tendsto_translatedWide_free_primal_conditionalLaw
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) (a : GridV)
    (η : ∀ k, ((translatedWideExhaustion a).box k).Exterior) :
    Tendsto (fun k => ((translatedWideExhaustion a).box k).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (wideM k) (wideN k)).freeBoundary) (η k)) atTop
      (𝓝 (ProbabilityMeasure.map (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual)
        (config (edgeTranslation a)))) := by
  let ζ : ∀ k, (wideExhaustion.box k).Exterior :=
    fun k => (outsideEquiv (wideExhaustion.box k) (edgeTranslation a)).symm (η k)
  have hbase := tendsto_wide_free_primal_conditionalLaw_of_complement_first_moment
    hq hq1 hp₀ hp₁ hdual ζ
  have ht := tendsto_conditionalLaw_map wideExhaustion (edgeTranslation a)
    hq hp₁.le
    (fun k _ => (rectanglePrimal (wideM k) (wideN k)).freeBoundary) ζ _ hbase
  apply ht.congr'
  filter_upwards with k
  dsimp only [translatedWideExhaustion, ζ]
  rw [show (outsideEquiv (wideExhaustion.box k) (edgeTranslation a))
    ((outsideEquiv (wideExhaustion.box k) (edgeTranslation a)).symm (η k)) = η k from
      (outsideEquiv (wideExhaustion.box k) (edgeTranslation a)).apply_symm_apply (η k)]

/-- Actual arbitrary-exterior weak limits on a fixed translated wide
exhaustion. -/
def TranslatedWideFreePrimalLimitMeasures {q p : NNReal}
    (hq : 0 < q) (hp : p ≤ 1) (a : GridV) :
    Set (ProbabilityMeasure (Configuration gridGraph.edgeSet)) :=
  {μ | ∃ η : ∀ k, ((translatedWideExhaustion a).box k).Exterior,
    Tendsto (fun k => ((translatedWideExhaustion a).box k).conditionalLaw hq hp
      (fun _ => (rectanglePrimal (wideM k) (wideN k)).freeBoundary) (η k))
      atTop (𝓝 μ)}

/-- Every translated wide free-limit class is the nonempty singleton obtained
by translating the selected high-primal law. -/
theorem translatedWideFreePrimalLimitMeasures_eq_singleton
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) (a : GridV) :
    TranslatedWideFreePrimalLimitMeasures hq hp₁.le a =
      {ProbabilityMeasure.map (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual)
        (config (edgeTranslation a))} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  constructor
  · refine ⟨fun k => ((translatedWideExhaustion a).box k).closedExterior, ?_⟩
    exact tendsto_translatedWide_free_primal_conditionalLaw hq hq1 hp₀ hp₁ hdual a _
  · intro μ hμ
    obtain ⟨η, hη⟩ := hμ
    exact tendsto_nhds_unique hη
      (tendsto_translatedWide_free_primal_conditionalLaw hq hq1 hp₀ hp₁ hdual a η)

end
end FK.PlaneTopology.TranslatedWideGeometry

#check @FK.InfiniteVolume.EdgeRelabel.map_conditionalLaw
#print axioms FK.InfiniteVolume.EdgeRelabel.map_conditionalLaw
#check @FK.InfiniteVolume.EdgeRelabel.tendsto_conditionalLaw_map
#print axioms FK.InfiniteVolume.EdgeRelabel.tendsto_conditionalLaw_map
#check @FK.PlaneTopology.TranslatedWideGeometry.tendsto_translatedWide_free_primal_conditionalLaw
#print axioms FK.PlaneTopology.TranslatedWideGeometry.tendsto_translatedWide_free_primal_conditionalLaw
#check @FK.PlaneTopology.TranslatedWideGeometry.translatedWideFreePrimalLimitMeasures_eq_singleton
#print axioms FK.PlaneTopology.TranslatedWideGeometry.translatedWideFreePrimalLimitMeasures_eq_singleton


namespace FK.PlaneTopology.QuarterTurnSquare

open FK.InfiniteVolume FK.Finite FK.FinitePlane FK.Configuration
open FK.InfiniteVolume.EdgeRelabel
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridCellularRectangles
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal
open FK.PlaneTopology.GridRectangleDualLimit

noncomputable section

/-- Quarter turn about `(1/2,1/2)` preserving integer vertices. -/
def quarterTurn (v : GridV) : GridV := (1 - v.2, v.1)

/-- Inverse quarter turn. -/
def quarterTurnInv (v : GridV) : GridV := (v.2, 1 - v.1)

/-- The quarter turn as a vertex equivalence. -/
def quarterTurnVertexEquiv : GridV ≃ GridV where
  toFun := quarterTurn
  invFun := quarterTurnInv
  left_inv v := by rcases v with ⟨x,y⟩; simp [quarterTurn, quarterTurnInv]
  right_inv v := by rcases v with ⟨x,y⟩; simp [quarterTurn, quarterTurnInv]

@[simp] lemma quarterTurnVertexEquiv_apply (v : GridV) :
    quarterTurnVertexEquiv v = quarterTurn v := rfl
@[simp] lemma quarterTurnVertexEquiv_symm_apply (v : GridV) :
    quarterTurnVertexEquiv.symm v = quarterTurnInv v := rfl

/-- The induced square-grid graph automorphism. -/
def quarterTurnIso : gridGraph ≃g gridGraph where
  toEquiv := quarterTurnVertexEquiv
  map_rel_iff' := by
    intro p q
    change gridAdj (quarterTurn p) (quarterTurn q) ↔ gridAdj p q
    rcases p with ⟨x,y⟩
    rcases q with ⟨u,v⟩
    simp only [gridAdj, quarterTurn]
    omega

/-- Induced relabelling of actual square-grid bonds. -/
def quarterTurnEdge : Equiv.Perm gridGraph.edgeSet := quarterTurnIso.mapEdgeSet

lemma quarterTurnEdge_val (e : gridGraph.edgeSet) :
    (quarterTurnEdge e).1 = e.1.map quarterTurn := rfl

lemma quarterTurnEdge_symm_val (e : gridGraph.edgeSet) :
    (quarterTurnEdge.symm e).1 = e.1.map quarterTurnInv := rfl

lemma quarterTurn_inPatch {k : ℕ} {v : GridV} (hv : InPatch k v) :
    InPatch k (quarterTurn v) := by
  rcases v with ⟨x,y⟩
  rcases hv with ⟨hx0,hx1,hy0,hy1⟩
  exact ⟨by dsimp [quarterTurn]; omega, by dsimp [quarterTurn]; omega,
    by dsimp [quarterTurn]; omega, by dsimp [quarterTurn]; omega⟩

lemma quarterTurnInv_inPatch {k : ℕ} {v : GridV} (hv : InPatch k v) :
    InPatch k (quarterTurnInv v) := by
  rcases v with ⟨x,y⟩
  rcases hv with ⟨hx0,hx1,hy0,hy1⟩
  exact ⟨by dsimp [quarterTurnInv]; omega, by dsimp [quarterTurnInv]; omega,
    by dsimp [quarterTurnInv]; omega, by dsimp [quarterTurnInv]; omega⟩

/-- Any bond with both endpoints in the stage patch is represented by the
actual rectangular stage. -/
theorem stagePrimalLabel_mem_of_adj_inPatch {k : ℕ} {p q : GridV}
    (hpq : gridGraph.Adj p q) (hp : InPatch k p) (hq : InPatch k q) :
    (⟨s(p,q), hpq⟩ : gridGraph.edgeSet) ∈ Set.range (stagePrimalLabel k) := by
  have hadj : gridAdj p q := hpq
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  change gridAdj (x,y) (u,v) at hadj
  simp only [gridAdj] at hadj
  rcases hadj with ⟨hxx, hvv | hvv⟩ | ⟨hyy, hxx | hxx⟩
  · subst u
    subst y
    have hm := leftEdge_mem_stage_of_inPatch x v k
      (by simpa using hq) (by simpa only [InPatch, Prod.fst, Prod.snd] using hp)
    rw [show (⟨s((x,v+1),(x,v)), hpq⟩ : gridGraph.edgeSet) = leftEdge x v from
      Subtype.ext Sym2.eq_swap]
    exact hm
  · subst u
    subst v
    have hm := leftEdge_mem_stage_of_inPatch x y k hp (by simpa using hq)
    exact hm
  · subst v
    subst x
    have hm := bottomEdge_mem_stage_of_inPatch u y k
      (by simpa using hq) (by simpa only [InPatch, Prod.fst, Prod.snd] using hp)
    rw [show (⟨s((u+1,y),(u,y)), hpq⟩ : gridGraph.edgeSet) = bottomEdge u y from
      Subtype.ext Sym2.eq_swap]
    exact hm
  · subst v
    subst u
    exact bottomEdge_mem_stage_of_inPatch x y k hp hq

/-- A grid automorphism carrying the stage patch into itself carries every
represented bond to a represented bond. -/
theorem stagePrimalLabel_mem_map_of_inPatch {k : ℕ} (tau : gridGraph ≃g gridGraph)
    (htau : ∀ {v : GridV}, InPatch k v → InPatch k (tau v)) (a : StageEdge k) :
    tau.mapEdgeSet (stagePrimalLabel k a) ∈ Set.range (stagePrimalLabel k) := by
  let p := stageVertex k ((rectanglePrimal (stageDim k) (stageDim k)).source a)
  let q := stageVertex k ((rectanglePrimal (stageDim k) (stageDim k)).target a)
  have hend : s(p,q) = (stagePrimalLabel k a).1 :=
    (stageGlobalEmbedding k).primal.endpoint a
  have hadj : gridGraph.Adj p q := by
    rw [← SimpleGraph.mem_edgeSet, hend]
    exact (stagePrimalLabel k a).property
  have hp : InPatch k p := inPatch_of_mem_stageVertex ⟨(rectanglePrimal
    (stageDim k) (stageDim k)).source a, rfl⟩
  have hq : InPatch k q := inPatch_of_mem_stageVertex ⟨(rectanglePrimal
    (stageDim k) (stageDim k)).target a, rfl⟩
  let e : gridGraph.edgeSet := ⟨s(tau p, tau q), (tau.map_rel_iff).2 hadj⟩
  have he : tau.mapEdgeSet (stagePrimalLabel k a) = e := by
    apply Subtype.ext
    change (stagePrimalLabel k a).1.map (fun v => tau v) = s(tau p, tau q)
    rw [← hend]
    rfl
  rw [he]
  exact stagePrimalLabel_mem_of_adj_inPatch _ (htau hp) (htau hq)

/-- The quarter turn preserves the exact centred-square bond carrier. -/
theorem stageEdges_map_quarterTurn (k : ℕ) :
    (stageEdges k).map quarterTurnEdge.toEmbedding = stageEdges k := by
  ext e
  constructor
  · intro he
    obtain ⟨f, hf, hfe⟩ := Finset.mem_map.mp he
    dsimp only [Equiv.toEmbedding_apply] at hfe
    subst e
    obtain ⟨a, rfl⟩ := (mem_stageEdges k f).1 hf
    exact (mem_stageEdges k _).2 (stagePrimalLabel_mem_map_of_inPatch
      quarterTurnIso (fun hv => quarterTurn_inPatch hv) a)
  · intro he
    apply Finset.mem_map.mpr
    refine ⟨quarterTurnEdge.symm e, ?_, quarterTurnEdge.apply_symm_apply e⟩
    obtain ⟨a, ha⟩ := (mem_stageEdges k e).1 he
    apply (mem_stageEdges k _).2
    have hm := stagePrimalLabel_mem_map_of_inPatch (k := k) quarterTurnIso.symm
      (fun hv => quarterTurnInv_inPatch hv) a
    rw [← ha]
    exact hm

/-- Local quarter turn of a centred-square vertex. -/
def localQuarterTurn (k : ℕ) (v : StageVertex k) : StageVertex k := (v.2.rev, v.1)

/-- Inverse local quarter turn. -/
def localQuarterTurnInv (k : ℕ) (v : StageVertex k) : StageVertex k := (v.2, v.1.rev)

/-- Local vertex equivalence induced by the quarter turn. -/
def localQuarterTurnEquiv (k : ℕ) : Equiv.Perm (StageVertex k) where
  toFun := localQuarterTurn k
  invFun := localQuarterTurnInv k
  left_inv v := by rcases v with ⟨i,j⟩; simp [localQuarterTurn, localQuarterTurnInv]
  right_inv v := by rcases v with ⟨i,j⟩; simp [localQuarterTurn, localQuarterTurnInv]

@[simp] lemma localQuarterTurnEquiv_apply (k : ℕ) (v : StageVertex k) :
    localQuarterTurnEquiv k v = localQuarterTurn k v := rfl
@[simp] lemma localQuarterTurnEquiv_symm_apply (k : ℕ) (v : StageVertex k) :
    (localQuarterTurnEquiv k).symm v = localQuarterTurnInv k v := rfl

/-- Exact compatibility between local and global centred-square rotations. -/
theorem stageVertex_localQuarterTurn (k : ℕ) (v : StageVertex k) :
    stageVertex k (localQuarterTurn k v) = quarterTurn (stageVertex k v) := by
  rcases v with ⟨i,j⟩
  have hj : j.rev.val + j.val = stageDim k + 1 := by
    rw [Fin.val_rev]
    have := j.isLt
    omega
  have hjZ : (j.rev.val : ℤ) + (j.val : ℤ) = ((stageDim k + 1 : ℕ) : ℤ) := by
    exact_mod_cast hj
  apply Prod.ext
  · change -(k : ℤ) + (j.rev.val : ℤ) = 1 - (-(k : ℤ) + (j.val : ℤ))
    simp only [stageDim, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hjZ ⊢
    omega
  · rfl

/-- The edge carrier of the relabelled stage box is unchanged. -/
lemma box_stage_edges_quarterTurn (k : ℕ) :
    (box (stageBox k) quarterTurnEdge).edges = stageEdges k :=
  stageEdges_map_quarterTurn k

/-- Unordered local endpoints after relabelling and rotating the vertices are
exactly the original stage endpoints. -/
theorem relabelStage_endpointPair (k : ℕ) (x : ↥(stageEdges k)) :
    let xR : (box (stageBox k) quarterTurnEdge).edges := ⟨x.1, by
      rw [box_stage_edges_quarterTurn]
      exact x.2⟩
    s(localQuarterTurn k ((box (stageBox k) quarterTurnEdge).source xR),
      localQuarterTurn k ((box (stageBox k) quarterTurnEdge).target xR)) =
      s((stageBox k).source x, (stageBox k).target x) := by
  dsimp only
  let xR : (box (stageBox k) quarterTurnEdge).edges := ⟨x.1, by
    rw [box_stage_edges_quarterTurn]
    exact x.2⟩
  let b : ↥(stageEdges k) := ⟨quarterTurnEdge.symm x.1,
    Finset.mem_map_equiv.mp xR.2⟩
  change s(localQuarterTurn k ((stageBox k).source b),
    localQuarterTurn k ((stageBox k).target b)) = _
  have hOld := (stageGlobalEmbedding k).primal.endpoint
    ((stageLocalEdgeEquiv k).symm b)
  change s(stageVertex k ((stageBox k).source b),
    stageVertex k ((stageBox k).target b)) =
      (stagePrimalLabel k ((stageLocalEdgeEquiv k).symm b) : Sym2 GridV) at hOld
  rw [stagePrimalLabel_stageLocalEdgeEquiv_symm] at hOld
  have hRight := (stageGlobalEmbedding k).primal.endpoint
    ((stageLocalEdgeEquiv k).symm x)
  change s(stageVertex k ((stageBox k).source x),
    stageVertex k ((stageBox k).target x)) =
      (stagePrimalLabel k ((stageLocalEdgeEquiv k).symm x) : Sym2 GridV) at hRight
  rw [stagePrimalLabel_stageLocalEdgeEquiv_symm] at hRight
  have hGlobal :
      s(stageVertex k (localQuarterTurn k ((stageBox k).source b)),
        stageVertex k (localQuarterTurn k ((stageBox k).target b))) =
        s(stageVertex k ((stageBox k).source x),
          stageVertex k ((stageBox k).target x)) := by
    calc
      s(stageVertex k (localQuarterTurn k ((stageBox k).source b)),
          stageVertex k (localQuarterTurn k ((stageBox k).target b))) =
          s(quarterTurn (stageVertex k ((stageBox k).source b)),
            quarterTurn (stageVertex k ((stageBox k).target b))) :=
      Sym2.eq_iff.mpr (Or.inl ⟨stageVertex_localQuarterTurn k _,
        stageVertex_localQuarterTurn k _⟩)
      _ = (s(stageVertex k ((stageBox k).source b),
            stageVertex k ((stageBox k).target b))).map quarterTurn := rfl
      _ = (b.1 : Sym2 GridV).map quarterTurn := by rw [hOld]
      _ = x.1 := by
        change ((quarterTurnEdge.symm x.1).1).map quarterTurn = x.1
        rw [quarterTurnEdge_symm_val, Sym2.map_map]
        have hcomp : quarterTurn ∘ quarterTurnInv = id := by
          funext v
          exact quarterTurnVertexEquiv.right_inv v
        rw [hcomp, Sym2.map_id]
        rfl
      _ = s(stageVertex k ((stageBox k).source x),
          stageVertex k ((stageBox k).target x)) := hRight.symm
  apply Sym2.map.injective (translatedGridVertex_injective (lowerLeft k))
  exact hGlobal

/-- The closed-exterior free FK law on every centred-square stage is exactly
invariant under the quarter turn. -/
theorem map_stageBox_finiteVolumeLaw_quarterTurn {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) (k : ℕ) :
    ProbabilityMeasure.map
      ((stageBox k).finiteVolumeLaw hq hp₁.le
        (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary)
      (config quarterTurnEdge) =
      (stageBox k).finiteVolumeLaw hq hp₁.le
        (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary := by
  refine (map_finiteVolumeLaw (stageBox k) quarterTurnEdge hq hp₁.le
    (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary).trans ?_
  apply ProbabilityMeasure.toMeasure_injective
  let B := stageBox k
  let C := box B quarterTurnEdge
  have hE : C.edges = B.edges := box_stage_edges_quarterTurn k
  let j : C.edges ≃ B.edges :=
    { toFun := fun x => ⟨x.1, by rw [← hE]; exact x.2⟩
      invFun := fun x => ⟨x.1, by rw [hE]; exact x.2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl }
  let R : StageVertex k ≃ B.graph.Vertex := localQuarterTurnEquiv k
  have hpairC (x : C.edges) :
      s(R (C.source x), R (C.target x)) = s(B.source (j x), B.target (j x)) := by
    exact relabelStage_endpointPair k (j x)
  let T := B.graph.transport R j
  have hpairT (x : C.edges) :
      s(R (T.source x), R (T.target x)) = s(B.source (j x), B.target (j x)) := by
    change s(R (R.symm (B.source (j x))), R (R.symm (B.target (j x)))) = _
    exact Sym2.eq_iff.mpr (Or.inl ⟨R.apply_symm_apply _, R.apply_symm_apply _⟩)
  have hst (x : C.edges) : s(C.source x, C.target x) = s(T.source x, T.target x) := by
    apply Sym2.map.injective R.injective
    exact (hpairC x).trans (hpairT x).symm
  have hjoin (x : C.edges) (u v : C.Vertex) : C.graph.Joins x u v ↔ T.Joins x u v := by
    calc
      C.graph.Joins x u v ↔ s(u,v) = s(C.source x, C.target x) :=
        FK.CyclicLiteralUpper.FiniteTriangle.joins_iff_pair C.graph x u v
      _ ↔ s(u,v) = s(T.source x, T.target x) := by rw [hst]
      _ ↔ T.Joins x u v :=
        (FK.CyclicLiteralUpper.FiniteTriangle.joins_iff_pair T x u v).symm
  have hCT : C.graph.fkMeasure hq hp₁.le C.graph.freeBoundary =
      T.fkMeasure hq hp₁.le T.freeBoundary := by
    apply Measure.ext
    intro A _hA
    exact FK.CyclicLiteralUpper.fkMeasure_free_eq_of_joins C.source C.target T.source T.target
      (fun x u v => hjoin x u v) q p hq hp₁.le A
  have htb : Measure.map (B.graph.transportConfig R j)
      (T.fkMeasure hq hp₁.le T.freeBoundary) =
      B.graph.fkMeasure hq hp₁.le B.graph.freeBoundary := by
    exact NestedMixture.map_transport_fkMeasure_free B.graph
      R j hq hp₀ hp₁
  have hglue : (fun ω : C.Interior => C.glue (C.closedExterior, ω)) =
      (fun ω : B.Interior => B.glue (B.closedExterior, ω)) ∘
        B.graph.transportConfig R j := by
    funext ω
    funext z
    by_cases hz : z ∈ B.edges
    · have hzC : z ∈ C.edges := by rw [hE]; exact hz
      simp [FiniteBox.glue, Function.comp_def, LabelledMultigraph.transportConfig,
        hz, hzC]
      exact congrArg ω (Subtype.ext rfl)
    · have hzC : z ∉ C.edges := by rw [hE]; exact hz
      simp [FiniteBox.glue, Function.comp_def, LabelledMultigraph.transportConfig,
        hz, hzC]
      rfl
  change Measure.map (fun ω : C.Interior => C.glue (C.closedExterior, ω))
      (C.graph.fkMeasure hq hp₁.le C.graph.freeBoundary) =
    Measure.map (fun ω : B.Interior => B.glue (B.closedExterior, ω))
      (B.graph.fkMeasure hq hp₁.le B.graph.freeBoundary)
  calc
    Measure.map (fun ω : C.Interior => C.glue (C.closedExterior, ω))
        (C.graph.fkMeasure hq hp₁.le C.graph.freeBoundary) =
      Measure.map (fun ω : C.Interior => C.glue (C.closedExterior, ω))
        (T.fkMeasure hq hp₁.le T.freeBoundary) := congrArg _ hCT
    _ = Measure.map ((fun ω : B.Interior => B.glue (B.closedExterior, ω)) ∘
        B.graph.transportConfig R j) (T.fkMeasure hq hp₁.le T.freeBoundary) := by
      rw [← hglue]
      rfl
    _ = Measure.map (fun ω : B.Interior => B.glue (B.closedExterior, ω))
        (Measure.map (B.graph.transportConfig R j)
          (T.fkMeasure hq hp₁.le T.freeBoundary)) :=
      (Measure.map_map (B.measurable_glue_const_left _)
        (NestedMixture.measurable_transportConfig _ _ _)).symm
    _ = Measure.map (fun ω : B.Interior => B.glue (B.closedExterior, ω))
        (B.graph.fkMeasure hq hp₁.le B.graph.freeBoundary) := by rw [htb]

end
end FK.PlaneTopology.QuarterTurnSquare

#check @FK.PlaneTopology.QuarterTurnSquare.stageEdges_map_quarterTurn
#print axioms FK.PlaneTopology.QuarterTurnSquare.stageEdges_map_quarterTurn
#check @FK.PlaneTopology.QuarterTurnSquare.stageVertex_localQuarterTurn
#print axioms FK.PlaneTopology.QuarterTurnSquare.stageVertex_localQuarterTurn
#check @FK.PlaneTopology.QuarterTurnSquare.relabelStage_endpointPair
#print axioms FK.PlaneTopology.QuarterTurnSquare.relabelStage_endpointPair
#check @FK.PlaneTopology.QuarterTurnSquare.map_stageBox_finiteVolumeLaw_quarterTurn
#print axioms FK.PlaneTopology.QuarterTurnSquare.map_stageBox_finiteVolumeLaw_quarterTurn


namespace FK.PlaneTopology.QuarterTurnWide

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology
open FK.InfiniteVolume FK.Finite FK.FinitePlane FK.Configuration
open FK.InfiniteVolume.EdgeRelabel
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridCellularRectangles
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal
open FK.PlaneTopology.GridRectangleDualLimit
open FK.PlaneTopology.WideRectangleDualLimit
open FK.PlaneTopology.QuarterTurnSquare

noncomputable section

/-- The selected high-primal law is invariant under the actual 90-degree grid
rotation about `(1/2,1/2)`. -/
theorem map_highPrimalStageLaw_quarterTurn {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) :
    ProbabilityMeasure.map (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual)
      (config quarterTurnEdge) = highPrimalStageLaw hq hq1 hp₀ hp₁ hdual := by
  have ht : Tendsto (fun k => (stageBox k).finiteVolumeLaw hq hp₁.le
      (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) atTop
      (𝓝 (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual)) := by
    exact tendsto_stage_free_primal_conditionalLaw_of_complement_first_moment
      hq hq1 hp₀ hp₁ hdual (fun k => (stageExhaustion.box k).closedExterior)
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ _ ht (continuous_config quarterTurnEdge)
  have heq : (fun k => ProbabilityMeasure.map
      ((stageBox k).finiteVolumeLaw hq hp₁.le
        (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary)
      (config quarterTurnEdge)) =
      (fun k => (stageBox k).finiteVolumeLaw hq hp₁.le
        (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) := by
    funext k
    exact map_stageBox_finiteVolumeLaw_quarterTurn hq hp₀ hp₁ k
  rw [heq] at hm
  exact tendsto_nhds_unique hm ht

/-- The aspect-reversed image of the actual wide free exhaustion. -/
noncomputable def quarterTurnWideExhaustion : BoxExhaustion gridGraph.edgeSet :=
  exhaustion wideExhaustion quarterTurnEdge

/-- Full-sequence arbitrary-exterior convergence on the aspect-reversed wide
exhaustion to the original, unrotated high-primal law. -/
theorem tendsto_quarterTurnWide_free_primal_conditionalLaw
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (η : ∀ k, (quarterTurnWideExhaustion.box k).Exterior) :
    Tendsto (fun k => (quarterTurnWideExhaustion.box k).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (wideM k) (wideN k)).freeBoundary) (η k)) atTop
      (𝓝 (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual)) := by
  let ζ : ∀ k, (wideExhaustion.box k).Exterior :=
    fun k => (outsideEquiv (wideExhaustion.box k) quarterTurnEdge).symm (η k)
  have hbase := tendsto_wide_free_primal_conditionalLaw_of_complement_first_moment
    hq hq1 hp₀ hp₁ hdual ζ
  have ht := tendsto_conditionalLaw_map wideExhaustion quarterTurnEdge
    hq hp₁.le
    (fun k _ => (rectanglePrimal (wideM k) (wideN k)).freeBoundary) ζ _ hbase
  rw [map_highPrimalStageLaw_quarterTurn hq hq1 hp₀ hp₁ hdual] at ht
  apply ht.congr'
  filter_upwards with k
  dsimp only [quarterTurnWideExhaustion, ζ]
  rw [show (outsideEquiv (wideExhaustion.box k) quarterTurnEdge)
    ((outsideEquiv (wideExhaustion.box k) quarterTurnEdge).symm (η k)) = η k from
      (outsideEquiv (wideExhaustion.box k) quarterTurnEdge).apply_symm_apply (η k)]

/-- Actual arbitrary-exterior weak limits on the aspect-reversed wide
exhaustion. -/
def QuarterTurnWideFreePrimalLimitMeasures {q p : NNReal}
    (hq : 0 < q) (hp : p ≤ 1) : Set (ProbabilityMeasure (Configuration gridGraph.edgeSet)) :=
  {μ | ∃ η : ∀ k, (quarterTurnWideExhaustion.box k).Exterior,
    Tendsto (fun k => (quarterTurnWideExhaustion.box k).conditionalLaw hq hp
      (fun _ => (rectanglePrimal (wideM k) (wideN k)).freeBoundary) (η k))
      atTop (𝓝 μ)}

/-- The aspect-reversed wide limit class is the same nonempty singleton as the
original square and wide stages. -/
theorem quarterTurnWideFreePrimalLimitMeasures_eq_singleton
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) :
    QuarterTurnWideFreePrimalLimitMeasures hq hp₁.le =
      {highPrimalStageLaw hq hq1 hp₀ hp₁ hdual} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  constructor
  · refine ⟨fun k => (quarterTurnWideExhaustion.box k).closedExterior, ?_⟩
    exact tendsto_quarterTurnWide_free_primal_conditionalLaw hq hq1 hp₀ hp₁ hdual _
  · intro μ hμ
    obtain ⟨η, hη⟩ := hμ
    exact tendsto_nhds_unique hη
      (tendsto_quarterTurnWide_free_primal_conditionalLaw hq hq1 hp₀ hp₁ hdual η)

/-- A horizontal bond present in the first aspect-reversed wide box. -/
theorem bottomEdge_neg_two_zero_mem_quarterTurnWide_one :
    bottomEdge (-2) 0 ∈ (quarterTurnWideExhaustion.box 1).edges := by
  change bottomEdge (-2) 0 ∈ (wideEdges 1).map quarterTurnEdge.toEmbedding
  apply Finset.mem_map_equiv.mpr
  have hpre : quarterTurnEdge.symm (bottomEdge (-2) 0) = leftEdge 0 2 := by
    apply Subtype.ext
    change ((bottomEdge (-2) 0).1).map quarterTurnInv = (leftEdge 0 2).1
    exact Sym2.eq_swap
  rw [hpre]
  apply (mem_wideEdges 1 _).2
  apply wideLeft_mem <;> norm_num [WideInPatch]

/-- The same bond is outside the first original wide box. -/
theorem bottomEdge_neg_two_zero_not_mem_wide_one :
    bottomEdge (-2) 0 ∉ wideEdges 1 := by
  rw [mem_wideEdges]
  rintro ⟨a, ha⟩
  cases a with
  | inl a =>
      rcases a with ⟨i,j⟩
      change bottomEdge (-1 + (i.val : ℤ)) (-2 + (j.val : ℤ)) =
        bottomEdge (-2) 0 at ha
      have hp : ((-1 + (i.val : ℤ), -2 + (j.val : ℤ)) : GridV) = ((-2, 0) : GridV) :=
        bottomEdge_injective ha
      have hx := congrArg Prod.fst hp
      dsimp at hx
      have hi : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _
      omega
  | inr a =>
      exact bottomEdge_ne_leftEdge _ _ _ _ ha.symm

/-- The aspect-reversed first finite box is genuinely different from the
original wide first box. -/
theorem quarterTurnWide_stage_one_edges_ne :
    (quarterTurnWideExhaustion.box 1).edges ≠ (wideExhaustion.box 1).edges := by
  intro h
  have hm := bottomEdge_neg_two_zero_mem_quarterTurnWide_one
  rw [h] at hm
  exact bottomEdge_neg_two_zero_not_mem_wide_one hm

/-- In particular, the new exhaustion is not a renaming of the original wide
exhaustion. -/
theorem quarterTurnWideExhaustion_ne_wideExhaustion :
    quarterTurnWideExhaustion ≠ wideExhaustion := by
  intro h
  apply quarterTurnWide_stage_one_edges_ne
  exact congrArg (fun E : BoxExhaustion gridGraph.edgeSet => (E.box 1).edges) h

end
end FK.PlaneTopology.QuarterTurnWide

#check @FK.PlaneTopology.QuarterTurnWide.map_highPrimalStageLaw_quarterTurn
#print axioms FK.PlaneTopology.QuarterTurnWide.map_highPrimalStageLaw_quarterTurn
#check @FK.PlaneTopology.QuarterTurnWide.tendsto_quarterTurnWide_free_primal_conditionalLaw
#print axioms FK.PlaneTopology.QuarterTurnWide.tendsto_quarterTurnWide_free_primal_conditionalLaw
#check @FK.PlaneTopology.QuarterTurnWide.quarterTurnWideFreePrimalLimitMeasures_eq_singleton
#print axioms FK.PlaneTopology.QuarterTurnWide.quarterTurnWideFreePrimalLimitMeasures_eq_singleton

#check @FK.PlaneTopology.QuarterTurnWide.quarterTurnWide_stage_one_edges_ne
#print axioms FK.PlaneTopology.QuarterTurnWide.quarterTurnWide_stage_one_edges_ne
#check @FK.PlaneTopology.QuarterTurnWide.quarterTurnWideExhaustion_ne_wideExhaustion
#print axioms FK.PlaneTopology.QuarterTurnWide.quarterTurnWideExhaustion_ne_wideExhaustion
