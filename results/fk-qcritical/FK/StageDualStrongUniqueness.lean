import FK.StageDualLimits
import FK.QOneLine
import FK.NestedMixture.Limit
import FK.SourceTheorem19
import FK.NestedTransportGeneral
import FK.BernoulliDuality
import FK.SquareLatticeStarInterval
import FK.SubcriticalBaseline
import FK.PrimeStageDomination
import FK.DominatedLimitNonpercolation

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Topology

noncomputable section

namespace FK.PlaneTopology.GridRectangleDualLimit

open Set
open FK.Configuration
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.FinitePlane
open FK.InfiniteVolume
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal
open FK.NestedMixture

/-- Every represented face centre of a strictly smaller stage is an interior
cell centre of the larger stage. -/
theorem stageCellCentre_mem_interior_of_lt {k l : ℕ} (hkl : k < l)
    (f : StageFace k) :
    stageCellCentre k f ∈ Set.range (stageInteriorCentre l) := by
  apply stageInteriorCentre_mem_of_inCore
  have hkl' : (k : ℤ) + 1 ≤ (l : ℤ) := by exact_mod_cast hkl
  cases f with
  | inl c =>
      have hi := c.1.isLt
      have hj := c.2.isLt
      change InCore l (-(k : ℤ) + (c.1.val : ℤ), -(k : ℤ) + (c.2.val : ℤ))
      simp only [stageDim] at hi hj
      exact ⟨by omega, by omega, by omega, by omega⟩
  | inr e =>
      cases e with
      | bottom i =>
          have hi := i.isLt
          change InCore l (-(k : ℤ) + (i.val : ℤ), -(k : ℤ) + (-1 : ℤ))
          simp only [stageDim] at hi
          exact ⟨by omega, by omega, by omega, by omega⟩
      | top i =>
          have hi := i.isLt
          change InCore l (-(k : ℤ) + (i.val : ℤ),
            -(k : ℤ) + ((2 * k + 1 : ℕ) : ℤ))
          simp only [stageDim] at hi
          exact ⟨by omega, by omega, by omega, by omega⟩
      | left j =>
          have hj := j.isLt
          change InCore l (-(k : ℤ) + (-1 : ℤ), -(k : ℤ) + (j.val : ℤ))
          simp only [stageDim] at hj
          exact ⟨by omega, by omega, by omega, by omega⟩
      | right j =>
          have hj := j.isLt
          change InCore l (-(k : ℤ) + ((2 * k + 1 : ℕ) : ℤ),
            -(k : ℤ) + (j.val : ℤ))
          simp only [stageDim] at hj
          exact ⟨by omega, by omega, by omega, by omega⟩

/-- The complete represented-face carriers, including every exterior side
cell, are nested. -/
theorem stageCellCentre_carrier_mono {k l : ℕ} (hkl : k ≤ l) :
    Set.range (stageCellCentre k) ⊆ Set.range (stageCellCentre l) := by
  intro v hv
  by_cases h : k = l
  · subst l
    exact hv
  · have hlt : k < l := lt_of_le_of_ne hkl h
    obtain ⟨f, rfl⟩ := hv
    obtain ⟨c, hc⟩ := stageCellCentre_mem_interior_of_lt hlt f
    exact ⟨Sum.inl c, hc⟩

/-- At `q = 1`, planar duality has the ordinary complementary Bernoulli
parameter. -/
lemma dualParameter_q_one {p : NNReal} (hp : p ≤ 1) :
    dualParameter 1 p = 1 - p := by
  apply NNReal.eq
  rw [coe_dualParameter zero_lt_one hp, NNReal.coe_sub hp]
  simp [FK.dual]

/-- The actual exterior-wired dual stage exhaustion has a singleton FK-limit
class on the whole `q = 1` line. -/
theorem stageDual_fkLimitMeasures_q_one {p : NNReal} (hp : p ≤ 1) :
    FKLimitMeasures (dualExhaustion stageExhaustion (fun k => StageFace k)
      stageDualSource stageDualTarget) (q := 1) zero_lt_one
      (dualParameter_le_one zero_lt_one hp) =
    {InfiniteVolume.QOne.bernoulliConst (dualParameter 1 p)
      (dualParameter_le_one zero_lt_one hp)} := by
  exact InfiniteVolume.QOne.fkLimitMeasures_q_one_eq_singleton _ _

/-- Strong uniqueness on the actual exterior-wired dual stages at `q = 1`,
including every boundary-convention DLR class. -/
theorem stageDual_fkFamily_q_one {p : NNReal} (hp : p ≤ 1) :
    FKFamily (dualExhaustion stageExhaustion (fun k => StageFace k)
      stageDualSource stageDualTarget) (q := 1) zero_lt_one
      (dualParameter_le_one zero_lt_one hp) =
    {InfiniteVolume.QOne.bernoulliConst (dualParameter 1 p)
      (dualParameter_le_one zero_lt_one hp)} := by
  exact InfiniteVolume.QOne.fkFamily_q_one_eq_singleton _ _

/-- Complementing the unique dual Bernoulli law recovers the primal Bernoulli
law at rate `p`. -/
theorem map_bernoulliConst_dualParameter_q_one_cfgDual
    {E : Type*} [Countable E] {p : NNReal} (hp : p ≤ 1) :
    ProbabilityMeasure.map (InfiniteVolume.QOne.bernoulliConst (E := E)
      (dualParameter 1 p) (dualParameter_le_one zero_lt_one hp)) (cfgDual E) =
      InfiniteVolume.QOne.bernoulliConst (E := E) p hp := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map (fun (ω : E → Bool) e => !(ω e))
    (FK.Configuration.bernoulliProduct (fun _ : E =>
      NestedFiniteAssembly.unitOfNN (dualParameter 1 p)
        (dualParameter_le_one zero_lt_one hp))) =
    FK.Configuration.bernoulliProduct (fun _ : E =>
      NestedFiniteAssembly.unitOfNN p hp)
  rw [FK.Configuration.map_not_bernoulliProduct]
  congr 1
  funext e
  apply Subtype.ext
  simp [NestedFiniteAssembly.unitOfNN, dualParameter_q_one hp,
    unitInterval.coe_symm_eq, NNReal.coe_sub hp]

/-- The arbitrary-exterior free-primal limit is completely identified at
`q = 1`.  This discharges the dual-uniqueness premise of
`eq_map_of_unique_dual_stage_generalExterior`; it is not a conditional
restatement of that theorem. -/
theorem stage_free_primal_limit_q_one {p : NNReal}
    (hp₀ : 0 < p) (hp₁ : p < 1)
    (η : ∀ k, (stageExhaustion.box k).Exterior)
    (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hμ : Tendsto (fun k => (stageExhaustion.box k).conditionalLaw
      (q := 1) zero_lt_one hp₁.le
      (fun _ => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) (η k))
      atTop (𝓝 μ)) :
    μ = InfiniteVolume.QOne.bernoulliConst (E := gridGraph.edgeSet) p hp₁.le := by
  have h := eq_map_of_unique_dual_stage_generalExterior
    (q := 1) (p := p) zero_lt_one hp₀ hp₁ η μ hμ
    (InfiniteVolume.QOne.bernoulliConst (E := gridGraph.edgeSet)
      (dualParameter 1 p) (dualParameter_le_one zero_lt_one hp₁.le)) (by
        intro ν hν
        rw [stageDual_fkLimitMeasures_q_one hp₁.le] at hν
        exact Set.mem_singleton_iff.mp hν)
  exact h.trans (map_bernoulliConst_dualParameter_q_one_cfgDual hp₁.le)

end FK.PlaneTopology.GridRectangleDualLimit

namespace FK.PlaneTopology.GridRectangleDualLimit

open Set
open FK.Configuration
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.FinitePlane
open FK.InfiniteVolume
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal
open FK.NestedMixture

/-- The lower/left dual centre depends only on the global primal label. -/
lemma translatedGlobalLo_eq_of_stagePrimalLabel_eq {k l : ℕ}
    {a : StageEdge k} {b : StageEdge l}
    (h : stagePrimalLabel k a = stagePrimalLabel l b) :
    translatedGlobalLo (lowerLeft k) a = translatedGlobalLo (lowerLeft l) b := by
  cases a with
  | inl a =>
      rcases a with ⟨i,j⟩
      cases b with
      | inl b =>
          rcases b with ⟨i',j'⟩
          have hp : (-(k : ℤ) + (i.val : ℤ), -(k : ℤ) + (j.val : ℤ)) =
              (-(l : ℤ) + (i'.val : ℤ), -(l : ℤ) + (j'.val : ℤ)) :=
            bottomEdge_injective h
          simp only [translatedGlobalLo, globalLo, lowerLeft, Prod.add_def]
          apply Prod.ext
          · have h₁ := congrArg Prod.fst hp
            dsimp at h₁ ⊢
            exact h₁
          · have h₂ := congrArg Prod.snd hp
            dsimp at h₂ ⊢
            omega
      | inr b =>
          rcases b with ⟨i',j'⟩
          exact (bottomEdge_ne_leftEdge _ _ _ _ h).elim
  | inr a =>
      rcases a with ⟨i,j⟩
      cases b with
      | inl b =>
          rcases b with ⟨i',j'⟩
          exact (bottomEdge_ne_leftEdge _ _ _ _ h.symm).elim
      | inr b =>
          rcases b with ⟨i',j'⟩
          have hp : (-(k : ℤ) + (i.val : ℤ), -(k : ℤ) + (j.val : ℤ)) =
              (-(l : ℤ) + (i'.val : ℤ), -(l : ℤ) + (j'.val : ℤ)) :=
            leftEdge_injective h
          simp only [translatedGlobalLo, globalLo, lowerLeft, Prod.add_def]
          apply Prod.ext
          · have h₁ := congrArg Prod.fst hp
            dsimp at h₁ ⊢
            omega
          · have h₂ := congrArg Prod.snd hp
            dsimp at h₂ ⊢
            exact h₂

/-- The upper/right dual centre likewise depends only on the global primal
label. -/
lemma translatedGlobalHi_eq_of_stagePrimalLabel_eq {k l : ℕ}
    {a : StageEdge k} {b : StageEdge l}
    (h : stagePrimalLabel k a = stagePrimalLabel l b) :
    translatedGlobalHi (lowerLeft k) a = translatedGlobalHi (lowerLeft l) b := by
  cases a with
  | inl a =>
      rcases a with ⟨i,j⟩
      cases b with
      | inl b =>
          rcases b with ⟨i',j'⟩
          have hp : (-(k : ℤ) + (i.val : ℤ), -(k : ℤ) + (j.val : ℤ)) =
              (-(l : ℤ) + (i'.val : ℤ), -(l : ℤ) + (j'.val : ℤ)) :=
            bottomEdge_injective h
          simpa [translatedGlobalHi, globalHi, lowerLeft, Prod.add_def] using
            congrArg id hp
      | inr b =>
          rcases b with ⟨i',j'⟩
          exact (bottomEdge_ne_leftEdge _ _ _ _ h).elim
  | inr a =>
      rcases a with ⟨i,j⟩
      cases b with
      | inl b =>
          rcases b with ⟨i',j'⟩
          exact (bottomEdge_ne_leftEdge _ _ _ _ h.symm).elim
      | inr b =>
          rcases b with ⟨i',j'⟩
          have hp : (-(k : ℤ) + (i.val : ℤ), -(k : ℤ) + (j.val : ℤ)) =
              (-(l : ℤ) + (i'.val : ℤ), -(l : ℤ) + (j'.val : ℤ)) :=
            leftEdge_injective h
          simpa [translatedGlobalHi, globalHi, lowerLeft, Prod.add_def] using
            congrArg id hp

lemma stageCellCentre_dualSource (k : ℕ) (a : StageEdge k) :
    stageCellCentre k ((repairedPair (stageDim k) (stageDim k)).dualSource a) =
      translatedGlobalLo (lowerLeft k) a := by
  change lowerLeft k + cellCentre
    ((repairedPair (stageDim k) (stageDim k)).dualSource a) =
      lowerLeft k + globalLo a
  rw [cellCentre_dualSource]

lemma stageCellCentre_dualTarget (k : ℕ) (a : StageEdge k) :
    stageCellCentre k ((repairedPair (stageDim k) (stageDim k)).dualTarget a) =
      translatedGlobalHi (lowerLeft k) a := by
  change lowerLeft k + cellCentre
    ((repairedPair (stageDim k) (stageDim k)).dualTarget a) =
      lowerLeft k + globalHi a
  rw [cellCentre_dualTarget]

end FK.PlaneTopology.GridRectangleDualLimit

namespace FK.PlaneTopology.GridRectangleDualLimit

open Set
open FK.Configuration
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.FinitePlane
open FK.InfiniteVolume
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal
open FK.NestedMixture

/-- Vertex/edge nesting of the actual exterior-wired dual stages.  Distinct
exterior side cells remain distinct in each finite graph; the chosen vertex in
the larger stage is only used to witness inclusion. -/
noncomputable def stageDualNested {k l : ℕ} (hkl : k ≤ l) :
    NestedBox (stageDualBox k) (stageDualBox l) where
  edge_sub := fun e he => (stageExhaustion.monotone hkl) he
  vert := fun f => Classical.choose
    (stageCellCentre_carrier_mono hkl (Set.mem_range_self f))
  vert_inj := by
    intro f g hfg
    apply translatedCellCentre_injective (lowerLeft k)
    have hf := Classical.choose_spec
      (stageCellCentre_carrier_mono hkl (Set.mem_range_self f))
    have hg := Classical.choose_spec
      (stageCellCentre_carrier_mono hkl (Set.mem_range_self g))
    change stageCellCentre k f = stageCellCentre k g
    exact hf.symm.trans ((congrArg (stageCellCentre l) hfg).trans hg)
  src := by
    intro e
    apply translatedCellCentre_injective (lowerLeft l)
    let f := Classical.choose
      (stageCellCentre_carrier_mono hkl
        (Set.mem_range_self ((stageDualBox k).source e)))
    have hf := Classical.choose_spec
      (stageCellCentre_carrier_mono hkl
        (Set.mem_range_self ((stageDualBox k).source e)))
    change stageCellCentre l ((stageDualBox l).source
      ⟨e.1, (stageExhaustion.monotone hkl) e.2⟩) = stageCellCentre l f
    rw [hf]
    change stageCellCentre l ((repairedPair (stageDim l) (stageDim l)).dualSource
      ((stageLocalEdgeEquiv l).symm ⟨e.1, (stageExhaustion.monotone hkl) e.2⟩)) =
      stageCellCentre k ((repairedPair (stageDim k) (stageDim k)).dualSource
        ((stageLocalEdgeEquiv k).symm e))
    rw [stageCellCentre_dualSource, stageCellCentre_dualSource]
    apply translatedGlobalLo_eq_of_stagePrimalLabel_eq
    rw [stagePrimalLabel_stageLocalEdgeEquiv_symm]
    exact (stagePrimalLabel_stageLocalEdgeEquiv_symm k e).symm
  tgt := by
    intro e
    apply translatedCellCentre_injective (lowerLeft l)
    let f := Classical.choose
      (stageCellCentre_carrier_mono hkl
        (Set.mem_range_self ((stageDualBox k).target e)))
    have hf := Classical.choose_spec
      (stageCellCentre_carrier_mono hkl
        (Set.mem_range_self ((stageDualBox k).target e)))
    change stageCellCentre l ((stageDualBox l).target
      ⟨e.1, (stageExhaustion.monotone hkl) e.2⟩) = stageCellCentre l f
    rw [hf]
    change stageCellCentre l ((repairedPair (stageDim l) (stageDim l)).dualTarget
      ((stageLocalEdgeEquiv l).symm ⟨e.1, (stageExhaustion.monotone hkl) e.2⟩)) =
      stageCellCentre k ((repairedPair (stageDim k) (stageDim k)).dualTarget
        ((stageLocalEdgeEquiv k).symm e))
    rw [stageCellCentre_dualTarget, stageCellCentre_dualTarget]
    apply translatedGlobalHi_eq_of_stagePrimalLabel_eq
    rw [stagePrimalLabel_stageLocalEdgeEquiv_symm]
    exact (stagePrimalLabel_stageLocalEdgeEquiv_symm k e).symm

/-- The exterior-wired dual rectangles form a genuine growing family with all
vertex injections, not merely a cofinal sequence of edge sets. -/
noncomputable def stageDualGrowingFamily : GrowingFamily gridGraph.edgeSet where
  box := stageDualBox
  edges_mono := fun _ _ hkl => stageExhaustion.monotone hkl
  covers := stageExhaustion.covers
  nest := fun _ _ hkl => stageDualNested hkl

/-- Its underlying edge exhaustion is the one used by `StageDualLimits`. -/
theorem stageDualGrowingFamily_exh :
    stageDualGrowingFamily.exh = dualExhaustion stageExhaustion
      (fun k => StageFace k) stageDualSource stageDualTarget := rfl

end FK.PlaneTopology.GridRectangleDualLimit

namespace FK.PlaneTopology.GridRectangleDualLimit

open Set
open FK.Configuration
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.FinitePlane
open FK.InfiniteVolume
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal
open FK.NestedMixture

/-- Interior cell centres lie in the core prescribed by their stage. -/
theorem inCore_of_mem_stageInteriorCentre {k : ℕ} {v : GridV}
    (hv : v ∈ Set.range (stageInteriorCentre k)) : InCore k v := by
  obtain ⟨c, rfl⟩ := hv
  have hi := c.1.isLt
  have hj := c.2.isLt
  change InCore k (-(k : ℤ) + (c.1.val : ℤ), -(k : ℤ) + (c.2.val : ℤ))
  simp only [stageDim] at hi hj
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Every represented interior or exterior cell lies in the one-cell shell. -/
theorem inCore_succ_of_mem_stageCellCentre {k : ℕ} {v : GridV}
    (hv : v ∈ Set.range (stageCellCentre k)) : InCore (k + 1) v := by
  obtain ⟨f, rfl⟩ := hv
  obtain ⟨c, hc⟩ := stageCellCentre_mem_interior_of_lt (Nat.lt_succ_self k) f
  rw [← hc]
  exact inCore_of_mem_stageInteriorCentre ⟨c, rfl⟩

/-- One dual-grid step directly outward from each exterior side cell. -/
def stageExteriorOutward (k : ℕ) : ExteriorCell (stageDim k) (stageDim k) → GridV
  | ExteriorCell.bottom i => (-(k : ℤ) + (i.val : ℤ), -(k : ℤ) - 2)
  | ExteriorCell.top i => (-(k : ℤ) + (i.val : ℤ), (k : ℤ) + 2)
  | ExteriorCell.left j => (-(k : ℤ) - 2, -(k : ℤ) + (j.val : ℤ))
  | ExteriorCell.right j => ((k : ℤ) + 2, -(k : ℤ) + (j.val : ℤ))

/-- Outward neighbours leave the one-cell shell. -/
theorem stageExteriorOutward_not_inCore (k : ℕ)
    (e : ExteriorCell (stageDim k) (stageDim k)) :
    ¬ InCore (k + 1) (stageExteriorOutward k e) := by
  cases e <;> simp only [stageExteriorOutward, InCore] <;> omega

/-- The chosen outward point is adjacent to its exterior cell centre. -/
theorem gridAdj_stageCellCentre_exteriorOutward (k : ℕ)
    (e : ExteriorCell (stageDim k) (stageDim k)) :
    gridAdj (stageCellCentre k (Sum.inr e)) (stageExteriorOutward k e) := by
  cases e with
  | bottom i =>
      simp only [stageCellCentre, translatedCellCentre, cellCentre,
        stageExteriorOutward, lowerLeft, gridAdj, Prod.add_def]
      exact Or.inl ⟨trivial, Or.inl (by omega)⟩
  | top i =>
      simp only [stageCellCentre, translatedCellCentre, cellCentre,
        stageExteriorOutward, lowerLeft, gridAdj, Prod.add_def, stageDim,
        Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      exact Or.inl ⟨trivial, Or.inr (by omega)⟩
  | left j =>
      simp only [stageCellCentre, translatedCellCentre, cellCentre,
        stageExteriorOutward, lowerLeft, gridAdj, Prod.add_def]
      exact Or.inr ⟨trivial, Or.inl (by omega)⟩
  | right j =>
      simp only [stageCellCentre, translatedCellCentre, cellCentre,
        stageExteriorOutward, lowerLeft, gridAdj, Prod.add_def, stageDim,
        Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      exact Or.inr ⟨trivial, Or.inr (by omega)⟩

/-- Star containment on the actual dual grid, pulled back to the primal labels
used by `StageDualLimits`. -/
def CrossStarContained (k : ℕ) (c : StageFace k) : Prop :=
  ∀ e : gridGraph.edgeSet,
    stageCellCentre k c ∈ ((gridCrossEquiv e : gridDual.edgeSet) : Sym2 GridV) →
      e ∈ stageEdges k

/-- Interior cells have singleton exterior-wired boundary classes. -/
theorem hasSingletonBoundaryClass_exterior_inl (k : ℕ)
    (c : Cell (stageDim k) (stageDim k)) :
    (stageDualBox k).graph.HasSingletonBoundaryClass
      (exteriorBoundary (stageDim k) (stageDim k)) (Sum.inl c) := by
  intro u hu
  change collapseFace (Sum.inl c) = collapseFace u at hu
  cases u with
  | inl d =>
      exact congrArg Sum.inl (Option.some.inj hu).symm
  | inr e =>
      simp [collapseFace] at hu

/-- **Source-boundary compatibility of exterior wiring, with crossed dual
labels.**  A cell whose entire ambient dual star belongs to the stage has a
singleton exterior-wired class.  In particular, only interior cells can satisfy
the premise; every exterior side cell has the explicit outward edge above. -/
theorem hasSingletonBoundaryClass_exterior_of_crossStarContained
    {k : ℕ} {c : StageFace k} (hc : CrossStarContained k c) :
    (stageDualBox k).graph.HasSingletonBoundaryClass
      (exteriorBoundary (stageDim k) (stageDim k)) c := by
  cases c with
  | inl c => exact hasSingletonBoundaryClass_exterior_inl k c
  | inr e =>
      exfalso
      let v : GridV := stageExteriorOutward k e
      let f : gridDual.edgeSet := ⟨s(stageCellCentre k (Sum.inr e), v),
        gridAdj_stageCellCentre_exteriorOutward k e⟩
      have hinc : stageCellCentre k (Sum.inr e) ∈
          ((gridCrossEquiv (gridCrossEquiv.symm f) : gridDual.edgeSet) : Sym2 GridV) := by
        rw [Equiv.apply_symm_apply]
        simp [f]
      have he := hc (gridCrossEquiv.symm f) hinc
      rw [mem_stageEdges] at he
      obtain ⟨a, ha⟩ := he
      have hlabel : (stageGlobalEmbedding k).dual.label a = f := by
        change gridCrossEquiv (stagePrimalLabel k a) = f
        rw [ha, Equiv.apply_symm_apply]
      have hv : v ∈ s(stageCellCentre k
          ((repairedPair (stageDim k) (stageDim k)).dualSource a),
          stageCellCentre k ((repairedPair (stageDim k) (stageDim k)).dualTarget a)) := by
        change v ∈ s((stageGlobalEmbedding k).dual.vertex
          ((repairedPair (stageDim k) (stageDim k)).faceDual.source a),
          (stageGlobalEmbedding k).dual.vertex
            ((repairedPair (stageDim k) (stageDim k)).faceDual.target a))
        rw [(stageGlobalEmbedding k).dual.endpoint a, hlabel]
        simp [f]
      rcases Sym2.mem_iff.mp hv with hv | hv
      · have hvr : v ∈ Set.range (stageCellCentre k) :=
          ⟨(repairedPair (stageDim k) (stageDim k)).dualSource a, hv.symm⟩
        exact stageExteriorOutward_not_inCore k e
          (inCore_succ_of_mem_stageCellCentre hvr)
      · have hvr : v ∈ Set.range (stageCellCentre k) :=
          ⟨(repairedPair (stageDim k) (stageDim k)).dualTarget a, hv.symm⟩
        exact stageExteriorOutward_not_inCore k e
          (inCore_succ_of_mem_stageCellCentre hvr)

end FK.PlaneTopology.GridRectangleDualLimit

namespace FK.PlaneTopology.GridRectangleDualLimit

open Set
open FK.Configuration
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.FinitePlane
open FK.InfiniteVolume
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal
open FK.NestedMixture

/-- Every interior cell has its complete ambient crossed dual star in the
stage. -/
theorem crossStarContained_inl (k : ℕ) (c : Cell (stageDim k) (stageDim k)) :
    CrossStarContained k (Sum.inl c) := by
  intro e he
  rw [mem_stageEdges]
  have hi := c.1.isLt
  have hj := c.2.isLt
  simp only [stageDim] at hi hj
  rcases edge_eq_bottomEdge_or_leftEdge e with ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩
  · rw [GridCellularRectangles.gridCrossEquiv_bottom_val] at he
    change (-(k : ℤ) + (c.1.val : ℤ), -(k : ℤ) + (c.2.val : ℤ)) ∈
      s(((a,b-1) : GridV), ((a,b) : GridV)) at he
    rcases Sym2.mem_iff.mp he with h | h
    · have ha : a = -(k : ℤ) + (c.1.val : ℤ) := by
        have hx := congrArg Prod.fst h
        dsimp at hx
        omega
      have hb : b = -(k : ℤ) + (c.2.val : ℤ) + 1 := by
        have hy := congrArg Prod.snd h
        dsimp at hy
        omega
      subst a
      subst b
      apply bottomEdge_mem_stage_of_inPatch
      · exact ⟨by omega, by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega, by omega⟩
    · have ha : a = -(k : ℤ) + (c.1.val : ℤ) := by
        have hx := congrArg Prod.fst h
        dsimp at hx
        omega
      have hb : b = -(k : ℤ) + (c.2.val : ℤ) := by
        have hy := congrArg Prod.snd h
        dsimp at hy
        omega
      subst a
      subst b
      apply bottomEdge_mem_stage_of_inPatch
      · exact ⟨by omega, by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega, by omega⟩
  · rw [GridCellularRectangles.gridCrossEquiv_left_val] at he
    change (-(k : ℤ) + (c.1.val : ℤ), -(k : ℤ) + (c.2.val : ℤ)) ∈
      s(((a-1,b) : GridV), ((a,b) : GridV)) at he
    rcases Sym2.mem_iff.mp he with h | h
    · have ha : a = -(k : ℤ) + (c.1.val : ℤ) + 1 := by
        have hx := congrArg Prod.fst h
        dsimp at hx
        omega
      have hb : b = -(k : ℤ) + (c.2.val : ℤ) := by
        have hy := congrArg Prod.snd h
        dsimp at hy
        omega
      subst a
      subst b
      apply leftEdge_mem_stage_of_inPatch
      · exact ⟨by omega, by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega, by omega⟩
    · have ha : a = -(k : ℤ) + (c.1.val : ℤ) := by
        have hx := congrArg Prod.fst h
        dsimp at hx
        omega
      have hb : b = -(k : ℤ) + (c.2.val : ℤ) := by
        have hy := congrArg Prod.snd h
        dsimp at hy
        omega
      subst a
      subst b
      apply leftEdge_mem_stage_of_inPatch
      · exact ⟨by omega, by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega, by omega⟩

/-- No exterior side cell has its complete crossed star in the stage. -/
theorem not_crossStarContained_inr (k : ℕ)
    (e : ExteriorCell (stageDim k) (stageDim k)) :
    ¬ CrossStarContained k (Sum.inr e) := by
  intro hc
  have hs := hasSingletonBoundaryClass_exterior_of_crossStarContained hc
  cases e with
  | bottom i =>
      have heq := hs (Sum.inr (ExteriorCell.top (0 : Fin (stageDim k + 1)))) rfl
      simp at heq
  | top i =>
      have heq := hs (Sum.inr (ExteriorCell.bottom (0 : Fin (stageDim k + 1)))) rfl
      simp at heq
  | left j =>
      have heq := hs (Sum.inr (ExteriorCell.bottom (0 : Fin (stageDim k + 1)))) rfl
      simp at heq
  | right j =>
      have heq := hs (Sum.inr (ExteriorCell.bottom (0 : Fin (stageDim k + 1)))) rfl
      simp at heq

/-- Exact characterization: crossed-star containment is precisely being an
interior cell, and exterior wiring therefore has the source boundary classes
for this geometry. -/
theorem crossStarContained_iff_isInterior {k : ℕ} (c : StageFace k) :
    CrossStarContained k c ↔ ∃ a : Cell (stageDim k) (stageDim k), c = Sum.inl a := by
  constructor
  · intro hc
    cases c with
    | inl a => exact ⟨a, rfl⟩
    | inr e => exact (not_crossStarContained_inr k e hc).elim
  · rintro ⟨a, rfl⟩
    exact crossStarContained_inl k a

end FK.PlaneTopology.GridRectangleDualLimit

namespace FK.PlaneTopology.GridRectangleDualLimit

open Set Filter MeasureTheory ProbabilityTheory
open scoped unitInterval
open FK.Configuration
open FK.FinitePlane
open FK.InfiniteVolume
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCofinal

/-- Strong uniqueness with an explicit nonpercolation phase window on the
actual dual stages.  At `q = 1` and `3/4 < p < 1`, the dual rate `1-p` is in
the square lattice's certified first-moment interval `(0,1/4)`. -/
theorem stageDual_fkFamily_q_one_nonpercolating_of_three_quarters_lt
    {p : NNReal} (hp₁ : p < 1) (hp34 : (3 : NNReal) / 4 < p) :
    ∃ ν₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      FKFamily (dualExhaustion stageExhaustion (fun k => StageFace k)
        stageDualSource stageDualTarget) (q := 1) zero_lt_one
        (dualParameter_le_one zero_lt_one hp₁.le) = {ν₀} ∧
      ∀ᵐ ω ∂(ν₀ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph := by
  let r : NNReal := dualParameter 1 p
  let hr : r ≤ 1 := dualParameter_le_one zero_lt_one hp₁.le
  let s : unitInterval := NestedFiniteAssembly.unitOfNN r hr
  refine ⟨InfiniteVolume.QOne.bernoulliConst r hr,
    stageDual_fkFamily_q_one hp₁.le, ?_⟩
  have hp34' : (3 : ℝ) / 4 < (p : ℝ) := by exact_mod_cast hp34
  have hsval : (s : ℝ) = 1 - (p : ℝ) := by
    simp [s, r, NestedFiniteAssembly.unitOfNN, dualParameter_q_one hp₁.le,
      NNReal.coe_sub hp₁.le]
  have hs4 : (s : ℝ) * 4 < 1 := by
    rw [hsval]
    linarith
  have hzero := FK.SquareLatticeStarInterval.ordinary_nonpercolating_of_first_moment
    (p := s) hs4
  change ∀ᵐ ω ∂(CurvatureVariance.Infra.Percolation.percolation gridGraph s),
    ω ∈ FK.NonPercolating gridGraph
  exact FK.InfiniteVolume.NestedAssembly.ae_nonPercolating_percolation_of_percolationProb_eq_zero
    s (fun x => (FK.PercolationRoot.percolationProb_eq_zero_iff_root
      (o := FK.SquareLatticeStar.origin) (x := x)
      FK.SquareLatticeStar.grid_connected s).mp hzero)

end FK.PlaneTopology.GridRectangleDualLimit

namespace FK.PlaneTopology.GridRectangleDualLimit

open FK.Finite.LabelledMultigraph
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal

/-- Source outer-boundary classes for the crossed dual-star geometry. -/
def CrossSourceBoundaryClass {k : ℕ} (ξ : (stageDualBox k).BoundaryPartition) : Prop :=
  ∀ c, CrossStarContained k c →
    (stageDualBox k).graph.HasSingletonBoundaryClass ξ c

/-- Exterior wiring is a source boundary condition for the actual crossed
geometry at every stage. -/
theorem exteriorBoundary_crossSourceBoundaryClass (k : ℕ) :
    CrossSourceBoundaryClass (exteriorBoundary (stageDim k) (stageDim k)) := by
  intro c hc
  exact hasSingletonBoundaryClass_exterior_of_crossStarContained hc

end FK.PlaneTopology.GridRectangleDualLimit

/-! ## Declaration and axiom audit -/

#check @FK.PlaneTopology.GridRectangleDualLimit.stageCellCentre_mem_interior_of_lt
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageCellCentre_mem_interior_of_lt
#check @FK.PlaneTopology.GridRectangleDualLimit.stageCellCentre_carrier_mono
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageCellCentre_carrier_mono
#check @FK.PlaneTopology.GridRectangleDualLimit.dualParameter_q_one
#print axioms FK.PlaneTopology.GridRectangleDualLimit.dualParameter_q_one
#check @FK.PlaneTopology.GridRectangleDualLimit.stageDual_fkLimitMeasures_q_one
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageDual_fkLimitMeasures_q_one
#check @FK.PlaneTopology.GridRectangleDualLimit.stageDual_fkFamily_q_one
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageDual_fkFamily_q_one
#check @FK.PlaneTopology.GridRectangleDualLimit.map_bernoulliConst_dualParameter_q_one_cfgDual
#print axioms FK.PlaneTopology.GridRectangleDualLimit.map_bernoulliConst_dualParameter_q_one_cfgDual
#check @FK.PlaneTopology.GridRectangleDualLimit.stage_free_primal_limit_q_one
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stage_free_primal_limit_q_one
#check @FK.PlaneTopology.GridRectangleDualLimit.stageDual_fkFamily_q_one_nonpercolating_of_three_quarters_lt
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageDual_fkFamily_q_one_nonpercolating_of_three_quarters_lt
#check @FK.PlaneTopology.GridRectangleDualLimit.stageDualNested
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageDualNested
#check @FK.PlaneTopology.GridRectangleDualLimit.stageDualGrowingFamily
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageDualGrowingFamily
#check @FK.PlaneTopology.GridRectangleDualLimit.stageDualGrowingFamily_exh
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageDualGrowingFamily_exh
#check @FK.PlaneTopology.GridRectangleDualLimit.CrossStarContained
#print axioms FK.PlaneTopology.GridRectangleDualLimit.CrossStarContained
#check @FK.PlaneTopology.GridRectangleDualLimit.hasSingletonBoundaryClass_exterior_of_crossStarContained
#print axioms FK.PlaneTopology.GridRectangleDualLimit.hasSingletonBoundaryClass_exterior_of_crossStarContained
#check @FK.PlaneTopology.GridRectangleDualLimit.crossStarContained_inl
#print axioms FK.PlaneTopology.GridRectangleDualLimit.crossStarContained_inl
#check @FK.PlaneTopology.GridRectangleDualLimit.not_crossStarContained_inr
#print axioms FK.PlaneTopology.GridRectangleDualLimit.not_crossStarContained_inr
#check @FK.PlaneTopology.GridRectangleDualLimit.crossStarContained_iff_isInterior
#print axioms FK.PlaneTopology.GridRectangleDualLimit.crossStarContained_iff_isInterior
#check @FK.PlaneTopology.GridRectangleDualLimit.CrossSourceBoundaryClass
#print axioms FK.PlaneTopology.GridRectangleDualLimit.CrossSourceBoundaryClass
#check @FK.PlaneTopology.GridRectangleDualLimit.exteriorBoundary_crossSourceBoundaryClass
#print axioms FK.PlaneTopology.GridRectangleDualLimit.exteriorBoundary_crossSourceBoundaryClass

/-! ## Global edge relabelling and crossed dual transport -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Topology
noncomputable section

namespace FK.InfiniteVolume.EdgeRelabel

open FK.Finite FK.Finite.LabelledMultigraph

universe u v

/-- Relabel the global edge type of a finite box along an equivalence. -/
noncomputable def box {E : Type u} {F : Type v} (B : FiniteBox E) (e : E ≃ F) : FiniteBox F where
  Vertex := B.Vertex
  edges := B.edges.map e.toEmbedding
  source f := B.source ⟨e.symm f.1, Finset.mem_map_equiv.mp f.2⟩
  target f := B.target ⟨e.symm f.1, Finset.mem_map_equiv.mp f.2⟩

/-- The local edge equivalence induced by a global relabelling. -/
noncomputable def localEdge {E : Type u} {F : Type v} (B : FiniteBox E) (e : E ≃ F) :
    (box B e).edges ≃ B.edges where
  toFun f := ⟨e.symm f.1, Finset.mem_map_equiv.mp f.2⟩
  invFun b := ⟨e b.1, Finset.mem_map_equiv.mpr (by simp)⟩
  left_inv f := Subtype.ext (e.apply_symm_apply f.1)
  right_inv b := Subtype.ext (e.symm_apply_apply b.1)

/-- Global configuration relabelling. -/
noncomputable def config {E : Type u} {F : Type v} (e : E ≃ F) :
    Configuration E ≃ᵐ Configuration F :=
  MeasurableEquiv.piCongrLeft (fun _ : F => Bool) e

/-- Local configuration relabelling. -/
noncomputable def localConfig {E : Type u} {F : Type v} (B : FiniteBox E) (e : E ≃ F) :
    (box B e).Interior ≃ B.Interior :=
  B.graph.transportConfig (Equiv.refl _) (localEdge B e)

example {E : Type u} {F : Type v} (B : FiniteBox E) (e : E ≃ F) :
    (box B e).graph = B.graph.transport (Equiv.refl _) (localEdge B e) := rfl

@[simp] lemma localConfig_symm_apply {E : Type u} {F : Type v}
    (B : FiniteBox E) (e : E ≃ F) (ω : B.Interior) (f : (box B e).edges) :
    (localConfig B e).symm ω f = ω (localEdge B e f) := rfl

/-- Gluing at a directly labelled coordinate. -/
lemma config_glue_at {E : Type u} {F : Type v} (B : FiniteBox E) (e : E ≃ F)
    (η : B.Exterior) (ω : B.Interior) (x : E) :
    config e (B.glue (η, ω)) (e x) =
      (box B e).glue
        ((fun f => η ⟨e.symm f.1, by
          intro hf
          exact f.2 (Finset.mem_map_equiv.mpr hf)⟩),
        (localConfig B e).symm ω) (e x) := by
  rw [show config e (B.glue (η, ω)) (e x) = B.glue (η, ω) x by
    exact Equiv.piCongrLeft_apply_apply (fun _ : F => Bool) e _ x]
  by_cases hx : x ∈ B.edges
  · have he : e x ∈ (box B e).edges := Finset.mem_map_equiv.mpr (by simpa using hx)
    simp [FiniteBox.glue, hx, he, localConfig_symm_apply]
    apply congrArg ω
    exact Subtype.ext (by simp [localEdge])
  · have he : e x ∉ (box B e).edges := by
      intro he
      exact hx (by simpa using Finset.mem_map_equiv.mp he)
    simp [FiniteBox.glue, hx, he]

/-- Gluing commutes with global and local edge relabelling. -/
lemma config_glue {E : Type u} {F : Type v} (B : FiniteBox E) (e : E ≃ F)
    (η : B.Exterior) (ω : B.Interior) :
    config e (B.glue (η, ω)) =
      (box B e).glue
        ((fun f => η ⟨e.symm f.1, by
          intro hf
          exact f.2 (Finset.mem_map_equiv.mpr hf)⟩),
        (localConfig B e).symm ω) := by
  funext f
  simpa using config_glue_at B e η ω (e.symm f)

/-- The finite FK measure is exactly transported to the relabelled box. -/
lemma map_local_fkMeasure {E : Type u} {F : Type v} (B : FiniteBox E) (e : E ≃ F)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) (α : B.BoundaryPartition) :
    Measure.map (localConfig B e).symm (B.graph.fkMeasure hq hp α) =
      (box B e).graph.fkMeasure hq hp α := by
  have hpmf : PMF.map (localConfig B e) ((box B e).graph.fkPMF hq hp α) =
      B.graph.fkPMF hq hp α := by
    exact NestedFinDLR.map_transport_fkPMF B.graph (Equiv.refl _)
      (localEdge B e) α hq hp
  have hmeasure : Measure.map (localConfig B e)
      ((box B e).graph.fkMeasure hq hp α) = B.graph.fkMeasure hq hp α := by
    change Measure.map (localConfig B e) ((box B e).graph.fkPMF hq hp α).toMeasure =
      (B.graph.fkPMF hq hp α).toMeasure
    rw [PMF.toMeasure_map _ _ (measurable_of_finite _), hpmf]
  rw [← hmeasure, Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  simp only [Equiv.symm_comp_self, Measure.map_id]

end FK.InfiniteVolume.EdgeRelabel

namespace FK.InfiniteVolume.EdgeRelabel

open FK.Finite FK.Finite.LabelledMultigraph

universe u v

/-- Finite-volume FK laws push forward exactly along global edge relabelling. -/
theorem map_finiteVolumeLaw {E : Type u} {F : Type v} (B : FiniteBox E) (e : E ≃ F)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) (α : B.BoundaryPartition) :
    ProbabilityMeasure.map (B.finiteVolumeLaw hq hp α) (config e) =
      (box B e).finiteVolumeLaw hq hp α := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (config e)
      (Measure.map (fun ω : B.Interior => B.glue (B.closedExterior, ω))
        (B.graph.fkMeasure hq hp α)) =
    Measure.map (fun ω : (box B e).Interior => (box B e).glue
      ((box B e).closedExterior, ω)) ((box B e).graph.fkMeasure hq hp α)
  rw [Measure.map_map (config e).measurable (B.measurable_glue_const_left _)]
  rw [← map_local_fkMeasure B e hq hp α]
  rw [Measure.map_map ((box B e).measurable_glue_const_left _)
    (measurable_of_finite _)]
  have hfun : (config e) ∘ (fun ω : B.Interior => B.glue (B.closedExterior, ω)) =
      (fun ω : (box B e).Interior => (box B e).glue
        ((box B e).closedExterior, ω)) ∘ (localConfig B e).symm := by
    funext ω
    rw [Function.comp_apply, Function.comp_apply, config_glue]
    rfl
  rw [hfun]

end FK.InfiniteVolume.EdgeRelabel

namespace FK.InfiniteVolume.EdgeRelabel

open FK.Finite FK.Finite.LabelledMultigraph

universe u v

/-- Relabel every box of a box exhaustion. -/
noncomputable def exhaustion {E : Type u} {F : Type v}
    (exh : BoxExhaustion E) (e : E ≃ F) : BoxExhaustion F where
  box n := box (exh.box n) e
  monotone k l hkl f hf := by
    apply Finset.mem_map_equiv.mpr
    exact exh.monotone hkl (Finset.mem_map_equiv.mp hf)
  covers f := by
    obtain ⟨n, hn⟩ := exh.covers (e.symm f)
    exact ⟨n, Finset.mem_map_equiv.mpr hn⟩

/-- Coordinate relabelling is a homeomorphism of Boolean configuration spaces. -/
lemma continuous_config {E : Type u} {F : Type v} (e : E ≃ F) :
    Continuous (config e) := by
  exact (Homeomorph.piCongrLeft (Y := fun _ : F => Bool) e).continuous

/-- Exact transport of FK weak limits along global edge relabelling. -/
theorem isFKLimit_map {E : Type u} {F : Type v} [Countable E] [Countable F]
    (exh : BoxExhaustion E) (e : E ≃ F) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (α : ∀ n, (exh.box n).BoundaryPartition)
    (μ : ProbabilityMeasure (Configuration E))
    (hμ : IsFKLimit exh hq hp α μ) :
    IsFKLimit (exhaustion exh e) hq hp α (ProbabilityMeasure.map μ (config e)) := by
  change Tendsto (fun n => ((exh.box n).finiteVolumeLaw hq hp (α n)))
    atTop (𝓝 μ) at hμ
  have ht' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ _ hμ (continuous_config e)
  change Tendsto (fun n => ((box (exh.box n) e).finiteVolumeLaw hq hp (α n)))
    atTop (𝓝 (ProbabilityMeasure.map μ (config e)))
  apply ht'.congr'
  filter_upwards with n
  exact map_finiteVolumeLaw (exh.box n) e hq hp (α n)

end FK.InfiniteVolume.EdgeRelabel

namespace FK.InfiniteVolume.EdgeRelabel

open FK.Finite FK.Finite.LabelledMultigraph
open FK.NestedMixture

universe u v

/-- Transport a nested box along a common global edge equivalence; vertex
maps and boundary partitions are unchanged. -/
noncomputable def nestedBox {E : Type u} {F : Type v} {B C : FiniteBox E}
    (N : NestedBox B C) (e : E ≃ F) : NestedBox (box B e) (box C e) where
  edge_sub f hf := Finset.mem_map_equiv.mpr (N.edge_sub _ (Finset.mem_map_equiv.mp hf))
  vert := N.vert
  vert_inj := N.vert_inj
  src f := by
    exact N.src ⟨e.symm f.1, Finset.mem_map_equiv.mp f.2⟩
  tgt f := by
    exact N.tgt ⟨e.symm f.1, Finset.mem_map_equiv.mp f.2⟩

/-- Relabel a growing family of boxes, retaining all vertex nesting data. -/
noncomputable def growingFamily {E : Type u} {F : Type v}
    (G : GrowingFamily E) (e : E ≃ F) : GrowingFamily F where
  box n := box (G.box n) e
  edges_mono _k _l hkl := (exhaustion G.exh e).monotone hkl
  covers := (exhaustion G.exh e).covers
  nest k l hkl := nestedBox (G.nest k l hkl) e

/-- The underlying relabelled exhaustion agrees extensionally with the direct
construction. -/
theorem growingFamily_exh {E : Type u} {F : Type v}
    (G : GrowingFamily E) (e : E ≃ F) :
    (growingFamily G e).exh = exhaustion G.exh e := rfl

end FK.InfiniteVolume.EdgeRelabel

namespace FK.PlaneTopology.GridRectangleDualLimit

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Topology
open FK.Configuration
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.FinitePlane
open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal
open FK.NestedMixture
open FK.InfiniteVolume.EdgeRelabel

/-- The actual dual stages after crossing their labels into the square-lattice
face dual. -/
noncomputable def stageDualCrossFamily : GrowingFamily gridDual.edgeSet :=
  FK.InfiniteVolume.EdgeRelabel.growingFamily stageDualGrowingFamily gridCrossEquiv

/-- Cell-centre data for the crossed stages. -/
noncomputable def stageDualCrossData :
    SimpleGraphBoxData gridDual stageDualCrossFamily.box where
  vertex k := stageCellCentre k
  endpoint k f := by
    let b₀ := FK.InfiniteVolume.EdgeRelabel.localEdge (stageDualBox k) gridCrossEquiv f
    let b : ↥(stageEdges k) := ⟨b₀.1, b₀.2⟩
    let a := (stageLocalEdgeEquiv k).symm b
    change s(stageCellCentre k ((repairedPair (stageDim k) (stageDim k)).dualSource a),
      stageCellCentre k ((repairedPair (stageDim k) (stageDim k)).dualTarget a)) = f.1.1
    have hlabel : (stageGlobalEmbedding k).dual.label a = f.1 := by
      change gridCrossEquiv (stagePrimalLabel k ((stageLocalEdgeEquiv k).symm b)) = f.1
      rw [stagePrimalLabel_stageLocalEdgeEquiv_symm]
      exact Equiv.apply_symm_apply gridCrossEquiv f.1
    exact ((stageGlobalEmbedding k).dual.endpoint a).trans
      (congrArg Subtype.val hlabel)

theorem stageDualCrossData_vertex_injective (k : ℕ) :
    Function.Injective (stageDualCrossData.vertex k) := by
  exact translatedCellCentre_injective (lowerLeft k)

/-- Vertex maps in the relabelled nesting are exactly compatible with the
cell-centre data. -/
theorem stageDualCrossData_nest_compat {k n : ℕ} (hkn : k ≤ n)
    (x : (stageDualCrossFamily.box k).Vertex) :
    stageDualCrossData.vertex n ((stageDualCrossFamily.nest k n hkn).vert x) =
      stageDualCrossData.vertex k x := by
  change stageCellCentre n ((stageDualNested hkn).vert x) = stageCellCentre k x
  exact Classical.choose_spec
    (stageCellCentre_carrier_mono hkn (Set.mem_range_self x))

/-- The crossed data's star predicate is the original-label
`CrossStarContained` predicate. -/
theorem starContained_stageDualCrossData_iff {k : ℕ} {c : StageFace k} :
    stageDualCrossData.StarContained k c ↔ CrossStarContained k c := by
  constructor
  · intro hc e he
    have hf : gridCrossEquiv e ∈ (stageDualCrossFamily.box k).edges := hc _ he
    have hs := Finset.mem_map_equiv.mp hf
    simp only [Equiv.symm_apply_apply] at hs
    change e ∈ (stageDualBox k).edges at hs
    exact hs
  · intro hc f hf
    apply Finset.mem_map_equiv.mpr
    have he : stageCellCentre k c ∈
        ((gridCrossEquiv (gridCrossEquiv.symm f) : gridDual.edgeSet) : Sym2 GridV) := by
      rw [Equiv.apply_symm_apply]
      exact hf
    have hs := hc (gridCrossEquiv.symm f) he
    exact hs

/-- Convert crossed source classes to the standard graph-data formulation. -/
theorem hasSourceBoundaryClass_stageDualCrossData {k : ℕ}
    {ξ : (stageDualBox k).BoundaryPartition}
    (hξ : CrossSourceBoundaryClass ξ) :
    Prop42Source.HasSourceBoundaryClass stageDualCrossData ξ := by
  intro c hc
  exact hξ c (starContained_stageDualCrossData_iff.mp hc)

/-- Every crossed source class is externally supported on the actual dual
labels. -/
theorem externallySupportedOn_stageDualCrossData {k : ℕ}
    {ξ : (stageDualBox k).BoundaryPartition}
    (hξ : CrossSourceBoundaryClass ξ) :
    NestedFinDLR.ExternallySupportedOn
      (NestedFinDLR.constantBoxData stageDualCrossData k) ξ := by
  have hsource := hasSourceBoundaryClass_stageDualCrossData hξ
  intro u v hne huv
  have hu : ¬ stageDualCrossData.StarContained k u := by
    intro hu
    have hvu : v = u := hsource u hu v huv
    exact hne hvu.symm
  have hv : ¬ stageDualCrossData.StarContained k v := by
    intro hv
    have huv' : u = v := hsource v hv u (ξ.iseqv.symm huv)
    exact hne huv'
  simp only [SimpleGraphBoxData.StarContained] at hu hv
  push Not at hu hv
  obtain ⟨eu, hue, heu⟩ := hu
  obtain ⟨ev, hve, hev⟩ := hv
  exact ⟨⟨eu, heu, by simpa only [NestedFinDLR.constantBoxData_vertex] using hue⟩,
    ⟨ev, hev, by simpa only [NestedFinDLR.constantBoxData_vertex] using hve⟩⟩

/-- Exterior wiring is externally supported on crossed labels at every stage. -/
theorem exteriorBoundary_externallySupported_stageDualCrossData (k : ℕ) :
    NestedFinDLR.ExternallySupportedOn
      (NestedFinDLR.constantBoxData stageDualCrossData k)
      (exteriorBoundary (stageDim k) (stageDim k)) := by
  exact externallySupportedOn_stageDualCrossData
    (exteriorBoundary_crossSourceBoundaryClass k)

end FK.PlaneTopology.GridRectangleDualLimit

namespace FK.PlaneTopology.GridRectangleDualLimit

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Topology
open FK.Configuration
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.FinitePlane
open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal
open FK.NestedMixture
open FK.InfiniteVolume.EdgeRelabel

/-- **Crossed-label DLR closure of source exterior-wired dual limits.**  The
source boundary assumption is explicit; arbitrary boundary partitions are not
silently included.  The conclusion concerns the canonical geometric free
convention on the actual crossed dual stages. -/
theorem mem_dlr_stageDualCross_of_globalAtMostOne {q r : NNReal}
    (hq : 0 < q) (hr₀ : 0 < r) (hr₁ : r < 1)
    (α : ∀ k, (stageDualBox k).BoundaryPartition)
    (hα : ∀ k, CrossSourceBoundaryClass (α k))
    (ν : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hν : IsFKLimit stageDualGrowingFamily.exh hq hr₁.le α ν)
    (hglobal : ∀ᵐ ω ∂((ProbabilityMeasure.map ν
      (FK.InfiniteVolume.EdgeRelabel.config gridCrossEquiv) :
      MeasureTheory.ProbabilityMeasure (Configuration gridDual.edgeSet)) :
      Measure (Configuration gridDual.edgeSet)),
      GlobalAtMostOne gridDual ω) :
    ProbabilityMeasure.map ν (FK.InfiniteVolume.EdgeRelabel.config gridCrossEquiv) ∈
      DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le := by
  have hlim : IsFKLimit stageDualCrossFamily.exh hq hr₁.le α
      (ProbabilityMeasure.map ν (FK.InfiniteVolume.EdgeRelabel.config gridCrossEquiv)) := by
    exact FK.InfiniteVolume.EdgeRelabel.isFKLimit_map
      stageDualGrowingFamily.exh gridCrossEquiv hq hr₁.le α ν hν
  exact NestedFinDLR.GlobalClosure.mem_dlrMeasures_of_globalAtMostOne_growingFamily_outerStage
    FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin
    stageDualCrossFamily stageDualCrossData stageDualCrossData_vertex_injective
    hq hr₀ hr₁ α hlim stageDualCrossData_nest_compat
    (fun k => externallySupportedOn_stageDualCrossData (hα k))
    stageDualCrossData.free stageDualCrossData.free_isGeometric hglobal

end FK.PlaneTopology.GridRectangleDualLimit

namespace FK.InfiniteVolume.EdgeRelabel

open FK.Finite FK.Finite.LabelledMultigraph

universe u v

/-- Coordinate relabelling preserves stochastic domination. -/
theorem stochasticallyDominates_map_config {E : Type u} {F : Type v}
    [Countable E] [Countable F] (e : E ≃ F)
    (ν μ : ProbabilityMeasure (Configuration E))
    (h : FKLimit.StochasticallyDominates ν μ) :
    FKLimit.StochasticallyDominates
      (ProbabilityMeasure.map ν (config e)) (ProbabilityMeasure.map μ (config e)) := by
  intro A hA hAup
  rw [ProbabilityMeasure.map_apply _ _ hA, ProbabilityMeasure.map_apply _ _ hA]
  all_goals try exact (config e).measurable.aemeasurable
  apply h (config e ⁻¹' A) ((config e).measurable hA)
  intro ω η hωη hω
  apply hAup _ hω
  refine Pi.le_def.mpr ?_
  intro f
  let x := e.symm f
  have hx : e x = f := e.apply_symm_apply f
  rw [← hx]
  change (Equiv.piCongrLeft (fun _ : F => Bool) e) ω (e x) ≤
    (Equiv.piCongrLeft (fun _ : F => Bool) e) η (e x)
  rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
  exact Pi.le_def.mp hωη x

/-- Bernoulli products relabel exactly along global edge equivalences. -/
theorem map_bernoulliProduct_config {E : Type u} {F : Type v}
    [Countable E] [Countable F] (e : E ≃ F) (r : E → unitInterval) :
    ProbabilityMeasure.map (FKLimit.bernoulliProduct r) (config e) =
      FKLimit.bernoulliProduct (fun f => r (e.symm f)) := by
  apply ProbabilityMeasure.toMeasure_injective
  exact FK.Configuration.map_reindex_bernoulliProduct e r

end FK.InfiniteVolume.EdgeRelabel

namespace FK.PlaneTopology.GridRectangleDualLimit

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Topology
open FK.Configuration
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.FinitePlane
open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal
open FK.NestedMixture
open FK.InfiniteVolume.EdgeRelabel

/-- **Subcritical source-limit DLR closure on the actual dual stages, with the
phase input supplied internally.**  At `q < 1`, the ordinary prime Bernoulli
majorant is transported through the exact primal/dual edge equivalence. -/
theorem mem_dlr_stageDualCross_of_subcritical_prime {q r : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (α : ∀ k, (stageDualBox k).BoundaryPartition)
    (hα : ∀ k, CrossSourceBoundaryClass (α k))
    (ν : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hν : IsFKLimit stageDualGrowingFamily.exh hq hr₁.le α ν)
    (hs : ∀ x : GridV,
      ((NestedFinDLR.primeUnitInterval hq hr₁ : unitInterval) : ℝ) <
        CurvatureVariance.Infra.Percolation.criticalProb gridDual x) :
    ProbabilityMeasure.map ν (FK.InfiniteVolume.EdgeRelabel.config gridCrossEquiv) ∈
      DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le := by
  let s : unitInterval := NestedFinDLR.primeUnitInterval hq hr₁
  let ρ : ProbabilityMeasure (Configuration gridDual.edgeSet) :=
    FKLimit.bernoulliProduct (fun _ => s)
  let νd : ProbabilityMeasure (Configuration gridDual.edgeSet) :=
    ProbabilityMeasure.map ν (FK.InfiniteVolume.EdgeRelabel.config gridCrossEquiv)
  have hlim : IsFKLimit stageDualCrossFamily.exh hq hr₁.le α νd :=
    FK.InfiniteVolume.EdgeRelabel.isFKLimit_map
      stageDualGrowingFamily.exh gridCrossEquiv hq hr₁.le α ν hν
  have hdom : ∀ n, FKLimit.StochasticallyDominates ρ
      ((stageDualCrossFamily.box n).finiteVolumeLaw hq hr₁.le (α n)) := by
    intro n
    have hprime := NestedFinDLR.stochasticallyDominates_bernoulliPrime_finiteVolumeLaw
      (stageDualBox n) hq hr₀ hr₁ hq1 (α n)
    have hmap := FK.InfiniteVolume.EdgeRelabel.stochasticallyDominates_map_config
      gridCrossEquiv ρ ((stageDualBox n).finiteVolumeLaw hq hr₁.le (α n)) hprime
    rw [map_bernoulliProduct_config, map_finiteVolumeLaw] at hmap
    exact hmap
  have hnoPerc : ∀ x : GridV, (ρ : Measure (Configuration gridDual.edgeSet))
      {ω | {z : GridV | CurvatureVariance.Infra.Percolation.OpenConnected
        gridDual ω Set.univ x z}.Infinite} = 0 :=
    NestedFinDLR.bernoulliProduct_prime_noPerc_of_subcritical
      FK.SquareLatticeStar.grid_connected hq hr₁ hs
  have hglobal : ∀ᵐ ω ∂(νd : Measure (Configuration gridDual.edgeSet)),
      GlobalAtMostOne gridDual ω :=
    NestedFinDLR.ae_globalAtMostOne_of_dominated_fkLimit
      FK.SquareLatticeStar.grid_connected stageDualCrossFamily.exh
      hq hr₁.le α νd ρ hlim hdom hnoPerc
  exact mem_dlr_stageDualCross_of_globalAtMostOne hq hr₀ hr₁ α hα ν hν hglobal

end FK.PlaneTopology.GridRectangleDualLimit

namespace FK.InfiniteVolume.EdgeRelabel

open FK.Finite FK.Finite.LabelledMultigraph

universe u v

/-- Reindexing back and forth is the identity on probability measures. -/
@[simp] theorem map_config_map_config_symm {E : Type u} {F : Type v}
    (e : E ≃ F) (ν : ProbabilityMeasure (Configuration F)) :
    ProbabilityMeasure.map (ProbabilityMeasure.map ν (config e).symm) (config e) = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (config e) (Measure.map (config e).symm (ν : Measure _)) = ν
  rw [Measure.map_map (config e).measurable (config e).symm.measurable]
  rw [(config e).self_comp_symm, Measure.map_id]

/-- Pushforward along a coordinate equivalence is injective. -/
theorem map_config_injective {E : Type u} {F : Type v} (e : E ≃ F) :
    Function.Injective (fun ν : ProbabilityMeasure (Configuration E) =>
      ProbabilityMeasure.map ν (config e)) := by
  intro μ ν h
  apply ProbabilityMeasure.toMeasure_injective
  apply (config e).map_measurableEquiv_injective
  exact congrArg Subtype.val h

end FK.InfiniteVolume.EdgeRelabel

namespace FK.PlaneTopology.GridRectangleDualLimit

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Topology
open FK.Configuration
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.FinitePlane
open FK.InfiniteVolume
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal
open FK.InfiniteVolume.EdgeRelabel

/-- FK limits on the actual dual stages restricted to genuine crossed source
outer-boundary schedules. -/
def StageDualSourceFKLimitMeasures {q r : NNReal} (hq : 0 < q) (hr : r ≤ 1) :
    Set (ProbabilityMeasure (Configuration gridGraph.edgeSet)) :=
  {ν | ∃ α : ∀ k, (stageDualBox k).BoundaryPartition,
    (∀ k, CrossSourceBoundaryClass (α k)) ∧
      IsFKLimit stageDualGrowingFamily.exh hq hr α ν}

/-- A singleton canonical free-DLR class on crossed labels determines every
source-boundary weak limit on the original labels, uniformly in the explicit
prime-subcritical window. -/
theorem eq_of_mem_stageDualSourceFKLimitMeasures_of_crossDLR_singleton
    {q r : NNReal} (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hs : ∀ x : GridV,
      ((NestedFinDLR.primeUnitInterval hq hr₁ : unitInterval) : ℝ) <
        CurvatureVariance.Infra.Percolation.criticalProb gridDual x)
    (νd₀ : ProbabilityMeasure (Configuration gridDual.edgeSet))
    (hd : DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le = {νd₀})
    {ν : ProbabilityMeasure (Configuration gridGraph.edgeSet)}
    (hν : ν ∈ StageDualSourceFKLimitMeasures hq hr₁.le) :
    ν = ProbabilityMeasure.map νd₀
      (FK.InfiniteVolume.EdgeRelabel.config gridCrossEquiv).symm := by
  obtain ⟨α, hα, hlim⟩ := hν
  have hmem := mem_dlr_stageDualCross_of_subcritical_prime
    hq hq1 hr₀ hr₁ α hα ν hlim hs
  rw [hd] at hmem
  apply FK.InfiniteVolume.EdgeRelabel.map_config_injective gridCrossEquiv
  change ProbabilityMeasure.map ν (FK.InfiniteVolume.EdgeRelabel.config gridCrossEquiv) =
    ProbabilityMeasure.map (ProbabilityMeasure.map νd₀
      (FK.InfiniteVolume.EdgeRelabel.config gridCrossEquiv).symm)
      (FK.InfiniteVolume.EdgeRelabel.config gridCrossEquiv)
  rw [FK.InfiniteVolume.EdgeRelabel.map_config_map_config_symm]
  exact Set.mem_singleton_iff.mp hmem

end FK.PlaneTopology.GridRectangleDualLimit

namespace FK.PlaneTopology.GridRectangleDualLimit

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Topology
open FK.Configuration
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.FinitePlane
open FK.InfiniteVolume
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal
open FK.InfiniteVolume.EdgeRelabel

/-- Arbitrary-exterior free-primal identification from uniqueness only on the
source-boundary dual limit class.  This is the exact source-compatible version
of `eq_map_of_unique_dual_stage_generalExterior`. -/
theorem eq_map_of_unique_dual_stage_source_generalExterior {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (η : ∀ k, (stageExhaustion.box k).Exterior)
    (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hμ : Tendsto (fun k => (stageExhaustion.box k).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) (η k))
      atTop (𝓝 μ))
    (ν₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (huniq : ∀ ν : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      ν ∈ StageDualSourceFKLimitMeasures hq (dualParameter_le_one hq hp₁.le) → ν = ν₀) :
    μ = ProbabilityMeasure.map ν₀ (cfgDual gridGraph.edgeSet) := by
  have hdual := tendsto_stageDual_conditionalLaw hq hp₀ hp₁ η μ hμ
  have hmem : ProbabilityMeasure.map μ (cfgDual gridGraph.edgeSet) ∈
      StageDualSourceFKLimitMeasures hq (dualParameter_le_one hq hp₁.le) := by
    refine ⟨fun k => exteriorBoundary (stageDim k) (stageDim k),
      exteriorBoundary_crossSourceBoundaryClass, ?_⟩
    exact (tendsto_finiteVolumeLaw_iff_tendsto_conditionalLaw
      (dualExhaustion stageExhaustion (fun k => StageFace k)
        stageDualSource stageDualTarget) hq (dualParameter_le_one hq hp₁.le)
      (fun k _ => exteriorBoundary (stageDim k) (stageDim k))
      (fun k => extDual (stageExhaustion.box k) (η k))
      (ProbabilityMeasure.map μ (cfgDual gridGraph.edgeSet))).2 hdual
  have hkey : ProbabilityMeasure.map μ (cfgDual gridGraph.edgeSet) = ν₀ :=
    huniq _ hmem
  calc
    μ = ProbabilityMeasure.map (ProbabilityMeasure.map μ (cfgDual gridGraph.edgeSet))
        (cfgDual gridGraph.edgeSet) := (map_cfgDual_map_cfgDual μ).symm
    _ = ProbabilityMeasure.map ν₀ (cfgDual gridGraph.edgeSet) := by rw [hkey]

/-- The full source-compatible assembly in the prime-subcritical window.  The
only uniqueness input left is the canonical free-DLR singleton on the exact
crossed dual exhaustion. -/
theorem stage_free_primal_limit_of_crossDLR_singleton {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hs : ∀ x : GridV,
      ((NestedFinDLR.primeUnitInterval hq
        (dualParameter_lt_one hq hp₀ hp₁.le) : unitInterval) : ℝ) <
        CurvatureVariance.Infra.Percolation.criticalProb gridDual x)
    (νd₀ : ProbabilityMeasure (Configuration gridDual.edgeSet))
    (hd : DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq
      (dualParameter_le_one hq hp₁.le) = {νd₀})
    (η : ∀ k, (stageExhaustion.box k).Exterior)
    (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hμ : Tendsto (fun k => (stageExhaustion.box k).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) (η k))
      atTop (𝓝 μ)) :
    μ = ProbabilityMeasure.map (ProbabilityMeasure.map νd₀
      (FK.InfiniteVolume.EdgeRelabel.config gridCrossEquiv).symm)
      (cfgDual gridGraph.edgeSet) := by
  let ν₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet) :=
    ProbabilityMeasure.map νd₀ (FK.InfiniteVolume.EdgeRelabel.config gridCrossEquiv).symm
  apply eq_map_of_unique_dual_stage_source_generalExterior hq hp₀ hp₁ η μ hμ ν₀
  intro ν hν
  exact eq_of_mem_stageDualSourceFKLimitMeasures_of_crossDLR_singleton
    hq hq1 (dualParameter_pos hq hp₀ hp₁) (dualParameter_lt_one hq hp₀ hp₁.le)
    hs νd₀ hd hν

end FK.PlaneTopology.GridRectangleDualLimit

/-! ## Crossed transport and source-assembly axiom audit -/

#check @FK.InfiniteVolume.EdgeRelabel.config_glue
#print axioms FK.InfiniteVolume.EdgeRelabel.config_glue
#check @FK.InfiniteVolume.EdgeRelabel.map_local_fkMeasure
#print axioms FK.InfiniteVolume.EdgeRelabel.map_local_fkMeasure
#check @FK.InfiniteVolume.EdgeRelabel.map_finiteVolumeLaw
#print axioms FK.InfiniteVolume.EdgeRelabel.map_finiteVolumeLaw
#check @FK.InfiniteVolume.EdgeRelabel.exhaustion
#print axioms FK.InfiniteVolume.EdgeRelabel.exhaustion
#check @FK.InfiniteVolume.EdgeRelabel.isFKLimit_map
#print axioms FK.InfiniteVolume.EdgeRelabel.isFKLimit_map
#check @FK.InfiniteVolume.EdgeRelabel.growingFamily
#print axioms FK.InfiniteVolume.EdgeRelabel.growingFamily
#check @FK.InfiniteVolume.EdgeRelabel.stochasticallyDominates_map_config
#print axioms FK.InfiniteVolume.EdgeRelabel.stochasticallyDominates_map_config
#check @FK.InfiniteVolume.EdgeRelabel.map_bernoulliProduct_config
#print axioms FK.InfiniteVolume.EdgeRelabel.map_bernoulliProduct_config
#check @FK.InfiniteVolume.EdgeRelabel.map_config_map_config_symm
#print axioms FK.InfiniteVolume.EdgeRelabel.map_config_map_config_symm
#check @FK.InfiniteVolume.EdgeRelabel.map_config_injective
#print axioms FK.InfiniteVolume.EdgeRelabel.map_config_injective
#check @FK.PlaneTopology.GridRectangleDualLimit.stageDualCrossData
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageDualCrossData
#check @FK.PlaneTopology.GridRectangleDualLimit.stageDualCrossData_nest_compat
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageDualCrossData_nest_compat
#check @FK.PlaneTopology.GridRectangleDualLimit.starContained_stageDualCrossData_iff
#print axioms FK.PlaneTopology.GridRectangleDualLimit.starContained_stageDualCrossData_iff
#check @FK.PlaneTopology.GridRectangleDualLimit.exteriorBoundary_externallySupported_stageDualCrossData
#print axioms FK.PlaneTopology.GridRectangleDualLimit.exteriorBoundary_externallySupported_stageDualCrossData
#check @FK.PlaneTopology.GridRectangleDualLimit.mem_dlr_stageDualCross_of_globalAtMostOne
#print axioms FK.PlaneTopology.GridRectangleDualLimit.mem_dlr_stageDualCross_of_globalAtMostOne
#check @FK.PlaneTopology.GridRectangleDualLimit.mem_dlr_stageDualCross_of_subcritical_prime
#print axioms FK.PlaneTopology.GridRectangleDualLimit.mem_dlr_stageDualCross_of_subcritical_prime
#check @FK.PlaneTopology.GridRectangleDualLimit.StageDualSourceFKLimitMeasures
#print axioms FK.PlaneTopology.GridRectangleDualLimit.StageDualSourceFKLimitMeasures
#check @FK.PlaneTopology.GridRectangleDualLimit.eq_of_mem_stageDualSourceFKLimitMeasures_of_crossDLR_singleton
#print axioms FK.PlaneTopology.GridRectangleDualLimit.eq_of_mem_stageDualSourceFKLimitMeasures_of_crossDLR_singleton
#check @FK.PlaneTopology.GridRectangleDualLimit.eq_map_of_unique_dual_stage_source_generalExterior
#print axioms FK.PlaneTopology.GridRectangleDualLimit.eq_map_of_unique_dual_stage_source_generalExterior
#check @FK.PlaneTopology.GridRectangleDualLimit.stage_free_primal_limit_of_crossDLR_singleton
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stage_free_primal_limit_of_crossDLR_singleton
