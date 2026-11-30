import FK.RectangleExternalDuality
import FK.DualLimit

/-!
# Dual weak limits along the explicit translated rectangles

This file turns the cofinal translated rectangle carriers into an actual
`BoxExhaustion` on `gridGraph.edgeSet`.  The rectangle label map is proved
injective, so each finite box is an edge-reindexing of the certified finite
rectangle, rather than a new or merely isomorphic label space.
-/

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
open FK.PlaneTopology.GridCellularRectangles
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal

lemma bottomEdge_injective : Function.Injective (fun p : ℤ × ℤ => bottomEdge p.1 p.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have h' := congrArg Subtype.val h
  change s((a,b), (a+1,b)) = s((c,d), (c+1,d)) at h'
  rcases Sym2.eq_iff.mp h' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have hac : a = c := congrArg Prod.fst h₁
    have hbd : b = d := congrArg Prod.snd h₁
    exact Prod.ext hac hbd
  · have h₁x := congrArg Prod.fst h₁
    have h₂x := congrArg Prod.fst h₂
    simp only at h₁x h₂x
    omega

lemma leftEdge_injective : Function.Injective (fun p : ℤ × ℤ => leftEdge p.1 p.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have h' := congrArg Subtype.val h
  change s((a,b), (a,b+1)) = s((c,d), (c,d+1)) at h'
  rcases Sym2.eq_iff.mp h' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have hac : a = c := congrArg Prod.fst h₁
    have hbd : b = d := congrArg Prod.snd h₁
    exact Prod.ext hac hbd
  · have h₁y := congrArg Prod.snd h₁
    have h₂y := congrArg Prod.snd h₂
    simp only at h₁y h₂y
    omega

lemma bottomEdge_ne_leftEdge (a b c d : ℤ) : bottomEdge a b ≠ leftEdge c d := by
  intro h
  have h' := congrArg Subtype.val h
  change s((a,b), (a+1,b)) = s((c,d), (c,d+1)) at h'
  rcases Sym2.eq_iff.mp h' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have h₁x := congrArg Prod.fst h₁
    have h₂x := congrArg Prod.fst h₂
    simp only at h₁x h₂x
    omega
  · have h₁y := congrArg Prod.snd h₁
    have h₂y := congrArg Prod.snd h₂
    simp only at h₁y h₂y
    omega

/-- The translated rectangular labels are distinct as global grid bonds. -/
theorem stagePrimalLabel_injective (k : ℕ) : Function.Injective (stagePrimalLabel k) := by
  intro x y hxy
  cases x with
  | inl x =>
      rcases x with ⟨i,j⟩
      cases y with
      | inl y =>
          rcases y with ⟨i',j'⟩
          have hxy' : bottomEdge (-(k : ℤ) + (i.val : ℤ)) (-(k : ℤ) + (j.val : ℤ)) =
              bottomEdge (-(k : ℤ) + (i'.val : ℤ)) (-(k : ℤ) + (j'.val : ℤ)) := hxy
          have h := @bottomEdge_injective
            (-(k : ℤ) + (i.val : ℤ), -(k : ℤ) + (j.val : ℤ))
            (-(k : ℤ) + (i'.val : ℤ), -(k : ℤ) + (j'.val : ℤ)) hxy'
          have hi : (i.val : ℤ) = (i'.val : ℤ) := by
            have := congrArg Prod.fst h
            dsimp [stagePrimalLabel, translatedGridPrimalLabel, lowerLeft] at this
            omega
          have hj : (j.val : ℤ) = (j'.val : ℤ) := by
            have := congrArg Prod.snd h
            dsimp [stagePrimalLabel, translatedGridPrimalLabel, lowerLeft] at this
            omega
          have hi' : i = i' := Fin.ext (by exact_mod_cast hi)
          have hj' : j = j' := Fin.ext (by exact_mod_cast hj)
          cases hi'
          cases hj'
          rfl
      | inr y =>
          rcases y with ⟨i',j'⟩
          exact (bottomEdge_ne_leftEdge _ _ _ _ hxy).elim
  | inr x =>
      rcases x with ⟨i,j⟩
      cases y with
      | inl y =>
          rcases y with ⟨i',j'⟩
          exact (bottomEdge_ne_leftEdge _ _ _ _ hxy.symm).elim
      | inr y =>
          rcases y with ⟨i',j'⟩
          have hxy' : leftEdge (-(k : ℤ) + (i.val : ℤ)) (-(k : ℤ) + (j.val : ℤ)) =
              leftEdge (-(k : ℤ) + (i'.val : ℤ)) (-(k : ℤ) + (j'.val : ℤ)) := hxy
          have h := @leftEdge_injective
            (-(k : ℤ) + (i.val : ℤ), -(k : ℤ) + (j.val : ℤ))
            (-(k : ℤ) + (i'.val : ℤ), -(k : ℤ) + (j'.val : ℤ)) hxy'
          have hi : (i.val : ℤ) = (i'.val : ℤ) := by
            have := congrArg Prod.fst h
            dsimp [stagePrimalLabel, translatedGridPrimalLabel, lowerLeft] at this
            omega
          have hj : (j.val : ℤ) = (j'.val : ℤ) := by
            have := congrArg Prod.snd h
            dsimp [stagePrimalLabel, translatedGridPrimalLabel, lowerLeft] at this
            omega
          have hi' : i = i' := Fin.ext (by exact_mod_cast hi)
          have hj' : j = j' := Fin.ext (by exact_mod_cast hj)
          cases hi'
          cases hj'
          rfl

/-- The exact global edge carrier of stage `k`, as a finset. -/
noncomputable def stageEdges (k : ℕ) : Finset gridGraph.edgeSet :=
  (finite_stagePrimalLabel_carrier k).toFinset

@[simp] lemma mem_stageEdges (k : ℕ) (e : gridGraph.edgeSet) :
    e ∈ stageEdges k ↔ e ∈ Set.range (stagePrimalLabel k) :=
  Set.Finite.mem_toFinset _

/-- Canonical equivalence between local rectangular labels and the subtype of
actual global bonds in the stage carrier. -/
noncomputable def stageLocalEdgeEquiv (k : ℕ) : StageEdge k ≃ ↥(stageEdges k) :=
  (Equiv.ofInjective (stagePrimalLabel k) (stagePrimalLabel_injective k)).trans
    (Equiv.subtypeEquivRight (fun e => (mem_stageEdges k e).symm))

@[simp] lemma stagePrimalLabel_stageLocalEdgeEquiv_symm (k : ℕ)
    (e : ↥(stageEdges k)) :
    stagePrimalLabel k ((stageLocalEdgeEquiv k).symm e) = e.1 := by
  change stagePrimalLabel k
    ((Equiv.ofInjective (stagePrimalLabel k) (stagePrimalLabel_injective k)).symm
      ((Equiv.subtypeEquivRight (fun e => (mem_stageEdges k e).symm)).symm e)) = e.1
  calc
    _ = (((Equiv.subtypeEquivRight (fun e => (mem_stageEdges k e).symm)).symm e :
        Set.range (stagePrimalLabel k)) : gridGraph.edgeSet) :=
      Equiv.apply_ofInjective_symm (stagePrimalLabel_injective k) _
    _ = e.1 := congrArg Subtype.val
      ((Equiv.subtypeEquivRight (fun e => (mem_stageEdges k e).symm)).apply_symm_apply e)

/-- The stage as a genuine finite box on the fixed infinite grid bond type. -/
noncomputable def stageBox (k : ℕ) : FiniteBox gridGraph.edgeSet where
  Vertex := StageVertex k
  edges := stageEdges k
  source e := (rectanglePrimal (stageDim k) (stageDim k)).source
    ((stageLocalEdgeEquiv k).symm e)
  target e := (rectanglePrimal (stageDim k) (stageDim k)).target
    ((stageLocalEdgeEquiv k).symm e)

lemma stageBox_graph (k : ℕ) :
    (stageBox k).graph =
      (rectanglePrimal (stageDim k) (stageDim k)).reindex (stageLocalEdgeEquiv k) :=
  rfl

/-- The explicit rectangular carriers form a `BoxExhaustion`: this uses the
proved carrier nesting and cofinality, not an assertion about finite laws. -/
noncomputable def stageExhaustion : BoxExhaustion gridGraph.edgeSet where
  box := stageBox
  monotone k l hkl := by
    intro e he
    exact (mem_stageEdges l e).2 (stagePrimalLabel_carrier_mono hkl ((mem_stageEdges k e).1 he))
  covers e := by
    obtain ⟨k,hk⟩ := stagePrimalLabel_carrier_cofinal e
    exact ⟨k, (mem_stageEdges k e).2 (hk k (Nat.le_refl k))⟩

@[simp] lemma stageExhaustion_box (k : ℕ) : stageExhaustion.box k = stageBox k := rfl
@[simp] lemma stageExhaustion_edges (k : ℕ) : (stageExhaustion.box k).edges = stageEdges k := rfl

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

local instance boundaryPartitionMeasurableSpaceM8 (V : Type*) : MeasurableSpace (Setoid V) := ⊤

/-- Source map of the exterior-wired dual box on the same global bond labels. -/
noncomputable def stageDualSource (k : ℕ) : (stageBox k).edges → StageFace k :=
  fun e => (repairedPair (stageDim k) (stageDim k)).dualSource
    ((stageLocalEdgeEquiv k).symm e)

/-- Target map of the exterior-wired dual box on the same global bond labels. -/
noncomputable def stageDualTarget (k : ℕ) : (stageBox k).edges → StageFace k :=
  fun e => (repairedPair (stageDim k) (stageDim k)).dualTarget
    ((stageLocalEdgeEquiv k).symm e)

/-- The genuine exterior-wired dual finite box. -/
noncomputable abbrev stageDualBox (k : ℕ) : FiniteBox gridGraph.edgeSet :=
  dualBox (stageBox k) (StageFace k) (stageDualSource k) (stageDualTarget k)

lemma stageDualBox_graph (k : ℕ) :
    (stageDualBox k).graph =
      (repairedPair (stageDim k) (stageDim k)).faceDual.reindex
        (stageLocalEdgeEquiv k) := rfl

@[simp] lemma dualExhaustion_stage_box (k : ℕ) :
    (dualExhaustion stageExhaustion (fun k => StageFace k)
      stageDualSource stageDualTarget).box k = stageDualBox k := rfl

/-- Evaluation of a PMF pushed along an equivalence. -/
lemma pmf_map_equiv_apply {α β : Type*} (P : PMF α) (e : α ≃ β) (b : β) :
    (PMF.map e P) b = P (e.symm b) := by
  classical
  rw [PMF.map_apply]
  rw [tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    have hne : e a ≠ b := by
      intro hab
      apply ha
      apply e.injective
      simpa using hab
    simp [hne.symm]

/-- Pointwise form of the normalized free-primal/exterior-wired-dual identity
on the actual rectangular label type. -/
theorem stage_fkPMF_exterior_apply (k : ℕ) (q p : NNReal)
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) (ω : StageEdge k → Bool) :
    (rectanglePrimal (stageDim k) (stageDim k)).fkPMF hq hp₁.le
        (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary ω =
      stageDualFK k hq (dualParameter_le_one hq hp₁.le)
        (dualConfig (Equiv.refl (StageEdge k)) ω) := by
  have h := congrArg (fun ν : PMF (StageEdge k → Bool) =>
      ν (dualConfig (Equiv.refl (StageEdge k)) ω))
    (stage_fkPMF_exterior_duality k q p hq hp₀ hp₁)
  have h' := (pmf_map_equiv_apply
    ((rectanglePrimal (stageDim k) (stageDim k)).fkPMF hq hp₁.le
      (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary)
    (dualEquiv (Equiv.refl (StageEdge k)))
    (dualConfig (Equiv.refl (StageEdge k)) ω)).symm.trans h
  have hsymm : (dualEquiv (Equiv.refl (StageEdge k))).symm
      (dualConfig (Equiv.refl (StageEdge k)) ω) = ω :=
    (dualEquiv (Equiv.refl (StageEdge k))).symm_apply_apply ω
  rw [hsymm] at h'
  exact h'

/-- Reindexing formula for the free primal rectangle in its global box. -/
lemma stageBox_fkPMF_reindex (k : ℕ) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (ω : (stageBox k).Interior) :
    (stageBox k).graph.fkPMF hq hp
        (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary ω =
      (rectanglePrimal (stageDim k) (stageDim k)).fkPMF hq hp
        (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary
        (fun a => ω (stageLocalEdgeEquiv k a)) := by
  exact FK.Finite.LabelledMultigraph.fkPMF_reindex
    (rectanglePrimal (stageDim k) (stageDim k)) (stageLocalEdgeEquiv k)
    hq hp (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary ω

/-- Reindexing formula for the exterior-wired dual rectangle in its global box. -/
lemma stageDualBox_fkPMF_reindex (k : ℕ) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (ω : (stageDualBox k).Interior) :
    (stageDualBox k).graph.fkPMF hq hp
        (exteriorBoundary (stageDim k) (stageDim k)) ω =
      (repairedPair (stageDim k) (stageDim k)).faceDual.fkPMF hq hp
        (exteriorBoundary (stageDim k) (stageDim k))
        (fun a => ω (stageLocalEdgeEquiv k a)) := by
  exact FK.Finite.LabelledMultigraph.fkPMF_reindex
    (repairedPair (stageDim k) (stageDim k)).faceDual (stageLocalEdgeEquiv k)
    hq hp (exteriorBoundary (stageDim k) (stageDim k)) ω

/-- The exact hypothesis of infinite-volume dual transport, reindexed onto
 actual global grid bonds.  The primal boundary is free and the dual boundary
 is the proved exterior-wired partition; neither is relabelled as arbitrary. -/
theorem stageBox_fkPMF_exterior_duality (k : ℕ) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∀ (_η : (stageBox k).Exterior) (ω : (stageBox k).Interior),
      (stageBox k).graph.fkPMF hq hp₁.le
          (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary ω =
        (stageDualBox k).graph.fkPMF hq (dualParameter_le_one hq hp₁.le)
          (exteriorBoundary (stageDim k) (stageDim k)) (intDual (stageBox k) ω) := by
  intro _η ω
  rw [stageBox_fkPMF_reindex, stageDualBox_fkPMF_reindex]
  let τ : StageEdge k → Bool := fun a => ω (stageLocalEdgeEquiv k a)
  have hcomp : (fun a => intDual (stageBox k) ω (stageLocalEdgeEquiv k a)) =
      dualConfig (Equiv.refl (StageEdge k)) τ := by
    funext a
    rw [intDual_apply]
    rfl
  change (rectanglePrimal (stageDim k) (stageDim k)).fkPMF hq hp₁.le
      (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary
      (fun a => ω (stageLocalEdgeEquiv k a)) =
    stageDualFK k hq (dualParameter_le_one hq hp₁.le)
      (fun a => intDual (stageBox k) ω (stageLocalEdgeEquiv k a))
  have hlocal := stage_fkPMF_exterior_apply k q p hq hp₀ hp₁ τ
  exact hlocal.trans (congrArg (stageDualFK k hq (dualParameter_le_one hq hp₁.le)) hcomp.symm)

end FK.PlaneTopology.GridRectangleDualLimit

namespace FK.PlaneTopology.GridRectangleDualLimit

open Set Filter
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

local instance boundaryPartitionMeasurableSpaceM8' (V : Type*) : MeasurableSpace (Setoid V) := ⊤

/-- **External-boundary weak-limit duality on the actual cofinal rectangles.**
If free-partition primal conditional laws converge at an arbitrary sequence of
global exterior configurations, their complements converge for the genuine
exterior-wired dual rectangles at the complemented exteriors and at the exact
`dualParameter`.  This is a weak-limit identity, not a claim that the finite
laws themselves form a projective family. -/
theorem tendsto_stageDual_conditionalLaw {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (η : ∀ k, (stageExhaustion.box k).Exterior)
    (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hμ : Tendsto (fun k => (stageExhaustion.box k).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) (η k))
      atTop (𝓝 μ)) :
    Tendsto (fun k => (stageDualBox k).conditionalLaw hq
      (dualParameter_le_one hq hp₁.le)
      (fun _ => exteriorBoundary (stageDim k) (stageDim k))
      (extDual (stageExhaustion.box k) (η k))) atTop
      (𝓝 (ProbabilityMeasure.map μ (cfgDual gridGraph.edgeSet))) := by
  exact tendsto_conditionalLaw_cfgDual stageExhaustion (fun k => StageFace k)
    stageDualSource stageDualTarget hq hp₁.le
    (fun k _ => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary)
    (fun _ => measurable_const)
    (fun k _ => exteriorBoundary (stageDim k) (stageDim k))
    (fun _ => measurable_const)
    (fun k => stageBox_fkPMF_exterior_duality k hq hp₀ hp₁) η μ hμ

/-- Closed-finite-volume form of dual transport along `stageExhaustion`. -/
theorem isFKLimit_map_cfgDual_stage {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hμ : IsFKLimit stageExhaustion hq hp₁.le
      (fun k => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) μ) :
    IsFKLimit (dualExhaustion stageExhaustion (fun k => StageFace k)
      stageDualSource stageDualTarget) hq (dualParameter_le_one hq hp₁.le)
      (fun k => exteriorBoundary (stageDim k) (stageDim k))
      (ProbabilityMeasure.map μ (cfgDual gridGraph.edgeSet)) := by
  exact isFKLimit_map_cfgDual stageExhaustion (fun k => StageFace k)
    stageDualSource stageDualTarget hq hp₁.le
    (fun k => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary)
    (fun k _ => exteriorBoundary (stageDim k) (stageDim k))
    (fun _ => measurable_const)
    (fun k => stageBox_fkPMF_exterior_duality k hq hp₀ hp₁) μ hμ

/-- **Dual uniqueness identifies the free-rectangle primal limit, including
its arbitrary-exterior presentation.**  The uniqueness input is exactly strong
uniqueness of the FK-limit class on the constructed dual box exhaustion.  No
uniqueness assertion is made for other primal boundary sequences. -/
theorem eq_map_of_unique_dual_stage_generalExterior {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (η : ∀ k, (stageExhaustion.box k).Exterior)
    (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hμ : Tendsto (fun k => (stageExhaustion.box k).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) (η k))
      atTop (𝓝 μ))
    (ν₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (huniq : ∀ ν : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      ν ∈ FKLimitMeasures (dualExhaustion stageExhaustion (fun k => StageFace k)
        stageDualSource stageDualTarget) hq (dualParameter_le_one hq hp₁.le) → ν = ν₀) :
    μ = ProbabilityMeasure.map ν₀ (cfgDual gridGraph.edgeSet) := by
  exact eq_map_of_unique_dual_generalExterior stageExhaustion (fun k => StageFace k)
    stageDualSource stageDualTarget hq hp₁.le
    (fun k _ => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary)
    (fun _ => measurable_const)
    (fun k _ => exteriorBoundary (stageDim k) (stageDim k))
    (fun _ => measurable_const)
    (fun k => stageBox_fkPMF_exterior_duality k hq hp₀ hp₁)
    η μ hμ ν₀ huniq

/-- Total-family form of the preceding identification.  This accepts strong
uniqueness of `FKFamily` on the constructed dual exhaustion, via its standard
restriction to `FKLimitMeasures`. -/
theorem eq_map_of_unique_dualFamily_stage_generalExterior {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (η : ∀ k, (stageExhaustion.box k).Exterior)
    (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hμ : Tendsto (fun k => (stageExhaustion.box k).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) (η k))
      atTop (𝓝 μ))
    (ν₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hdual : ∀ ν : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      ν ∈ FKFamily (dualExhaustion stageExhaustion (fun k => StageFace k)
        stageDualSource stageDualTarget) hq (dualParameter_le_one hq hp₁.le) → ν = ν₀) :
    μ = ProbabilityMeasure.map ν₀ (cfgDual gridGraph.edgeSet) := by
  apply eq_map_of_unique_dual_stage_generalExterior hq hp₀ hp₁ η μ hμ ν₀
  intro ν hν
  exact hdual ν (mem_fkFamily_of_mem_fkLimit hq (dualParameter_le_one hq hp₁.le)
    (dualExhaustion stageExhaustion (fun k => StageFace k)
      stageDualSource stageDualTarget) hν)

end FK.PlaneTopology.GridRectangleDualLimit

/-! ## Declaration and dependency audit -/

#check FK.PlaneTopology.GridRectangleDualLimit.bottomEdge_injective
#print axioms FK.PlaneTopology.GridRectangleDualLimit.bottomEdge_injective
#check FK.PlaneTopology.GridRectangleDualLimit.leftEdge_injective
#print axioms FK.PlaneTopology.GridRectangleDualLimit.leftEdge_injective
#check FK.PlaneTopology.GridRectangleDualLimit.bottomEdge_ne_leftEdge
#print axioms FK.PlaneTopology.GridRectangleDualLimit.bottomEdge_ne_leftEdge
#check FK.PlaneTopology.GridRectangleDualLimit.stagePrimalLabel_injective
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stagePrimalLabel_injective
#check FK.PlaneTopology.GridRectangleDualLimit.stageEdges
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageEdges
#check FK.PlaneTopology.GridRectangleDualLimit.mem_stageEdges
#print axioms FK.PlaneTopology.GridRectangleDualLimit.mem_stageEdges
#check FK.PlaneTopology.GridRectangleDualLimit.stageLocalEdgeEquiv
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageLocalEdgeEquiv
#check FK.PlaneTopology.GridRectangleDualLimit.stagePrimalLabel_stageLocalEdgeEquiv_symm
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stagePrimalLabel_stageLocalEdgeEquiv_symm
#check FK.PlaneTopology.GridRectangleDualLimit.stageBox
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageBox
#check FK.PlaneTopology.GridRectangleDualLimit.stageBox_graph
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageBox_graph
#check FK.PlaneTopology.GridRectangleDualLimit.stageExhaustion
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageExhaustion
#check FK.PlaneTopology.GridRectangleDualLimit.stageExhaustion_box
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageExhaustion_box
#check FK.PlaneTopology.GridRectangleDualLimit.stageExhaustion_edges
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageExhaustion_edges
#check FK.PlaneTopology.GridRectangleDualLimit.stageDualSource
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageDualSource
#check FK.PlaneTopology.GridRectangleDualLimit.stageDualTarget
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageDualTarget
#check FK.PlaneTopology.GridRectangleDualLimit.stageDualBox
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageDualBox
#check FK.PlaneTopology.GridRectangleDualLimit.stageDualBox_graph
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageDualBox_graph
#check FK.PlaneTopology.GridRectangleDualLimit.dualExhaustion_stage_box
#print axioms FK.PlaneTopology.GridRectangleDualLimit.dualExhaustion_stage_box
#check FK.PlaneTopology.GridRectangleDualLimit.pmf_map_equiv_apply
#print axioms FK.PlaneTopology.GridRectangleDualLimit.pmf_map_equiv_apply
#check FK.PlaneTopology.GridRectangleDualLimit.stage_fkPMF_exterior_apply
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stage_fkPMF_exterior_apply
#check FK.PlaneTopology.GridRectangleDualLimit.stageBox_fkPMF_reindex
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageBox_fkPMF_reindex
#check FK.PlaneTopology.GridRectangleDualLimit.stageDualBox_fkPMF_reindex
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageDualBox_fkPMF_reindex
#check FK.PlaneTopology.GridRectangleDualLimit.stageBox_fkPMF_exterior_duality
#print axioms FK.PlaneTopology.GridRectangleDualLimit.stageBox_fkPMF_exterior_duality
#check FK.PlaneTopology.GridRectangleDualLimit.tendsto_stageDual_conditionalLaw
#print axioms FK.PlaneTopology.GridRectangleDualLimit.tendsto_stageDual_conditionalLaw
#check FK.PlaneTopology.GridRectangleDualLimit.isFKLimit_map_cfgDual_stage
#print axioms FK.PlaneTopology.GridRectangleDualLimit.isFKLimit_map_cfgDual_stage
#check FK.PlaneTopology.GridRectangleDualLimit.eq_map_of_unique_dual_stage_generalExterior
#print axioms FK.PlaneTopology.GridRectangleDualLimit.eq_map_of_unique_dual_stage_generalExterior
#check FK.PlaneTopology.GridRectangleDualLimit.eq_map_of_unique_dualFamily_stage_generalExterior
#print axioms FK.PlaneTopology.GridRectangleDualLimit.eq_map_of_unique_dualFamily_stage_generalExterior
