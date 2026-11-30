import FK.GridRectangleCofinal
import FK.DualParameterDuality

/-!
# External-configuration FK duality on split rectangles

The interior of the finite box and its exterior labels form an arbitrary
splitting of the actual finite rectangular edge type.  Both boundary
partitions are computed from the exterior configuration.  No DLR or Euler
hypothesis is added at the rectangle instance: Euler's identity is transported
from `rectangleCellularSphere` by edge reindexing.
-/

namespace FK.PlaneTopology.GridRectangleExternal

open scoped Classical BigOperators
open FK.Configuration
open FK.FinitePlane
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.InfiniteVolume
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal

variable {m n : ℕ} {I O : Type} [Fintype I] [Fintype O]

/-- The primal source map after identifying a sum of interior and exterior
labels with the actual rectangular edge type. -/
noncomputable def splitPrimalSource (e : I ⊕ O ≃ Edge m n) : I ⊕ O → Vertex m n :=
  fun a => (rectanglePair m n).source (e a)

/-- The primal target map for the same splitting. -/
noncomputable def splitPrimalTarget (e : I ⊕ O ≃ Edge m n) : I ⊕ O → Vertex m n :=
  fun a => (rectanglePair m n).target (e a)

/-- The label equivalence on the dual side of `planeBox`. -/
noncomputable def splitDualEquiv (e : I ⊕ O ≃ Edge m n) :
    ↥(sumEdges I O) ⊕ O ≃ Edge m n :=
  ((sumEdgesEquiv I O).sumCongr (Equiv.refl O)).symm.trans e

/-- The spherical-dual source map for the split rectangle. -/
noncomputable def splitDualSource (e : I ⊕ O ≃ Edge m n) :
    ↥(sumEdges I O) ⊕ O → Face m n :=
  fun a => (rectanglePair m n).dualSource (splitDualEquiv e a)

/-- The spherical-dual target map for the split rectangle. -/
noncomputable def splitDualTarget (e : I ⊕ O ≃ Edge m n) :
    ↥(sumEdges I O) ⊕ O → Face m n :=
  fun a => (rectanglePair m n).dualTarget (splitDualEquiv e a)

/-- The split ambient primal is just the certified rectangular primal with
reindexed edges. -/
theorem ambientPrimal_eq_reindex (e : I ⊕ O ≃ Edge m n) :
    ambientOfSum (splitPrimalSource e) (splitPrimalTarget e) =
      (rectanglePrimal m n).reindex e.symm := rfl

/-- The split ambient spherical dual is the certified rectangular dual with
reindexed edges. -/
theorem ambientDual_eq_reindex (e : I ⊕ O ≃ Edge m n) :
    ambientOfSum (splitDualSource e) (splitDualTarget e) =
      (rectangleDual m n).reindex (splitDualEquiv e).symm := rfl

/-- **Euler's component identity for every internal/external split of the
actual rectangle.**  Its proof is only label bookkeeping plus the cellular
sphere certificate; the external configuration is arbitrary. -/
theorem rectangleEuler_split (e : I ⊕ O ≃ Edge m n) (ρ : I ⊕ O → Bool) :
    (ambientOfSum (splitDualSource e) (splitDualTarget e)).componentCount
        (ambientOfSum (splitDualSource e) (splitDualTarget e)).freeBoundary
        (dualConfig ((sumEdgesEquiv I O).sumCongr (Equiv.refl O)) ρ) +
      Fintype.card (Vertex m n) =
    (ambientOfSum (splitPrimalSource e) (splitPrimalTarget e)).componentCount
        (ambientOfSum (splitPrimalSource e) (splitPrimalTarget e)).freeBoundary ρ +
      1 + openCard ρ := by
  let eD : I ⊕ O ≃ ↥(sumEdges I O) ⊕ O :=
    (sumEdgesEquiv I O).sumCongr (Equiv.refl O)
  let τ : Edge m n → Bool := fun a => ρ (e.symm a)
  have hdual : (fun a : Edge m n =>
      dualConfig eD ρ ((splitDualEquiv e).symm a)) =
      dualConfig (Equiv.refl (Edge m n)) τ := by
    funext a
    simp [eD, splitDualEquiv, τ, dualConfig]
  have hD :
      (ambientOfSum (splitDualSource e) (splitDualTarget e)).componentCount
          (ambientOfSum (splitDualSource e) (splitDualTarget e)).freeBoundary
          (dualConfig eD ρ) =
        (rectangleDual m n).componentCount (rectangleDual m n).freeBoundary
          (fun a => dualConfig eD ρ ((splitDualEquiv e).symm a)) := by
    change ((rectangleDual m n).reindex (splitDualEquiv e).symm).componentCount
      (rectangleDual m n).freeBoundary (dualConfig eD ρ) = _
    exact FK.Finite.LabelledMultigraph.componentCount_reindex
      (rectangleDual m n) (splitDualEquiv e).symm (dualConfig eD ρ)
  have hP :
      (ambientOfSum (splitPrimalSource e) (splitPrimalTarget e)).componentCount
          (ambientOfSum (splitPrimalSource e) (splitPrimalTarget e)).freeBoundary ρ =
        (rectanglePrimal m n).componentCount (rectanglePrimal m n).freeBoundary τ := by
    change ((rectanglePrimal m n).reindex e.symm).componentCount
      (rectanglePrimal m n).freeBoundary ρ = _
    exact FK.Finite.LabelledMultigraph.componentCount_reindex
      (rectanglePrimal m n) e.symm ρ
  have hO : openCard ρ = openCard τ := by
    exact FK.Finite.LabelledMultigraph.openCard_reindex
      (rectanglePrimal m n) e.symm ρ
  rw [hD, hP, hO, hdual]
  exact componentCount_rectangle m n τ

end FK.PlaneTopology.GridRectangleExternal

#check FK.PlaneTopology.GridRectangleExternal.rectangleEuler_split
#print axioms FK.PlaneTopology.GridRectangleExternal.rectangleEuler_split

namespace FK.PlaneTopology.GridRectangleExternal

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators
open FK.Configuration
open FK.FinitePlane
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.InfiniteVolume
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal

variable {m n : ℕ} {I O : Type} [Fintype I] [Fintype O]

/-- **Normalized FK equation (12) on an actual split rectangle.**  The primal
and spherical-dual boundary setoids are those induced by the genuinely external
`O`-coordinates.  The dual coordinate is the complement of the primal one;
no free-boundary identification is made. -/
theorem rectangle_external_fkPMF_duality (e : I ⊕ O ≃ Edge m n)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∀ (η : (planeBox (V := Vertex m n)
        (splitPrimalSource e) (splitPrimalTarget e)).Exterior)
      (ω : (planeBox (V := Vertex m n)
        (splitPrimalSource e) (splitPrimalTarget e)).Interior),
      (planeBox (V := Vertex m n)
        (splitPrimalSource e) (splitPrimalTarget e)).graph.fkPMF hq hp₁.le
          (primalConvention (V := Vertex m n)
            (splitPrimalSource e) (splitPrimalTarget e)
            (extDual (planeBox (V := Vertex m n)
              (splitPrimalSource e) (splitPrimalTarget e)) η)) ω =
        (dualBox (planeBox (V := Vertex m n)
            (splitPrimalSource e) (splitPrimalTarget e)) (Face m n)
            (fun a => splitDualSource e (Sum.inl a))
            (fun a => splitDualTarget e (Sum.inl a))).graph.fkPMF hq
          (dualParameter_le_one hq hp₁.le)
          (dualConvention (V := Vertex m n)
            (splitPrimalSource e) (splitPrimalTarget e)
            (splitDualSource e) (splitDualTarget e) (Equiv.refl O) η)
          (intDual (planeBox (V := Vertex m n)
            (splitPrimalSource e) (splitPrimalTarget e)) ω) := by
  exact planeBox_pmf_dualParameter
    (splitPrimalSource e) (splitPrimalTarget e)
    (splitDualSource e) (splitDualTarget e) (Equiv.refl O)
    hq hp₀ hp₁ (fun ρ => rectangleEuler_split e ρ)

/-- The split-rectangle equation transports any actual finite-label DLR law to
its complemented dual law.  This is a finite global label space, not an
infinite-volume or projective-family assertion. -/
theorem rectangle_external_isDLR_map_cfgDual (e : I ⊕ O ≃ Edge m n)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (μ : ProbabilityMeasure (Configuration (I ⊕ O)))
    (hμ : (planeBox (V := Vertex m n)
      (splitPrimalSource e) (splitPrimalTarget e)).IsDLR hq hp₁.le
        (primalConvention (V := Vertex m n)
          (splitPrimalSource e) (splitPrimalTarget e))
        (measurable_primalConvention (splitPrimalSource e) (splitPrimalTarget e)) μ) :
    (dualBox (planeBox (V := Vertex m n)
        (splitPrimalSource e) (splitPrimalTarget e)) (Face m n)
        (fun a => splitDualSource e (Sum.inl a))
        (fun a => splitDualTarget e (Sum.inl a))).IsDLR hq
      (dualParameter_le_one hq hp₁.le)
      (dualConvention (V := Vertex m n)
        (splitPrimalSource e) (splitPrimalTarget e)
        (splitDualSource e) (splitDualTarget e) (Equiv.refl O))
      (measurable_dualConvention (splitPrimalSource e) (splitPrimalTarget e)
        (splitDualSource e) (splitDualTarget e) (Equiv.refl O))
      (ProbabilityMeasure.map μ (cfgDual (I ⊕ O))) := by
  exact isDLR_map_cfgDual_equation_twelve
    (splitPrimalSource e) (splitPrimalTarget e)
    (splitDualSource e) (splitDualTarget e) (Equiv.refl O)
    hq hp₀ hp₁ (fun ρ => rectangleEuler_split e ρ)
    (measurable_primalConvention (splitPrimalSource e) (splitPrimalTarget e))
    (measurable_dualConvention (splitPrimalSource e) (splitPrimalTarget e)
      (splitDualSource e) (splitDualTarget e) (Equiv.refl O)) μ hμ

/-- The same normalized external-configuration identity at every cofinal
stage.  The global translation changes the realization, not the finite law. -/
theorem stage_external_fkPMF_duality (k : ℕ) (e : I ⊕ O ≃ StageEdge k)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∀ (η : (planeBox (V := Vertex (stageDim k) (stageDim k))
        (splitPrimalSource e) (splitPrimalTarget e)).Exterior)
      (ω : (planeBox (V := Vertex (stageDim k) (stageDim k))
        (splitPrimalSource e) (splitPrimalTarget e)).Interior),
      (planeBox (V := Vertex (stageDim k) (stageDim k))
        (splitPrimalSource e) (splitPrimalTarget e)).graph.fkPMF hq hp₁.le
          (primalConvention (V := Vertex (stageDim k) (stageDim k))
            (splitPrimalSource e) (splitPrimalTarget e)
            (extDual (planeBox (V := Vertex (stageDim k) (stageDim k))
              (splitPrimalSource e) (splitPrimalTarget e)) η)) ω =
        (dualBox (planeBox (V := Vertex (stageDim k) (stageDim k))
            (splitPrimalSource e) (splitPrimalTarget e))
            (Face (stageDim k) (stageDim k))
            (fun a => splitDualSource e (Sum.inl a))
            (fun a => splitDualTarget e (Sum.inl a))).graph.fkPMF hq
          (dualParameter_le_one hq hp₁.le)
          (dualConvention (V := Vertex (stageDim k) (stageDim k))
            (splitPrimalSource e) (splitPrimalTarget e)
            (splitDualSource e) (splitDualTarget e) (Equiv.refl O) η)
          (intDual (planeBox (V := Vertex (stageDim k) (stageDim k))
            (splitPrimalSource e) (splitPrimalTarget e)) ω) := by
  exact rectangle_external_fkPMF_duality (m := stageDim k) (n := stageDim k)
    e hq hp₀ hp₁

/-- The canonical split with exactly one distinguished interior rectangle
label and every other label genuinely external. -/
noncomputable def oneLabelSplit (m n : ℕ) (a : Edge m n) :
    {x : Edge m n // x = a} ⊕ {x : Edge m n // x ≠ a} ≃ Edge m n :=
  Equiv.sumCompl (fun x => x = a)

/-- The chosen exterior in a one-label split is nonempty: a vertical label is
different from the distinguished bottom horizontal label. -/
theorem oneLabelSplit_exterior_nonempty (m n : ℕ) :
    Nonempty {x : Edge m n // x ≠ Sum.inl (0, 0)} := by
  refine ⟨⟨Sum.inr (0, 0), ?_⟩⟩
  simp

end FK.PlaneTopology.GridRectangleExternal

#check FK.PlaneTopology.GridRectangleExternal.rectangle_external_fkPMF_duality
#print axioms FK.PlaneTopology.GridRectangleExternal.rectangle_external_fkPMF_duality
#check FK.PlaneTopology.GridRectangleExternal.rectangle_external_isDLR_map_cfgDual
#print axioms FK.PlaneTopology.GridRectangleExternal.rectangle_external_isDLR_map_cfgDual
#check FK.PlaneTopology.GridRectangleExternal.stage_external_fkPMF_duality
#print axioms FK.PlaneTopology.GridRectangleExternal.stage_external_fkPMF_duality
#check FK.PlaneTopology.GridRectangleExternal.oneLabelSplit
#print axioms FK.PlaneTopology.GridRectangleExternal.oneLabelSplit
#check FK.PlaneTopology.GridRectangleExternal.oneLabelSplit_exterior_nonempty
#print axioms FK.PlaneTopology.GridRectangleExternal.oneLabelSplit_exterior_nonempty

#check FK.PlaneTopology.GridRectangleExternal.splitPrimalSource
#check FK.PlaneTopology.GridRectangleExternal.splitPrimalTarget
#check FK.PlaneTopology.GridRectangleExternal.splitDualEquiv
#check FK.PlaneTopology.GridRectangleExternal.splitDualSource
#check FK.PlaneTopology.GridRectangleExternal.splitDualTarget
#check FK.PlaneTopology.GridRectangleExternal.ambientPrimal_eq_reindex
#print axioms FK.PlaneTopology.GridRectangleExternal.ambientPrimal_eq_reindex
#check FK.PlaneTopology.GridRectangleExternal.ambientDual_eq_reindex
#print axioms FK.PlaneTopology.GridRectangleExternal.ambientDual_eq_reindex
#print axioms FK.PlaneTopology.GridRectangleExternal.splitPrimalSource
#print axioms FK.PlaneTopology.GridRectangleExternal.splitPrimalTarget
#print axioms FK.PlaneTopology.GridRectangleExternal.splitDualEquiv
#print axioms FK.PlaneTopology.GridRectangleExternal.splitDualSource
#print axioms FK.PlaneTopology.GridRectangleExternal.splitDualTarget
