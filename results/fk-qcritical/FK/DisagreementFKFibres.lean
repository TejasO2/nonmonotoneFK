import FK.DisagreementClusters
import FK.CyclicLiteralUpper
import FK.MarkovFactorization
import FK.RegionSeal

/-!
# Actual finite FK fibre interchange and an unsealed counterexample

For a finite labelled multigraph `G` and a vertex region `U`, this module
samples independently from the actual ambient FK conditional laws on two fixed
exterior configurations.  Their interiors are exchanged by
`FKLimit.JointStoppedKernel.swapInside` on the internal labels.

If both exteriors are sealed and both boundary setoids are trivial on `U`, the
two fibre laws are the same free region FK law.  Hence the independent fibre
product is invariant under the regional interchange.  The Boolean join of the
two lower configurations supplies a genuine ordered upper configuration.

The last part computes an unsealed free-triangle example at `q = p = 1/2`.
One exterior configuration opens the two-edge bypass and the other closes it.
The actual normalized paired masses before and after interchange are `1/6` and
`1/3`.  Thus sealing (or another identification of the conditional interior
laws) is not removable from the positive statement.

This is a finite conditional-fibre result.  It does not prove interchange for
an arbitrary infinite-volume coupling, and it does not derive equality of the
full lower marginals.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FK.Disagreement.FiniteFibre

open FK FK.Finite FK.Finite.LabelledMultigraph
open FK.Finite.MarkovFactorization FK.FinitePlane FK.RegionSeal
open FKLimit.JointStoppedKernel

universe u

variable {G : LabelledMultigraph} (U : Set G.Vertex) [DecidablePred (· ∈ U)]

/-- Interiors exchanged by the regional interchange. -/
abbrev InteriorPair := (Internal G U → Bool) × (Internal G U → Bool)

/-- Exchanging the two interiors is an involutive equivalence. -/
noncomputable def interiorSwap : InteriorPair (G := G) U ≃ InteriorPair (G := G) U :=
  Equiv.prodComm _ _

/-- The independent product of the two actual ambient FK exterior fibres. -/
noncomputable def pairLaw (α α' : G.BoundaryPartition)
    (ζ ζ' : External G U → Bool) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) : PMF (InteriorPair (G := G) U) :=
  independentProd (fiberPMF G U α ζ hq hp₀ hp₁)
    (fiberPMF G U α' ζ' hq hp₀ hp₁)

/-- **Sealed FK fibre product is regionally exchangeable.**  No equality of
boundary setoids or exterior configurations is assumed. -/
theorem map_interiorSwap_pairLaw (α α' : G.BoundaryPartition)
    (ζ ζ' : External G U → Bool)
    (hwire : ∀ v : G.Vertex, v ∈ U → ∀ w : G.Vertex, α.r v w → v = w)
    (hwire' : ∀ v : G.Vertex, v ∈ U → ∀ w : G.Vertex, α'.r v w → v = w)
    (hseal : ∀ o : External G U, ζ o = true →
      G.source o.1 ∉ U ∧ G.target o.1 ∉ U)
    (hseal' : ∀ o : External G U, ζ' o = true →
      G.source o.1 ∉ U ∧ G.target o.1 ∉ U)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    (pairLaw U α α' ζ ζ' hq hp₀ hp₁).map (interiorSwap U) =
      pairLaw U α α' ζ ζ' hq hp₀ hp₁ := by
  have hfibre : fiberPMF G U α ζ hq hp₀ hp₁ =
      fiberPMF G U α' ζ' hq hp₀ hp₁ :=
    fiberPMF_eq_of_sealed α α' ζ ζ' hwire hwire' hseal hseal' hq hp₀ hp₁
  apply PMF.ext
  rintro ⟨a, b⟩
  rw [pmf_map_equiv_apply]
  change fiberPMF G U α ζ hq hp₀ hp₁ b * fiberPMF G U α' ζ' hq hp₀ hp₁ a =
    fiberPMF G U α ζ hq hp₀ hp₁ a * fiberPMF G U α' ζ' hq hp₀ hp₁ b
  rw [hfibre]
  exact mul_comm _ _

/-- Internal labels of the vertex region. -/
def regionLabels : Finset G.Edge := Finset.univ.filter (IsInternal G U)

@[simp] lemma mem_regionLabels (e : G.Edge) :
    e ∈ regionLabels (G := G) U ↔ IsInternal G U e := by
  simp [regionLabels]

/-- Exchange one interior while retaining its own exterior. -/
lemma exchangeInside_regionLabels_glue (a b : Internal G U → Bool)
    (ζ ζ' : External G U → Bool) :
    exchangeInside (regionLabels (G := G) U) (glueExt G U a ζ) (glueExt G U b ζ') =
      glueExt G U b ζ := by
  funext e
  by_cases h : IsInternal G U e
  · rw [exchangeInside_apply_of_mem ((mem_regionLabels U e).2 h),
      glueExt_of_internal G U b ζ' e h, glueExt_of_internal G U b ζ e h]
  · rw [exchangeInside_apply_of_not_mem (fun he => h ((mem_regionLabels U e).1 he)),
      glueExt_of_external G U a ζ e h, glueExt_of_external G U b ζ e h]

/-- Read the two full configurations and their Boolean-join upper
configuration from the interior pair. -/
def pairReadout (ζ ζ' : External G U → Bool) (z : InteriorPair (G := G) U) :
    Triple G.Edge :=
  (glueExt G U z.1 ζ, glueExt G U z.2 ζ',
    fun e => glueExt G U z.1 ζ e || glueExt G U z.2 ζ' e)

/-- The independent sealed-fibre product with its Boolean-join upper sample. -/
noncomputable def jointLaw (α α' : G.BoundaryPartition)
    (ζ ζ' : External G U → Bool) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) : PMF (Triple G.Edge) :=
  (pairLaw U α α' ζ ζ' hq hp₀ hp₁).map (pairReadout U ζ ζ')

/-- The join is commutative, independently of the two different exteriors. -/
lemma join_interiorSwap (a b : Internal G U → Bool) (ζ ζ' : External G U → Bool) :
    (fun e => glueExt G U b ζ e || glueExt G U a ζ' e) =
      (fun e => glueExt G U a ζ e || glueExt G U b ζ' e) := by
  funext e
  by_cases h : IsInternal G U e
  · rw [glueExt_of_internal G U b ζ e h, glueExt_of_internal G U a ζ' e h,
      glueExt_of_internal G U a ζ e h, glueExt_of_internal G U b ζ' e h]
    exact Bool.or_comm _ _
  · rw [glueExt_of_external G U b ζ e h, glueExt_of_external G U a ζ' e h,
      glueExt_of_external G U a ζ e h, glueExt_of_external G U b ζ' e h]

/-- Interior exchange is exactly the public regional interchange after reading
out the full ordered triple. -/
lemma pairReadout_interiorSwap (ζ ζ' : External G U → Bool)
    (z : InteriorPair (G := G) U) :
    pairReadout U ζ ζ' (interiorSwap U z) =
      swapInside (regionLabels (G := G) U) (pairReadout U ζ ζ' z) := by
  apply Prod.ext
  · exact (exchangeInside_regionLabels_glue U z.1 z.2 ζ ζ').symm
  · apply Prod.ext
    · exact (exchangeInside_regionLabels_glue U z.2 z.1 ζ' ζ).symm
    · exact join_interiorSwap U z.1 z.2 ζ ζ'

/-- Reading out the interiors is injective when both exteriors are fixed. -/
lemma pairReadout_injective (ζ ζ' : External G U → Bool) :
    Function.Injective (pairReadout (G := G) U ζ ζ') := by
  intro x y h
  apply Prod.ext
  · have hi := congrArg (fun t : Triple G.Edge => restrictI G U t.1) h
    simpa only [pairReadout, restrictI_glueExt] using hi
  · have hi := congrArg (fun t : Triple G.Edge => restrictI G U t.2.1) h
    simpa only [pairReadout, restrictI_glueExt] using hi

/-- Before using any seal, interchange on the ordered triple is readout of
interior interchange on the two actual FK exterior fibres. -/
lemma map_swapInside_jointLaw_eq_readout_map
    (α α' : G.BoundaryPartition) (ζ ζ' : External G U → Bool)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    (jointLaw U α α' ζ ζ' hq hp₀ hp₁).map (swapInside (regionLabels (G := G) U)) =
      ((pairLaw U α α' ζ ζ' hq hp₀ hp₁).map (interiorSwap U)).map
        (pairReadout U ζ ζ') := by
  unfold jointLaw
  rw [PMF.map_comp]
  have hcomp : swapInside (regionLabels (G := G) U) ∘ pairReadout U ζ ζ' =
      pairReadout U ζ ζ' ∘ interiorSwap U := by
    funext z
    exact (pairReadout_interiorSwap U ζ ζ' z).symm
  rw [hcomp, ← PMF.map_comp]

/-- **Measure rigidity at the level of the actual ordered triple law.** -/
theorem map_swapInside_jointLaw (α α' : G.BoundaryPartition)
    (ζ ζ' : External G U → Bool)
    (hwire : ∀ v : G.Vertex, v ∈ U → ∀ w : G.Vertex, α.r v w → v = w)
    (hwire' : ∀ v : G.Vertex, v ∈ U → ∀ w : G.Vertex, α'.r v w → v = w)
    (hseal : ∀ o : External G U, ζ o = true →
      G.source o.1 ∉ U ∧ G.target o.1 ∉ U)
    (hseal' : ∀ o : External G U, ζ' o = true →
      G.source o.1 ∉ U ∧ G.target o.1 ∉ U)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    (jointLaw U α α' ζ ζ' hq hp₀ hp₁).map (swapInside (regionLabels (G := G) U)) =
      jointLaw U α α' ζ ζ' hq hp₀ hp₁ := by
  unfold jointLaw
  rw [PMF.map_comp]
  have hcomp : swapInside (regionLabels (G := G) U) ∘ pairReadout U ζ ζ' =
      pairReadout U ζ ζ' ∘ interiorSwap U := by
    funext z
    exact (pairReadout_interiorSwap U ζ ζ' z).symm
  rw [hcomp, ← PMF.map_comp, map_interiorSwap_pairLaw U α α' ζ ζ'
    hwire hwire' hseal hseal' hq hp₀ hp₁]

/-- The same ordered triple as a probability measure. -/
noncomputable def jointProbabilityLaw (α α' : G.BoundaryPartition)
    (ζ ζ' : External G U → Bool) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) : ProbabilityMeasure (Triple G.Edge) :=
  ⟨(jointLaw U α α' ζ ζ' hq hp₀ hp₁).toMeasure, inferInstance⟩

/-- Measure-preserving form of sealed FK regional interchange. -/
theorem measurePreserving_swapInside_jointProbabilityLaw
    (α α' : G.BoundaryPartition) (ζ ζ' : External G U → Bool)
    (hwire : ∀ v : G.Vertex, v ∈ U → ∀ w : G.Vertex, α.r v w → v = w)
    (hwire' : ∀ v : G.Vertex, v ∈ U → ∀ w : G.Vertex, α'.r v w → v = w)
    (hseal : ∀ o : External G U, ζ o = true →
      G.source o.1 ∉ U ∧ G.target o.1 ∉ U)
    (hseal' : ∀ o : External G U, ζ' o = true →
      G.source o.1 ∉ U ∧ G.target o.1 ∉ U)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    MeasurePreserving (swapInside (regionLabels (G := G) U))
      (jointProbabilityLaw U α α' ζ ζ' hq hp₀ hp₁ : Measure (Triple G.Edge))
      (jointProbabilityLaw U α α' ζ ζ' hq hp₀ hp₁ : Measure (Triple G.Edge)) := by
  refine ⟨measurable_of_finite _, ?_⟩
  change Measure.map (swapInside (regionLabels (G := G) U))
    (jointLaw U α α' ζ ζ' hq hp₀ hp₁).toMeasure =
      (jointLaw U α α' ζ ζ' hq hp₀ hp₁).toMeasure
  rw [PMF.toMeasure_map _ _ (measurable_of_finite _),
    map_swapInside_jointLaw U α α' ζ ζ' hwire hwire' hseal hseal' hq hp₀ hp₁]

/-- Consequently the two candidates have the same mass on every event supported
on the exchanged internal labels, despite their different global exteriors. -/
theorem measureReal_second_eq_first_of_sealed
    (α α' : G.BoundaryPartition) (ζ ζ' : External G U → Bool)
    (hwire : ∀ v : G.Vertex, v ∈ U → ∀ w : G.Vertex, α.r v w → v = w)
    (hwire' : ∀ v : G.Vertex, v ∈ U → ∀ w : G.Vertex, α'.r v w → v = w)
    (hseal : ∀ o : External G U, ζ o = true →
      G.source o.1 ∉ U ∧ G.target o.1 ∉ U)
    (hseal' : ∀ o : External G U, ζ' o = true →
      G.source o.1 ∉ U ∧ G.target o.1 ∉ U)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    {A : Set G.Configuration} (hAR : FKLimit.DependsOnCoordinates A (regionLabels U))
    (hA : MeasurableSet A) :
    (jointProbabilityLaw U α α' ζ ζ' hq hp₀ hp₁ : Measure (Triple G.Edge)).real
        (secondEvent A) =
      (jointProbabilityLaw U α α' ζ ζ' hq hp₀ hp₁ : Measure (Triple G.Edge)).real
        (firstEvent A) :=
  measureReal_second_eq_first_of_measurePreserving_swapInside
    (jointProbabilityLaw U α α' ζ ζ' hq hp₀ hp₁)
    (measurePreserving_swapInside_jointProbabilityLaw U α α' ζ ζ'
      hwire hwire' hseal hseal' hq hp₀ hp₁) hAR hA

/-! ## An exact unsealed free-triangle obstruction -/

namespace TriangleObstruction

open FK.CyclicLiteralUpper

/-- The two endpoints of the direct edge are the region. -/
def region : Set (Fin 3) := {0, 1}

abbrev Interior := Internal tri region
abbrev Exterior := External tri region

/-- The unique internal label, namely `0 = 01`. -/
def i0 : Interior := ⟨0, by simp [IsInternal, region, tri]⟩

lemma internal_eq_i0 (i : Interior) : i = i0 := by
  apply Subtype.ext
  rcases i with ⟨e, he⟩
  fin_cases e
  · rfl
  · simp [IsInternal, region, tri] at he
  · simp [IsInternal, region, tri] at he

/-- Reindex the one-bit interior configuration space by its value on `01`. -/
def insideEquiv : (Interior → Bool) ≃ Bool where
  toFun ω := ω i0
  invFun b := fun _ => b
  left_inv ω := by
    funext i
    rw [internal_eq_i0 i]
  right_inv _ := rfl

@[simp] lemma insideEquiv_symm_apply (b : Bool) :
    insideEquiv.symm b = (fun _ => b) := rfl

/-- Constant configurations on the unique internal label. -/
def inside (b : Bool) : Interior → Bool := fun _ => b

/-- Configurations on the two exterior labels `1 = 02` and `2 = 12`.
The value at the impossible external label `0` is irrelevant. -/
def outside (b c : Bool) : Exterior → Bool := fun o =>
  if o.1 = 1 then b else if o.1 = 2 then c else false

/-- The open two-edge bypass and the completely closed exterior. -/
def bypass : Exterior → Bool := outside true true
def noBypass : Exterior → Bool := outside false false

/-- Gluing the three bits recovers the public triangle configuration. -/
lemma glue_inside_outside (a b c : Bool) :
    glueExt tri region (inside a) (outside b c) = cfg a b c := by
  funext e
  fin_cases e <;>
    simp [glueExt, IsInternal, region, tri, inside, outside, cfg]

/-- Both internal states have weight `1/16` when the exterior bypass is open:
the three triangle vertices are connected either way. -/
lemma weight_bypass (a : Bool) :
    tri.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal) tri.freeBoundary
      (glueExt tri region (inside a) bypass) = 1 / 16 := by
  rw [show bypass = outside true true from rfl, glue_inside_outside,
    FK.CyclicLiteralUpper.fkWeight_cfg]
  cases a <;> norm_num

/-- With closed exterior and open direct edge there are two components. -/
lemma weight_noBypass_true :
    tri.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal) tri.freeBoundary
      (glueExt tri region (inside true) noBypass) = 1 / 32 := by
  rw [show noBypass = outside false false from rfl, glue_inside_outside,
    FK.CyclicLiteralUpper.fkWeight_cfg]
  norm_num

/-- With every edge closed there are three components. -/
lemma weight_noBypass_false :
    tri.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal) tri.freeBoundary
      (glueExt tri region (inside false) noBypass) = 1 / 64 := by
  rw [show noBypass = outside false false from rfl, glue_inside_outside,
    FK.CyclicLiteralUpper.fkWeight_cfg]
  norm_num

/-- The normalizing sum of the actual open-bypass FK exterior fibre. -/
lemma normalizer_bypass :
    (∑' ω : Interior → Bool,
      (tri.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal) tri.freeBoundary
        (glueExt tri region ω bypass) : ℝ≥0∞)) = 1 / 8 := by
  rw [tsum_fintype, ← Equiv.sum_comp insideEquiv.symm
    (fun ω : Interior → Bool =>
      (tri.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal) tri.freeBoundary
        (glueExt tri region ω bypass) : ℝ≥0∞))]
  simp only [Fintype.sum_bool, insideEquiv_symm_apply]
  change ((tri.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal) tri.freeBoundary
      (glueExt tri region (inside true) bypass) : NNReal) : ℝ≥0∞) +
    ((tri.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal) tri.freeBoundary
      (glueExt tri region (inside false) bypass) : NNReal) : ℝ≥0∞) = 1 / 8
  rw [weight_bypass, weight_bypass]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_add, ENNReal.toReal_div]

/-- The normalizing sum of the actual closed-exterior FK exterior fibre. -/
lemma normalizer_noBypass :
    (∑' ω : Interior → Bool,
      (tri.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal) tri.freeBoundary
        (glueExt tri region ω noBypass) : ℝ≥0∞)) = 3 / 64 := by
  rw [tsum_fintype, ← Equiv.sum_comp insideEquiv.symm
    (fun ω : Interior → Bool =>
      (tri.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal) tri.freeBoundary
        (glueExt tri region ω noBypass) : ℝ≥0∞))]
  simp only [Fintype.sum_bool, insideEquiv_symm_apply]
  change ((tri.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal) tri.freeBoundary
      (glueExt tri region (inside true) noBypass) : NNReal) : ℝ≥0∞) +
    ((tri.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal) tri.freeBoundary
      (glueExt tri region (inside false) noBypass) : NNReal) : ℝ≥0∞) = 3 / 64
  rw [weight_noBypass_true, weight_noBypass_false]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_add, ENNReal.toReal_div]

abbrev hq : (0 : NNReal) < 1 / 2 := by norm_num
abbrev hp₀ : (0 : NNReal) < 1 / 2 := by norm_num
abbrev hp₁ : (1 / 2 : NNReal) < 1 := by norm_num

/-- An actual free-triangle FK exterior fibre. -/
noncomputable abbrev fibre (ζ : Exterior → Bool) : PMF (Interior → Bool) :=
  fiberPMF tri region tri.freeBoundary ζ hq hp₀ hp₁

/-- Point-mass formula for the actual exterior fibre, including its exact
FK normalizer. -/
lemma fibre_apply (ζ : Exterior → Bool) (ω : Interior → Bool) :
    fibre ζ ω =
      ((tri.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal) tri.freeBoundary
        (glueExt tri region ω ζ) : NNReal) : ℝ≥0∞) *
      (∑' ξ : Interior → Bool,
        (tri.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal) tri.freeBoundary
          (glueExt tri region ξ ζ) : ℝ≥0∞))⁻¹ := by
  exact normalizedPMF_apply
    (fun ξ : Interior → Bool => tri.fkWeight (1 / 2 : NNReal) (1 / 2 : NNReal)
      tri.freeBoundary (glueExt tri region ξ ζ))
    (fun ξ => tri.fkWeight_pos hq hp₀ hp₁ tri.freeBoundary
      (glueExt tri region ξ ζ)) ω

/-- The open-bypass conditional interior law is uniform on the direct bit. -/
lemma fibre_bypass (a : Bool) : fibre bypass (inside a) = 1 / 2 := by
  rw [fibre_apply, normalizer_bypass, weight_bypass]
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (by finiteness) (ENNReal.inv_ne_top.mpr (by norm_num)))
    (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div]

/-- With no bypass, the open direct bit has conditional mass `2/3`. -/
lemma fibre_noBypass_true : fibre noBypass (inside true) = 2 / 3 := by
  rw [fibre_apply, normalizer_noBypass, weight_noBypass_true]
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (by finiteness) (ENNReal.inv_ne_top.mpr (by norm_num)))
    (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div]

/-- With no bypass, the closed direct bit has conditional mass `1/3`. -/
lemma fibre_noBypass_false : fibre noBypass (inside false) = 1 / 3 := by
  rw [fibre_apply, normalizer_noBypass, weight_noBypass_false]
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (by finiteness) (ENNReal.inv_ne_top.mpr (by norm_num)))
    (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div]

/-- The independent product of the two different actual FK exterior fibres. -/
noncomputable abbrev paired : PMF (InteriorPair (G := tri) region) :=
  pairLaw region tri.freeBoundary tri.freeBoundary bypass noBypass hq hp₀ hp₁

/-- Before interchange, `(open, closed)` has actual paired mass `1/6`. -/
lemma paired_open_closed : paired (inside true, inside false) = 1 / 6 := by
  change fibre bypass (inside true) * fibre noBypass (inside false) = 1 / 6
  rw [fibre_bypass, fibre_noBypass_false]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

/-- After interchange, the inverse image point `(closed, open)` has
actual paired mass `1/3`. -/
lemma paired_map_interiorSwap_open_closed :
    paired.map (interiorSwap (G := tri) region) (inside true, inside false) = 1 / 3 := by
  rw [pmf_map_equiv_apply]
  change paired (inside false, inside true) = 1 / 3
  change fibre bypass (inside false) * fibre noBypass (inside true) = 1 / 3
  rw [fibre_bypass, fibre_noBypass_true]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

/-- **Normalized conditional FK interchange fails without the seal.** -/
theorem paired_map_interiorSwap_ne :
    paired.map (interiorSwap (G := tri) region) ≠ paired := by
  intro h
  have hpoint := congrArg (fun P : PMF (InteriorPair (G := tri) region) =>
    P (inside true, inside false)) h
  rw [paired_map_interiorSwap_open_closed, paired_open_closed] at hpoint
  have hreal := congrArg ENNReal.toReal hpoint
  norm_num [ENNReal.toReal_div] at hreal

/-- The full ordered triple sampled from these two actual FK exterior fibres. -/
noncomputable abbrev jointPaired : PMF (Triple tri.Edge) :=
  jointLaw region tri.freeBoundary tri.freeBoundary bypass noBypass hq hp₀ hp₁

/-- The distinguished interior point before interchange. -/
def witness : InteriorPair (G := tri) region := (inside true, inside false)

/-- Exact mass at the corresponding full ordered-triple point. -/
lemma jointPaired_witness :
    jointPaired (pairReadout (G := tri) region bypass noBypass witness) = 1 / 6 := by
  change (paired.map (pairReadout (G := tri) region bypass noBypass))
    (pairReadout (G := tri) region bypass noBypass witness) = 1 / 6
  rw [FK.Exploration.Sequential.map_apply_of_injective
    (pairReadout_injective (G := tri) region bypass noBypass)]
  exact paired_open_closed

/-- Exact mass at that same ordered-triple point after `swapInside`. -/
lemma jointPaired_map_swapInside_witness :
    jointPaired.map (swapInside (regionLabels (G := tri) region))
      (pairReadout (G := tri) region bypass noBypass witness) = 1 / 3 := by
  rw [map_swapInside_jointLaw_eq_readout_map]
  rw [FK.Exploration.Sequential.map_apply_of_injective
    (pairReadout_injective (G := tri) region bypass noBypass)
    (paired.map (interiorSwap (G := tri) region)) witness]
  exact paired_map_interiorSwap_open_closed

/-- The public regional interchange does not preserve the actual unsealed
free-FK ordered triple.  The obstruction is exactly the unequal conditional
interior laws `{1/2,1/2}` and `{2/3,1/3}` on the two exterior fibres. -/
theorem jointPaired_map_swapInside_ne :
    jointPaired.map (swapInside (regionLabels (G := tri) region)) ≠ jointPaired := by
  intro h
  have hpoint := congrArg (fun P : PMF (Triple tri.Edge) =>
    P (pairReadout (G := tri) region bypass noBypass witness)) h
  rw [jointPaired_map_swapInside_witness, jointPaired_witness] at hpoint
  have hreal := congrArg ENNReal.toReal hpoint
  norm_num [ENNReal.toReal_div] at hreal

end TriangleObstruction

end FK.Disagreement.FiniteFibre

#print axioms FK.Disagreement.FiniteFibre.map_interiorSwap_pairLaw
#print axioms FK.Disagreement.FiniteFibre.pairReadout_interiorSwap
#print axioms FK.Disagreement.FiniteFibre.map_swapInside_jointLaw_eq_readout_map
#print axioms FK.Disagreement.FiniteFibre.map_swapInside_jointLaw
#print axioms FK.Disagreement.FiniteFibre.measurePreserving_swapInside_jointProbabilityLaw
#print axioms FK.Disagreement.FiniteFibre.measureReal_second_eq_first_of_sealed
#print axioms FK.Disagreement.FiniteFibre.TriangleObstruction.weight_bypass
#print axioms FK.Disagreement.FiniteFibre.TriangleObstruction.normalizer_bypass
#print axioms FK.Disagreement.FiniteFibre.TriangleObstruction.normalizer_noBypass
#print axioms FK.Disagreement.FiniteFibre.TriangleObstruction.fibre_bypass
#print axioms FK.Disagreement.FiniteFibre.TriangleObstruction.fibre_noBypass_true
#print axioms FK.Disagreement.FiniteFibre.TriangleObstruction.fibre_noBypass_false
#print axioms FK.Disagreement.FiniteFibre.TriangleObstruction.paired_map_interiorSwap_ne
#print axioms FK.Disagreement.FiniteFibre.TriangleObstruction.jointPaired_map_swapInside_ne
