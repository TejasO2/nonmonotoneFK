import FK.ExteriorMarkov
import FK.StoppedInterior
import FK.DLRInsertionToleranceCore

/-!
# Exact finite-block FK resampling

For a finite labelled multigraph and an arbitrary finite set of edge labels,
this module identifies the conditional law on that set after every other edge
has been exposed.  The boundary partition is arbitrary: in particular, the
calculation is not restricted to free or wired boundary conditions.

The conditional law is normalized actual FK weight, not an independent edge
product.  We also record its exact likelihood-balance identity and a uniform
positive lower bound over all boundary partitions and exterior assignments.
-/

open scoped BigOperators ENNReal NNReal Classical

namespace FK.Finite.BlockResampling

open FK.Finite FK.Finite.LabelledMultigraph FK.FinitePlane

noncomputable section

universe u v

/-- Edge labels in the block being resampled. -/
abbrev Inside {E : Type u} (F : Finset E) := {e // e ∈ F}

/-- Edge labels fixed by the conditioning. -/
abbrev Outside {E : Type u} (F : Finset E) := {e // e ∉ F}

/-- The canonical sum presentation of a finite edge set and its complement. -/
noncomputable def edgeSumEquiv {E : Type u} (F : Finset E) :
    Inside F ⊕ Outside F ≃ E :=
  Equiv.sumCompl (fun e => e ∈ F)

/-- Reindex a configuration on the sum presentation of a block. -/
def toSumConfig {E : Type u} (F : Finset E) (ω : E → Bool) :
    Inside F ⊕ Outside F → Bool :=
  ω ∘ edgeSumEquiv F

/-- Restore a configuration from the sum presentation of a block. -/
def ofSumConfig {E : Type u} (F : Finset E) (ρ : Inside F ⊕ Outside F → Bool) :
    E → Bool :=
  ρ ∘ (edgeSumEquiv F).symm

/-- Configurations are equivalently configurations on the block and its
complement. -/
def configEquiv {E : Type u} (F : Finset E) :
    (E → Bool) ≃ (Inside F ⊕ Outside F → Bool) where
  toFun := toSumConfig F
  invFun := ofSumConfig F
  left_inv ω := by
    funext e
    exact congrArg ω ((edgeSumEquiv F).apply_symm_apply e)
  right_inv ρ := by
    funext a
    exact congrArg ρ ((edgeSumEquiv F).symm_apply_apply a)

@[simp] lemma configEquiv_apply {E : Type u} (F : Finset E) (ω : E → Bool) :
    configEquiv F ω = toSumConfig F ω := rfl

@[simp] lemma configEquiv_symm_apply {E : Type u} (F : Finset E)
    (ρ : Inside F ⊕ Outside F → Bool) :
    (configEquiv F).symm ρ = ofSumConfig F ρ := rfl

@[simp] lemma ofSumConfig_toSumConfig {E : Type u} (F : Finset E) (ω : E → Bool) :
    ofSumConfig F (toSumConfig F ω) = ω :=
  (configEquiv F).symm_apply_apply ω

@[simp] lemma toSumConfig_ofSumConfig {E : Type u} (F : Finset E)
    (ρ : Inside F ⊕ Outside F → Bool) :
    toSumConfig F (ofSumConfig F ρ) = ρ :=
  (configEquiv F).apply_symm_apply ρ

/-- Glue a block configuration to a fixed configuration on its complement. -/
def glue {E : Type u} (F : Finset E) (ξ : Inside F → Bool)
    (η : Outside F → Bool) : E → Bool :=
  ofSumConfig F (FinitePlane.glue ξ η)

@[simp] lemma ofSumConfig_on_edge {E : Type u} (F : Finset E)
    (ρ : Inside F ⊕ Outside F → Bool) (a : Inside F ⊕ Outside F) :
    ofSumConfig F ρ (edgeSumEquiv F a) = ρ a := by
  simp [ofSumConfig]

@[simp] lemma glue_inside {E : Type u} (F : Finset E) (ξ : Inside F → Bool)
    (η : Outside F → Bool) (e : Inside F) :
    glue F ξ η e = ξ e := by
  change ofSumConfig F (FinitePlane.glue ξ η) (edgeSumEquiv F (Sum.inl e)) = ξ e
  rw [ofSumConfig_on_edge]
  rfl

@[simp] lemma glue_outside {E : Type u} (F : Finset E) (ξ : Inside F → Bool)
    (η : Outside F → Bool) (e : Outside F) :
    glue F ξ η e = η e := by
  change ofSumConfig F (FinitePlane.glue ξ η) (edgeSumEquiv F (Sum.inr e)) = η e
  rw [ofSumConfig_on_edge]
  rfl

/-- The configurations with a prescribed assignment off the block. -/
def blockFiber {E : Type u} (F : Finset E) (η : Outside F → Bool) :
    Set (E → Bool) :=
  {ω | ∀ e : Outside F, ω e = η e}

@[simp] lemma glue_mem_blockFiber {E : Type u} (F : Finset E)
    (ξ : Inside F → Bool) (η : Outside F → Bool) :
    glue F ξ η ∈ blockFiber F η := by
  intro e
  exact glue_outside F ξ η e

lemma toSumConfig_preimage_blockFiber {E : Type u} (F : Finset E)
    (η : Outside F → Bool) :
    (configEquiv F).symm ⁻¹' blockFiber F η = exteriorFiber η := by
  ext ρ
  constructor
  · intro hρ e
    have h := hρ e
    change ofSumConfig F ρ (e : E) = η e at h
    have he : (e : E) = edgeSumEquiv F (Sum.inr e) := rfl
    rw [he, ofSumConfig_on_edge] at h
    exact h
  · intro hρ e
    change ofSumConfig F ρ e = η e
    have he : (e : E) = edgeSumEquiv F (Sum.inr e) := rfl
    rw [he, ofSumConfig_on_edge]
    exact hρ e

/-- Actual FK weight after reindexing to the block/complement sum. -/
noncomputable def blockWeight (G : LabelledMultigraph) (F : Finset G.Edge)
    (q p : NNReal) (α : G.BoundaryPartition) :
    (Inside F ⊕ Outside F → Bool) → NNReal :=
  fun ρ => G.fkWeight q p α (ofSumConfig F ρ)

lemma blockWeight_pos (G : LabelledMultigraph) (F : Finset G.Edge)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : G.BoundaryPartition) (ρ : Inside F ⊕ Outside F → Bool) :
    0 < blockWeight G F q p α ρ :=
  G.fkWeight_pos hq hp₀ hp₁ α _

lemma blockWeight_glue (G : LabelledMultigraph) (F : Finset G.Edge)
    (q p : NNReal) (α : G.BoundaryPartition) (ξ : Inside F → Bool)
    (η : Outside F → Bool) :
    blockWeight G F q p α (FinitePlane.glue ξ η) =
      G.fkWeight q p α (glue F ξ η) := rfl

/-- Normalizing actual FK weight on one exterior fibre gives the block
resampling law. -/
noncomputable def blockPMF (G : LabelledMultigraph) (F : Finset G.Edge)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : G.BoundaryPartition) (η : Outside F → Bool) : PMF (Inside F → Bool) :=
  conditionedPMF (blockWeight G F q p α) (blockWeight_pos G F hq hp₀ hp₁ α) η

@[simp] lemma blockPMF_apply (G : LabelledMultigraph) (F : Finset G.Edge)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : G.BoundaryPartition) (η : Outside F → Bool) (ξ : Inside F → Bool) :
    blockPMF G F hq hp₀ hp₁ α η ξ =
      (G.fkWeight q p α (glue F ξ η) : ℝ≥0∞) *
        (∑' ζ : Inside F → Bool,
          (G.fkWeight q p α (glue F ζ η) : ℝ≥0∞))⁻¹ := by
  exact conditionedPMF_apply _ _ _ _

lemma fkPMF_ne_zero (G : LabelledMultigraph) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : G.BoundaryPartition) (ω : G.Configuration) :
    G.fkPMF hq hp₁.le α ω ≠ 0 := by
  rw [LabelledMultigraph.fkPMF_apply]
  exact_mod_cast (div_pos (G.fkWeight_pos hq hp₀ hp₁ α ω)
    (G.partitionFunction_pos hq hp₁.le α)).ne'

/-- Transporting the reindexed normalized FK weight back to the original edge
labels gives the actual FK law, with no change of boundary partition. -/
lemma map_configEquiv_normalized_blockWeight (G : LabelledMultigraph)
    (F : Finset G.Edge) {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p)
    (hp₁ : p < 1) (α : G.BoundaryPartition) :
    PMF.map (configEquiv F).symm
      (normalizedPMF (blockWeight G F q p α) (blockWeight_pos G F hq hp₀ hp₁ α)) =
      G.fkPMF hq hp₁.le α := by
  rw [← normalizedPMF_eq_actual_fkPMF G α hq hp₀ hp₁]
  apply normalizedPMF_map_eq_of_proportional (configEquiv F).symm _ _ 1 zero_lt_one
  intro ρ
  simpa [blockWeight] using
    (plane_fkWeight_eq_actual G α q p (ofSumConfig F ρ))

/-- **Exact finite-block FK conditional law.**  Filtering the actual FK PMF to
an exterior fibre and gluing the resampled block back gives `blockPMF`. -/
theorem map_glue_blockPMF (G : LabelledMultigraph) (F : Finset G.Edge)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : G.BoundaryPartition) (η : Outside F → Bool) :
    PMF.map (fun ξ : Inside F → Bool => glue F ξ η)
        (blockPMF G F hq hp₀ hp₁ α η) =
      (G.fkPMF hq hp₁.le α).filter (blockFiber F η) (by
        refine ⟨glue F (fun _ => false) η, glue_mem_blockFiber F _ η, ?_⟩
        exact (PMF.mem_support_iff _ _).2 (fkPMF_ne_zero G hq hp₀ hp₁ α _)) := by
  classical
  let e := (configEquiv F).symm
  let ν := normalizedPMF (blockWeight G F q p α) (blockWeight_pos G F hq hp₀ hp₁ α)
  have hnorm : PMF.map e ν = G.fkPMF hq hp₁.le α :=
    map_configEquiv_normalized_blockWeight G F hq hp₀ hp₁ α
  have hpre : e ⁻¹' blockFiber F η = exteriorFiber η :=
    toSumConfig_preimage_blockFiber F η
  have hA : ∃ ρ ∈ e ⁻¹' blockFiber F η, ρ ∈ ν.support := by
    rw [hpre]
    exact exteriorFiber_support _ (blockWeight_pos G F hq hp₀ hp₁ α) η
  have hB : ∃ ω ∈ blockFiber F η, ω ∈ (PMF.map e ν).support := by
    rw [hnorm]
    refine ⟨glue F (fun _ => false) η, glue_mem_blockFiber F _ η, ?_⟩
    exact (PMF.mem_support_iff _ _).2 (fkPMF_ne_zero G hq hp₀ hp₁ α _)
  have hB' : ∃ ω ∈ blockFiber F η, ω ∈ (G.fkPMF hq hp₁.le α).support := by
    refine ⟨glue F (fun _ => false) η, glue_mem_blockFiber F _ η, ?_⟩
    exact (PMF.mem_support_iff _ _).2 (fkPMF_ne_zero G hq hp₀ hp₁ α _)
  have hfilter := FK.Exploration.StoppedInterior.map_filter_equiv e ν
    (blockFiber F η) hA hB
  simp only [hpre, hnorm] at hfilter
  calc
    PMF.map (fun ξ : Inside F → Bool => glue F ξ η)
        (blockPMF G F hq hp₀ hp₁ α η) =
        PMF.map e (PMF.map (fun ξ : Inside F → Bool => FinitePlane.glue ξ η)
          (blockPMF G F hq hp₀ hp₁ α η)) := by
            rw [PMF.map_comp]
            rfl
    _ = PMF.map e (ν.filter (exteriorFiber η)
        (exteriorFiber_support _ (blockWeight_pos G F hq hp₀ hp₁ α) η)) := by
          congr 1
          exact map_glue_conditionedPMF _ _ η
    _ = (G.fkPMF hq hp₁.le α).filter (blockFiber F η) hB' := hfilter

/-- Likelihood balance for two block configurations on the same exterior
fibre.  The normalizer is unchanged, so the exact FK weights cross-multiply
the two conditional point masses. -/
theorem weight_mul_blockPMF (G : LabelledMultigraph) (F : Finset G.Edge)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : G.BoundaryPartition) (η : Outside F → Bool)
    (ξ ζ : Inside F → Bool) :
    (G.fkWeight q p α (glue F ζ η) : ℝ≥0∞) *
        blockPMF G F hq hp₀ hp₁ α η ξ =
      (G.fkWeight q p α (glue F ξ η) : ℝ≥0∞) *
        blockPMF G F hq hp₀ hp₁ α η ζ := by
  rw [blockPMF_apply, blockPMF_apply]
  ac_rfl

/-- The unnormalized mass of an exterior fibre under the actual FK law. -/
noncomputable def fiberMass (G : LabelledMultigraph) (F : Finset G.Edge)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (α : G.BoundaryPartition) (η : Outside F → Bool) : ℝ≥0∞ :=
  ∑' ω, (blockFiber F η).indicator (G.fkPMF hq hp α) ω

lemma fiberMass_pos (G : LabelledMultigraph) (F : Finset G.Edge)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : G.BoundaryPartition) (η : Outside F → Bool) :
    0 < fiberMass G F hq hp₁.le α η := by
  apply pos_iff_ne_zero.mpr
  intro hzero
  have hz := (ENNReal.tsum_eq_zero.mp hzero) (glue F (fun _ => false) η)
  rw [Set.indicator_of_mem (glue_mem_blockFiber F _ η)] at hz
  exact fkPMF_ne_zero G hq hp₀ hp₁ α _ hz

lemma fiberMass_ne_top (G : LabelledMultigraph) (F : Finset G.Edge)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (α : G.BoundaryPartition) (η : Outside F → Bool) :
    fiberMass G F hq hp α η ≠ ∞ := by
  simp [fiberMass, tsum_fintype, Set.indicator_apply]
  intro ω
  split_ifs
  · exact PMF.apply_ne_top _ _
  · exact ENNReal.zero_ne_top

lemma glue_injective (G : LabelledMultigraph) (F : Finset G.Edge)
    (η : Outside F → Bool) :
    Function.Injective (fun ξ : Inside F → Bool => glue F ξ η) := by
  intro ξ ζ h
  funext e
  have he := congrFun h (e : G.Edge)
  simpa using he

/-- Joint singleton masses factor exactly into the exterior-fibre mass and
the normalized block law. -/
theorem fiberMass_mul_blockPMF (G : LabelledMultigraph) (F : Finset G.Edge)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : G.BoundaryPartition) (η : Outside F → Bool) (ξ : Inside F → Bool) :
    fiberMass G F hq hp₁.le α η * blockPMF G F hq hp₀ hp₁ α η ξ =
      G.fkPMF hq hp₁.le α (glue F ξ η) := by
  have hmap := congrArg (fun P : PMF G.Configuration => P (glue F ξ η))
    (map_glue_blockPMF G F hq hp₀ hp₁ α η)
  rw [FK.Exploration.Sequential.map_apply_of_injective (glue_injective G F η)] at hmap
  rw [PMF.filter_apply, Set.indicator_of_mem (glue_mem_blockFiber F ξ η)] at hmap
  rw [hmap]
  have h0 : fiberMass G F hq hp₁.le α η ≠ 0 := (fiberMass_pos G F hq hp₀ hp₁ α η).ne'
  have htop := fiberMass_ne_top G F hq hp₁.le α η
  calc
    fiberMass G F hq hp₁.le α η *
        (G.fkPMF hq hp₁.le α (glue F ξ η) *
          (fiberMass G F hq hp₁.le α η)⁻¹) =
        G.fkPMF hq hp₁.le α (glue F ξ η) *
          (fiberMass G F hq hp₁.le α η * (fiberMass G F hq hp₁.le α η)⁻¹) := by
            ac_rfl
    _ = G.fkPMF hq hp₁.le α (glue F ξ η) := by
      rw [ENNReal.mul_inv_cancel h0 htop, mul_one]

lemma blockPMF_ne_zero (G : LabelledMultigraph) (F : Finset G.Edge)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : G.BoundaryPartition) (η : Outside F → Bool) (ξ : Inside F → Bool) :
    blockPMF G F hq hp₀ hp₁ α η ξ ≠ 0 := by
  rw [blockPMF_apply]
  apply mul_ne_zero
  · exact ENNReal.coe_ne_zero.mpr (G.fkWeight_pos hq hp₀ hp₁ α _).ne'
  · exact ENNReal.inv_ne_zero.mpr (tsum_coe_ne_top _)

local instance finiteBoundaryPartition (V : Type*) [Finite V] : Finite (Setoid V) := by
  classical
  apply Finite.of_injective (fun α : Setoid V => α.r)
  intro α β h
  exact Setoid.eq_iff_rel_eq.mpr h

local instance fintypeBoundaryPartition (V : Type*) [Finite V] :
    Fintype (Setoid V) := Fintype.ofFinite _

/-- A uniform positive lower bound for every normalized block point mass.
The minimum ranges over all boundary partitions, exterior assignments, and
block configurations.  It depends on `q` and `p` through the actual FK PMF,
not on a Bernoulli-product approximation. -/
noncomputable def blockFloor (G : LabelledMultigraph) (F : Finset G.Edge)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) : ℝ≥0∞ := by
  classical
  letI : Nonempty G.BoundaryPartition := ⟨G.freeBoundary⟩
  exact Finset.univ.inf' Finset.univ_nonempty
    (fun z : G.BoundaryPartition × ((Outside F → Bool) × (Inside F → Bool)) =>
      blockPMF G F hq hp₀ hp₁ z.1 z.2.1 z.2.2)

lemma blockFloor_pos (G : LabelledMultigraph) (F : Finset G.Edge)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    0 < blockFloor G F hq hp₀ hp₁ := by
  classical
  let _ : Nonempty G.BoundaryPartition := ⟨G.freeBoundary⟩
  unfold blockFloor
  apply (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
  intro z _hz
  exact pos_iff_ne_zero.mpr (blockPMF_ne_zero G F hq hp₀ hp₁ _ _ _)

lemma blockFloor_le (G : LabelledMultigraph) (F : Finset G.Edge)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : G.BoundaryPartition) (η : Outside F → Bool) (ξ : Inside F → Bool) :
    blockFloor G F hq hp₀ hp₁ ≤ blockPMF G F hq hp₀ hp₁ α η ξ := by
  classical
  let _ : Nonempty G.BoundaryPartition := ⟨G.freeBoundary⟩
  unfold blockFloor
  exact Finset.inf'_le _ (Finset.mem_univ (α, (η, ξ)))

/-- Quantitative finite pattern insertion on an exterior fibre: the joint mass
of a prescribed block pattern is at least the uniform conditional floor times
the exterior-fibre mass. -/
theorem fiberMass_mul_blockFloor_le_fkPMF (G : LabelledMultigraph)
    (F : Finset G.Edge) {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p)
    (hp₁ : p < 1) (α : G.BoundaryPartition) (η : Outside F → Bool)
    (ξ : Inside F → Bool) :
    fiberMass G F hq hp₁.le α η * blockFloor G F hq hp₀ hp₁ ≤
      G.fkPMF hq hp₁.le α (glue F ξ η) := by
  rw [← fiberMass_mul_blockPMF G F hq hp₀ hp₁ α η ξ]
  gcongr
  exact blockFloor_le G F hq hp₀ hp₁ α η ξ

/-- The direct product splitting of a configuration into its block and
exterior restrictions. -/
def splitConfigEquiv {E : Type u} (F : Finset E) :
    (E → Bool) ≃ (Inside F → Bool) × (Outside F → Bool) where
  toFun ω := (fun e => ω e, fun e => ω e)
  invFun z := glue F z.1 z.2
  left_inv ω := by
    funext e
    by_cases he : e ∈ F
    · let i : Inside F := ⟨e, he⟩
      change glue F _ _ e = ω e
      rw [show e = (i : E) from rfl, glue_inside]
    · let o : Outside F := ⟨e, he⟩
      change glue F _ _ e = ω e
      rw [show e = (o : E) from rfl, glue_outside]
  right_inv z := by
    apply Prod.ext
    · funext e
      exact glue_inside F z.1 z.2 e
    · funext e
      exact glue_outside F z.1 z.2 e

@[simp] lemma glue_splitConfigEquiv {E : Type u} (F : Finset E) (ω : E → Bool) :
    glue F ((splitConfigEquiv F ω).1) ((splitConfigEquiv F ω).2) = ω :=
  (splitConfigEquiv F).symm_apply_apply ω

/-- The event that the exterior assignment lies in `A` and the block is
exactly `ξ`. -/
def jointEvent {E : Type u} (F : Finset E) (A : Set (Outside F → Bool))
    (ξ : Inside F → Bool) : Set (E → Bool) :=
  (splitConfigEquiv F) ⁻¹' {z | z.2 ∈ A ∧ z.1 = ξ}

/-- FK mass carried by a set of exterior assignments, with no restriction on
the block. -/
noncomputable def exteriorMass (G : LabelledMultigraph) (F : Finset G.Edge)
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (α : G.BoundaryPartition) (A : Set (Outside F → Bool)) : ℝ≥0∞ :=
  ∑' η, A.indicator (fiberMass G F hq hp α) η

/-- **Exterior-event factorization.**  The mass of an arbitrary exterior event
intersected with a prescribed block configuration is the integral, over that
exterior event, of fibre mass times the exact block conditional probability. -/
theorem fkPMF_mass_jointEvent (G : LabelledMultigraph) (F : Finset G.Edge)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : G.BoundaryPartition) (A : Set (Outside F → Bool))
    (ξ : Inside F → Bool) :
    (∑' ω, (jointEvent F A ξ).indicator (G.fkPMF hq hp₁.le α) ω) =
      ∑' η, A.indicator (fun η => fiberMass G F hq hp₁.le α η *
        blockPMF G F hq hp₀ hp₁ α η ξ) η := by
  classical
  rw [tsum_fintype, tsum_fintype]
  let e := splitConfigEquiv F
  calc
    (∑ ω, (jointEvent F A ξ).indicator (G.fkPMF hq hp₁.le α) ω) =
        ∑ z : (Inside F → Bool) × (Outside F → Bool),
          if z.2 ∈ A ∧ z.1 = ξ then G.fkPMF hq hp₁.le α (glue F z.1 z.2) else 0 := by
      apply Fintype.sum_equiv e
      intro ω
      by_cases hω : ω ∈ jointEvent F A ξ
      · have hz : (e ω).2 ∈ A ∧ (e ω).1 = ξ := hω
        rw [Set.indicator_of_mem hω, ite_eq_left hz]
        change G.fkPMF hq hp₁.le α ω =
          G.fkPMF hq hp₁.le α (glue F (e ω).1 (e ω).2)
        rw [show glue F (e ω).1 (e ω).2 = ω from e.symm_apply_apply ω]
      · rw [Set.indicator_of_notMem hω, ite_eq_right]
        intro hz
        exact hω hz
    _ = ∑ η : Outside F → Bool, ∑ ζ : Inside F → Bool,
          if η ∈ A ∧ ζ = ξ then G.fkPMF hq hp₁.le α (glue F ζ η) else 0 :=
      by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = ∑ η, A.indicator (fun η => fiberMass G F hq hp₁.le α η *
        blockPMF G F hq hp₀ hp₁ α η ξ) η := by
      apply Finset.sum_congr rfl
      intro η _hη
      by_cases hη : η ∈ A
      · simp only [hη, true_and, Set.indicator_of_mem]
        rw [Finset.sum_ite_eq' Finset.univ ξ
          (fun ζ => G.fkPMF hq hp₁.le α (glue F ζ η))]
        simp only [Finset.mem_univ, ite_true]
        exact (fiberMass_mul_blockPMF G F hq hp₀ hp₁ α η ξ).symm
      · simp [hη]

/-- Quantitative finite-pattern insertion for an arbitrary exterior event.
The same uniform block floor works simultaneously for every boundary
partition and every exterior configuration in the event. -/
theorem exteriorMass_mul_blockFloor_le_mass_jointEvent
    (G : LabelledMultigraph) (F : Finset G.Edge) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : G.BoundaryPartition) (A : Set (Outside F → Bool))
    (ξ : Inside F → Bool) :
    exteriorMass G F hq hp₁.le α A * blockFloor G F hq hp₀ hp₁ ≤
      ∑' ω, (jointEvent F A ξ).indicator (G.fkPMF hq hp₁.le α) ω := by
  classical
  rw [fkPMF_mass_jointEvent G F hq hp₀ hp₁ α A ξ, exteriorMass,
    ← ENNReal.tsum_mul_right, tsum_fintype, tsum_fintype]
  apply Finset.sum_le_sum
  intro η _hη
  by_cases hη : η ∈ A
  · rw [Set.indicator_of_mem hη, Set.indicator_of_mem hη]
    gcongr
    exact blockFloor_le G F hq hp₀ hp₁ α η ξ
  · simp [hη]

/-- An event depending only on the configuration outside the block. -/
def outsideEvent {E : Type u} (F : Finset E) (A : Set (Outside F → Bool)) :
    Set (E → Bool) :=
  (splitConfigEquiv F) ⁻¹' {z | z.2 ∈ A}

/-- Summing the joint factorization over all block configurations recovers the
exterior-fibre mass. -/
theorem fiberMass_eq_tsum_glue (G : LabelledMultigraph) (F : Finset G.Edge)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : G.BoundaryPartition) (η : Outside F → Bool) :
    fiberMass G F hq hp₁.le α η =
      ∑' ξ : Inside F → Bool, G.fkPMF hq hp₁.le α (glue F ξ η) := by
  calc
    fiberMass G F hq hp₁.le α η = fiberMass G F hq hp₁.le α η * 1 :=
      (mul_one _).symm
    _ = fiberMass G F hq hp₁.le α η *
        ∑' ξ : Inside F → Bool, blockPMF G F hq hp₀ hp₁ α η ξ := by
      rw [PMF.tsum_coe]
    _ = ∑' ξ : Inside F → Bool, fiberMass G F hq hp₁.le α η *
        blockPMF G F hq hp₀ hp₁ α η ξ := ENNReal.tsum_mul_left.symm
    _ = ∑' ξ : Inside F → Bool, G.fkPMF hq hp₁.le α (glue F ξ η) := by
      apply tsum_congr
      intro ξ
      exact fiberMass_mul_blockPMF G F hq hp₀ hp₁ α η ξ

/-- `exteriorMass` is exactly the actual FK mass of the corresponding
unrestricted exterior event. -/
theorem fkPMF_mass_outsideEvent (G : LabelledMultigraph) (F : Finset G.Edge)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : G.BoundaryPartition) (A : Set (Outside F → Bool)) :
    (∑' ω, (outsideEvent F A).indicator (G.fkPMF hq hp₁.le α) ω) =
      exteriorMass G F hq hp₁.le α A := by
  classical
  rw [exteriorMass, tsum_fintype, tsum_fintype]
  let e := splitConfigEquiv F
  calc
    (∑ ω, (outsideEvent F A).indicator (G.fkPMF hq hp₁.le α) ω) =
        ∑ z : (Inside F → Bool) × (Outside F → Bool),
          if z.2 ∈ A then G.fkPMF hq hp₁.le α (glue F z.1 z.2) else 0 := by
      apply Fintype.sum_equiv e
      intro ω
      by_cases hω : ω ∈ outsideEvent F A
      · have hz : (e ω).2 ∈ A := hω
        rw [Set.indicator_of_mem hω, ite_eq_left hz]
        change G.fkPMF hq hp₁.le α ω =
          G.fkPMF hq hp₁.le α (glue F (e ω).1 (e ω).2)
        rw [show glue F (e ω).1 (e ω).2 = ω from e.symm_apply_apply ω]
      · rw [Set.indicator_of_notMem hω, ite_eq_right]
        intro hz
        exact hω hz
    _ = ∑ η : Outside F → Bool, ∑ ζ : Inside F → Bool,
          if η ∈ A then G.fkPMF hq hp₁.le α (glue F ζ η) else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = ∑ η, A.indicator (fiberMass G F hq hp₁.le α) η := by
      apply Finset.sum_congr rfl
      intro η _hη
      by_cases hη : η ∈ A
      · simp only [hη, Set.indicator_of_mem, ite_true]
        simpa only [tsum_fintype] using
          (fiberMass_eq_tsum_glue G F hq hp₀ hp₁ α η).symm
      · simp [hη]

/-- Measure-level quantitative finite-pattern insertion.  Both terms are
actual FK measures: the left event imposes only the exterior condition, while
the right event additionally prescribes the entire block. -/
theorem fkMeasure_outsideEvent_mul_blockFloor_le_jointEvent
    (G : LabelledMultigraph) (F : Finset G.Edge) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : G.BoundaryPartition) (A : Set (Outside F → Bool))
    (ξ : Inside F → Bool) :
    G.fkMeasure hq hp₁.le α (outsideEvent F A) * blockFloor G F hq hp₀ hp₁ ≤
      G.fkMeasure hq hp₁.le α (jointEvent F A ξ) := by
  have hbound := exteriorMass_mul_blockFloor_le_mass_jointEvent
    G F hq hp₀ hp₁ α A ξ
  rw [← fkPMF_mass_outsideEvent G F hq hp₀ hp₁ α A] at hbound
  simpa only [LabelledMultigraph.fkMeasure, PMF.toMeasure_apply_fintype,
    tsum_fintype] using hbound

namespace DLR

open FK.InfiniteVolume MeasureTheory ProbabilityTheory

local instance boundaryPartitionMeasurableSpace (V : Type*) :
    MeasurableSpace (Setoid V) := ⊤

/-- A finite box block, viewed as global edge labels. -/
noncomputable def embeddedPatch {E : Type u} (B : FiniteBox.{u, v} E)
    (F : Finset B.edges) : Finset E :=
  F.image (fun e => (e : E))

@[simp] lemma mem_embeddedPatch {E : Type u} (B : FiniteBox.{u, v} E)
    (F : Finset B.edges) (e : E) :
    e ∈ embeddedPatch B F ↔ ∃ b : B.edges, b.1 = e ∧ b ∈ F := by
  classical
  simp [embeddedPatch, eq_comm]

/-- The global cylinder prescribing a block inside a finite box. -/
def forcedBlock {E : Type u} (B : FiniteBox.{u, v} E) (F : Finset B.edges)
    (ξ : Inside F → Bool) : Set (InfiniteVolume.Configuration E) :=
  {ω | ∀ e : Inside F, ω e.1.1 = ξ e}

/-- The exterior event seen after the box exterior has been fixed.  The block
is set to all-closed in this definition; exterior dependence of the original
event proves that this choice is irrelevant. -/
def localOutsideEvent {E : Type u} (B : FiniteBox.{u, v} E)
    (F : Finset B.edges) (A : Set (InfiniteVolume.Configuration E))
    (η : B.Exterior) : Set (Outside F → Bool) :=
  {ζ | B.glue (η, glue F (fun _ => false) ζ) ∈ A}

lemma localAgreement {E : Type u} (B : FiniteBox.{u, v} E)
    (F : Finset B.edges) {A : Set (InfiniteVolume.Configuration E)}
    (hAdep : DependsOn (· ∈ A) ((embeddedPatch B F : Finset E) : Set E)ᶜ)
    (η : B.Exterior) (ζ : B.Interior) :
    (B.glue (η, ζ) ∈ A) =
      (B.glue (η, glue F (fun _ => false) ((splitConfigEquiv F ζ).2)) ∈ A) := by
  classical
  apply hAdep
  intro e he
  by_cases heB : e ∈ B.edges
  · let b : B.edges := ⟨e, heB⟩
    by_cases heF : b ∈ F
    · have hem : e ∈ embeddedPatch B F := by
        exact (mem_embeddedPatch B F e).2 ⟨b, rfl, heF⟩
      exact (he hem).elim
    · let o : Outside F := ⟨b, heF⟩
      simp only [FiniteBox.glue, dite_eq_left heB]
      change ζ b = glue F (fun _ => false) ((splitConfigEquiv F ζ).2) b
      exact (glue_outside F (fun _ => false) ((splitConfigEquiv F ζ).2) o).symm
  · simp [FiniteBox.glue, heB]

lemma preimage_localOutsideEvent {E : Type u} (B : FiniteBox.{u, v} E)
    (F : Finset B.edges) {A : Set (InfiniteVolume.Configuration E)}
    (hAdep : DependsOn (· ∈ A) ((embeddedPatch B F : Finset E) : Set E)ᶜ)
    (η : B.Exterior) :
    (fun ζ : B.Interior => B.glue (η, ζ)) ⁻¹' A =
      outsideEvent F (localOutsideEvent B F A η) := by
  ext ζ
  change B.glue (η, ζ) ∈ A ↔
    B.glue (η, glue F (fun _ => false) ((splitConfigEquiv F ζ).2)) ∈ A
  rw [localAgreement B F hAdep η ζ]

lemma preimage_localJointEvent {E : Type u} (B : FiniteBox.{u, v} E)
    (F : Finset B.edges) {A : Set (InfiniteVolume.Configuration E)}
    (hAdep : DependsOn (· ∈ A) ((embeddedPatch B F : Finset E) : Set E)ᶜ)
    (η : B.Exterior) (ξ : Inside F → Bool) :
    (fun ζ : B.Interior => B.glue (η, ζ)) ⁻¹' (A ∩ forcedBlock B F ξ) =
      jointEvent F (localOutsideEvent B F A η) ξ := by
  ext ζ
  change (B.glue (η, ζ) ∈ A ∧ ∀ e : Inside F, B.glue (η, ζ) e.1.1 = ξ e) ↔
    (B.glue (η, glue F (fun _ => false) ((splitConfigEquiv F ζ).2)) ∈ A ∧
      (splitConfigEquiv F ζ).1 = ξ)
  rw [localAgreement B F hAdep η ζ]
  constructor
  · rintro ⟨hA, hforce⟩
    refine ⟨hA, ?_⟩
    funext e
    have he := hforce e
    change ζ e.1 = ξ e
    simpa [FiniteBox.glue, e.1.2] using he
  · rintro ⟨hA, hfirst⟩
    refine ⟨hA, ?_⟩
    intro e
    have he := congrFun hfirst e
    change ζ e.1 = ξ e at he
    simpa [FiniteBox.glue, e.1.2] using he

lemma measurableSet_forcedBlock {E : Type u} (B : FiniteBox.{u, v} E)
    (F : Finset B.edges) (ξ : Inside F → Bool) :
    MeasurableSet (forcedBlock B F ξ) := by
  have heq : forcedBlock B F ξ =
      ⋂ e : Inside F, {ω | ω e.1.1 = ξ e} := by
    ext ω
    simp [forcedBlock]
  rw [heq]
  exact MeasurableSet.iInter fun e =>
    (measurable_pi_apply (X := fun _ : E => Bool) e.1.1)
      (measurableSet_singleton (ξ e))

lemma blockFloor_ne_top (G : LabelledMultigraph) (F : Finset G.Edge)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : G.BoundaryPartition) (η : Outside F → Bool) (ξ : Inside F → Bool) :
    blockFloor G F hq hp₀ hp₁ ≠ ∞ :=
  ne_top_of_le_ne_top (PMF.apply_ne_top _ _)
    (blockFloor_le G F hq hp₀ hp₁ α η ξ)

/-- Pointwise conditional finite-pattern estimate for every finite-box
exterior. -/
lemma conditionalLaw_mul_blockFloor_le {E : Type u} (B : FiniteBox.{u, v} E)
    (F : Finset B.edges) {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p)
    (hp₁ : p < 1) (α : B.Exterior → B.BoundaryPartition)
    (η : B.Exterior) {A : Set (InfiniteVolume.Configuration E)}
    (hA : MeasurableSet A)
    (hAdep : DependsOn (· ∈ A) ((embeddedPatch B F : Finset E) : Set E)ᶜ)
    (ξ : Inside F → Bool) :
    (B.conditionalLaw hq hp₁.le α η : Measure (InfiniteVolume.Configuration E)) A *
        blockFloor B.graph F hq hp₀ hp₁ ≤
      (B.conditionalLaw hq hp₁.le α η : Measure (InfiniteVolume.Configuration E))
        (A ∩ forcedBlock B F ξ) := by
  have hOut :
      (B.conditionalLaw hq hp₁.le α η : Measure (InfiniteVolume.Configuration E)) A =
        B.graph.fkMeasure hq hp₁.le (α η)
          (outsideEvent F (localOutsideEvent B F A η)) := by
    change (Measure.map (fun ζ : B.Interior => B.glue (η, ζ))
      (B.graph.fkMeasure hq hp₁.le (α η))) A = _
    rw [Measure.map_apply (B.measurable_glue_const_left η) hA,
      preimage_localOutsideEvent B F hAdep η]
  have hJoint :
      (B.conditionalLaw hq hp₁.le α η : Measure (InfiniteVolume.Configuration E))
          (A ∩ forcedBlock B F ξ) =
        B.graph.fkMeasure hq hp₁.le (α η)
          (jointEvent F (localOutsideEvent B F A η) ξ) := by
    change (Measure.map (fun ζ : B.Interior => B.glue (η, ζ))
      (B.graph.fkMeasure hq hp₁.le (α η))) (A ∩ forcedBlock B F ξ) = _
    rw [Measure.map_apply (B.measurable_glue_const_left η)
      (hA.inter (measurableSet_forcedBlock B F ξ)),
      preimage_localJointEvent B F hAdep η ξ]
  rw [hOut, hJoint]
  exact fkMeasure_outsideEvent_mul_blockFloor_le_jointEvent
    B.graph F hq hp₀ hp₁ (α η) (localOutsideEvent B F A η) ξ

/-- **Quantitative finite-pattern insertion from the actual DLR equation.**
The constant is the uniform block conditional floor.  The event is arbitrary
among measurable events independent of the embedded block coordinates. -/
theorem blockFloor_mul_measure_le_measure_inter_of_isDLR
    {E : Type u} (B : FiniteBox.{u, v} E) (F : Finset B.edges)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : B.Exterior → B.BoundaryPartition) (hα : Measurable α)
    (μ : ProbabilityMeasure (InfiniteVolume.Configuration E))
    (hμ : B.IsDLR hq hp₁.le α hα μ)
    {A : Set (InfiniteVolume.Configuration E)} (hA : MeasurableSet A)
    (hAdep : DependsOn (· ∈ A) ((embeddedPatch B F : Finset E) : Set E)ᶜ)
    (ξ : Inside F → Bool) :
    blockFloor B.graph F hq hp₀ hp₁ *
        (μ : Measure (InfiniteVolume.Configuration E)) A ≤
      (μ : Measure (InfiniteVolume.Configuration E)) (A ∩ forcedBlock B F ξ) := by
  rw [B.apply_of_isDLR hq hp₁.le α hα μ hμ hA,
    B.apply_of_isDLR hq hp₁.le α hα μ hμ
      (hA.inter (measurableSet_forcedBlock B F ξ)),
    ← lintegral_const_mul' (blockFloor B.graph F hq hp₀ hp₁) _
      (blockFloor_ne_top B.graph F hq hp₀ hp₁ (α (B.closedExterior))
        (fun _ => false) ξ)]
  apply lintegral_mono
  intro η
  simpa only [mul_comm] using
    (conditionalLaw_mul_blockFloor_le B F hq hp₀ hp₁ α η hA hAdep ξ)

/-- The quantitative DLR estimate implies positive mass for every prescribed
block pattern on every positive-measure exterior event. -/
theorem measure_pos_inter_forcedBlock_of_isDLR
    {E : Type u} (B : FiniteBox.{u, v} E) (F : Finset B.edges)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (α : B.Exterior → B.BoundaryPartition) (hα : Measurable α)
    (μ : ProbabilityMeasure (InfiniteVolume.Configuration E))
    (hμ : B.IsDLR hq hp₁.le α hα μ)
    {A : Set (InfiniteVolume.Configuration E)} (hA : MeasurableSet A)
    (hAdep : DependsOn (· ∈ A) ((embeddedPatch B F : Finset E) : Set E)ᶜ)
    (ξ : Inside F → Bool) (hApos : 0 < (μ : Measure _) A) :
    0 < (μ : Measure (InfiniteVolume.Configuration E)) (A ∩ forcedBlock B F ξ) := by
  exact lt_of_lt_of_le
    (ENNReal.mul_pos (blockFloor_pos B.graph F hq hp₀ hp₁).ne' hApos.ne')
    (blockFloor_mul_measure_le_measure_inter_of_isDLR
      B F hq hp₀ hp₁ α hα μ hμ hA hAdep ξ)

end DLR

end

end FK.Finite.BlockResampling

-- Axiom audit of the public interface (numbered).
-- 1. Exact transport of normalized FK weight.
#print axioms FK.Finite.BlockResampling.map_configEquiv_normalized_blockWeight
-- 2. Actual FK exterior-fibre filter equals the block resampling law.
#print axioms FK.Finite.BlockResampling.map_glue_blockPMF
-- 3. Exact block likelihood balance.
#print axioms FK.Finite.BlockResampling.weight_mul_blockPMF
-- 4. Exterior-fibre mass times block conditional mass gives joint mass.
#print axioms FK.Finite.BlockResampling.fiberMass_mul_blockPMF
-- 5. Every block conditional point mass is nonzero at interior parameters.
#print axioms FK.Finite.BlockResampling.blockPMF_ne_zero
-- 6. The uniform block floor is positive.
#print axioms FK.Finite.BlockResampling.blockFloor_pos
-- 7. The uniform block floor is below each conditional point mass.
#print axioms FK.Finite.BlockResampling.blockFloor_le
-- 8. Singleton finite-pattern insertion estimate.
#print axioms FK.Finite.BlockResampling.fiberMass_mul_blockFloor_le_fkPMF
-- 9. Exact arbitrary-exterior-event factorization.
#print axioms FK.Finite.BlockResampling.fkPMF_mass_jointEvent
-- 10. Arbitrary-exterior-event finite-pattern insertion estimate.
#print axioms FK.Finite.BlockResampling.exteriorMass_mul_blockFloor_le_mass_jointEvent
-- 11. Fibre mass is the sum of all its block extensions.
#print axioms FK.Finite.BlockResampling.fiberMass_eq_tsum_glue
-- 12. `exteriorMass` agrees with the actual unrestricted exterior-event mass.
#print axioms FK.Finite.BlockResampling.fkPMF_mass_outsideEvent
-- 13. Actual-FK-measure finite-pattern insertion estimate.
#print axioms FK.Finite.BlockResampling.fkMeasure_outsideEvent_mul_blockFloor_le_jointEvent
-- 14. Quantitative finite-pattern insertion for an actual finite-box DLR law.
#print axioms FK.Finite.BlockResampling.DLR.blockFloor_mul_measure_le_measure_inter_of_isDLR
-- 15. Positive-mass corollary for an arbitrary block pattern.
#print axioms FK.Finite.BlockResampling.DLR.measure_pos_inter_forcedBlock_of_isDLR
