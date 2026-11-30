import FK.GridRectangleCellRepair

/-!
# Cofinal translated rectangular embeddings

The imported origin-anchored rectangles are now translated to arbitrary
lower-left corners.  The stage `k` has lower-left corner `(-k,-k)` and `2k+1` cells on
each side.  Its primal vertices therefore include the whole vertex square
`[-k,k]²`.  We prove that both the vertex and bond carriers are nested and
exhaust the actual square grid, and that every interior cell centre occurs
cofinally.  The finite FK statements remain statements about the actual
rectangular exterior-wired model, not about a new limiting measure.
-/

namespace FK.PlaneTopology.GridRectangleCofinal

open Set
open scoped Classical BigOperators
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Configuration
open FK.FinitePlane
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair

/-- Translate a local primal vertex by an arbitrary lattice vector. -/
def translatedGridVertex {m n : ℕ} (a : GridV) (v : Vertex m n) : GridV :=
  a + GridRectangleCellRepair.gridVertex v

/-- Translate every local horizontal or vertical bond label. -/
def translatedGridPrimalLabel {m n : ℕ} (a : GridV) : Edge m n → gridGraph.edgeSet
  | Sum.inl (i,j) => GridCellularRectangles.bottomEdge (a.1 + i.val) (a.2 + j.val)
  | Sum.inr (i,j) => GridCellularRectangles.leftEdge (a.1 + i.val) (a.2 + j.val)

/-- The full rectangular primal patch embedded at any lower-left corner. -/
def translatedGridPrimalEmbedding {m n : ℕ} (a : GridV) :
    LabelledSimpleGraphEmbedding (repairedPair m n).primal gridGraph where
  vertex := translatedGridVertex a
  label := translatedGridPrimalLabel a
  endpoint e := by
    cases e with
    | inl e =>
        rcases e with ⟨i,j⟩
        rcases a with ⟨a,b⟩
        change s(translatedGridVertex (a,b) ((rectanglePrimal m n).source (Sum.inl (i,j))),
          translatedGridVertex (a,b) ((rectanglePrimal m n).target (Sum.inl (i,j)))) = _
        simp [translatedGridVertex, translatedGridPrimalLabel,
          rectanglePrimal, GridRectangleCellRepair.gridVertex,
          GridCellularRectangles.bottomEdge, Prod.add_def, Fin.val_succ,
          Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring
    | inr e =>
        rcases e with ⟨i,j⟩
        rcases a with ⟨a,b⟩
        change s(translatedGridVertex (a,b) ((rectanglePrimal m n).source (Sum.inr (i,j))),
          translatedGridVertex (a,b) ((rectanglePrimal m n).target (Sum.inr (i,j)))) = _
        simp [translatedGridVertex, translatedGridPrimalLabel,
          rectanglePrimal, GridRectangleCellRepair.gridVertex,
          GridCellularRectangles.leftEdge, Prod.add_def, Fin.val_succ,
          Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring

/-- Translation preserves injectivity of the primal vertex embedding. -/
theorem translatedGridVertex_injective {m n : ℕ} (a : GridV) :
    Function.Injective (@translatedGridVertex m n a) := by
  intro u v h
  have h' : GridRectangleCellRepair.gridVertex u = GridRectangleCellRepair.gridVertex v :=
    add_left_cancel h
  apply Prod.ext
  · apply Fin.ext
    have hx := congrArg Prod.fst h'
    change (u.1.val : ℤ) = (v.1.val : ℤ) at hx
    exact_mod_cast hx
  · apply Fin.ext
    have hy := congrArg Prod.snd h'
    change (u.2.val : ℤ) = (v.2.val : ℤ) at hy
    exact_mod_cast hy

/-- Translate a represented interior or exterior cell centre. -/
def translatedCellCentre {m n : ℕ} (a : GridV) (f : RepairedFace m n) : GridV :=
  a + cellCentre f

/-- The lower/left global face centre after translation. -/
def translatedGlobalLo {m n : ℕ} (a : GridV) (e : Edge m n) : GridV :=
  a + globalLo e

/-- The upper/right global face centre after translation. -/
def translatedGlobalHi {m n : ℕ} (a : GridV) (e : Edge m n) : GridV :=
  a + globalHi e

/-- The translated distinct-cell dual embeds in the actual whole-grid dual. -/
noncomputable def translatedGridDualEmbedding {m n : ℕ} (a : GridV) :
    LabelledSimpleGraphEmbedding (repairedPair m n).faceDual gridDual where
  vertex := translatedCellCentre a
  label e := gridCrossEquiv (translatedGridPrimalLabel a e)
  endpoint e := by
    change s(a + cellCentre ((repairedPair m n).dualSource e),
      a + cellCentre ((repairedPair m n).dualTarget e)) = _
    rw [cellCentre_dualSource e, cellCentre_dualTarget e]
    cases e with
    | inl e =>
        rcases e with ⟨i,j⟩
        simpa [translatedGridPrimalLabel, translatedGlobalLo, translatedGlobalHi,
          globalLo, globalHi, Prod.add_def, sub_eq_add_neg, add_assoc] using
          (GridCellularRectangles.gridCrossEquiv_bottom_val
            (a.1 + i.val) (a.2 + j.val)).symm
    | inr e =>
        rcases e with ⟨i,j⟩
        simpa [translatedGridPrimalLabel, translatedGlobalLo, translatedGlobalHi,
          globalLo, globalHi, Prod.add_def, sub_eq_add_neg, add_assoc] using
          (GridCellularRectangles.gridCrossEquiv_left_val
            (a.1 + i.val) (a.2 + j.val)).symm

/-- Translation preserves distinctness of every interior and exterior cell. -/
theorem translatedCellCentre_injective {m n : ℕ} (a : GridV) :
    Function.Injective (@translatedCellCentre m n a) := by
  intro u v h
  exact cellCentre_injective (add_left_cancel h)

/-- Compatible primal/dual embedding at an arbitrary lattice translation. -/
noncomputable def translatedGlobalEmbedding {m n : ℕ} (a : GridV) :
    LabelledDualPairEmbedding (repairedPair m n) gridGraph gridDual gridCrossEquiv where
  primal := translatedGridPrimalEmbedding a
  dual := translatedGridDualEmbedding a
  label_comm _ := rfl

/-- The translated embedding has injective dual vertex map. -/
theorem translatedGlobalEmbedding_dual_vertex_injective {m n : ℕ} (a : GridV) :
    Function.Injective (@translatedGlobalEmbedding m n a).dual.vertex :=
  translatedCellCentre_injective a

/-- Ambient component identity at every translated rectangle. -/
theorem translated_global_dualRestriction_componentCount {m n : ℕ} (a : GridV)
    (ω : gridGraph.edgeSet → Bool) :
    (repairedPair m n).faceDual.componentCount (exteriorBoundary m n)
        ((translatedGlobalEmbedding a).dualRestriction ω) =
      (rectanglePair m n).faceDual.componentCount
        (rectanglePair m n).faceDual.freeBoundary
        (FK.Configuration.dualConfig (Equiv.refl (Edge m n))
          ((translatedGridPrimalEmbedding a).restriction ω)) := by
  exact repaired_componentCount ((translatedGlobalEmbedding a).dualRestriction ω)

/-- Lower-left corner of the explicit stage-`k` rectangle. -/
def lowerLeft (k : ℕ) : GridV := (-(k : ℤ), -(k : ℤ))

/-- The stage has `2k+1` cells on each side, so `m=n=2k`. -/
abbrev stageDim (k : ℕ) : ℕ := 2 * k

/-- Local vertex type of stage `k`. -/
abbrev StageVertex (k : ℕ) := Vertex (stageDim k) (stageDim k)

/-- Local bond type of stage `k`. -/
abbrev StageEdge (k : ℕ) := Edge (stageDim k) (stageDim k)

/-- Local distinct-cell type of stage `k`. -/
abbrev StageFace (k : ℕ) := RepairedFace (stageDim k) (stageDim k)

/-- Stage-`k` primal vertices in the global grid. -/
def stageVertex (k : ℕ) : StageVertex k → GridV := translatedGridVertex (lowerLeft k)

/-- Stage-`k` primal bond labels in the global grid. -/
def stagePrimalLabel (k : ℕ) : StageEdge k → gridGraph.edgeSet :=
  translatedGridPrimalLabel (lowerLeft k)

/-- Stage-`k` represented cell centres in the global dual. -/
def stageCellCentre (k : ℕ) : StageFace k → GridV := translatedCellCentre (lowerLeft k)

/-- The actual compatible global embedding at stage `k`. -/
noncomputable def stageGlobalEmbedding (k : ℕ) :=
  translatedGlobalEmbedding (m := stageDim k) (n := stageDim k) (lowerLeft k)

/-- The finite exterior-wired dual law at stage `k`. -/
noncomputable def stageDualFK (k : ℕ) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) :=
  (repairedPair (stageDim k) (stageDim k)).faceDual.fkPMF hq hp
    (exteriorBoundary (stageDim k) (stageDim k))

/-- Exact normalized primal/spherical-dual transport at every exhaustion stage. -/
theorem stage_fkPMF_rectangle_duality (k : ℕ) (q p : NNReal)
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    PMF.map (dualEquiv (Equiv.refl (StageEdge k)))
        ((rectanglePair (stageDim k) (stageDim k)).primal.fkPMF hq hp₁.le
          (rectanglePair (stageDim k) (stageDim k)).primal.freeBoundary) =
      (rectanglePair (stageDim k) (stageDim k)).faceDual.fkPMF hq
        (dualParameter_le_one hq hp₁.le)
        (rectanglePair (stageDim k) (stageDim k)).faceDual.freeBoundary :=
  fkPMF_rectangle_duality (stageDim k) (stageDim k) q p hq hp₀ hp₁

/-- Exact pointwise normalization of the exterior-wired stage law, including
both endpoint probabilities. -/
theorem stageDualFK_apply (k : ℕ) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (ω : StageEdge k → Bool) :
    stageDualFK k hq hp ω =
      (rectangleDual (stageDim k) (stageDim k)).fkPMF hq hp
        (rectangleDual (stageDim k) (stageDim k)).freeBoundary ω := by
  exact repaired_fkPMF_apply hq hp ω

/-- Ambient stage restriction/complementation component identity. -/
theorem stage_global_dualRestriction_componentCount (k : ℕ)
    (ω : gridGraph.edgeSet → Bool) :
    (repairedPair (stageDim k) (stageDim k)).faceDual.componentCount
        (exteriorBoundary (stageDim k) (stageDim k))
        ((stageGlobalEmbedding k).dualRestriction ω) =
      (rectanglePair (stageDim k) (stageDim k)).faceDual.componentCount
        (rectanglePair (stageDim k) (stageDim k)).faceDual.freeBoundary
        (FK.Configuration.dualConfig (Equiv.refl (StageEdge k))
          ((translatedGridPrimalEmbedding (lowerLeft k)).restriction ω)) :=
  translated_global_dualRestriction_componentCount (lowerLeft k) ω

end FK.PlaneTopology.GridRectangleCofinal


namespace FK.PlaneTopology.GridRectangleCofinal

open Set
open scoped Classical BigOperators
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Configuration
open FK.FinitePlane
open FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair

/-- The exact vertex patch of stage `k`: `[-k,k+1]²`. -/
def InPatch (k : ℕ) (v : GridV) : Prop :=
  -(k : ℤ) ≤ v.1 ∧ v.1 ≤ (k : ℤ) + 1 ∧
    -(k : ℤ) ≤ v.2 ∧ v.2 ≤ (k : ℤ) + 1

/-- The slightly smaller square which is also covered by interior cells. -/
def InCore (k : ℕ) (v : GridV) : Prop :=
  -(k : ℤ) ≤ v.1 ∧ v.1 ≤ (k : ℤ) ∧
    -(k : ℤ) ≤ v.2 ∧ v.2 ≤ (k : ℤ)

lemma inCore_inPatch {k : ℕ} {v : GridV} (h : InCore k v) : InPatch k v := by
  rcases h with ⟨hx0,hx1,hy0,hy1⟩
  exact ⟨hx0, by omega, hy0, by omega⟩

lemma inPatch_mono {k l : ℕ} (hkl : k ≤ l) {v : GridV} (h : InPatch k v) :
    InPatch l v := by
  have hkl' : (k : ℤ) ≤ (l : ℤ) := by exact_mod_cast hkl
  rcases h with ⟨hx0,hx1,hy0,hy1⟩
  exact ⟨by omega, by omega, by omega, by omega⟩

lemma inCore_mono {k l : ℕ} (hkl : k ≤ l) {v : GridV} (h : InCore k v) :
    InCore l v := by
  have hkl' : (k : ℤ) ≤ (l : ℤ) := by exact_mod_cast hkl
  rcases h with ⟨hx0,hx1,hy0,hy1⟩
  exact ⟨by omega, by omega, by omega, by omega⟩

lemma inCore_of_natAbs_le {k : ℕ} {x y : ℤ}
    (hx : x.natAbs ≤ k) (hy : y.natAbs ≤ k) : InCore k (x,y) := by
  have hx' := (natAbs_le_iff x k).mp hx
  have hy' := (natAbs_le_iff y k).mp hy
  exact ⟨hx'.1, hx'.2, hy'.1, hy'.2⟩

/-- Every point of the exact stage patch is a represented primal vertex. -/
theorem stageVertex_mem_of_inPatch {k : ℕ} {v : GridV} (hv : InPatch k v) :
    v ∈ Set.range (stageVertex k) := by
  rcases v with ⟨x,y⟩
  rcases hv with ⟨hx0,hx1,hy0,hy1⟩
  have hxi : 0 ≤ x + (k : ℤ) := by omega
  have hyj : 0 ≤ y + (k : ℤ) := by omega
  have hxik : (((x + (k : ℤ)).toNat : ℕ) : ℤ) = x + (k : ℤ) :=
    Int.toNat_of_nonneg hxi
  have hyjk : (((y + (k : ℤ)).toNat : ℕ) : ℤ) = y + (k : ℤ) :=
    Int.toNat_of_nonneg hyj
  let i : Fin (2*k + 2) := ⟨(x + (k : ℤ)).toNat, by
    have hxle : (x + (k : ℤ)).toNat ≤ 2*k+1 := by omega
    omega⟩
  let j : Fin (2*k + 2) := ⟨(y + (k : ℤ)).toNat, by
    have hyle : (y + (k : ℤ)).toNat ≤ 2*k+1 := by omega
    omega⟩
  refine ⟨(i,j), ?_⟩
  change (-(k : ℤ) + (i.val : ℤ), -(k : ℤ) + (j.val : ℤ)) = (x,y)
  apply Prod.ext
  · change -(k : ℤ) + (((x + (k : ℤ)).toNat : ℕ) : ℤ) = x
    rw [hxik]
    ring
  · change -(k : ℤ) + (((y + (k : ℤ)).toNat : ℕ) : ℤ) = y
    rw [hyjk]
    ring

/-- Every represented primal vertex lies in the exact stage patch. -/
theorem inPatch_of_mem_stageVertex {k : ℕ} {v : GridV}
    (hv : v ∈ Set.range (stageVertex k)) : InPatch k v := by
  obtain ⟨⟨i,j⟩, rfl⟩ := hv
  have hi := i.isLt
  have hj := j.isLt
  simp only [stageDim] at hi hj
  change InPatch k (-(k : ℤ) + (i.val : ℤ), -(k : ℤ) + (j.val : ℤ))
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- The represented primal vertex carriers are nested. -/
theorem stageVertex_carrier_mono {k l : ℕ} (hkl : k ≤ l) :
    Set.range (stageVertex k) ⊆ Set.range (stageVertex l) := by
  intro v hv
  exact stageVertex_mem_of_inPatch
    (inPatch_mono hkl (inPatch_of_mem_stageVertex hv))

/-- Every global grid vertex occurs at every sufficiently large stage. -/
theorem stageVertex_carrier_cofinal (v : GridV) :
    ∃ k : ℕ, ∀ l : ℕ, k ≤ l → v ∈ Set.range (stageVertex l) := by
  let k := v.1.natAbs + v.2.natAbs
  have hx : v.1.natAbs ≤ k := by dsimp [k]; omega
  have hy : v.2.natAbs ≤ k := by dsimp [k]; omega
  refine ⟨k, fun l hkl => stageVertex_mem_of_inPatch (inPatch_mono hkl
    (inCore_inPatch (inCore_of_natAbs_le hx hy)))⟩

/-- A horizontal bond belongs to stage `k` whenever both endpoints lie in its
vertex patch. -/
theorem bottomEdge_mem_stage_of_inPatch (a b : ℤ) (k : ℕ)
    (h₀ : InPatch k (a,b)) (h₁ : InPatch k (a+1,b)) :
    GridCellularRectangles.bottomEdge a b ∈ Set.range (stagePrimalLabel k) := by
  rcases h₀ with ⟨ha0,ha1,hb0,hb1⟩
  rcases h₁ with ⟨ha10,ha11,hb10,hb11⟩
  have hai : 0 ≤ a + (k : ℤ) := by omega
  have hbj : 0 ≤ b + (k : ℤ) := by omega
  have haik : (((a + (k : ℤ)).toNat : ℕ) : ℤ) = a + (k : ℤ) :=
    Int.toNat_of_nonneg hai
  have hbjk : (((b + (k : ℤ)).toNat : ℕ) : ℤ) = b + (k : ℤ) :=
    Int.toNat_of_nonneg hbj
  let i : Fin (2*k + 1) := ⟨(a + (k : ℤ)).toNat, by
    have hale : (a + (k : ℤ)).toNat ≤ 2*k := by omega
    omega⟩
  let j : Fin (2*k + 2) := ⟨(b + (k : ℤ)).toNat, by
    have hble : (b + (k : ℤ)).toNat ≤ 2*k+1 := by omega
    omega⟩
  refine ⟨Sum.inl (i,j), ?_⟩
  change GridCellularRectangles.bottomEdge (-(k : ℤ) + (i.val : ℤ))
    (-(k : ℤ) + (j.val : ℤ)) = GridCellularRectangles.bottomEdge a b
  congr 1
  · change -(k : ℤ) + (((a + (k : ℤ)).toNat : ℕ) : ℤ) = a
    rw [haik]
    ring
  · change -(k : ℤ) + (((b + (k : ℤ)).toNat : ℕ) : ℤ) = b
    rw [hbjk]
    ring

/-- A vertical bond belongs to stage `k` whenever both endpoints lie in its
vertex patch. -/
theorem leftEdge_mem_stage_of_inPatch (a b : ℤ) (k : ℕ)
    (h₀ : InPatch k (a,b)) (h₁ : InPatch k (a,b+1)) :
    GridCellularRectangles.leftEdge a b ∈ Set.range (stagePrimalLabel k) := by
  rcases h₀ with ⟨ha0,ha1,hb0,hb1⟩
  rcases h₁ with ⟨ha10,ha11,hb10,hb11⟩
  have hai : 0 ≤ a + (k : ℤ) := by omega
  have hbj : 0 ≤ b + (k : ℤ) := by omega
  have haik : (((a + (k : ℤ)).toNat : ℕ) : ℤ) = a + (k : ℤ) :=
    Int.toNat_of_nonneg hai
  have hbjk : (((b + (k : ℤ)).toNat : ℕ) : ℤ) = b + (k : ℤ) :=
    Int.toNat_of_nonneg hbj
  let i : Fin (2*k + 2) := ⟨(a + (k : ℤ)).toNat, by
    have hale : (a + (k : ℤ)).toNat ≤ 2*k+1 := by omega
    omega⟩
  let j : Fin (2*k + 1) := ⟨(b + (k : ℤ)).toNat, by
    have hble : (b + (k : ℤ)).toNat ≤ 2*k := by omega
    omega⟩
  refine ⟨Sum.inr (i,j), ?_⟩
  change GridCellularRectangles.leftEdge (-(k : ℤ) + (i.val : ℤ))
    (-(k : ℤ) + (j.val : ℤ)) = GridCellularRectangles.leftEdge a b
  congr 1
  · change -(k : ℤ) + (((a + (k : ℤ)).toNat : ℕ) : ℤ) = a
    rw [haik]
    ring
  · change -(k : ℤ) + (((b + (k : ℤ)).toNat : ℕ) : ℤ) = b
    rw [hbjk]
    ring

/-- Canonical orientation of an arbitrary square-grid bond. -/
theorem edge_eq_bottomEdge_or_leftEdge (e : gridGraph.edgeSet) :
    (∃ a b : ℤ, e = GridCellularRectangles.bottomEdge a b) ∨
      (∃ a b : ℤ, e = GridCellularRectangles.leftEdge a b) := by
  rcases e with ⟨z,hz⟩
  induction z using Sym2.ind with
  | _ p q =>
      change gridAdj p q at hz
      rcases p with ⟨x,y⟩
      rcases q with ⟨u,v⟩
      simp only [gridAdj, Prod.fst, Prod.snd] at hz
      rcases hz with ⟨hxx,hvv | hvv⟩ | ⟨hyy,hxx | hxx⟩
      · subst u
        subst y
        right
        refine ⟨x,v, ?_⟩
        apply Subtype.ext
        exact Sym2.eq_swap
      · subst u
        subst v
        right
        exact ⟨x,y, rfl⟩
      · subst v
        subst x
        left
        refine ⟨u,y, ?_⟩
        apply Subtype.ext
        exact Sym2.eq_swap
      · subst v
        subst u
        left
        exact ⟨x,y, rfl⟩

/-- The global bond carriers of the explicit stages are nested. -/
theorem stagePrimalLabel_carrier_mono {k l : ℕ} (hkl : k ≤ l) :
    Set.range (stagePrimalLabel k) ⊆ Set.range (stagePrimalLabel l) := by
  intro e he
  obtain ⟨e', rfl⟩ := he
  cases e' with
  | inl e' =>
      rcases e' with ⟨i,j⟩
      have hi := i.isLt
      have hj := j.isLt
      simp only [stageDim] at hi hj
      have h₀ : InPatch k (-(k : ℤ) + (i.val : ℤ), -(k : ℤ) + (j.val : ℤ)) := by
        exact ⟨by omega, by omega, by omega, by omega⟩
      have h₁ : InPatch k (-(k : ℤ) + (i.val : ℤ) + 1,
          -(k : ℤ) + (j.val : ℤ)) := by
        exact ⟨by omega, by omega, by omega, by omega⟩
      exact bottomEdge_mem_stage_of_inPatch _ _ l (inPatch_mono hkl h₀)
        (inPatch_mono hkl h₁)
  | inr e' =>
      rcases e' with ⟨i,j⟩
      have hi := i.isLt
      have hj := j.isLt
      simp only [stageDim] at hi hj
      have h₀ : InPatch k (-(k : ℤ) + (i.val : ℤ), -(k : ℤ) + (j.val : ℤ)) := by
        exact ⟨by omega, by omega, by omega, by omega⟩
      have h₁ : InPatch k (-(k : ℤ) + (i.val : ℤ),
          -(k : ℤ) + (j.val : ℤ) + 1) := by
        exact ⟨by omega, by omega, by omega, by omega⟩
      exact leftEdge_mem_stage_of_inPatch _ _ l (inPatch_mono hkl h₀)
        (inPatch_mono hkl h₁)

/-- Every actual square-grid bond occurs in the explicit rectangular carrier
at every sufficiently large stage. -/
theorem stagePrimalLabel_carrier_cofinal (e : gridGraph.edgeSet) :
    ∃ k : ℕ, ∀ l : ℕ, k ≤ l → e ∈ Set.range (stagePrimalLabel l) := by
  rcases edge_eq_bottomEdge_or_leftEdge e with ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩
  · let k := a.natAbs + (a+1).natAbs + b.natAbs
    have ha : a.natAbs ≤ k := by dsimp [k]; omega
    have ha1 : (a+1).natAbs ≤ k := by dsimp [k]; omega
    have hb : b.natAbs ≤ k := by dsimp [k]; omega
    have hmem : GridCellularRectangles.bottomEdge a b ∈ Set.range (stagePrimalLabel k) :=
      bottomEdge_mem_stage_of_inPatch a b k
        (inCore_inPatch (inCore_of_natAbs_le ha hb))
        (inCore_inPatch (inCore_of_natAbs_le ha1 hb))
    exact ⟨k, fun l hkl => stagePrimalLabel_carrier_mono hkl hmem⟩
  · let k := a.natAbs + b.natAbs + (b+1).natAbs
    have ha : a.natAbs ≤ k := by dsimp [k]; omega
    have hb : b.natAbs ≤ k := by dsimp [k]; omega
    have hb1 : (b+1).natAbs ≤ k := by dsimp [k]; omega
    have hmem : GridCellularRectangles.leftEdge a b ∈ Set.range (stagePrimalLabel k) :=
      leftEdge_mem_stage_of_inPatch a b k
        (inCore_inPatch (inCore_of_natAbs_le ha hb))
        (inCore_inPatch (inCore_of_natAbs_le ha hb1))
    exact ⟨k, fun l hkl => stagePrimalLabel_carrier_mono hkl hmem⟩

/-- Interior cell centre embedding at one stage. -/
def stageInteriorCentre (k : ℕ) (c : Cell (stageDim k) (stageDim k)) : GridV :=
  stageCellCentre k (Sum.inl c)

/-- Every core cell occurs as an actual interior cell of the translated model. -/
theorem stageInteriorCentre_mem_of_inCore {k : ℕ} {v : GridV} (hv : InCore k v) :
    v ∈ Set.range (stageInteriorCentre k) := by
  rcases v with ⟨x,y⟩
  rcases hv with ⟨hx0,hx1,hy0,hy1⟩
  have hxi : 0 ≤ x + (k : ℤ) := by omega
  have hyj : 0 ≤ y + (k : ℤ) := by omega
  have hxik : (((x + (k : ℤ)).toNat : ℕ) : ℤ) = x + (k : ℤ) :=
    Int.toNat_of_nonneg hxi
  have hyjk : (((y + (k : ℤ)).toNat : ℕ) : ℤ) = y + (k : ℤ) :=
    Int.toNat_of_nonneg hyj
  let i : Fin (2*k + 1) := ⟨(x + (k : ℤ)).toNat, by
    have hxle : (x + (k : ℤ)).toNat ≤ 2*k := by omega
    omega⟩
  let j : Fin (2*k + 1) := ⟨(y + (k : ℤ)).toNat, by
    have hyle : (y + (k : ℤ)).toNat ≤ 2*k := by omega
    omega⟩
  refine ⟨(i,j), ?_⟩
  change (-(k : ℤ) + (i.val : ℤ), -(k : ℤ) + (j.val : ℤ)) = (x,y)
  apply Prod.ext
  · change -(k : ℤ) + (((x + (k : ℤ)).toNat : ℕ) : ℤ) = x
    rw [hxik]
    ring
  · change -(k : ℤ) + (((y + (k : ℤ)).toNat : ℕ) : ℤ) = y
    rw [hyjk]
    ring

/-- Interior cell centres are nested as actual represented interior cells. -/
theorem stageInteriorCentre_carrier_mono {k l : ℕ} (hkl : k ≤ l) :
    Set.range (stageInteriorCentre k) ⊆ Set.range (stageInteriorCentre l) := by
  intro v hv
  obtain ⟨⟨i,j⟩, rfl⟩ := hv
  have hi := i.isLt
  have hj := j.isLt
  simp only [stageDim] at hi hj
  have hcore : InCore k (-(k : ℤ) + (i.val : ℤ), -(k : ℤ) + (j.val : ℤ)) := by
    exact ⟨by omega, by omega, by omega, by omega⟩
  exact stageInteriorCentre_mem_of_inCore (inCore_mono hkl hcore)

/-- Every global square-lattice cell centre occurs cofinally as an interior
cell, without using exterior wiring or an exterior representative. -/
theorem stageInteriorCentre_carrier_cofinal (v : GridV) :
    ∃ k : ℕ, ∀ l : ℕ, k ≤ l → v ∈ Set.range (stageInteriorCentre l) := by
  let k := v.1.natAbs + v.2.natAbs
  have hx : v.1.natAbs ≤ k := by dsimp [k]; omega
  have hy : v.2.natAbs ≤ k := by dsimp [k]; omega
  refine ⟨k, fun l hkl => stageInteriorCentre_mem_of_inCore
    (inCore_mono hkl (inCore_of_natAbs_le hx hy))⟩

/-- Each stage has finite primal and represented-dual carriers. -/
theorem finite_stagePrimalLabel_carrier (k : ℕ) :
    (Set.range (stagePrimalLabel k)).Finite := Set.finite_range _

/-- Each stage has finitely many represented cell centres. -/
theorem finite_stageCellCentre_carrier (k : ℕ) :
    (Set.range (stageCellCentre k)).Finite := Set.finite_range _

end FK.PlaneTopology.GridRectangleCofinal

/-! ## Numbered axiom audit of the translated/cofinal construction -/

/- 16. Arbitrary-translation primal embedding. -/
#check FK.PlaneTopology.GridRectangleCofinal.translatedGridPrimalEmbedding
#print axioms FK.PlaneTopology.GridRectangleCofinal.translatedGridPrimalEmbedding
/- 17. Arbitrary-translation dual embedding with distinct exterior cells. -/
#check FK.PlaneTopology.GridRectangleCofinal.translatedGridDualEmbedding
#print axioms FK.PlaneTopology.GridRectangleCofinal.translatedGridDualEmbedding
/- 18. Compatible arbitrary-translation labelled-pair embedding. -/
#check FK.PlaneTopology.GridRectangleCofinal.translatedGlobalEmbedding
#print axioms FK.PlaneTopology.GridRectangleCofinal.translatedGlobalEmbedding
/- 19. Injectivity of all translated primal vertices. -/
#check FK.PlaneTopology.GridRectangleCofinal.translatedGridVertex_injective
#print axioms FK.PlaneTopology.GridRectangleCofinal.translatedGridVertex_injective
/- 20. Injectivity of all translated cell centres. -/
#check FK.PlaneTopology.GridRectangleCofinal.translatedCellCentre_injective
#print axioms FK.PlaneTopology.GridRectangleCofinal.translatedCellCentre_injective
/- 21. Exact normalized rectangular transport at every stage. -/
#check FK.PlaneTopology.GridRectangleCofinal.stage_fkPMF_rectangle_duality
#print axioms FK.PlaneTopology.GridRectangleCofinal.stage_fkPMF_rectangle_duality
/- 22. Exact exterior-wired masses at every stage, including endpoints. -/
#check FK.PlaneTopology.GridRectangleCofinal.stageDualFK_apply
#print axioms FK.PlaneTopology.GridRectangleCofinal.stageDualFK_apply
/- 23. Ambient translated component identity. -/
#check FK.PlaneTopology.GridRectangleCofinal.stage_global_dualRestriction_componentCount
#print axioms FK.PlaneTopology.GridRectangleCofinal.stage_global_dualRestriction_componentCount
/- 24. Exact vertex characterization and nesting. -/
#check FK.PlaneTopology.GridRectangleCofinal.stageVertex_carrier_mono
#print axioms FK.PlaneTopology.GridRectangleCofinal.stageVertex_carrier_mono
/- 25. Cofinal exhaustion of all global grid vertices. -/
#check FK.PlaneTopology.GridRectangleCofinal.stageVertex_carrier_cofinal
#print axioms FK.PlaneTopology.GridRectangleCofinal.stageVertex_carrier_cofinal
/- 26. Canonical representation of every actual grid bond. -/
#check FK.PlaneTopology.GridRectangleCofinal.edge_eq_bottomEdge_or_leftEdge
#print axioms FK.PlaneTopology.GridRectangleCofinal.edge_eq_bottomEdge_or_leftEdge
/- 27. Nested global bond carriers. -/
#check FK.PlaneTopology.GridRectangleCofinal.stagePrimalLabel_carrier_mono
#print axioms FK.PlaneTopology.GridRectangleCofinal.stagePrimalLabel_carrier_mono
/- 28. Cofinal exhaustion of all actual grid bonds. -/
#check FK.PlaneTopology.GridRectangleCofinal.stagePrimalLabel_carrier_cofinal
#print axioms FK.PlaneTopology.GridRectangleCofinal.stagePrimalLabel_carrier_cofinal
/- 29. Nested actual interior-cell carriers. -/
#check FK.PlaneTopology.GridRectangleCofinal.stageInteriorCentre_carrier_mono
#print axioms FK.PlaneTopology.GridRectangleCofinal.stageInteriorCentre_carrier_mono
/- 30. Cofinal exhaustion of all cells by actual interior cells. -/
#check FK.PlaneTopology.GridRectangleCofinal.stageInteriorCentre_carrier_cofinal
#print axioms FK.PlaneTopology.GridRectangleCofinal.stageInteriorCentre_carrier_cofinal


namespace FK.PlaneTopology.GridRectangleCofinal

open Set
open scoped Classical BigOperators
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.Configuration
open FK.FinitePlane
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridRectangleCellRepair

/-- Normalized transport from the actual rectangular primal FK law to the
actual distinct-cell **exterior-wired** dual law, at the actual dual parameter.
This is not merely transport to the spherical intermediate model. -/
theorem stage_fkPMF_exterior_duality (k : ℕ) (q p : NNReal)
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    PMF.map (dualEquiv (Equiv.refl (StageEdge k)))
        ((rectanglePair (stageDim k) (stageDim k)).primal.fkPMF hq hp₁.le
          (rectanglePair (stageDim k) (stageDim k)).primal.freeBoundary) =
      stageDualFK k hq (dualParameter_le_one hq hp₁.le) := by
  rw [stage_fkPMF_rectangle_duality k q p hq hp₀ hp₁]
  apply PMF.ext
  intro η
  exact (stageDualFK_apply k hq (dualParameter_le_one hq hp₁.le) η).symm

/-- Finite-cylinder form of cofinality: one stage works simultaneously for all
bonds in a prescribed finite set, and the inclusion persists at all later
stages. -/
theorem stagePrimalLabel_carrier_cofinal_finset (s : Finset gridGraph.edgeSet) :
    ∃ k : ℕ, ∀ l : ℕ, k ≤ l → ∀ e ∈ s, e ∈ Set.range (stagePrimalLabel l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨0, by simp⟩
  | @insert e s he ih =>
      obtain ⟨k,hk⟩ := stagePrimalLabel_carrier_cofinal e
      obtain ⟨k',hk'⟩ := ih
      refine ⟨max k k', ?_⟩
      intro l hl f hf
      rw [Finset.mem_insert] at hf
      rcases hf with rfl | hf
      · exact hk l ((le_max_left _ _).trans hl)
      · exact hk' l ((le_max_right _ _).trans hl) f hf

/-- Finite-subset form of cofinality for primal vertices. -/
theorem stageVertex_carrier_cofinal_finset (s : Finset GridV) :
    ∃ k : ℕ, ∀ l : ℕ, k ≤ l → ∀ v ∈ s, v ∈ Set.range (stageVertex l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨0, by simp⟩
  | @insert v s hv ih =>
      obtain ⟨k,hk⟩ := stageVertex_carrier_cofinal v
      obtain ⟨k',hk'⟩ := ih
      refine ⟨max k k', ?_⟩
      intro l hl f hf
      rw [Finset.mem_insert] at hf
      rcases hf with rfl | hf
      · exact hk l ((le_max_left _ _).trans hl)
      · exact hk' l ((le_max_right _ _).trans hl) f hf

/-- The union of the explicit primal bond carriers is the entire grid edge
set; nesting was proved separately. -/
theorem iUnion_stagePrimalLabel_carrier :
    (⋃ k : ℕ, Set.range (stagePrimalLabel k)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro e
  obtain ⟨k,hk⟩ := stagePrimalLabel_carrier_cofinal e
  exact Set.mem_iUnion.mpr ⟨k, hk k (Nat.le_refl k)⟩

/-- The union of the explicit primal vertex carriers is `Z²`. -/
theorem iUnion_stageVertex_carrier :
    (⋃ k : ℕ, Set.range (stageVertex k)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  obtain ⟨k,hk⟩ := stageVertex_carrier_cofinal v
  exact Set.mem_iUnion.mpr ⟨k, hk k (Nat.le_refl k)⟩

/-- The union of actual interior-cell carriers is the entire cell grid. -/
theorem iUnion_stageInteriorCentre_carrier :
    (⋃ k : ℕ, Set.range (stageInteriorCentre k)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  obtain ⟨k,hk⟩ := stageInteriorCentre_carrier_cofinal v
  exact Set.mem_iUnion.mpr ⟨k, hk k (Nat.le_refl k)⟩

end FK.PlaneTopology.GridRectangleCofinal

/- 31. Actual normalized transport to the exterior-wired dual. -/
#check FK.PlaneTopology.GridRectangleCofinal.stage_fkPMF_exterior_duality
#print axioms FK.PlaneTopology.GridRectangleCofinal.stage_fkPMF_exterior_duality
/- 32. Uniform cofinality on every finite bond set. -/
#check FK.PlaneTopology.GridRectangleCofinal.stagePrimalLabel_carrier_cofinal_finset
#print axioms FK.PlaneTopology.GridRectangleCofinal.stagePrimalLabel_carrier_cofinal_finset
/- 33. Uniform cofinality on every finite vertex set. -/
#check FK.PlaneTopology.GridRectangleCofinal.stageVertex_carrier_cofinal_finset
#print axioms FK.PlaneTopology.GridRectangleCofinal.stageVertex_carrier_cofinal_finset
/- 34. Exact union of the nested bond carriers. -/
#check FK.PlaneTopology.GridRectangleCofinal.iUnion_stagePrimalLabel_carrier
#print axioms FK.PlaneTopology.GridRectangleCofinal.iUnion_stagePrimalLabel_carrier
/- 35. Exact union of the nested vertex carriers. -/
#check FK.PlaneTopology.GridRectangleCofinal.iUnion_stageVertex_carrier
#print axioms FK.PlaneTopology.GridRectangleCofinal.iUnion_stageVertex_carrier
/- 36. Exact union of the actual interior-cell carriers. -/
#check FK.PlaneTopology.GridRectangleCofinal.iUnion_stageInteriorCentre_carrier
#print axioms FK.PlaneTopology.GridRectangleCofinal.iUnion_stageInteriorCentre_carrier

/- 37. The actual compatible global embedding at every explicit stage. -/
#check FK.PlaneTopology.GridRectangleCofinal.stageGlobalEmbedding
#print axioms FK.PlaneTopology.GridRectangleCofinal.stageGlobalEmbedding
/- 38. Finiteness of every global bond carrier. -/
#check FK.PlaneTopology.GridRectangleCofinal.finite_stagePrimalLabel_carrier
#print axioms FK.PlaneTopology.GridRectangleCofinal.finite_stagePrimalLabel_carrier
