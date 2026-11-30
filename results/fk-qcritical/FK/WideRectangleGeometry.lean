import FK.HighParameterStageUniqueness

/-!
# A fixed non-square rectangular exhaustion

Centred rectangles with `2k` horizontal and `4k` vertical cells.  The generic
carrier lemmas are stated for arbitrary translated rectangles so that the
interleaving with the centred square stages is proved by the same geometry.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology

namespace FK.PlaneTopology.WideRectangleDualLimit

open FK.InfiniteVolume
open FK.Finite FK.FinitePlane
open FK.Configuration
open FK.NestedMixture
open FK.NestedFinDLR
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.EdgeRelabel
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair
open FK.PlaneTopology.GridRectangleCofinal
open FK.PlaneTopology.GridRectangleDualLimit

noncomputable section

/-- The vertices of a translated rectangle, including its upper boundary. -/
def InRectPatch {m n : ℕ} (a : GridV) (v : GridV) : Prop :=
  a.1 ≤ v.1 ∧ v.1 ≤ a.1 + (m + 1 : ℕ) ∧
    a.2 ≤ v.2 ∧ v.2 ≤ a.2 + (n + 1 : ℕ)

lemma inRectPatch_mono {m m' n n' : ℕ} {a : GridV} {v : GridV}
    (hm : m ≤ m') (hn : n ≤ n') (h : InRectPatch (m := m) (n := n) a v) :
    InRectPatch (m := m') (n := n') a v := by
  rcases h with ⟨hx0, hx1, hy0, hy1⟩
  have hm' : (m : ℤ) ≤ m' := by exact_mod_cast hm
  have hn' : (n : ℤ) ≤ n' := by exact_mod_cast hn
  simp only [Nat.cast_add, Nat.cast_one] at *
  exact ⟨hx0, by omega, hy0, by omega⟩

/-- Exact characterization of the represented vertices of an arbitrary
translated rectangle. -/
theorem mem_range_translatedGridVertex_iff {m n : ℕ} (a : GridV) (v : GridV) :
    v ∈ Set.range (@translatedGridVertex m n a) ↔ InRectPatch (m := m) (n := n) a v := by
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    have hi := i.isLt
    have hj := j.isLt
    have hi' : (i.val : ℤ) ≤ (m + 1 : ℕ) := by exact_mod_cast (Nat.le_of_lt_succ hi)
    have hj' : (j.val : ℤ) ≤ (n + 1 : ℕ) := by exact_mod_cast (Nat.le_of_lt_succ hj)
    have hi0 : 0 ≤ (i.val : ℤ) := Int.ofNat_nonneg _
    have hj0 : 0 ≤ (j.val : ℤ) := Int.ofNat_nonneg _
    refine ⟨?_, ?_, ?_, ?_⟩
    · change a.1 ≤ a.1 + (i.val : ℤ)
      linarith
    · change a.1 + (i.val : ℤ) ≤ a.1 + ((m + 1 : ℕ) : ℤ)
      linarith
    · change a.2 ≤ a.2 + (j.val : ℤ)
      linarith
    · change a.2 + (j.val : ℤ) ≤ a.2 + ((n + 1 : ℕ) : ℤ)
      linarith
  · rintro ⟨hx0, hx1, hy0, hy1⟩
    have hxi : 0 ≤ v.1 - a.1 := by omega
    have hyj : 0 ≤ v.2 - a.2 := by omega
    have hxik : ((((v.1 - a.1).toNat : ℕ) : ℤ)) = v.1 - a.1 :=
      Int.toNat_of_nonneg hxi
    have hyjk : ((((v.2 - a.2).toNat : ℕ) : ℤ)) = v.2 - a.2 :=
      Int.toNat_of_nonneg hyj
    let i : Fin (m + 2) := ⟨(v.1 - a.1).toNat, by omega⟩
    let j : Fin (n + 2) := ⟨(v.2 - a.2).toNat, by omega⟩
    refine ⟨(i, j), ?_⟩
    rcases a with ⟨a, b⟩
    rcases v with ⟨x, y⟩
    simp only [translatedGridVertex, GridRectangleCellRepair.gridVertex,
      Prod.add_def, Prod.mk.injEq]
    constructor
    · change a + (((x - a).toNat : ℕ) : ℤ) = x
      rw [hxik]
      ring
    · change b + (((y - b).toNat : ℕ) : ℤ) = y
      rw [hyjk]
      ring

/-- A horizontal bond belongs to a translated rectangle whenever both its
endpoints are represented vertices. -/
theorem bottomEdge_mem_translated_of_inRectPatch {m n : ℕ} (a : GridV)
    (x y : ℤ) (h₀ : InRectPatch (m := m) (n := n) a (x, y))
    (h₁ : InRectPatch (m := m) (n := n) a (x + 1, y)) :
    GridCellularRectangles.bottomEdge x y ∈
      Set.range (@translatedGridPrimalLabel m n a) := by
  rcases h₀ with ⟨hx0, hx1, hy0, hy1⟩
  rcases h₁ with ⟨hx10, hx11, hy10, hy11⟩
  have hxi : 0 ≤ x - a.1 := by omega
  have hyj : 0 ≤ y - a.2 := by omega
  have hxik : ((((x - a.1).toNat : ℕ) : ℤ)) = x - a.1 :=
    Int.toNat_of_nonneg hxi
  have hyjk : ((((y - a.2).toNat : ℕ) : ℤ)) = y - a.2 :=
    Int.toNat_of_nonneg hyj
  let i : Fin (m + 1) := ⟨(x - a.1).toNat, by omega⟩
  let j : Fin (n + 2) := ⟨(y - a.2).toNat, by omega⟩
  refine ⟨Sum.inl (i, j), ?_⟩
  change GridCellularRectangles.bottomEdge (a.1 + (i.val : ℤ))
    (a.2 + (j.val : ℤ)) = GridCellularRectangles.bottomEdge x y
  congr 1
  · change a.1 + ((((x - a.1).toNat : ℕ) : ℤ)) = x
    rw [hxik]
    ring
  · change a.2 + ((((y - a.2).toNat : ℕ) : ℤ)) = y
    rw [hyjk]
    ring

/-- A vertical bond belongs to a translated rectangle whenever both its
endpoints are represented vertices. -/
theorem leftEdge_mem_translated_of_inRectPatch {m n : ℕ} (a : GridV)
    (x y : ℤ) (h₀ : InRectPatch (m := m) (n := n) a (x, y))
    (h₁ : InRectPatch (m := m) (n := n) a (x, y + 1)) :
    GridCellularRectangles.leftEdge x y ∈
      Set.range (@translatedGridPrimalLabel m n a) := by
  rcases h₀ with ⟨hx0, hx1, hy0, hy1⟩
  rcases h₁ with ⟨hx10, hx11, hy10, hy11⟩
  have hxi : 0 ≤ x - a.1 := by omega
  have hyj : 0 ≤ y - a.2 := by omega
  have hxik : ((((x - a.1).toNat : ℕ) : ℤ)) = x - a.1 :=
    Int.toNat_of_nonneg hxi
  have hyjk : ((((y - a.2).toNat : ℕ) : ℤ)) = y - a.2 :=
    Int.toNat_of_nonneg hyj
  let i : Fin (m + 2) := ⟨(x - a.1).toNat, by omega⟩
  let j : Fin (n + 1) := ⟨(y - a.2).toNat, by omega⟩
  refine ⟨Sum.inr (i, j), ?_⟩
  change GridCellularRectangles.leftEdge (a.1 + (i.val : ℤ))
    (a.2 + (j.val : ℤ)) = GridCellularRectangles.leftEdge x y
  congr 1
  · change a.1 + ((((x - a.1).toNat : ℕ) : ℤ)) = x
    rw [hxik]
    ring
  · change a.2 + ((((y - a.2).toNat : ℕ) : ℤ)) = y
    rw [hyjk]
    ring

/-- Horizontal and vertical cell counts of the fixed wide family. -/
abbrev wideM (k : ℕ) : ℕ := 2 * k
abbrev wideN (k : ℕ) : ℕ := 4 * k

/-- Lower-left corner `(-k,-2k)`. -/
def wideLowerLeft (k : ℕ) : GridV := (-(k : ℤ), -(2 * k : ℤ))

abbrev WideVertex (k : ℕ) := Vertex (wideM k) (wideN k)
abbrev WideEdge (k : ℕ) := Edge (wideM k) (wideN k)
abbrev WideFace (k : ℕ) := RepairedFace (wideM k) (wideN k)

/-- The wide patch is `[-k,k+1] × [-2k,2k+1]`. -/
def WideInPatch (k : ℕ) (v : GridV) : Prop :=
  -(k : ℤ) ≤ v.1 ∧ v.1 ≤ (k : ℤ) + 1 ∧
    -(2 * k : ℤ) ≤ v.2 ∧ v.2 ≤ (2 * k : ℤ) + 1

lemma wideInPatch_eq {k : ℕ} {v : GridV} :
    WideInPatch k v ↔ InRectPatch (m := wideM k) (n := wideN k) (wideLowerLeft k) v := by
  simp only [WideInPatch, InRectPatch, wideLowerLeft, wideM, wideN,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  constructor <;> intro h <;> rcases h with ⟨hx0, hx1, hy0, hy1⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Global primal data at a wide stage. -/
def wideVertex (k : ℕ) : WideVertex k → GridV :=
  translatedGridVertex (wideLowerLeft k)
def widePrimalLabel (k : ℕ) : WideEdge k → gridGraph.edgeSet :=
  translatedGridPrimalLabel (wideLowerLeft k)
def wideCellCentre (k : ℕ) : WideFace k → GridV :=
  translatedCellCentre (wideLowerLeft k)
noncomputable def wideGlobalEmbedding (k : ℕ) :=
  translatedGlobalEmbedding (m := wideM k) (n := wideN k) (wideLowerLeft k)

lemma wideVertex_injective (k : ℕ) : Function.Injective (wideVertex k) :=
  translatedGridVertex_injective (wideLowerLeft k)
lemma wideCellCentre_injective (k : ℕ) : Function.Injective (wideCellCentre k) :=
  translatedCellCentre_injective (wideLowerLeft k)

lemma mem_wideVertex_iff {k : ℕ} {v : GridV} :
    v ∈ Set.range (wideVertex k) ↔ WideInPatch k v := by
  change v ∈ Set.range (@translatedGridVertex (wideM k) (wideN k)
    (wideLowerLeft k)) ↔ WideInPatch k v
  rw [mem_range_translatedGridVertex_iff]
  exact wideInPatch_eq.symm

/-- The exact global edge carrier of wide stage `k`. -/
noncomputable def wideEdges (k : ℕ) : Finset gridGraph.edgeSet :=
  (Set.finite_range (widePrimalLabel k)).toFinset

@[simp] lemma mem_wideEdges (k : ℕ) (e : gridGraph.edgeSet) :
    e ∈ wideEdges k ↔ e ∈ Set.range (widePrimalLabel k) :=
  Set.Finite.mem_toFinset _

/-- Injectivity of translated primal labels, using both edge orientations. -/
theorem widePrimalLabel_injective (k : ℕ) : Function.Injective (widePrimalLabel k) := by
  intro x y hxy
  cases x with
  | inl x =>
      cases y with
      | inl y =>
          rcases x with ⟨i, j⟩
          rcases y with ⟨i', j'⟩
          change GridCellularRectangles.bottomEdge (-(k : ℤ) + (i.val : ℤ))
            (-(2 * k : ℤ) + (j.val : ℤ)) =
            GridCellularRectangles.bottomEdge (-(k : ℤ) + (i'.val : ℤ))
            (-(2 * k : ℤ) + (j'.val : ℤ)) at hxy
          have hpair : (-(k : ℤ) + (i.val : ℤ), -(2 * k : ℤ) + (j.val : ℤ)) =
              (-(k : ℤ) + (i'.val : ℤ), -(2 * k : ℤ) + (j'.val : ℤ)) :=
            bottomEdge_injective hxy
          have hi := congrArg Prod.fst hpair
          have hj := congrArg Prod.snd hpair
          dsimp at hi hj
          have hi' : i = i' := by
            apply Fin.ext
            exact_mod_cast (show (i.val : ℤ) = (i'.val : ℤ) by omega)
          have hj' : j = j' := by
            apply Fin.ext
            exact_mod_cast (show (j.val : ℤ) = (j'.val : ℤ) by omega)
          cases hi'
          cases hj'
          rfl
      | inr y => exact (bottomEdge_ne_leftEdge _ _ _ _ hxy).elim
  | inr x =>
      cases y with
      | inl y => exact (bottomEdge_ne_leftEdge _ _ _ _ hxy.symm).elim
      | inr y =>
          rcases x with ⟨i, j⟩
          rcases y with ⟨i', j'⟩
          change GridCellularRectangles.leftEdge (-(k : ℤ) + (i.val : ℤ))
            (-(2 * k : ℤ) + (j.val : ℤ)) =
            GridCellularRectangles.leftEdge (-(k : ℤ) + (i'.val : ℤ))
            (-(2 * k : ℤ) + (j'.val : ℤ)) at hxy
          have hpair : (-(k : ℤ) + (i.val : ℤ), -(2 * k : ℤ) + (j.val : ℤ)) =
              (-(k : ℤ) + (i'.val : ℤ), -(2 * k : ℤ) + (j'.val : ℤ)) :=
            leftEdge_injective hxy
          have hi := congrArg Prod.fst hpair
          have hj := congrArg Prod.snd hpair
          dsimp at hi hj
          have hi' : i = i' := by
            apply Fin.ext
            exact_mod_cast (show (i.val : ℤ) = (i'.val : ℤ) by omega)
          have hj' : j = j' := by
            apply Fin.ext
            exact_mod_cast (show (j.val : ℤ) = (j'.val : ℤ) by omega)
          cases hi'
          cases hj'
          rfl

/-- Canonical equivalence between local and actual global wide-bond labels. -/
noncomputable def wideLocalEdgeEquiv (k : ℕ) : WideEdge k ≃ ↥(wideEdges k) :=
  (Equiv.ofInjective (widePrimalLabel k) (widePrimalLabel_injective k)).trans
    (Equiv.subtypeEquivRight (fun e => (mem_wideEdges k e).symm))

@[simp] lemma widePrimalLabel_wideLocalEdgeEquiv_symm (k : ℕ)
    (e : ↥(wideEdges k)) :
    widePrimalLabel k ((wideLocalEdgeEquiv k).symm e) = e.1 := by
  change widePrimalLabel k
    ((Equiv.ofInjective (widePrimalLabel k) (widePrimalLabel_injective k)).symm
      ((Equiv.subtypeEquivRight (fun e => (mem_wideEdges k e).symm)).symm e)) = e.1
  calc
    _ = (((Equiv.subtypeEquivRight (fun e => (mem_wideEdges k e).symm)).symm e :
        Set.range (widePrimalLabel k)) : gridGraph.edgeSet) :=
      Equiv.apply_ofInjective_symm (widePrimalLabel_injective k) _
    _ = e.1 := congrArg Subtype.val
      ((Equiv.subtypeEquivRight (fun e => (mem_wideEdges k e).symm)).apply_symm_apply e)

end
end FK.PlaneTopology.WideRectangleDualLimit

namespace FK.PlaneTopology.WideRectangleDualLimit

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology
open FK.InfiniteVolume FK.Finite FK.FinitePlane FK.Configuration
open FK.PlaneTopology.GridFrontier FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair FK.PlaneTopology.GridRectangleCofinal
open FK.PlaneTopology.GridRectangleDualLimit

noncomputable section

lemma wideBottom_mem (k : ℕ) (a b : ℤ)
    (h₀ : WideInPatch k (a, b)) (h₁ : WideInPatch k (a + 1, b)) :
    GridCellularRectangles.bottomEdge a b ∈ Set.range (widePrimalLabel k) := by
  exact bottomEdge_mem_translated_of_inRectPatch (wideLowerLeft k) a b
    (wideInPatch_eq.mp h₀) (wideInPatch_eq.mp h₁)

lemma wideLeft_mem (k : ℕ) (a b : ℤ)
    (h₀ : WideInPatch k (a, b)) (h₁ : WideInPatch k (a, b + 1)) :
    GridCellularRectangles.leftEdge a b ∈ Set.range (widePrimalLabel k) := by
  exact leftEdge_mem_translated_of_inRectPatch (wideLowerLeft k) a b
    (wideInPatch_eq.mp h₀) (wideInPatch_eq.mp h₁)

/-- A bond is in a wide stage whenever both endpoints lie in its patch. -/
theorem widePrimalLabel_mem_of_inPatch {k : ℕ} {e : gridGraph.edgeSet}
    (h : ∀ v ∈ (e.1 : Sym2 GridV), WideInPatch k v) :
    e ∈ Set.range (widePrimalLabel k) := by
  rcases edge_eq_bottomEdge_or_leftEdge e with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · apply wideBottom_mem
    · exact h _ (by simp [GridCellularRectangles.bottomEdge])
    · exact h _ (by simp [GridCellularRectangles.bottomEdge])
  · apply wideLeft_mem
    · exact h _ (by simp [GridCellularRectangles.leftEdge])
    · exact h _ (by simp [GridCellularRectangles.leftEdge])

lemma wideInPatch_mono {k l : ℕ} (hkl : k ≤ l) {v : GridV}
    (h : WideInPatch k v) : WideInPatch l v := by
  have hkl' : (k : ℤ) ≤ l := by exact_mod_cast hkl
  rcases h with ⟨hx0, hx1, hy0, hy1⟩
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Wide primal carriers are nested. -/
theorem widePrimalLabel_carrier_mono {k l : ℕ} (hkl : k ≤ l) :
    Set.range (widePrimalLabel k) ⊆ Set.range (widePrimalLabel l) := by
  intro e he
  obtain ⟨a, rfl⟩ := he
  apply widePrimalLabel_mem_of_inPatch
  intro v hv
  apply wideInPatch_mono hkl
  cases a with
  | inl a =>
      rcases a with ⟨i, j⟩
      have hi := i.isLt
      have hj := j.isLt
      simp only [widePrimalLabel, translatedGridPrimalLabel,
        wideLowerLeft, GridCellularRectangles.bottomEdge] at hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;>
        simp only [WideInPatch, wideM, wideN, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one, Nat.cast_ofNat] at * <;>
        exact ⟨by omega, by omega, by omega, by omega⟩
  | inr a =>
      rcases a with ⟨i, j⟩
      have hi := i.isLt
      have hj := j.isLt
      simp only [widePrimalLabel, translatedGridPrimalLabel,
        wideLowerLeft, GridCellularRectangles.leftEdge] at hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;>
        simp only [WideInPatch, wideM, wideN, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one, Nat.cast_ofNat] at * <;>
        exact ⟨by omega, by omega, by omega, by omega⟩

/-- Every square stage is contained in the wide stage with the same index. -/
theorem stagePrimalLabel_mem_wide (k : ℕ) (a : StageEdge k) :
    stagePrimalLabel k a ∈ Set.range (widePrimalLabel k) := by
  cases a with
  | inl a =>
      rcases a with ⟨i, j⟩
      have hi := i.isLt
      have hj := j.isLt
      apply wideBottom_mem <;>
        simp only [WideInPatch, stageDim, lowerLeft, Nat.cast_mul,
          Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at * <;>
        exact ⟨by omega, by omega, by omega, by omega⟩
  | inr a =>
      rcases a with ⟨i, j⟩
      have hi := i.isLt
      have hj := j.isLt
      apply wideLeft_mem <;>
        simp only [WideInPatch, stageDim, lowerLeft, Nat.cast_mul,
          Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at * <;>
        exact ⟨by omega, by omega, by omega, by omega⟩

/-- Every wide stage is contained in the square stage of doubled index. -/
theorem widePrimalLabel_mem_stage_two (k : ℕ) (a : WideEdge k) :
    widePrimalLabel k a ∈ Set.range (stagePrimalLabel (2 * k)) := by
  cases a with
  | inl a =>
      rcases a with ⟨i, j⟩
      have hi := i.isLt
      have hj := j.isLt
      apply bottomEdge_mem_stage_of_inPatch <;>
        simp only [InPatch, wideM, wideN, wideLowerLeft, stageDim, Nat.cast_mul,
          Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at * <;>
        exact ⟨by omega, by omega, by omega, by omega⟩
  | inr a =>
      rcases a with ⟨i, j⟩
      have hi := i.isLt
      have hj := j.isLt
      apply leftEdge_mem_stage_of_inPatch <;>
        simp only [InPatch, wideM, wideN, wideLowerLeft, stageDim, Nat.cast_mul,
          Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at * <;>
        exact ⟨by omega, by omega, by omega, by omega⟩

/-- Every global grid bond occurs eventually in the wide family. -/
theorem widePrimalLabel_carrier_cofinal (e : gridGraph.edgeSet) :
    ∃ k : ℕ, ∀ l : ℕ, k ≤ l → e ∈ Set.range (widePrimalLabel l) := by
  obtain ⟨k, hk⟩ := stagePrimalLabel_carrier_cofinal e
  refine ⟨k, fun l hkl => widePrimalLabel_carrier_mono hkl ?_⟩
  obtain ⟨a, ha⟩ := hk k (Nat.le_refl k)
  rw [← ha]
  exact stagePrimalLabel_mem_wide k a

/-- The wide stages as finite boxes on the fixed grid bonds. -/
noncomputable def wideBox (k : ℕ) : FiniteBox gridGraph.edgeSet where
  Vertex := WideVertex k
  edges := wideEdges k
  source e := (rectanglePrimal (wideM k) (wideN k)).source
    ((wideLocalEdgeEquiv k).symm e)
  target e := (rectanglePrimal (wideM k) (wideN k)).target
    ((wideLocalEdgeEquiv k).symm e)

lemma wideBox_graph (k : ℕ) :
    (wideBox k).graph = (rectanglePrimal (wideM k) (wideN k)).reindex
      (wideLocalEdgeEquiv k) := rfl

/-- The exact non-square edge exhaustion. -/
noncomputable def wideExhaustion : BoxExhaustion gridGraph.edgeSet where
  box := wideBox
  monotone k l hkl := by
    intro e he
    exact (mem_wideEdges l e).2 (widePrimalLabel_carrier_mono hkl ((mem_wideEdges k e).1 he))
  covers e := by
    obtain ⟨k, hk⟩ := widePrimalLabel_carrier_cofinal e
    exact ⟨k, (mem_wideEdges k e).2 (hk k (Nat.le_refl k))⟩

@[simp] lemma wideExhaustion_box (k : ℕ) : wideExhaustion.box k = wideBox k := rfl
@[simp] lemma wideExhaustion_edges (k : ℕ) : (wideExhaustion.box k).edges = wideEdges k := rfl

end
end FK.PlaneTopology.WideRectangleDualLimit

namespace FK.PlaneTopology.WideRectangleDualLimit

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology
open FK.Finite FK.FinitePlane FK.Configuration FK.InfiniteVolume
open FK.NestedMixture FK.NestedFinDLR FK.InfiniteVolume.ConventionTransport
open FK.PlaneTopology.GridFrontier FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair FK.PlaneTopology.GridRectangleCofinal
open FK.PlaneTopology.GridRectangleDualLimit

noncomputable section

/-- The slightly smaller cell-centre core of a wide rectangle. -/
def WideInCore (k : ℕ) (v : GridV) : Prop :=
  -(k : ℤ) ≤ v.1 ∧ v.1 ≤ (k : ℤ) ∧
    -(2 * k : ℤ) ≤ v.2 ∧ v.2 ≤ (2 * k : ℤ)

/-- Interior face centres, without exterior side cells. -/
def wideInteriorCentre (k : ℕ) (c : Cell (wideM k) (wideN k)) : GridV :=
  wideCellCentre k (Sum.inl c)

lemma wideInCore_mono {k l : ℕ} (hkl : k ≤ l) {v : GridV}
    (h : WideInCore k v) : WideInCore l v := by
  have hkl' : (k : ℤ) ≤ l := by exact_mod_cast hkl
  rcases h with ⟨hx0, hx1, hy0, hy1⟩
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Every point in the wide core is represented by an actual interior cell. -/
theorem wideInteriorCentre_mem_of_inCore {k : ℕ} {v : GridV}
    (hv : WideInCore k v) : v ∈ Set.range (wideInteriorCentre k) := by
  rcases v with ⟨x, y⟩
  rcases hv with ⟨hx0, hx1, hy0, hy1⟩
  have hxi : 0 ≤ x + (k : ℤ) := by omega
  have hyj : 0 ≤ y + (2 * k : ℤ) := by omega
  have hxik : ((((x + (k : ℤ)).toNat : ℕ) : ℤ)) = x + (k : ℤ) :=
    Int.toNat_of_nonneg hxi
  have hyjk : ((((y + (2 * k : ℤ)).toNat : ℕ) : ℤ)) = y + (2 * k : ℤ) :=
    Int.toNat_of_nonneg hyj
  let i : Fin (wideM k + 1) := ⟨(x + (k : ℤ)).toNat, by
    simp only [wideM]
    omega⟩
  let j : Fin (wideN k + 1) := ⟨(y + (2 * k : ℤ)).toNat, by
    simp only [wideN]
    omega⟩
  refine ⟨(i, j), ?_⟩
  change (-(k : ℤ) + (i.val : ℤ), -(2 * k : ℤ) + (j.val : ℤ)) = (x, y)
  apply Prod.ext
  · change -(k : ℤ) + (((x + (k : ℤ)).toNat : ℕ) : ℤ) = x
    rw [hxik]
    ring
  · change -(2 * k : ℤ) + (((y + (2 * k : ℤ)).toNat : ℕ) : ℤ) = y
    rw [hyjk]
    ring

/-- Every represented face of a strictly smaller wide stage is an interior
face of the larger wide stage. -/
theorem wideCellCentre_mem_interior_of_lt {k l : ℕ} (hkl : k < l)
    (f : WideFace k) : wideCellCentre k f ∈ Set.range (wideInteriorCentre l) := by
  apply wideInteriorCentre_mem_of_inCore
  have hkl' : (k : ℤ) + 1 ≤ l := by exact_mod_cast hkl
  cases f with
  | inl c =>
      have hi := c.1.isLt
      have hj := c.2.isLt
      change WideInCore l (-(k : ℤ) + (c.1.val : ℤ),
        -(2 * k : ℤ) + (c.2.val : ℤ))
      simp only [wideM, wideN] at hi hj
      exact ⟨by omega, by omega, by omega, by omega⟩
  | inr e =>
      cases e with
      | bottom i =>
          have hi := i.isLt
          change WideInCore l (-(k : ℤ) + (i.val : ℤ),
            -(2 * k : ℤ) + (-1 : ℤ))
          simp only [wideM] at hi
          exact ⟨by omega, by omega, by omega, by omega⟩
      | top i =>
          have hi := i.isLt
          change WideInCore l (-(k : ℤ) + (i.val : ℤ),
            -(2 * k : ℤ) + ((4 * k + 1 : ℕ) : ℤ))
          simp only [wideM] at hi
          exact ⟨by omega, by omega, by omega, by omega⟩
      | left j =>
          have hj := j.isLt
          change WideInCore l (-(k : ℤ) + (-1 : ℤ),
            -(2 * k : ℤ) + (j.val : ℤ))
          simp only [wideN] at hj
          exact ⟨by omega, by omega, by omega, by omega⟩
      | right j =>
          have hj := j.isLt
          change WideInCore l (-(k : ℤ) + ((2 * k + 1 : ℕ) : ℤ),
            -(2 * k : ℤ) + (j.val : ℤ))
          simp only [wideN] at hj
          exact ⟨by omega, by omega, by omega, by omega⟩

/-- Every represented wide face, including exterior sides, is carrier-nested. -/
theorem wideCellCentre_carrier_mono {k l : ℕ} (hkl : k ≤ l) :
    Set.range (wideCellCentre k) ⊆ Set.range (wideCellCentre l) := by
  intro v hv
  by_cases h : k = l
  · subst l
    exact hv
  · have hlt : k < l := lt_of_le_of_ne hkl h
    obtain ⟨f, rfl⟩ := hv
    obtain ⟨c, hc⟩ := wideCellCentre_mem_interior_of_lt hlt f
    exact ⟨Sum.inl c, hc⟩

/-- Interior cells of the square and wide stages at the same index coincide
on their common horizontal core and fit in the wider vertical core. -/
theorem stageInteriorCentre_mem_wide (k : ℕ) (c : Cell (stageDim k) (stageDim k)) :
    stageInteriorCentre k c ∈ Set.range (wideInteriorCentre k) := by
  apply wideInteriorCentre_mem_of_inCore
  have hi := c.1.isLt
  have hj := c.2.isLt
  change WideInCore k (-(k : ℤ) + (c.1.val : ℤ),
    -(k : ℤ) + (c.2.val : ℤ))
  simp only [stageDim] at hi hj
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Eventually the wide family covers every original square face. -/
theorem eventually_mem_wideCellCentre (m : ℕ) (f : StageFace m) :
    ∀ᶠ n in atTop, stageCellCentre m f ∈ Set.range (wideCellCentre n) := by
  filter_upwards [eventually_ge_atTop (m + 1)] with n hn
  have hmn : m < n := by omega
  obtain ⟨c, hc⟩ := stageCellCentre_mem_interior_of_lt hmn f
  obtain ⟨d, hd⟩ := stageInteriorCentre_mem_wide n c
  exact ⟨Sum.inl d, hd.trans hc⟩

end
end FK.PlaneTopology.WideRectangleDualLimit

namespace FK.PlaneTopology.WideRectangleDualLimit

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology
open FK.InfiniteVolume FK.Finite FK.FinitePlane FK.Configuration
open FK.NestedMixture FK.NestedFinDLR FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.EdgeRelabel
open FK.PlaneTopology.GridFrontier FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair FK.PlaneTopology.GridRectangleCofinal
open FK.PlaneTopology.GridRectangleDualLimit

noncomputable section

/-- Source map of the exterior-wired wide dual box on global primal labels. -/
noncomputable def wideDualSource (k : ℕ) : (wideBox k).edges → WideFace k :=
  fun e => (repairedPair (wideM k) (wideN k)).dualSource
    ((wideLocalEdgeEquiv k).symm e)

/-- Target map of the exterior-wired wide dual box. -/
noncomputable def wideDualTarget (k : ℕ) : (wideBox k).edges → WideFace k :=
  fun e => (repairedPair (wideM k) (wideN k)).dualTarget
    ((wideLocalEdgeEquiv k).symm e)

noncomputable abbrev wideDualBox (k : ℕ) : FiniteBox gridGraph.edgeSet :=
  dualBox (wideBox k) (WideFace k) (wideDualSource k) (wideDualTarget k)

lemma wideDualBox_graph (k : ℕ) :
    (wideDualBox k).graph = (repairedPair (wideM k) (wideN k)).faceDual.reindex
      (wideLocalEdgeEquiv k) := rfl

lemma wideCellCentre_dualSource (k : ℕ) (a : WideEdge k) :
    wideCellCentre k ((repairedPair (wideM k) (wideN k)).dualSource a) =
      translatedGlobalLo (wideLowerLeft k) a := by
  change wideLowerLeft k + cellCentre
    ((repairedPair (wideM k) (wideN k)).dualSource a) = wideLowerLeft k + globalLo a
  rw [cellCentre_dualSource]

lemma wideCellCentre_dualTarget (k : ℕ) (a : WideEdge k) :
    wideCellCentre k ((repairedPair (wideM k) (wideN k)).dualTarget a) =
      translatedGlobalHi (wideLowerLeft k) a := by
  change wideLowerLeft k + cellCentre
    ((repairedPair (wideM k) (wideN k)).dualTarget a) = wideLowerLeft k + globalHi a
  rw [cellCentre_dualTarget]

/-- The lower/left dual centre is determined by the actual global bond. -/
lemma wideGlobalLo_eq_of_label_eq {k l : ℕ} {a : WideEdge k} {b : WideEdge l}
    (h : widePrimalLabel k a = widePrimalLabel l b) :
    translatedGlobalLo (wideLowerLeft k) a = translatedGlobalLo (wideLowerLeft l) b := by
  cases a with
  | inl a =>
      rcases a with ⟨i, j⟩
      cases b with
      | inl b =>
          rcases b with ⟨i', j'⟩
          have hp : (-(k : ℤ) + (i.val : ℤ), -(2 * k : ℤ) + (j.val : ℤ)) =
              (-(l : ℤ) + (i'.val : ℤ), -(2 * l : ℤ) + (j'.val : ℤ)) :=
            bottomEdge_injective h
          simp only [translatedGlobalLo, globalLo, wideLowerLeft, Prod.add_def]
          apply Prod.ext
          · have hx := congrArg (fun z : GridV => z.1) hp
            dsimp at hx ⊢
            omega
          · have hy := congrArg Prod.snd hp
            dsimp at hy ⊢
            omega
      | inr b => exact (bottomEdge_ne_leftEdge _ _ _ _ h).elim
  | inr a =>
      rcases a with ⟨i, j⟩
      cases b with
      | inl b => exact (bottomEdge_ne_leftEdge _ _ _ _ h.symm).elim
      | inr b =>
          rcases b with ⟨i', j'⟩
          have hp : (-(k : ℤ) + (i.val : ℤ), -(2 * k : ℤ) + (j.val : ℤ)) =
              (-(l : ℤ) + (i'.val : ℤ), -(2 * l : ℤ) + (j'.val : ℤ)) :=
            leftEdge_injective h
          simp only [translatedGlobalLo, globalLo, wideLowerLeft, Prod.add_def]
          apply Prod.ext
          · have hx := congrArg Prod.fst hp
            dsimp at hx ⊢
            omega
          · have hy := congrArg (fun z : GridV => z.2) hp
            dsimp at hy ⊢
            omega

/-- The upper/right dual centre is likewise determined by the global bond. -/
lemma wideGlobalHi_eq_of_label_eq {k l : ℕ} {a : WideEdge k} {b : WideEdge l}
    (h : widePrimalLabel k a = widePrimalLabel l b) :
    translatedGlobalHi (wideLowerLeft k) a = translatedGlobalHi (wideLowerLeft l) b := by
  cases a with
  | inl a =>
      rcases a with ⟨i, j⟩
      cases b with
      | inl b =>
          rcases b with ⟨i', j'⟩
          have hp : (-(k : ℤ) + (i.val : ℤ), -(2 * k : ℤ) + (j.val : ℤ)) =
              (-(l : ℤ) + (i'.val : ℤ), -(2 * l : ℤ) + (j'.val : ℤ)) :=
            bottomEdge_injective h
          simpa [translatedGlobalHi, globalHi, wideLowerLeft, Prod.add_def] using
            congrArg id hp
      | inr b => exact (bottomEdge_ne_leftEdge _ _ _ _ h).elim
  | inr a =>
      rcases a with ⟨i, j⟩
      cases b with
      | inl b => exact (bottomEdge_ne_leftEdge _ _ _ _ h.symm).elim
      | inr b =>
          rcases b with ⟨i', j'⟩
          have hp : (-(k : ℤ) + (i.val : ℤ), -(2 * k : ℤ) + (j.val : ℤ)) =
              (-(l : ℤ) + (i'.val : ℤ), -(2 * l : ℤ) + (j'.val : ℤ)) :=
            leftEdge_injective h
          simpa [translatedGlobalHi, globalHi, wideLowerLeft, Prod.add_def] using
            congrArg id hp

/-- Vertex/edge nesting of the actual wide exterior-wired dual boxes. -/
noncomputable def wideDualNested {k l : ℕ} (hkl : k ≤ l) :
    NestedBox (wideDualBox k) (wideDualBox l) where
  edge_sub := fun e he => wideExhaustion.monotone hkl he
  vert := fun f => Classical.choose
    (wideCellCentre_carrier_mono hkl (Set.mem_range_self f))
  vert_inj := by
    intro f g hfg
    apply wideCellCentre_injective k
    have hf := Classical.choose_spec
      (wideCellCentre_carrier_mono hkl (Set.mem_range_self f))
    have hg := Classical.choose_spec
      (wideCellCentre_carrier_mono hkl (Set.mem_range_self g))
    exact hf.symm.trans ((congrArg (wideCellCentre l) hfg).trans hg)
  src := by
    intro e
    apply wideCellCentre_injective l
    let f := Classical.choose (wideCellCentre_carrier_mono hkl
      (Set.mem_range_self ((wideDualBox k).source e)))
    have hf := Classical.choose_spec (wideCellCentre_carrier_mono hkl
      (Set.mem_range_self ((wideDualBox k).source e)))
    change wideCellCentre l ((wideDualBox l).source
      ⟨e.1, wideExhaustion.monotone hkl e.2⟩) = wideCellCentre l f
    rw [hf]
    change wideCellCentre l ((repairedPair (wideM l) (wideN l)).dualSource
      ((wideLocalEdgeEquiv l).symm ⟨e.1, wideExhaustion.monotone hkl e.2⟩)) =
      wideCellCentre k ((repairedPair (wideM k) (wideN k)).dualSource
        ((wideLocalEdgeEquiv k).symm e))
    rw [wideCellCentre_dualSource, wideCellCentre_dualSource]
    apply wideGlobalLo_eq_of_label_eq
    rw [widePrimalLabel_wideLocalEdgeEquiv_symm]
    exact (widePrimalLabel_wideLocalEdgeEquiv_symm k e).symm
  tgt := by
    intro e
    apply wideCellCentre_injective l
    let f := Classical.choose (wideCellCentre_carrier_mono hkl
      (Set.mem_range_self ((wideDualBox k).target e)))
    have hf := Classical.choose_spec (wideCellCentre_carrier_mono hkl
      (Set.mem_range_self ((wideDualBox k).target e)))
    change wideCellCentre l ((wideDualBox l).target
      ⟨e.1, wideExhaustion.monotone hkl e.2⟩) = wideCellCentre l f
    rw [hf]
    change wideCellCentre l ((repairedPair (wideM l) (wideN l)).dualTarget
      ((wideLocalEdgeEquiv l).symm ⟨e.1, wideExhaustion.monotone hkl e.2⟩)) =
      wideCellCentre k ((repairedPair (wideM k) (wideN k)).dualTarget
        ((wideLocalEdgeEquiv k).symm e))
    rw [wideCellCentre_dualTarget, wideCellCentre_dualTarget]
    apply wideGlobalHi_eq_of_label_eq
    rw [widePrimalLabel_wideLocalEdgeEquiv_symm]
    exact (widePrimalLabel_wideLocalEdgeEquiv_symm k e).symm

/-- The wide dual boxes form a genuine growing family. -/
noncomputable def wideDualGrowingFamily : GrowingFamily gridGraph.edgeSet where
  box := wideDualBox
  edges_mono := fun _ _ hkl => wideExhaustion.monotone hkl
  covers := wideExhaustion.covers
  nest := fun _ _ hkl => wideDualNested hkl

theorem wideDualGrowingFamily_exh :
    wideDualGrowingFamily.exh = dualExhaustion wideExhaustion
      (fun k => WideFace k) wideDualSource wideDualTarget := rfl

/-- The crossed actual-grid-dual growing family. -/
noncomputable def wideDualCrossFamily : GrowingFamily gridDual.edgeSet :=
  FK.InfiniteVolume.EdgeRelabel.growingFamily wideDualGrowingFamily gridCrossEquiv

/-- Cell-centre embedding data for the crossed wide family. -/
noncomputable def wideDualCrossData :
    SimpleGraphBoxData gridDual wideDualCrossFamily.box where
  vertex k := wideCellCentre k
  endpoint k f := by
    let b₀ := FK.InfiniteVolume.EdgeRelabel.localEdge (wideDualBox k) gridCrossEquiv f
    let b : ↥(wideEdges k) := ⟨b₀.1, b₀.2⟩
    let a := (wideLocalEdgeEquiv k).symm b
    change s(wideCellCentre k ((repairedPair (wideM k) (wideN k)).dualSource a),
      wideCellCentre k ((repairedPair (wideM k) (wideN k)).dualTarget a)) = f.1.1
    have hlabel : (wideGlobalEmbedding k).dual.label a = f.1 := by
      change gridCrossEquiv (widePrimalLabel k a) = f.1
      rw [widePrimalLabel_wideLocalEdgeEquiv_symm]
      exact Equiv.apply_symm_apply gridCrossEquiv f.1
    exact ((wideGlobalEmbedding k).dual.endpoint a).trans (congrArg Subtype.val hlabel)

lemma wideDualCrossData_vertex_injective (k : ℕ) :
    Function.Injective (wideDualCrossData.vertex k) := wideCellCentre_injective k

lemma wideDualCrossData_nest_compat {k n : ℕ} (hkn : k ≤ n)
    (x : (wideDualCrossFamily.box k).Vertex) :
    wideDualCrossData.vertex n ((wideDualCrossFamily.nest k n hkn).vert x) =
      wideDualCrossData.vertex k x := by
  change wideCellCentre n ((wideDualNested hkn).vert x) = wideCellCentre k x
  exact Classical.choose_spec (wideCellCentre_carrier_mono hkn (Set.mem_range_self x))

end
end FK.PlaneTopology.WideRectangleDualLimit

namespace FK.PlaneTopology.WideRectangleDualLimit

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology
open FK.InfiniteVolume FK.Finite FK.FinitePlane FK.Configuration
open FK.NestedMixture FK.NestedFinDLR FK.InfiniteVolume.ConventionTransport
open FK.PlaneTopology.GridFrontier FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair FK.PlaneTopology.GridRectangleCofinal
open FK.PlaneTopology.GridRectangleDualLimit

noncomputable section

/-- Crossed dual-star containment for the wide changed-face boxes. -/
def WideCrossStarContained (k : ℕ) (c : WideFace k) : Prop :=
  ∀ e : gridGraph.edgeSet,
    wideCellCentre k c ∈ ((gridCrossEquiv e : gridDual.edgeSet) : Sym2 GridV) →
      e ∈ wideEdges k

/-- The exact bounding shell, one dual step beyond the primal patch. -/
def WideFaceShell (k : ℕ) (v : GridV) : Prop :=
  -(k : ℤ) - 1 ≤ v.1 ∧ v.1 ≤ (k : ℤ) + 1 ∧
    -(2 * k : ℤ) - 1 ≤ v.2 ∧ v.2 ≤ (2 * k : ℤ) + 1

/-- One dual-grid step directly outward from every exterior side face. -/
def wideExteriorOutward (k : ℕ) : ExteriorCell (wideM k) (wideN k) → GridV
  | ExteriorCell.bottom i => (-(k : ℤ) + (i.val : ℤ), -(2 * k : ℤ) - 2)
  | ExteriorCell.top i => (-(k : ℤ) + (i.val : ℤ), (2 * k : ℤ) + 2)
  | ExteriorCell.left j => (-(k : ℤ) - 2, -(2 * k : ℤ) + (j.val : ℤ))
  | ExteriorCell.right j => ((k : ℤ) + 2, -(2 * k : ℤ) + (j.val : ℤ))

lemma wideExteriorOutward_not_mem_faceShell (k : ℕ)
    (e : ExteriorCell (wideM k) (wideN k)) :
    ¬ WideFaceShell k (wideExteriorOutward k e) := by
  cases e <;> simp only [wideExteriorOutward, WideFaceShell] <;> omega

lemma gridAdj_wideCellCentre_exteriorOutward (k : ℕ)
    (e : ExteriorCell (wideM k) (wideN k)) :
    gridAdj (wideCellCentre k (Sum.inr e)) (wideExteriorOutward k e) := by
  cases e with
  | bottom i =>
      simp only [wideCellCentre, translatedCellCentre, cellCentre,
        wideExteriorOutward, wideLowerLeft, gridAdj, Prod.add_def]
      exact Or.inl ⟨trivial, Or.inl (by omega)⟩
  | top i =>
      simp only [wideCellCentre, translatedCellCentre, cellCentre,
        wideExteriorOutward, wideLowerLeft, gridAdj, Prod.add_def, wideN,
        Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      exact Or.inl ⟨trivial, Or.inr (by omega)⟩
  | left j =>
      simp only [wideCellCentre, translatedCellCentre, cellCentre,
        wideExteriorOutward, wideLowerLeft, gridAdj, Prod.add_def]
      exact Or.inr ⟨trivial, Or.inl (by omega)⟩
  | right j =>
      simp only [wideCellCentre, translatedCellCentre, cellCentre,
        wideExteriorOutward, wideLowerLeft, gridAdj, Prod.add_def, wideM,
        Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      exact Or.inr ⟨trivial, Or.inr (by omega)⟩

lemma inWideFaceShell_of_mem_wideCellCentre {k : ℕ} {v : GridV}
    (hv : v ∈ Set.range (wideCellCentre k)) : WideFaceShell k v := by
  obtain ⟨f, rfl⟩ := hv
  cases f with
  | inl c =>
      have hi := c.1.isLt
      have hj := c.2.isLt
      change WideFaceShell k (-(k : ℤ) + (c.1.val : ℤ),
        -(2 * k : ℤ) + (c.2.val : ℤ))
      simp only [wideM, wideN] at hi hj
      exact ⟨by omega, by omega, by omega, by omega⟩
  | inr e =>
      cases e with
      | bottom i =>
          have hi := i.isLt
          change WideFaceShell k (-(k : ℤ) + (i.val : ℤ),
            -(2 * k : ℤ) + (-1 : ℤ))
          simp only [wideM] at hi
          exact ⟨by omega, by omega, by omega, by omega⟩
      | top i =>
          have hi := i.isLt
          change WideFaceShell k (-(k : ℤ) + (i.val : ℤ),
            -(2 * k : ℤ) + ((4 * k + 1 : ℕ) : ℤ))
          simp only [wideM] at hi
          exact ⟨by omega, by omega, by omega, by omega⟩
      | left j =>
          have hj := j.isLt
          change WideFaceShell k (-(k : ℤ) + (-1 : ℤ),
            -(2 * k : ℤ) + (j.val : ℤ))
          simp only [wideN] at hj
          exact ⟨by omega, by omega, by omega, by omega⟩
      | right j =>
          have hj := j.isLt
          change WideFaceShell k (-(k : ℤ) + ((2 * k + 1 : ℕ) : ℤ),
            -(2 * k : ℤ) + (j.val : ℤ))
          simp only [wideN] at hj
          exact ⟨by omega, by omega, by omega, by omega⟩

/-- Interior cells have singleton exterior-wired boundary classes. -/
theorem hasSingletonBoundaryClass_wideExterior_inl (k : ℕ)
    (c : Cell (wideM k) (wideN k)) :
    (wideDualBox k).graph.HasSingletonBoundaryClass
      (exteriorBoundary (wideM k) (wideN k)) (Sum.inl c) := by
  intro u hu
  change collapseFace (Sum.inl c) = collapseFace u at hu
  cases u with
  | inl d => exact congrArg Sum.inl (Option.some.inj hu).symm
  | inr e => simp [collapseFace] at hu

/-- Exterior wiring is a source outer-boundary condition on every wide box. -/
theorem hasSingletonBoundaryClass_wideExterior_of_crossStarContained
    {k : ℕ} {c : WideFace k} (hc : WideCrossStarContained k c) :
    (wideDualBox k).graph.HasSingletonBoundaryClass
      (exteriorBoundary (wideM k) (wideN k)) c := by
  cases c with
  | inl c => exact hasSingletonBoundaryClass_wideExterior_inl k c
  | inr e =>
      exfalso
      let v : GridV := wideExteriorOutward k e
      let f : gridDual.edgeSet := ⟨s(wideCellCentre k (Sum.inr e), v),
        gridAdj_wideCellCentre_exteriorOutward k e⟩
      have hinc : wideCellCentre k (Sum.inr e) ∈
          ((gridCrossEquiv (gridCrossEquiv.symm f) : gridDual.edgeSet) : Sym2 GridV) := by
        rw [Equiv.apply_symm_apply]
        simp [f]
      have he := hc (gridCrossEquiv.symm f) hinc
      rw [mem_wideEdges] at he
      obtain ⟨a, ha⟩ := he
      have hlabel : (wideGlobalEmbedding k).dual.label a = f := by
        change gridCrossEquiv (widePrimalLabel k a) = f
        rw [ha, Equiv.apply_symm_apply]
      have hv : v ∈ s(wideCellCentre k
          ((repairedPair (wideM k) (wideN k)).dualSource a),
          wideCellCentre k ((repairedPair (wideM k) (wideN k)).dualTarget a)) := by
        change v ∈ s((wideGlobalEmbedding k).dual.vertex
          ((repairedPair (wideM k) (wideN k)).faceDual.source a),
          (wideGlobalEmbedding k).dual.vertex
            ((repairedPair (wideM k) (wideN k)).faceDual.target a))
        rw [(wideGlobalEmbedding k).dual.endpoint a, hlabel]
        simp [f]
      rcases Sym2.mem_iff.mp hv with hv | hv
      · have hvr : v ∈ Set.range (wideCellCentre k) :=
          ⟨(repairedPair (wideM k) (wideN k)).dualSource a, hv.symm⟩
        exact wideExteriorOutward_not_mem_faceShell k e
          (inWideFaceShell_of_mem_wideCellCentre hvr)
      · have hvr : v ∈ Set.range (wideCellCentre k) :=
          ⟨(repairedPair (wideM k) (wideN k)).dualTarget a, hv.symm⟩
        exact wideExteriorOutward_not_mem_faceShell k e
          (inWideFaceShell_of_mem_wideCellCentre hvr)

/-- Source-boundary package used by global DLR closure. -/
def WideCrossSourceBoundaryClass {k : ℕ} (ξ : (wideDualBox k).BoundaryPartition) : Prop :=
  ∀ c, WideCrossStarContained k c →
    (wideDualBox k).graph.HasSingletonBoundaryClass ξ c

lemma exteriorBoundary_wideCrossSourceBoundaryClass (k : ℕ) :
    WideCrossSourceBoundaryClass (exteriorBoundary (wideM k) (wideN k)) := by
  intro c hc
  exact hasSingletonBoundaryClass_wideExterior_of_crossStarContained hc

lemma starContained_wideDualCrossData_iff {k : ℕ} {c : WideFace k} :
    wideDualCrossData.StarContained k c ↔ WideCrossStarContained k c := by
  constructor
  · intro hc e he
    have hf : gridCrossEquiv e ∈ (wideDualCrossFamily.box k).edges := hc _ he
    have hs := Finset.mem_map_equiv.mp hf
    simp only [Equiv.symm_apply_apply] at hs
    exact hs
  · intro hc f hf
    apply Finset.mem_map_equiv.mpr
    have he : wideCellCentre k c ∈
        ((gridCrossEquiv (gridCrossEquiv.symm f) : gridDual.edgeSet) : Sym2 GridV) := by
      rw [Equiv.apply_symm_apply]
      exact hf
    have hs := hc (gridCrossEquiv.symm f) he
    exact hs

lemma hasSourceBoundaryClass_wideDualCrossData {k : ℕ}
    {ξ : (wideDualBox k).BoundaryPartition}
    (hξ : WideCrossSourceBoundaryClass ξ) :
    Prop42Source.HasSourceBoundaryClass wideDualCrossData ξ := by
  intro c hc
  exact hξ c (starContained_wideDualCrossData_iff.mp hc)

lemma externallySupportedOn_wideDualCrossData {k : ℕ}
    {ξ : (wideDualBox k).BoundaryPartition}
    (hξ : WideCrossSourceBoundaryClass ξ) :
    NestedFinDLR.ExternallySupportedOn
      (NestedFinDLR.constantBoxData wideDualCrossData k) ξ := by
  have hsource := hasSourceBoundaryClass_wideDualCrossData hξ
  intro u v hne huv
  have hu : ¬ wideDualCrossData.StarContained k u := by
    intro hu
    have hvu : v = u := hsource u hu v huv
    exact hne hvu.symm
  have hv : ¬ wideDualCrossData.StarContained k v := by
    intro hv
    have huv' : u = v := hsource v hv u (ξ.iseqv.symm huv)
    exact hne huv'
  simp only [SimpleGraphBoxData.StarContained] at hu hv
  push Not at hu hv
  obtain ⟨eu, hue, heu⟩ := hu
  obtain ⟨ev, hve, hev⟩ := hv
  exact ⟨⟨eu, heu, by simpa only [NestedFinDLR.constantBoxData_vertex] using hue⟩,
    ⟨ev, hev, by simpa only [NestedFinDLR.constantBoxData_vertex] using hve⟩⟩

lemma exteriorBoundary_externallySupported_wideDualCrossData (k : ℕ) :
    NestedFinDLR.ExternallySupportedOn
      (NestedFinDLR.constantBoxData wideDualCrossData k)
      (exteriorBoundary (wideM k) (wideN k)) := by
  exact externallySupportedOn_wideDualCrossData
    (exteriorBoundary_wideCrossSourceBoundaryClass k)

end
end FK.PlaneTopology.WideRectangleDualLimit

namespace FK.PlaneTopology.WideRectangleDualLimit

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology
open FK.InfiniteVolume FK.Finite FK.FinitePlane FK.Configuration
open FK.NestedMixture FK.NestedFinDLR FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.EdgeRelabel
open FK.PlaneTopology.GridFrontier FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair FK.PlaneTopology.GridRectangleCofinal
open FK.PlaneTopology.GridRectangleDualLimit

noncomputable section

/-- The repaired exterior-wired dual FK law on a wide local edge type. -/
noncomputable def wideDualFK (k : ℕ) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) :=
  (repairedPair (wideM k) (wideN k)).faceDual.fkPMF hq hp
    (exteriorBoundary (wideM k) (wideN k))

lemma wideDualFK_apply (k : ℕ) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (ω : WideEdge k → Bool) :
    wideDualFK k hq hp ω = (rectangleDual (wideM k) (wideN k)).fkPMF hq hp
      (rectangleDual (wideM k) (wideN k)).freeBoundary ω := by
  exact repaired_fkPMF_apply hq hp ω

/-- Normalized rectangle duality transported to the exterior-wired law. -/
theorem wide_fkPMF_exterior_duality (k : ℕ) (q p : NNReal)
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    PMF.map (dualEquiv (Equiv.refl (WideEdge k)))
        ((rectanglePair (wideM k) (wideN k)).primal.fkPMF hq hp₁.le
          (rectanglePair (wideM k) (wideN k)).primal.freeBoundary) =
      wideDualFK k hq (dualParameter_le_one hq hp₁.le) := by
  rw [fkPMF_rectangle_duality (wideM k) (wideN k) q p hq hp₀ hp₁]
  apply PMF.ext
  intro η
  exact (wideDualFK_apply k hq (dualParameter_le_one hq hp₁.le) η).symm

/-- Pointwise free-primal/exterior-wired-dual identity on wide local labels. -/
theorem wide_fkPMF_exterior_apply (k : ℕ) (q p : NNReal)
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) (ω : WideEdge k → Bool) :
    (rectanglePrimal (wideM k) (wideN k)).fkPMF hq hp₁.le
        (rectanglePrimal (wideM k) (wideN k)).freeBoundary ω =
      wideDualFK k hq (dualParameter_le_one hq hp₁.le)
        (dualConfig (Equiv.refl (WideEdge k)) ω) := by
  have h := congrArg (fun ν : PMF (WideEdge k → Bool) =>
      ν (dualConfig (Equiv.refl (WideEdge k)) ω))
    (wide_fkPMF_exterior_duality k q p hq hp₀ hp₁)
  have h' := (pmf_map_equiv_apply
    ((rectanglePrimal (wideM k) (wideN k)).fkPMF hq hp₁.le
      (rectanglePrimal (wideM k) (wideN k)).freeBoundary)
    (dualEquiv (Equiv.refl (WideEdge k)))
    (dualConfig (Equiv.refl (WideEdge k)) ω)).symm.trans h
  have hsymm : (dualEquiv (Equiv.refl (WideEdge k))).symm
      (dualConfig (Equiv.refl (WideEdge k)) ω) = ω :=
    (dualEquiv (Equiv.refl (WideEdge k))).symm_apply_apply ω
  rw [hsymm] at h'
  exact h'

lemma wideBox_fkPMF_reindex (k : ℕ) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (ω : (wideBox k).Interior) :
    (wideBox k).graph.fkPMF hq hp
        (rectanglePrimal (wideM k) (wideN k)).freeBoundary ω =
      (rectanglePrimal (wideM k) (wideN k)).fkPMF hq hp
        (rectanglePrimal (wideM k) (wideN k)).freeBoundary
        (fun a => ω (wideLocalEdgeEquiv k a)) := by
  exact FK.Finite.LabelledMultigraph.fkPMF_reindex
    (rectanglePrimal (wideM k) (wideN k)) (wideLocalEdgeEquiv k)
    hq hp (rectanglePrimal (wideM k) (wideN k)).freeBoundary ω

lemma wideDualBox_fkPMF_reindex (k : ℕ) {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (ω : (wideDualBox k).Interior) :
    (wideDualBox k).graph.fkPMF hq hp (exteriorBoundary (wideM k) (wideN k)) ω =
      (repairedPair (wideM k) (wideN k)).faceDual.fkPMF hq hp
        (exteriorBoundary (wideM k) (wideN k))
        (fun a => ω (wideLocalEdgeEquiv k a)) := by
  exact FK.Finite.LabelledMultigraph.fkPMF_reindex
    (repairedPair (wideM k) (wideN k)).faceDual (wideLocalEdgeEquiv k)
    hq hp (exteriorBoundary (wideM k) (wideN k)) ω

/-- Exact equation (12) for every wide global finite box. -/
theorem wideBox_fkPMF_exterior_duality (k : ℕ) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∀ (_η : (wideBox k).Exterior) (ω : (wideBox k).Interior),
      (wideBox k).graph.fkPMF hq hp₁.le
          (rectanglePrimal (wideM k) (wideN k)).freeBoundary ω =
        (wideDualBox k).graph.fkPMF hq (dualParameter_le_one hq hp₁.le)
          (exteriorBoundary (wideM k) (wideN k)) (intDual (wideBox k) ω) := by
  intro _η ω
  rw [wideBox_fkPMF_reindex, wideDualBox_fkPMF_reindex]
  let τ : WideEdge k → Bool := fun a => ω (wideLocalEdgeEquiv k a)
  have hcomp : (fun a => intDual (wideBox k) ω (wideLocalEdgeEquiv k a)) =
      dualConfig (Equiv.refl (WideEdge k)) τ := by
    funext a
    rw [intDual_apply]
    rfl
  change (rectanglePrimal (wideM k) (wideN k)).fkPMF hq hp₁.le
      (rectanglePrimal (wideM k) (wideN k)).freeBoundary
      (fun a => ω (wideLocalEdgeEquiv k a)) =
    wideDualFK k hq (dualParameter_le_one hq hp₁.le)
      (fun a => intDual (wideBox k) ω (wideLocalEdgeEquiv k a))
  have hlocal := wide_fkPMF_exterior_apply k q p hq hp₀ hp₁ τ
  exact hlocal.trans (congrArg (wideDualFK k hq (dualParameter_le_one hq hp₁.le)) hcomp.symm)

/-- Complementing a free-primal wide limit gives an exterior-wired dual limit. -/
theorem tendsto_wide_conditionalLaw_cfgDual {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (η : ∀ k, (wideExhaustion.box k).Exterior)
    (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hμ : Tendsto (fun k => (wideExhaustion.box k).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (wideM k) (wideN k)).freeBoundary) (η k))
      atTop (𝓝 μ)) :
    Tendsto (fun k => (wideDualBox k).conditionalLaw hq
      (dualParameter_le_one hq hp₁.le)
      (fun _ => exteriorBoundary (wideM k) (wideN k)) (extDual (wideBox k) (η k)))
      atTop (𝓝 (ProbabilityMeasure.map μ (cfgDual gridGraph.edgeSet))) := by
  exact tendsto_conditionalLaw_cfgDual wideExhaustion (fun k => WideFace k)
    wideDualSource wideDualTarget hq hp₁.le
    (fun k _ => (rectanglePrimal (wideM k) (wideN k)).freeBoundary)
    (fun _ => measurable_const)
    (fun k _ => exteriorBoundary (wideM k) (wideN k))
    (fun _ => measurable_const)
    (fun k => wideBox_fkPMF_exterior_duality k hq hp₀ hp₁) η μ hμ

/-- Every crossed wide exterior-wired dual limit has the geometric free-DLR
law when the prime upper product is subcritical. -/
theorem mem_dlr_wideDualCross_of_subcritical_prime
    {q r : NNReal} (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (α : ∀ k, (wideDualBox k).BoundaryPartition)
    (hα : ∀ k, WideCrossSourceBoundaryClass (α k))
    (ν : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hν : IsFKLimit wideDualGrowingFamily.exh hq hr₁.le α ν)
    (hs : ∀ x : GridV,
      ((primeUnitInterval hq hr₁ : unitInterval) : ℝ) <
        CurvatureVariance.Infra.Percolation.criticalProb gridDual x) :
    ProbabilityMeasure.map ν (config gridCrossEquiv) ∈
      DLRMeasures wideDualCrossFamily.exh wideDualCrossData.free hq hr₁.le := by
  let νd : ProbabilityMeasure (Configuration gridDual.edgeSet) :=
    ProbabilityMeasure.map ν (config gridCrossEquiv)
  let s : unitInterval := primeUnitInterval hq hr₁
  let ρ : ProbabilityMeasure (Configuration gridDual.edgeSet) :=
    FKLimit.bernoulliProduct (fun _ => s)
  have hlim : IsFKLimit wideDualCrossFamily.exh hq hr₁.le α νd := by
    exact FK.InfiniteVolume.EdgeRelabel.isFKLimit_map
      wideDualGrowingFamily.exh gridCrossEquiv hq hr₁.le α ν hν
  have hdom : ∀ n, FKLimit.StochasticallyDominates ρ
      ((wideDualCrossFamily.box n).finiteVolumeLaw hq hr₁.le (α n)) := by
    intro n
    have hprime := stochasticallyDominates_bernoulliPrime_finiteVolumeLaw
      (wideDualBox n) hq hr₀ hr₁ hq1 (α n)
    have hmap := FK.InfiniteVolume.EdgeRelabel.stochasticallyDominates_map_config
      gridCrossEquiv ρ ((wideDualBox n).finiteVolumeLaw hq hr₁.le (α n)) hprime
    rw [map_bernoulliProduct_config, map_finiteVolumeLaw] at hmap
    exact hmap
  have hnoPerc : ∀ x : GridV, (ρ : Measure (Configuration gridDual.edgeSet))
      {ω | {z : GridV | CurvatureVariance.Infra.Percolation.OpenConnected
        gridDual ω Set.univ x z}.Infinite} = 0 :=
    bernoulliProduct_prime_noPerc_of_subcritical
      FK.SquareLatticeStar.grid_connected hq hr₁ hs
  have hglobal : ∀ᵐ ω ∂(νd : Measure (Configuration gridDual.edgeSet)),
      GlobalAtMostOne gridDual ω :=
    ae_globalAtMostOne_of_dominated_fkLimit
      FK.SquareLatticeStar.grid_connected wideDualCrossFamily.exh hq hr₁.le α νd
      ρ hlim hdom hnoPerc
  exact NestedFinDLR.GlobalClosure.mem_dlrMeasures_of_globalAtMostOne_growingFamily_outerStage
    FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin
    wideDualCrossFamily wideDualCrossData wideDualCrossData_vertex_injective
    hq hr₀ hr₁ α hlim
    (fun {_ _} hkn x => wideDualCrossData_nest_compat hkn x)
    (fun n => externallySupportedOn_wideDualCrossData (hα n))
    wideDualCrossData.free wideDualCrossData.free_isGeometric hglobal

/-- The original square's crossed edge carrier embeds in the same-index wide
carrier. -/
lemma stageDualCross_edges_subset_wide (k : ℕ) :
    (stageDualCrossFamily.box k).edges ⊆ (wideDualCrossFamily.box k).edges := by
  intro f hf
  have hf0 := Finset.mem_map_equiv.mp hf
  have hs : gridCrossEquiv.symm f ∈ wideEdges k := (mem_wideEdges k _).2 (by
    obtain ⟨a, ha⟩ := (mem_stageEdges k _).1 hf0
    rw [← ha]
    exact stagePrimalLabel_mem_wide k a)
  exact Finset.mem_map_equiv.mpr hs

/-- Every original square crossed box embeds eventually in a wide crossed box,
with compatible global cell-centre data. -/
theorem eventually_nonempty_weakNestedBox_wideDualCross_stage (m : ℕ) :
    ∀ᶠ n in atTop, ∃ N : WeakNestedBox (stageDualCrossFamily.box m)
      (wideDualCrossFamily.box n), ∀ x,
      (NestedFinDLR.constantBoxData wideDualCrossData n).vertex 0 (N.vert x) =
        (NestedFinDLR.constantBoxData stageDualCrossData m).vertex 0 x := by
  let S : Finset GridV := Finset.univ.image
    (fun x : (stageDualCrossFamily.box m).Vertex => stageDualCrossData.vertex m x)
  have hS : ∀ᶠ n in atTop, ∀ v ∈ S, v ∈ Set.range (wideDualCrossData.vertex n) := by
    rw [Finset.eventually_all]
    intro v hv
    obtain ⟨f, _hf, rfl⟩ := Finset.mem_image.mp hv
    exact eventually_mem_wideCellCentre m f
  filter_upwards [eventually_ge_atTop m, hS] with n hn hv
  let hedge : (stageDualCrossFamily.box m).edges ⊆ (wideDualCrossFamily.box n).edges :=
    fun _ he => stageDualCross_edges_subset_wide n
      (stageDualCrossFamily.edges_mono m n hn _ he)
  have hcv : ∀ x, (NestedFinDLR.constantBoxData stageDualCrossData m).vertex 0 x ∈
      Set.range ((NestedFinDLR.constantBoxData wideDualCrossData n).vertex 0) := by
    intro x
    exact hv _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
  let N := weakNestedBoxOfVertexCover
    (NestedFinDLR.constantBoxData stageDualCrossData m)
    (NestedFinDLR.constantBoxData wideDualCrossData n)
    (stageDualCrossData_vertex_injective m)
    (wideDualCrossData_vertex_injective n) hedge hcv
  exact ⟨N, weakNestedBoxOfVertexCover_vertex
    (NestedFinDLR.constantBoxData stageDualCrossData m)
    (NestedFinDLR.constantBoxData wideDualCrossData n)
    (stageDualCrossData_vertex_injective m)
    (wideDualCrossData_vertex_injective n) hedge hcv⟩

/-- A crossed wide dual limit restricts to the original square crossed class. -/
theorem mem_dlr_stageDualCross_of_mem_wideDualCross
    {q r : NNReal} (hq : 0 < q) (hr₀ : 0 < r) (hr₁ : r < 1)
    (ν : ProbabilityMeasure (Configuration gridDual.edgeSet))
    (hν : ν ∈ DLRMeasures wideDualCrossFamily.exh wideDualCrossData.free hq hr₁.le) :
    ν ∈ DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le := by
  intro m
  obtain ⟨n, N, hvert⟩ := (eventually_nonempty_weakNestedBox_wideDualCross_stage m).exists
  exact N.isDLR_free_of_isDLR_large
    (NestedFinDLR.constantBoxData stageDualCrossData m)
    (NestedFinDLR.constantBoxData wideDualCrossData n) hvert
    (wideDualCrossData_vertex_injective n) hq hr₀ hr₁ ν (hν n)

end
end FK.PlaneTopology.WideRectangleDualLimit

namespace FK.PlaneTopology.WideRectangleDualLimit

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology
open FK.InfiniteVolume FK.Finite FK.FinitePlane FK.Configuration
open FK.NestedMixture FK.NestedFinDLR FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.EdgeRelabel
open FK.PlaneTopology.GridFrontier FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair FK.PlaneTopology.GridRectangleCofinal
open FK.PlaneTopology.GridRectangleDualLimit

noncomputable section

/-- Wide primal stages reindexed along a strictly increasing sequence. -/
noncomputable def wideReindexedExhaustion (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    BoxExhaustion gridGraph.edgeSet where
  box n := wideExhaustion.box (φ n)
  monotone _ _ hmn := wideExhaustion.monotone (hφ.monotone hmn)
  covers e := by
    obtain ⟨m, hm⟩ := wideExhaustion.covers e
    obtain ⟨n, hn⟩ := (hφ.tendsto_atTop.eventually (eventually_ge_atTop m)).exists
    exact ⟨n, wideExhaustion.monotone hn hm⟩

/-- A strictly reindexed wide crossed dual limit restricts to the original
square crossed free-DLR class. -/
theorem mem_dlr_stageDualCross_of_reindexed_wide_subcritical_prime
    {q r : NNReal} (hq : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (α : ∀ k, (wideDualBox k).BoundaryPartition)
    (hα : ∀ k, WideCrossSourceBoundaryClass (α k))
    (ν : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hν : IsFKLimit (wideDualGrowingFamily.reindex φ hφ).exh hq hr₁.le
      (fun k => α (φ k)) ν)
    (hs : ∀ x : GridV,
      ((primeUnitInterval hq hr₁ : unitInterval) : ℝ) <
        CurvatureVariance.Infra.Percolation.criticalProb gridDual x) :
    ProbabilityMeasure.map ν (config gridCrossEquiv) ∈
      DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free hq hr₁.le := by
  let F' := wideDualCrossFamily.reindex φ hφ
  let data' := SimpleGraphBoxData.reindex wideDualCrossFamily wideDualCrossData φ hφ
  let νd : ProbabilityMeasure (Configuration gridDual.edgeSet) :=
    ProbabilityMeasure.map ν (config gridCrossEquiv)
  let s : unitInterval := primeUnitInterval hq hr₁
  let ρ : ProbabilityMeasure (Configuration gridDual.edgeSet) :=
    FKLimit.bernoulliProduct (fun _ => s)
  have hlim : IsFKLimit F'.exh hq hr₁.le (fun k => α (φ k)) νd := by
    exact FK.InfiniteVolume.EdgeRelabel.isFKLimit_map
      (wideDualGrowingFamily.reindex φ hφ).exh gridCrossEquiv hq hr₁.le
      (fun k => α (φ k)) ν hν
  have hdom : ∀ n, FKLimit.StochasticallyDominates ρ
      ((F'.box n).finiteVolumeLaw hq hr₁.le (α (φ n))) := by
    intro n
    have hprime := stochasticallyDominates_bernoulliPrime_finiteVolumeLaw
      (wideDualBox (φ n)) hq hr₀ hr₁ hq1 (α (φ n))
    have hmap := FK.InfiniteVolume.EdgeRelabel.stochasticallyDominates_map_config
      gridCrossEquiv ρ ((wideDualBox (φ n)).finiteVolumeLaw hq hr₁.le (α (φ n))) hprime
    rw [map_bernoulliProduct_config, map_finiteVolumeLaw] at hmap
    exact hmap
  have hnoPerc : ∀ x : GridV, (ρ : Measure (Configuration gridDual.edgeSet))
      {ω | {z : GridV | CurvatureVariance.Infra.Percolation.OpenConnected
        gridDual ω Set.univ x z}.Infinite} = 0 :=
    bernoulliProduct_prime_noPerc_of_subcritical
      FK.SquareLatticeStar.grid_connected hq hr₁ hs
  have hglobal : ∀ᵐ ω ∂(νd : Measure (Configuration gridDual.edgeSet)),
      GlobalAtMostOne gridDual ω :=
    ae_globalAtMostOne_of_dominated_fkLimit
      FK.SquareLatticeStar.grid_connected F'.exh hq hr₁.le
      (fun k => α (φ k)) νd ρ hlim hdom hnoPerc
  have hν' : νd ∈ DLRMeasures F'.exh data'.free hq hr₁.le := by
    exact NestedFinDLR.GlobalClosure.mem_dlrMeasures_of_globalAtMostOne_growingFamily_outerStage
      FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin
      F' data' (fun n => wideDualCrossData_vertex_injective (φ n))
      hq hr₀ hr₁ (fun k => α (φ k)) hlim
      (fun {_ _} hkn x => wideDualCrossData_nest_compat (hφ.monotone hkn) x)
      (fun n => externallySupportedOn_wideDualCrossData (hα (φ n)))
      data'.free data'.free_isGeometric hglobal
  intro m
  obtain ⟨j, N, hN⟩ := (hφ.tendsto_atTop.eventually
    (eventually_nonempty_weakNestedBox_wideDualCross_stage m)).exists
  exact N.isDLR_free_of_isDLR_large
    (NestedFinDLR.constantBoxData stageDualCrossData m)
    (NestedFinDLR.constantBoxData wideDualCrossData (φ j)) hN
    (wideDualCrossData_vertex_injective (φ j)) hq hr₀ hr₁ νd (hν' j)

/-- Every arbitrary-exterior free-primal limit along any strict reindexing of
the wide exhaustion is the dual of the existing square crossed law. -/
theorem wide_reindexed_free_primal_limit_of_subcritical_prime
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hs : ∀ x : GridV,
      ((primeUnitInterval hq (dualParameter_lt_one hq hp₀ hp₁.le) : unitInterval) : ℝ) <
        CurvatureVariance.Infra.Percolation.criticalProb gridDual x)
    (η : ∀ k, (wideExhaustion.box k).Exterior)
    (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hμ : Tendsto (fun k => (wideExhaustion.box (φ k)).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (wideM (φ k)) (wideN (φ k))).freeBoundary)
      (η (φ k))) atTop (𝓝 μ)) :
    μ = ProbabilityMeasure.map (ProbabilityMeasure.map
      (stageDualCrossLaw hq hq1 (dualParameter_pos hq hp₀ hp₁)
        (dualParameter_lt_one hq hp₀ hp₁.le) hs)
      (config gridCrossEquiv).symm) (cfgDual gridGraph.edgeSet) := by
  let E := wideReindexedExhaustion φ hφ
  have hμE : Tendsto (fun k => (E.box k).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (wideM (φ k)) (wideN (φ k))).freeBoundary)
      (η (φ k))) atTop (𝓝 μ) := hμ
  have hdualT := tendsto_conditionalLaw_cfgDual E (fun k => WideFace (φ k))
    (fun k => wideDualSource (φ k)) (fun k => wideDualTarget (φ k)) hq hp₁.le
    (fun k _ => (rectanglePrimal (wideM (φ k)) (wideN (φ k))).freeBoundary)
    (fun _ => measurable_const)
    (fun k _ => exteriorBoundary (wideM (φ k)) (wideN (φ k)))
    (fun _ => measurable_const)
    (fun k => wideBox_fkPMF_exterior_duality (φ k) hq hp₀ hp₁)
    (fun k => η (φ k)) μ hμE
  have hν : IsFKLimit (wideDualGrowingFamily.reindex φ hφ).exh hq
      (dualParameter_le_one hq hp₁.le)
      (fun k => exteriorBoundary (wideM (φ k)) (wideN (φ k)))
      (ProbabilityMeasure.map μ (cfgDual gridGraph.edgeSet)) := by
    apply (tendsto_finiteVolumeLaw_iff_tendsto_conditionalLaw
      (wideDualGrowingFamily.reindex φ hφ).exh hq
      (dualParameter_le_one hq hp₁.le)
      (fun k _ => exteriorBoundary (wideM (φ k)) (wideN (φ k)))
      (fun k => extDual (wideExhaustion.box (φ k)) (η (φ k)))
      (ProbabilityMeasure.map μ (cfgDual gridGraph.edgeSet))).2
    exact hdualT
  have hmem := mem_dlr_stageDualCross_of_reindexed_wide_subcritical_prime
    hq hq1 (dualParameter_pos hq hp₀ hp₁)
    (dualParameter_lt_one hq hp₀ hp₁.le) φ hφ
    (fun k => exteriorBoundary (wideM k) (wideN k))
    exteriorBoundary_wideCrossSourceBoundaryClass
    (ProbabilityMeasure.map μ (cfgDual gridGraph.edgeSet)) hν hs
  rw [stageDualCrossLaw_spec hq hq1 (dualParameter_pos hq hp₀ hp₁)
    (dualParameter_lt_one hq hp₀ hp₁.le) hs] at hmem
  have hdualEq : ProbabilityMeasure.map μ (cfgDual gridGraph.edgeSet) =
      ProbabilityMeasure.map
        (stageDualCrossLaw hq hq1 (dualParameter_pos hq hp₀ hp₁)
          (dualParameter_lt_one hq hp₀ hp₁.le) hs)
        (config gridCrossEquiv).symm := by
    apply FK.InfiniteVolume.EdgeRelabel.map_config_injective gridCrossEquiv
    change ProbabilityMeasure.map (ProbabilityMeasure.map μ (cfgDual gridGraph.edgeSet))
        (config gridCrossEquiv) =
      ProbabilityMeasure.map (ProbabilityMeasure.map
        (stageDualCrossLaw hq hq1 (dualParameter_pos hq hp₀ hp₁)
          (dualParameter_lt_one hq hp₀ hp₁.le) hs)
        (config gridCrossEquiv).symm) (config gridCrossEquiv)
    rw [FK.InfiniteVolume.EdgeRelabel.map_config_map_config_symm]
    exact Set.mem_singleton_iff.mp hmem
  calc
    μ = ProbabilityMeasure.map (ProbabilityMeasure.map μ (cfgDual gridGraph.edgeSet))
        (cfgDual gridGraph.edgeSet) := (map_cfgDual_map_cfgDual μ).symm
    _ = _ := by rw [hdualEq]

/-- High-parameter form using `prime(q,p_D) = 1-p`. -/
theorem wide_reindexed_free_primal_limit_of_complement_first_moment
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (η : ∀ k, (wideExhaustion.box k).Exterior)
    (μ : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hμ : Tendsto (fun k => (wideExhaustion.box (φ k)).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (wideM (φ k)) (wideN (φ k))).freeBoundary)
      (η (φ k))) atTop (𝓝 μ)) :
    μ = highPrimalStageLaw hq hq1 hp₀ hp₁ hdual := by
  unfold highPrimalStageLaw
  apply wide_reindexed_free_primal_limit_of_subcritical_prime hq hq1 hp₀ hp₁ φ hφ
    _ η μ hμ

/-- The whole arbitrary-exterior free-primal wide sequence converges. -/
theorem tendsto_wide_free_primal_conditionalLaw_of_complement_first_moment
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1)
    (η : ∀ k, (wideExhaustion.box k).Exterior) :
    Tendsto (fun k => (wideExhaustion.box k).conditionalLaw hq hp₁.le
      (fun _ => (rectanglePrimal (wideM k) (wideN k)).freeBoundary) (η k))
      atTop (𝓝 (highPrimalStageLaw hq hq1 hp₀ hp₁ hdual)) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro μ hcluster
  obtain ⟨φ, hφ, hμ⟩ := hcluster.tendsto_subseq
  apply wide_reindexed_free_primal_limit_of_complement_first_moment
    hq hq1 hp₀ hp₁ hdual φ hφ η μ
  simpa only [Function.comp_def] using hμ

/-- Actual arbitrary-exterior free limits on the non-square wide exhaustion. -/
def WideFreePrimalLimitMeasures {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) :
    Set (ProbabilityMeasure (Configuration gridGraph.edgeSet)) :=
  {μ | ∃ η : ∀ k, (wideExhaustion.box k).Exterior,
    Tendsto (fun k => (wideExhaustion.box k).conditionalLaw hq hp
      (fun _ => (rectanglePrimal (wideM k) (wideN k)).freeBoundary) (η k))
      atTop (𝓝 μ)}

/-- The wide limit class is nonempty and equals the existing high-primal law. -/
theorem wideFreePrimalLimitMeasures_eq_singleton_of_complement_first_moment
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hdual : (1 - (p : ℝ)) * 4 < 1) :
    WideFreePrimalLimitMeasures hq hp₁.le =
      {highPrimalStageLaw hq hq1 hp₀ hp₁ hdual} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  constructor
  · refine ⟨fun k => (wideExhaustion.box k).closedExterior, ?_⟩
    exact tendsto_wide_free_primal_conditionalLaw_of_complement_first_moment
      hq hq1 hp₀ hp₁ hdual _
  · intro μ hμ
    obtain ⟨η, hη⟩ := hμ
    exact tendsto_nhds_unique hη
      (tendsto_wide_free_primal_conditionalLaw_of_complement_first_moment
        hq hq1 hp₀ hp₁ hdual η)

end
end FK.PlaneTopology.WideRectangleDualLimit

namespace FK.PlaneTopology.WideRectangleDualLimit

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology
open FK.InfiniteVolume FK.Configuration
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridRectangleDualLimit
open CurvatureVariance.Infra.Percolation

/-- At every `0<q<1`, a genuinely supercritical parameter realizes both the
new wide singleton and the existing exact-one theorem on the same law. -/
theorem exists_wide_primal_stage_singleton_and_count_one_q_lt_one (q : NNReal)
    (hq : 0 < q) (hq1 : q < 1) :
    ∃ (p : NNReal) (hp₀ : 0 < p) (hp₁ : p < 1)
      (hdual : (1 - (p : ℝ)) * 4 < 1),
      criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ) ∧
      WideFreePrimalLimitMeasures hq hp₁.le =
        {highPrimalStageLaw hq hq1 hp₀ hp₁ hdual} ∧
      ∀ᵐ ω ∂((highPrimalStageLaw hq hq1 hp₀ hp₁ hdual :
        ProbabilityMeasure (Configuration gridGraph.edgeSet)) :
          Measure (Configuration gridGraph.edgeSet)),
        InfiniteClusterErgodicity.infiniteClusterCount gridGraph ω = 1 := by
  obtain ⟨p, hp₀, hp₁, hpc, hdual⟩ :=
    FK.HighParameterExactOne.exists_supercritical_complement_first_moment_rate
  refine ⟨p, hp₀, hp₁, hdual, hpc, ?_, ?_⟩
  · exact wideFreePrimalLimitMeasures_eq_singleton_of_complement_first_moment
      hq hq1 hp₀ hp₁ hdual
  · exact ae_infiniteClusterCount_eq_one_highPrimalStageLaw
      hq hq1 hp₀ hp₁ hpc hdual

end FK.PlaneTopology.WideRectangleDualLimit

#check @FK.PlaneTopology.WideRectangleDualLimit.wideExhaustion
#print axioms FK.PlaneTopology.WideRectangleDualLimit.wideExhaustion
#check @FK.PlaneTopology.WideRectangleDualLimit.wideBox_fkPMF_exterior_duality
#print axioms FK.PlaneTopology.WideRectangleDualLimit.wideBox_fkPMF_exterior_duality
#check @FK.PlaneTopology.WideRectangleDualLimit.mem_dlr_wideDualCross_of_subcritical_prime
#print axioms FK.PlaneTopology.WideRectangleDualLimit.mem_dlr_wideDualCross_of_subcritical_prime
#check @FK.PlaneTopology.WideRectangleDualLimit.mem_dlr_stageDualCross_of_reindexed_wide_subcritical_prime
#print axioms FK.PlaneTopology.WideRectangleDualLimit.mem_dlr_stageDualCross_of_reindexed_wide_subcritical_prime
#check @FK.PlaneTopology.WideRectangleDualLimit.wide_reindexed_free_primal_limit_of_subcritical_prime
#print axioms FK.PlaneTopology.WideRectangleDualLimit.wide_reindexed_free_primal_limit_of_subcritical_prime
#check @FK.PlaneTopology.WideRectangleDualLimit.wide_reindexed_free_primal_limit_of_complement_first_moment
#print axioms FK.PlaneTopology.WideRectangleDualLimit.wide_reindexed_free_primal_limit_of_complement_first_moment
#check @FK.PlaneTopology.WideRectangleDualLimit.tendsto_wide_free_primal_conditionalLaw_of_complement_first_moment
#print axioms FK.PlaneTopology.WideRectangleDualLimit.tendsto_wide_free_primal_conditionalLaw_of_complement_first_moment
#check @FK.PlaneTopology.WideRectangleDualLimit.WideFreePrimalLimitMeasures
#print axioms FK.PlaneTopology.WideRectangleDualLimit.WideFreePrimalLimitMeasures
#check @FK.PlaneTopology.WideRectangleDualLimit.wideFreePrimalLimitMeasures_eq_singleton_of_complement_first_moment
#print axioms FK.PlaneTopology.WideRectangleDualLimit.wideFreePrimalLimitMeasures_eq_singleton_of_complement_first_moment
#check @FK.PlaneTopology.WideRectangleDualLimit.exists_wide_primal_stage_singleton_and_count_one_q_lt_one
#print axioms FK.PlaneTopology.WideRectangleDualLimit.exists_wide_primal_stage_singleton_and_count_one_q_lt_one
