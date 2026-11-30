import FK.WideCrossingSymmetry

/-!
# First crossing height and its immediate dual barrier

For a fixed width, the public vertex boxes `[0,k+1] × [0,n]` are nested in
`n`, and the left and right walls do not move.  We select the first height at
which such a box has an open primal left--right crossing.  At a positive
successor first height we prove two configurationwise facts:

* there is a simple open crossing which touches the new top wall;
* the preceding box has a closed-cell dual bottom--top crossing.

The first assertion is not proved by a planar choice axiom: a top-avoiding
walk is mapped into the preceding box, contradicting firstness.  The second is
the public finite-box XOR duality.  We also give explicit finite supports,
measurability, and the resulting exact partition of every crossing event into
its first-height strata.

This is an extremal *height* selection, not the standard lowest-crossing contour
and not an RSW, wide-crossing, Harris, Kesten, FK, or critical-point theorem.
No probability lower bound for the hard aspect ratio is claimed.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.OrdinaryFirstCrossingHeight

open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.PrimalClosedDuality
open FK.PlaneTopology.BoxSeamBridge
open FK.PlaneTopology.GridBoxCrossing
open FK.OrdinarySelfDualCrossing
open FK.OrdinaryWideCrossingSymmetry
open FK.BurtonKeane.Automorphism

noncomputable section

/-- `m` is the first height at which the width-`k` public box has an open
primal left--right crossing. -/
def FirstCrossingHeight (ω : gridGraph.edgeSet → Bool) (k m : ℕ) : Prop :=
  PrimalOpenCrossing ω k m ∧ ∀ l < m, ¬ PrimalOpenCrossing ω k l

/-- A configuration can have at most one first crossing height. -/
theorem firstCrossingHeight_unique {ω : gridGraph.edgeSet → Bool} {k a b : ℕ}
    (ha : FirstCrossingHeight ω k a) (hb : FirstCrossingHeight ω k b) : a = b := by
  by_contra hab
  rcases lt_or_gt_of_ne hab with hab' | hba
  · exact hb.2 a hab' ha.1
  · exact ha.2 b hba hb.1

/-- Every crossing at height `n` has a first crossing height at most `n`. -/
theorem exists_firstCrossingHeight_le {ω : gridGraph.edgeSet → Bool} {k n : ℕ}
    (h : PrimalOpenCrossing ω k n) :
    ∃ m ≤ n, FirstCrossingHeight ω k m := by
  let hex : ∃ m, PrimalOpenCrossing ω k m := ⟨n, h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, ?_⟩
  intro l hl
  exact Nat.find_min hex hl

/-! ## Height embeddings and the simple top-touching crossing -/

/-- The identity on coordinates, regarded as a vertex map from a shorter box to
a taller box. -/
def heightVertex {k m n : ℕ} (hmn : m ≤ n) (v : BVert k m) : BVert k n :=
  ⟨v.1, by
    have hv := v.2
    simp only [inBox] at hv ⊢
    omega⟩

/-- Open box graphs are nested when only the height changes. -/
def heightHom (ω : gridGraph.edgeSet → Bool) {k m n : ℕ} (hmn : m ≤ n) :
    primalGraph ω k m →g primalGraph ω k n where
  toFun := heightVertex hmn
  map_rel' := fun h => h

/-- An open crossing of a shorter box is also an open crossing of every taller
box of the same width. -/
theorem primalOpenCrossing_mono_height {ω : gridGraph.edgeSet → Bool} {k m n : ℕ}
    (hmn : m ≤ n) (h : PrimalOpenCrossing ω k m) : PrimalOpenCrossing ω k n := by
  obtain ⟨u, v, hu, hv, hwalk⟩ := h
  exact ⟨heightVertex hmn u, heightVertex hmn v, hu, hv,
    hwalk.map (heightHom ω hmn)⟩

/-- Vertices of the successor-height box lying on or below the old top wall. -/
def BelowTop (k r : ℕ) : Set (BVert k (r + 1)) :=
  {v | v.1.2 ≤ (r : ℤ)}

/-- Forget that a below-top vertex belongs to the successor-height box. -/
def belowTopVertex {k r : ℕ} (v : BelowTop k r) : BVert k r :=
  ⟨v.1.1, by
    have hv := v.1.2
    have htop := v.2
    simp only [inBox] at hv ⊢
    simp only [BelowTop, Set.mem_ofPred_eq] at htop
    omega⟩

/-- The below-top induced open graph is realized in the preceding box. -/
def belowTopHom (ω : gridGraph.edgeSet → Bool) (k r : ℕ) :
    (primalGraph ω k (r + 1)).induce (BelowTop k r) →g primalGraph ω k r where
  toFun := belowTopVertex
  map_rel' := fun h => h

/-- At the first successor height, **every** open left--right walk touches the
new top wall.  A top-avoiding walk would map into the preceding box. -/
theorem exists_top_support_of_firstCrossingHeight {ω : gridGraph.edgeSet → Bool}
    {k r : ℕ} (hfirst : FirstCrossingHeight ω k (r + 1))
    {u v : BVert k (r + 1)} (hu : u ∈ leftWall k (r + 1))
    (hv : v ∈ rightWall k (r + 1))
    (p : (primalGraph ω k (r + 1)).Walk u v) :
    ∃ z ∈ p.support, z.1.2 = (r : ℤ) + 1 := by
  by_contra htop
  push Not at htop
  have hbelow : ∀ z ∈ p.support, z ∈ BelowTop k r := by
    intro z hz
    have hzbox := z.2
    have hzne := htop z hz
    simp only [BelowTop, Set.mem_ofPred_eq]
    simp only [inBox] at hzbox
    omega
  have huMem : u ∈ BelowTop k r := hbelow u p.start_mem_support
  have hvMem : v ∈ BelowTop k r := hbelow v p.end_mem_support
  let q := (p.induce (BelowTop k r) hbelow).map (belowTopHom ω k r)
  apply hfirst.2 r (Nat.lt_succ_self r)
  exact ⟨belowTopVertex ⟨u, huMem⟩, belowTopVertex ⟨v, hvMem⟩, hu, hv, ⟨q⟩⟩

/-- At the first successor height, some simple open crossing touches the new
top wall.  Its walk is obtained by `Walk.toPath`, hence is genuinely
self-avoiding. -/
theorem exists_simple_topTouching_crossing {ω : gridGraph.edgeSet → Bool} {k r : ℕ}
    (hfirst : FirstCrossingHeight ω k (r + 1)) :
    ∃ u v : BVert k (r + 1), u ∈ leftWall k (r + 1) ∧
      v ∈ rightWall k (r + 1) ∧
      ∃ p : (primalGraph ω k (r + 1)).Walk u v, p.IsPath ∧
        ∃ z ∈ p.support, z.1.2 = (r : ℤ) + 1 := by
  obtain ⟨u, v, hu, hv, ⟨w⟩⟩ := hfirst.1
  let p : (primalGraph ω k (r + 1)).Walk u v := w.toPath
  have hp : p.IsPath := w.toPath.property
  exact ⟨u, v, hu, hv, p, hp,
    exists_top_support_of_firstCrossingHeight hfirst hu hv p⟩

/-- At first height `r+1`, the immediately preceding box carries the honest
closed-cell dual bottom--top crossing. -/
theorem dualBoxCrossing_predecessor {ω : gridGraph.edgeSet → Bool} {k r : ℕ}
    (hr : 0 < r) (hfirst : FirstCrossingHeight ω k (r + 1)) :
    DualBoxCrossing ω k r := by
  by_contra hdual
  exact hfirst.2 r (Nat.lt_succ_self r)
    ((primalOpenCrossing_iff_no_dualBoxCrossing (k := k) hr).mpr hdual)

/-- The preceding dual crossing can also be chosen simple, with its original
bottom and top exterior-row cells as endpoints. -/
theorem exists_simple_dual_predecessor {ω : gridGraph.edgeSet → Bool} {k r : ℕ}
    (hr : 0 < r) (hfirst : FirstCrossingHeight ω k (r + 1)) :
    ∃ f g : DCell k r, f.1.2 = -1 ∧ g.1.2 = (r : ℤ) ∧
      ∃ q : (dCellGraph ω k r).Walk f g, q.IsPath := by
  obtain ⟨f, g, hf, hg, ⟨w⟩⟩ := dualBoxCrossing_predecessor hr hfirst
  exact ⟨f, g, hf, hg, w.toPath, w.toPath.property⟩

/-- The combined deterministic two-sided picture at a positive predecessor
height: a simple primal crossing touching the top of the outer box and a closed
dual crossing of the immediately preceding box. -/
theorem simple_topTouching_and_dual_predecessor {ω : gridGraph.edgeSet → Bool}
    {k r : ℕ} (hr : 0 < r) (hfirst : FirstCrossingHeight ω k (r + 1)) :
    (∃ u v : BVert k (r + 1), u ∈ leftWall k (r + 1) ∧
      v ∈ rightWall k (r + 1) ∧
      ∃ p : (primalGraph ω k (r + 1)).Walk u v, p.IsPath ∧
        ∃ z ∈ p.support, z.1.2 = (r : ℤ) + 1) ∧ DualBoxCrossing ω k r :=
  ⟨exists_simple_topTouching_crossing hfirst,
    dualBoxCrossing_predecessor hr hfirst⟩

/-! ## Horizontal reflection of the extremal selection -/

/-- Reflection of the first lattice coordinate in the vertical line `x=c/2`;
at integer `c` this is an involution of the square lattice. -/
def reflectPoint (c : ℤ) (v : GridV) : GridV := (c - v.1, v.2)

/-- The horizontal mirror as a square-grid automorphism. -/
def gridReflectIso (c : ℤ) : gridGraph ≃g gridGraph where
  toFun := reflectPoint c
  invFun := reflectPoint c
  left_inv v := by
    apply Prod.ext <;> simp [reflectPoint]
  right_inv v := by
    apply Prod.ext <;> simp [reflectPoint]
  map_rel_iff' := by
    intro u v
    change gridAdj (reflectPoint c u) (reflectPoint c v) ↔ gridAdj u v
    unfold gridAdj reflectPoint
    omega

open FK.BurtonKeane.Automorphism in
/-- Pull back a bond configuration along the horizontal mirror. -/
def reflectPrimal (c : ℤ) (ω : gridGraph.edgeSet → Bool) : gridGraph.edgeSet → Bool :=
  permConfig (gridReflectIso c).symm ω

lemma bondOpen_reflectPrimal_iff {c : ℤ} {ω : gridGraph.edgeSet → Bool}
    {u v : GridV} (h : gridAdj u v) :
    bondOpen (reflectPrimal c ω) u v ↔
      bondOpen ω (reflectPoint c u) (reflectPoint c v) := by
  have hr : gridAdj (reflectPoint c u) (reflectPoint c v) :=
    (gridReflectIso c).map_rel_iff.mpr h
  rw [bondOpen_iff h, bondOpen_iff hr]
  have he : (gridReflectIso c).symm.mapEdgeSet
      (⟨s(u, v), h⟩ : gridGraph.edgeSet) =
      (⟨s(reflectPoint c u, reflectPoint c v), hr⟩ : gridGraph.edgeSet) := by
    apply Subtype.ext
    rfl
  change ω ((gridReflectIso c).symm.mapEdgeSet
    (⟨s(u, v), h⟩ : gridGraph.edgeSet)) = true ↔ _
  rw [he]

/-- Adjacency-free form of reflected bond transport. -/
theorem bondOpen_reflectPrimal (c : ℤ) (ω : gridGraph.edgeSet → Bool) (u v : GridV) :
    bondOpen (reflectPrimal c ω) u v ↔
      bondOpen ω (reflectPoint c u) (reflectPoint c v) := by
  constructor
  · intro hbo
    have h : gridAdj u v := by
      obtain ⟨h, -⟩ := hbo
      exact h
    exact (bondOpen_reflectPrimal_iff h).mp hbo
  · intro hbo
    have hr : gridAdj (reflectPoint c u) (reflectPoint c v) := by
      obtain ⟨hr, -⟩ := hbo
      exact hr
    have h : gridAdj u v := (gridReflectIso c).map_rel_iff.mp hr
    exact (bondOpen_reflectPrimal_iff h).mpr hbo

/-- The horizontal mirror of a box vertex about its two side walls. -/
def reflectBoxVertex (k n : ℕ) (v : BVert k n) : BVert k n :=
  ⟨reflectPoint ((k : ℤ) + 1) v.1, by
    have hv := v.2
    simp only [inBox] at hv ⊢
    simp only [reflectPoint]
    omega⟩

lemma reflectBoxVertex_reflectBoxVertex {k n : ℕ} (v : BVert k n) :
    reflectBoxVertex k n (reflectBoxVertex k n v) = v := by
  apply Subtype.ext
  apply Prod.ext <;> simp [reflectBoxVertex, reflectPoint]

/-- The mirrored finite open-box graph, as a genuine graph isomorphism. -/
def reflectBoxIso (ω : gridGraph.edgeSet → Bool) (k n : ℕ) :
    primalGraph (reflectPrimal ((k : ℤ) + 1) ω) k n ≃g primalGraph ω k n where
  toEquiv :=
    { toFun := reflectBoxVertex k n
      invFun := reflectBoxVertex k n
      left_inv := reflectBoxVertex_reflectBoxVertex
      right_inv := reflectBoxVertex_reflectBoxVertex }
  map_rel_iff' := by
    intro u v
    exact (bondOpen_reflectPrimal ((k : ℤ) + 1) ω u.1 v.1).symm

lemma reflectBoxVertex_left_of_right {k n : ℕ} {v : BVert k n}
    (hv : v ∈ rightWall k n) : reflectBoxVertex k n v ∈ leftWall k n := by
  change ((k : ℤ) + 1) - v.1.1 = 0
  change v.1.1 = (k : ℤ) + 1 at hv
  omega

lemma reflectBoxVertex_right_of_left {k n : ℕ} {v : BVert k n}
    (hv : v ∈ leftWall k n) : reflectBoxVertex k n v ∈ rightWall k n := by
  change ((k : ℤ) + 1) - v.1.1 = (k : ℤ) + 1
  change v.1.1 = 0 at hv
  omega

/-- Horizontal reflection preserves every public crossing event: the side walls
are exchanged and the walk is reversed. -/
theorem primalOpenCrossing_reflectPrimal_iff {ω : gridGraph.edgeSet → Bool} (k n : ℕ) :
    PrimalOpenCrossing (reflectPrimal ((k : ℤ) + 1) ω) k n ↔
      PrimalOpenCrossing ω k n := by
  let R := reflectBoxIso ω k n
  constructor
  · rintro ⟨u, v, hu, hv, hwalk⟩
    refine ⟨R v, R u, ?_, ?_, (hwalk.map R.toHom).symm⟩
    · exact reflectBoxVertex_left_of_right hv
    · exact reflectBoxVertex_right_of_left hu
  · rintro ⟨u, v, hu, hv, hwalk⟩
    let S := R.symm
    refine ⟨S v, S u, ?_, ?_, (hwalk.map S.toHom).symm⟩
    · exact reflectBoxVertex_left_of_right hv
    · exact reflectBoxVertex_right_of_left hu

/-- The first-height predicate is exactly invariant under the horizontal
mirror, including all the negative lower-height conditions. -/
theorem firstCrossingHeight_reflectPrimal_iff {ω : gridGraph.edgeSet → Bool} (k m : ℕ) :
    FirstCrossingHeight (reflectPrimal ((k : ℤ) + 1) ω) k m ↔
      FirstCrossingHeight ω k m := by
  constructor
  · rintro ⟨hm, hmin⟩
    refine ⟨(primalOpenCrossing_reflectPrimal_iff k m).mp hm, fun l hl hn =>
      hmin l hl ((primalOpenCrossing_reflectPrimal_iff k l).mpr hn)⟩
  · rintro ⟨hm, hmin⟩
    refine ⟨(primalOpenCrossing_reflectPrimal_iff k m).mpr hm, fun l hl hn =>
      hmin l hl ((primalOpenCrossing_reflectPrimal_iff k l).mp hn)⟩

/-! ## Explicit finite supports and measurability -/

/-- All primal bonds occurring in any box up to height `m`. -/
def firstHeightEdges (k m : ℕ) : Finset gridGraph.edgeSet :=
  (Finset.range (m + 1)).biUnion (fun l => boxEdges k l)

lemma mem_firstHeightEdges_of_le {k m l : ℕ} (hl : l ≤ m)
    {e : gridGraph.edgeSet} (he : e ∈ boxEdges k l) : e ∈ firstHeightEdges k m := by
  exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr (by omega), he⟩

/-- Box vertices are nested in height. -/
lemma boxVertices_mono_height {k m n : ℕ} (hmn : m ≤ n) :
    boxVertices k m ⊆ boxVertices k n := by
  intro v hv
  rw [mem_boxVertices] at hv ⊢
  simp only [inBox] at hv ⊢
  omega

/-- The explicit primal bond support is nested in height. -/
lemma boxEdges_mono_height {k m n : ℕ} (hmn : m ≤ n) :
    boxEdges k m ⊆ boxEdges k n := by
  intro e he
  simp only [boxEdges, Finset.mem_filterMap] at he ⊢
  obtain ⟨z, hz, heq⟩ := he
  exact ⟨z, Finset.sym2_mono (boxVertices_mono_height hmn) hz, heq⟩

/-- Taking every lower box's bonds is redundant: the top box already contains
all of them. -/
lemma firstHeightEdges_eq_boxEdges (k m : ℕ) :
    firstHeightEdges k m = boxEdges k m := by
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨l, hl, hel⟩ := Finset.mem_biUnion.mp he
    exact boxEdges_mono_height (by have := Finset.mem_range.mp hl; omega) hel
  · intro e he
    exact mem_firstHeightEdges_of_le le_rfl he

/-- Agreement on all bonds through height `m` preserves the first-height
statement at `m`. -/
theorem firstCrossingHeight_congr_of_agree {k m : ℕ}
    {ω η : gridGraph.edgeSet → Bool}
    (h : ∀ e ∈ firstHeightEdges k m, ω e = η e) :
    FirstCrossingHeight ω k m ↔ FirstCrossingHeight η k m := by
  have hc : ∀ l ≤ m, PrimalOpenCrossing ω k l ↔ PrimalOpenCrossing η k l := by
    intro l hl
    apply primalOpenCrossing_congr_of_agree
    intro e he
    exact h e (mem_firstHeightEdges_of_le hl he)
  constructor
  · rintro ⟨hm, hmin⟩
    refine ⟨(hc m le_rfl).mp hm, fun l hl hn => hmin l hl ((hc l (by omega)).mpr hn)⟩
  · rintro ⟨hm, hmin⟩
    refine ⟨(hc m le_rfl).mpr hm, fun l hl hn => hmin l hl ((hc l (by omega)).mp hn)⟩

/-- The first-height stratum has an explicit finite coordinate support. -/
lemma dependsOnCoordinates_firstCrossingHeight (k m : ℕ) :
    FKLimit.DependsOnCoordinates {ω | FirstCrossingHeight ω k m} (firstHeightEdges k m) := by
  intro ω η h
  exact firstCrossingHeight_congr_of_agree h

/-- The sharper support is just the bonds with both endpoints in the top box. -/
lemma dependsOnCoordinates_firstCrossingHeight_boxEdges (k m : ℕ) :
    FKLimit.DependsOnCoordinates {ω | FirstCrossingHeight ω k m} (boxEdges k m) := by
  simpa only [firstHeightEdges_eq_boxEdges] using
    dependsOnCoordinates_firstCrossingHeight k m

/-- Every first-height stratum is finite-cylinder measurable. -/
lemma measurableSet_firstCrossingHeight (k m : ℕ) :
    MeasurableSet {ω | FirstCrossingHeight ω k m} :=
  (dependsOnCoordinates_firstCrossingHeight k m).measurableSet

/-- Every first-height stratum has exactly the same mass after mirroring, for
every ordinary homogeneous Bernoulli parameter. -/
theorem measure_firstCrossingHeight_reflectPrimal (p : unitInterval) (k m : ℕ) :
    (percolation gridGraph p)
      {ω | FirstCrossingHeight (reflectPrimal ((k : ℤ) + 1) ω) k m} =
      (percolation gridGraph p) {ω | FirstCrossingHeight ω k m} := by
  have hmp : MeasurePreserving (reflectPrimal ((k : ℤ) + 1))
      (percolation gridGraph p) (percolation gridGraph p) := by
    exact measurePreserving_permConfig_percolation p (gridReflectIso ((k : ℤ) + 1)).symm
  have hme := hmp.measure_preimage (measurableSet_firstCrossingHeight k m).nullMeasurableSet
  have hset : (reflectPrimal ((k : ℤ) + 1)) ⁻¹'
      {ω | FirstCrossingHeight ω k m} =
      {ω | FirstCrossingHeight (reflectPrimal ((k : ℤ) + 1) ω) k m} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [← hset]
  exact hme

/-- **Off-support resampling.**  Under ordinary homogeneous Bernoulli bond
percolation, a first-height stratum factors against every measurable event
supported on disjoint finite coordinates. -/
theorem percolation_firstHeight_inter_eq_mul_of_disjoint (p : unitInterval)
    (k m : ℕ) {B : Set (gridGraph.edgeSet → Bool)} {T : Finset gridGraph.edgeSet}
    (hB : MeasurableSet B) (hBdep : FKLimit.DependsOnCoordinates B T)
    (hdisj : Disjoint (boxEdges k m : Set gridGraph.edgeSet) (T : Set gridGraph.edgeSet)) :
    (percolation gridGraph p) ({ω | FirstCrossingHeight ω k m} ∩ B) =
      (percolation gridGraph p) {ω | FirstCrossingHeight ω k m} *
        (percolation gridGraph p) B := by
  have hAdep : DependsOn (fun ω => ω ∈ {ω | FirstCrossingHeight ω k m})
      (boxEdges k m : Set gridGraph.edgeSet) := by
    intro ω η h
    exact propext (dependsOnCoordinates_firstCrossingHeight_boxEdges k m ω η h)
  have hBdep' : DependsOn (fun ω => ω ∈ B) (T : Set gridGraph.edgeSet) := by
    intro ω η h
    exact propext (hBdep ω η h)
  exact measure_inter_eq_mul_of_dependsOn
    (measurableSet_firstCrossingHeight k m) hB hAdep hBdep' hdisj p

/-! ## The exact first-height partition -/

/-- A crossing through height `n` is exactly the disjoint union of its first
height strata with index at most `n`. -/
theorem crossing_event_eq_biUnion_firstHeight (k n : ℕ) :
    {ω | PrimalOpenCrossing ω k n} =
      ⋃ m ∈ Finset.range (n + 1), {ω | FirstCrossingHeight ω k m} := by
  ext ω
  constructor
  · intro hω
    obtain ⟨m, hmn, hm⟩ := exists_firstCrossingHeight_le hω
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩⟩
  · intro hω
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hω
    obtain ⟨hmrange, hfirst⟩ := Set.mem_iUnion.mp hm
    have hmn : m ≤ n := by
      have := Finset.mem_range.mp hmrange
      omega
    exact primalOpenCrossing_mono_height hmn hfirst.1

/-- Distinct first-height strata are disjoint. -/
lemma pairwiseDisjoint_firstCrossingHeight (k n : ℕ) :
    (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint
      (fun m => {ω | FirstCrossingHeight ω k m}) := by
  intro a _ b _ hab
  apply Set.disjoint_left.mpr
  intro ω ha hb
  exact hab (firstCrossingHeight_unique ha hb)

/-- Exact finite additivity for every measure on the bond configuration space:
the crossing mass is the sum of its first-height stratum masses. -/
theorem measure_crossing_eq_sum_firstHeight
    (μ : Measure (gridGraph.edgeSet → Bool)) (k n : ℕ) :
    μ {ω | PrimalOpenCrossing ω k n} =
      ∑ m ∈ Finset.range (n + 1), μ {ω | FirstCrossingHeight ω k m} := by
  rw [crossing_event_eq_biUnion_firstHeight]
  exact measure_biUnion_finset (pairwiseDisjoint_firstCrossingHeight k n)
    (fun m _ => measurableSet_firstCrossingHeight k m)

/-- Ordinary Bernoulli specialization of the exact mass partition. -/
theorem percolation_crossing_eq_sum_firstHeight (p : unitInterval) (k n : ℕ) :
    (percolation gridGraph p) {ω | PrimalOpenCrossing ω k n} =
      ∑ m ∈ Finset.range (n + 1),
        (percolation gridGraph p) {ω | FirstCrossingHeight ω k m} :=
  measure_crossing_eq_sum_firstHeight (percolation gridGraph p) k n

/-! ## A non-vacuous positive-height instance -/

/-- Left endpoint of the unique open bond in the example. -/
def topLeft : GridV := (0, 2)

/-- Right endpoint of the unique open bond in the example. -/
def topRight : GridV := (1, 2)

/-- Only the horizontal bond from `(0,2)` to `(1,2)` is open. -/
def topTwoOnly (e : gridGraph.edgeSet) : Bool :=
  if e.1 = s(topLeft, topRight) then true else false

lemma not_adj_topTwoOnly_of_lt_two {n : ℕ} (hn : n < 2)
    {u v : BVert 0 n} : ¬ (primalGraph topTwoOnly 0 n).Adj u v := by
  have hne : s(u.1, v.1) ≠ s(topLeft, topRight) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hy : u.1.2 = 2 := by rw [hu]; rfl
      have hbox := u.2
      simp only [inBox] at hbox
      omega
    · have hy : u.1.2 = 2 := by rw [hu]; rfl
      have hbox := u.2
      simp only [inBox] at hbox
      omega
  intro hadj
  have hbo : bondOpen topTwoOnly u.1 v.1 := hadj
  obtain ⟨hg, hopen⟩ := hbo
  simp [topTwoOnly, hne] at hopen

/-- Below height two, the example's open graph has no walks between distinct
vertices. -/
lemma eq_of_reachable_topTwoOnly_of_lt_two {n : ℕ} (hn : n < 2)
    {u v : BVert 0 n} (h : (primalGraph topTwoOnly 0 n).Reachable u v) : u = v := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => rfl
  | cons hadj w => exact (not_adj_topTwoOnly_of_lt_two hn hadj).elim

/-- The example has no crossing at height zero or one. -/
theorem no_crossing_topTwoOnly_of_lt_two {n : ℕ} (hn : n < 2) :
    ¬ PrimalOpenCrossing topTwoOnly 0 n := by
  rintro ⟨u, v, hu, hv, hwalk⟩
  have huv := eq_of_reachable_topTwoOnly_of_lt_two hn hwalk
  subst v
  have h0 : u.1.1 = 0 := hu
  have h1 : u.1.1 = 1 := by
    change u.1.1 = ((0 : ℕ) : ℤ) + 1 at hv
    norm_num at hv ⊢
    exact hv
  omega

/-- The sole open top bond gives a crossing at height two. -/
theorem crossing_topTwoOnly_two : PrimalOpenCrossing topTwoOnly 0 2 := by
  let u : BVert 0 2 := ⟨(0, 2), by simp [inBox]⟩
  let v : BVert 0 2 := ⟨(1, 2), by simp [inBox]⟩
  have hg : gridAdj (0, 2) (1, 2) := by
    unfold gridAdj
    norm_num
  have hadj : (primalGraph topTwoOnly 0 2).Adj u v := by
    change bondOpen topTwoOnly u.1 v.1
    apply (bondOpen_iff hg).mpr
    simp [topTwoOnly, topLeft, topRight]
  exact ⟨u, v, by simp [u, leftWall], by simp [v, rightWall],
    ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩⟩

/-- Hence the explicit example has first crossing height two. -/
theorem firstCrossingHeight_topTwoOnly : FirstCrossingHeight topTwoOnly 0 2 := by
  refine ⟨crossing_topTwoOnly_two, fun l hl => no_crossing_topTwoOnly_of_lt_two (by omega)⟩

/-- In particular the positive-predecessor dual-barrier theorem is non-vacuous:
this concrete configuration has an honest closed-cell dual crossing at height
one. -/
theorem dualBoxCrossing_topTwoOnly_one : DualBoxCrossing topTwoOnly 0 1 :=
  dualBoxCrossing_predecessor (by omega) firstCrossingHeight_topTwoOnly

end

end FK.OrdinaryFirstCrossingHeight

#print axioms FK.OrdinaryFirstCrossingHeight.exists_top_support_of_firstCrossingHeight
#print axioms FK.OrdinaryFirstCrossingHeight.exists_simple_topTouching_crossing
#print axioms FK.OrdinaryFirstCrossingHeight.dualBoxCrossing_predecessor
#print axioms FK.OrdinaryFirstCrossingHeight.exists_simple_dual_predecessor
#print axioms FK.OrdinaryFirstCrossingHeight.simple_topTouching_and_dual_predecessor
#print axioms FK.OrdinaryFirstCrossingHeight.measurableSet_firstCrossingHeight
#print axioms FK.OrdinaryFirstCrossingHeight.primalOpenCrossing_reflectPrimal_iff
#print axioms FK.OrdinaryFirstCrossingHeight.firstCrossingHeight_reflectPrimal_iff
#print axioms FK.OrdinaryFirstCrossingHeight.measure_firstCrossingHeight_reflectPrimal
#print axioms FK.OrdinaryFirstCrossingHeight.percolation_firstHeight_inter_eq_mul_of_disjoint
#print axioms FK.OrdinaryFirstCrossingHeight.measure_crossing_eq_sum_firstHeight
#print axioms FK.OrdinaryFirstCrossingHeight.percolation_crossing_eq_sum_firstHeight
#print axioms FK.OrdinaryFirstCrossingHeight.firstCrossingHeight_topTwoOnly
#print axioms FK.OrdinaryFirstCrossingHeight.dualBoxCrossing_topTwoOnly_one
