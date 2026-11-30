import FK.CriticalSelfDuality
import FK.StaircaseConnected
import FK.ExternalRoot

/-!
# Robust finite-patch obstruction for primal/dual exact-one coexistence

The positive horizontal ray is open and every other primal edge is closed.
Its primal open graph has exactly one infinite cluster.  The complementary
face dual is the square grid with a vertical ray of edges deleted; every dual
vertex reaches the safe column `x = -1`, so the dual also has exactly one
infinite cluster.

More strongly, every finite Boolean coordinate patch of this configuration
preserves exact-one coexistence on both sides.  An explicit coordinate bound
makes the distant primal ray untouched.  For the dual, an incidence-avoiding
external component supplies a sufficiently distant vertex, from which explicit
far-row and far-left-column paths reach a common anchor.  The transported dual
patch uses complementary bits and commutes with `dualConfig`.

This is a deterministic pointwise obstruction, not a stationary law, a
counterexample to Harris' theorem, or a proof of critical nonpercolation.
Stationarity and the additional alternating-arm geometry are indispensable
for the probabilistic Zhang/Harris argument.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.CriticalSelfDuality.RayCoexistenceObstruction

open FK.Configuration
open FK.ClusterCover
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.ConventionGeometry
open FK.OrdinaryExactOne
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.PlanarTarget
open FK.PlaneTopology.StaircaseConnected

noncomputable section

open FK.BurtonKeane

/-- The maximum absolute coordinate of a lattice vertex. -/
def vertexBound (v : GridV) : ℕ := max v.1.natAbs v.2.natAbs

/-- The largest vertex bound on an unordered edge. -/
def symBound (z : Sym2 GridV) : ℕ := z.toFinset.sup vertexBound

lemma vertexBound_le_symBound {z : Sym2 GridV} {v : GridV} (hv : v ∈ z) :
    vertexBound v ≤ symBound z := by
  exact Finset.le_sup (f := vertexBound) (Sym2.mem_toFinset.mpr hv)

/-- All vertices incident to a finite Boolean patch. -/
def patchVertices (j : PatchIndex gridGraph.edgeSet) : Finset GridV :=
  j.1.biUnion fun e => (e : Sym2 GridV).toFinset

/-- A strict finite bound beyond which no patch coordinate can occur. -/
def patchBound (j : PatchIndex gridGraph.edgeSet) : ℕ :=
  j.1.sup (fun e => symBound (e : Sym2 GridV)) + 1

lemma vertexBound_rayVertex (k : ℕ) : vertexBound ((k : ℤ), 0) = k := by
  simp [vertexBound]

/-- An edge incident to a sufficiently large vertex is unchanged by the patch. -/
lemma updateFinset_eq_of_vertex_bound
    (j : PatchIndex gridGraph.edgeSet) (ω : gridGraph.edgeSet → Bool)
    {e : gridGraph.edgeSet} {v : GridV} (hv : v ∈ (e : Sym2 GridV))
    (hb : patchBound j ≤ vertexBound v) :
    Function.updateFinset ω j.1 j.2 e = ω e := by
  have he : e ∉ j.1 := by
    intro he
    have h₁ : vertexBound v ≤ symBound (e : Sym2 GridV) :=
      vertexBound_le_symBound hv
    have h₂ : symBound (e : Sym2 GridV) ≤
        j.1.sup (fun e => symBound (e : Sym2 GridV)) :=
      Finset.le_sup (s := j.1) (f := fun e => symBound (e : Sym2 GridV)) he
    unfold patchBound at hb
    omega
  simp [Function.updateFinset, he]

/-- Every patch edge meets the finite vertex set used for incidence avoidance. -/
lemma patch_edge_mem_incidence (j : PatchIndex gridGraph.edgeSet)
    {e : gridGraph.edgeSet} (he : e ∈ j.1) :
    (e : Sym2 GridV) ∈ incidence gridGraph (↑(patchVertices j) : Set GridV) := by
  let v := (e : Sym2 GridV).out.1
  have hv : v ∈ (e : Sym2 GridV) := Sym2.out_fst_mem _
  refine ⟨e.2, v, ?_, hv⟩
  exact Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hv⟩

/-- Away from patch incidence, the patched and original configurations agree. -/
lemma rayConfig_eq_updateFinset_of_not_mem_incidence
    (j : PatchIndex gridGraph.edgeSet) (ω : gridGraph.edgeSet → Bool)
    {e : gridGraph.edgeSet}
    (he : (e : Sym2 GridV) ∉ incidence gridGraph (↑(patchVertices j) : Set GridV)) :
    ω e = Function.updateFinset ω j.1 j.2 e := by
  have hej : e ∉ j.1 := by
    intro hej
    exact he (patch_edge_mem_incidence j hej)
  simp [Function.updateFinset, hej]

/-- Only the edges of the positive horizontal ray are open. -/
def rayConfig : gridGraph.edgeSet → Bool := fun e => !(staircaseConfig e)

lemma rayConfig_eq_true_iff (e : gridGraph.edgeSet) :
    rayConfig e = true ↔ ∃ k : ℕ, e = staircaseEdge k := by
  unfold rayConfig
  by_cases h : ∃ k : ℕ, e = staircaseEdge k
  · simp [staircaseConfig, h]
  · simp [staircaseConfig, h]

lemma rayConfig_eq_false_iff (e : gridGraph.edgeSet) :
    rayConfig e = false ↔ ∀ k : ℕ, e ≠ staircaseEdge k := by
  constructor
  · intro hf k hk
    have ht := (rayConfig_eq_true_iff e).mpr ⟨k, hk⟩
    rw [hf] at ht
    contradiction
  · intro h
    cases he : rayConfig e with
    | false => rfl
    | true =>
        obtain ⟨k, hk⟩ := (rayConfig_eq_true_iff e).mp he
        exact (h k hk).elim

/-- The complementary dual is open precisely where the original staircase
configuration is open, after transport by the actual face-edge equivalence. -/
lemma dual_rayConfig_apply (e : gridDual.edgeSet) :
    dualConfig gridCrossEquiv rayConfig e = staircaseConfig (gridCrossEquiv.symm e) := by
  simp [dualConfig, rayConfig]

/-- The `k`-th vertex of the open primal ray. -/
def rayVertex (k : ℕ) : GridV := ((k : ℤ), 0)

lemma rayVertex_injective : Function.Injective rayVertex := by
  intro a b h
  have h' := congrArg Prod.fst h
  change (a : ℤ) = (b : ℤ) at h'
  exact_mod_cast h'

lemma rayVertex_zero : rayVertex 0 = ((0, 0) : GridV) := rfl

lemma rayVertex_succ (k : ℕ) :
    rayVertex (k + 1) = (((k : ℤ) + 1, 0) : GridV) := by
  simp [rayVertex, Nat.cast_add, Nat.cast_one]

lemma rayEdge_endpoints (k : ℕ) :
    staircaseEdge k = ⟨s(rayVertex k, rayVertex (k + 1)), by
      rw [rayVertex, rayVertex_succ]
      exact gridAdj_fst_add (k : ℤ) 0⟩ := by
  apply Subtype.ext
  rfl

/-- Every positive-ray vertex is openly joined to the origin. -/
lemma openConnected_rayVertex (k : ℕ) :
    OpenConnected gridGraph rayConfig Set.univ ((0, 0) : GridV) (rayVertex k) := by
  induction k with
  | zero => exact OpenConnected.refl _ _ _
  | succ k ih =>
      have hopen : rayConfig (staircaseEdge k) = true :=
        (rayConfig_eq_true_iff _).mpr ⟨k, rfl⟩
      rw [rayEdge_endpoints] at hopen
      exact ih.trans (OpenConnected.of_adj (by
        rw [rayVertex, rayVertex_succ]
        exact gridAdj_fst_add (k : ℤ) 0) (Set.mem_univ _) hopen)

/-- The whole open ray is contained in the origin's infinite cluster. -/
lemma hasInfiniteCluster_rayConfig : HasInfiniteCluster gridGraph rayConfig := by
  refine ⟨((0, 0) : GridV), ?_⟩
  rw [clusterAvoid_empty_eq]
  have hsub : Set.range rayVertex ⊆
      {y | OpenConnected gridGraph rayConfig Set.univ ((0, 0) : GridV) y} := by
    rintro y ⟨k, rfl⟩
    exact openConnected_rayVertex k
  exact (Set.infinite_range_of_injective rayVertex_injective).mono hsub

/-- Both endpoints of an open edge lie on the positive horizontal ray. -/
lemma mem_range_of_open_left {x y : GridV} (hxy : gridGraph.Adj x y)
    (hopen : rayConfig ⟨s(x, y), hxy⟩ = true) : x ∈ Set.range rayVertex := by
  obtain ⟨k, hk⟩ := (rayConfig_eq_true_iff _).mp hopen
  have hs : s(x, y) = s(rayVertex k, rayVertex (k + 1)) := by
    have := congrArg Subtype.val hk
    rw [rayEdge_endpoints] at this
    exact this
  rcases Sym2.eq_iff.mp hs with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨k, hx.symm⟩
  · exact ⟨k + 1, hx.symm⟩

/-- The other endpoint of an open edge also lies on the ray. -/
lemma mem_range_of_open_right {x y : GridV} (hxy : gridGraph.Adj x y)
    (hopen : rayConfig ⟨s(x, y), hxy⟩ = true) : y ∈ Set.range rayVertex := by
  apply mem_range_of_open_left hxy.symm
  simpa only [Sym2.eq_swap] using hopen

/-- Open connection starting on the ray stays on the ray. -/
lemma mem_range_of_openConnected {A : Set (Sym2 GridV)} {x y : GridV}
    (hx : x ∈ Set.range rayVertex)
    (h : OpenConnected gridGraph rayConfig A x y) : y ∈ Set.range rayVertex := by
  obtain ⟨p, hp⟩ := h
  induction p with
  | nil => exact hx
  | @cons x z y hxz p ih =>
      rw [isOpenIn_cons] at hp
      exact ih (mem_range_of_open_right hxz hp.1.2) hp.2

/-- A vertex off the ray has only itself in its open component. -/
lemma eq_self_of_openConnected_of_not_mem_range {A : Set (Sym2 GridV)} {x y : GridV}
    (hx : x ∉ Set.range rayVertex)
    (h : OpenConnected gridGraph rayConfig A x y) : y = x := by
  obtain ⟨p, hp⟩ := h
  cases p with
  | nil => rfl
  | @cons x z y hxz p =>
      rw [isOpenIn_cons] at hp
      exact (hx (mem_range_of_open_left hxz hp.1.2)).elim

/-- Every infinite open component is based on the ray. -/
lemma mem_range_of_infinite {x : GridV}
    (hx : ExteriorInfiniteCluster gridGraph rayConfig Set.univ x) :
    x ∈ Set.range rayVertex := by
  by_contra hnot
  apply hx
  exact (Set.finite_singleton x).subset (fun y hy =>
    eq_self_of_openConnected_of_not_mem_range hnot hy)

/-- The primal open graph has at most one infinite cluster. -/
theorem globalAtMostOne_rayConfig : GlobalAtMostOne gridGraph rayConfig := by
  intro x y hx hy
  obtain ⟨a, rfl⟩ := mem_range_of_infinite hx
  obtain ⟨b, rfl⟩ := mem_range_of_infinite hy
  exact (openConnected_symm (openConnected_rayVertex a)).trans
    (openConnected_rayVertex b)

/-- The primal positive ray has exactly one infinite open cluster. -/
theorem globalExactlyOne_rayConfig : GlobalExactlyOne gridGraph rayConfig :=
  ⟨hasInfiniteCluster_rayConfig, globalAtMostOne_rayConfig⟩

/-- An upward vertical path using only a prescribed interval of open edges. -/
lemma col_open_of_le_on_interval {ω : gridGraph.edgeSet → Bool}
    {m a b : ℤ} (hab : a ≤ b)
    (hopen : ∀ n : ℤ, a ≤ n → n < b →
      ω (⟨s((m, n), (m, n + 1)), gridAdj_snd_add m n⟩ : gridGraph.edgeSet) = true) :
    OpenConnected gridGraph ω Set.univ ((m, a) : GridV) ((m, b) : GridV) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b = a + (d : ℤ) := ⟨(b - a).toNat, by omega⟩
  have key : ∀ d : ℕ, a + (d : ℤ) ≤ b →
      OpenConnected gridGraph ω Set.univ ((m, a) : GridV)
        ((m, a + (d : ℤ)) : GridV) := by
    intro d
    induction d with
    | zero =>
        intro _
        simpa using OpenConnected.refl (G := gridGraph) ω Set.univ ((m, a) : GridV)
    | succ d ih =>
        intro hd
        have hstep : OpenConnected gridGraph ω Set.univ
            ((m, a + (d : ℤ)) : GridV) ((m, (a + (d : ℤ)) + 1) : GridV) :=
          OpenConnected.of_adj (gridAdj_snd_add m (a + (d : ℤ))) (Set.mem_univ _)
            (hopen (a + (d : ℤ)) (by omega) (by omega))
        have hres := (ih (by omega)).trans hstep
        push_cast at hres ⊢
        simpa [add_assoc] using hres
  rw [hd]
  exact key d (by omega)

/-- Patch-free ray edges above the finite patch bound stay open after patching. -/
lemma update_rayConfig_staircaseEdge (j : PatchIndex gridGraph.edgeSet)
    {k : ℕ} (hk : patchBound j ≤ k) :
    Function.updateFinset rayConfig j.1 j.2 (staircaseEdge k) = true := by
  rw [rayEdge_endpoints]
  rw [updateFinset_eq_of_vertex_bound j rayConfig (v := rayVertex k) (by simp)
    (by simpa [rayVertex, vertexBound] using hk)]
  exact (rayConfig_eq_true_iff _).mpr ⟨k, rfl⟩

/-- The untouched part of the positive ray is openly connected after any patch. -/
lemma openConnected_update_rayVertex (j : PatchIndex gridGraph.edgeSet)
    {M N : ℕ} (hb : patchBound j ≤ M) (hMN : M ≤ N) :
    OpenConnected gridGraph (Function.updateFinset rayConfig j.1 j.2) Set.univ
      (rayVertex M) (rayVertex N) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
  clear hMN
  induction d with
  | zero => exact OpenConnected.refl _ _ _
  | succ d ih =>
      have hopen := update_rayConfig_staircaseEdge j (k := M + d)
        (hb.trans (Nat.le_add_right M d))
      rw [rayEdge_endpoints] at hopen
      have hstep : OpenConnected gridGraph
          (Function.updateFinset rayConfig j.1 j.2) Set.univ
          (rayVertex (M + d)) (rayVertex (M + d + 1)) :=
        OpenConnected.of_adj (by
          rw [rayVertex, rayVertex_succ]
          exact gridAdj_fst_add ((M + d : ℕ) : ℤ) 0) (Set.mem_univ _) hopen
      simpa only [Nat.add_assoc] using ih.trans hstep

/-- Every infinite component of the patched ray reaches its untouched tail. -/
lemma exists_tail_connection_of_infinite_update
    (j : PatchIndex gridGraph.edgeSet) {x : GridV}
    (hx : ExteriorInfiniteCluster gridGraph
      (Function.updateFinset rayConfig j.1 j.2) Set.univ x) :
    ∃ N : ℕ, patchBound j ≤ N ∧
      OpenConnected gridGraph (Function.updateFinset rayConfig j.1 j.2) Set.univ
        x (rayVertex N) := by
  let η := Function.updateFinset rayConfig j.1 j.2
  let U : Set GridV := ↑(patchVertices j)
  have hU : U.Finite := (patchVertices j).finite_toSet
  obtain ⟨z, hzU, hzinf, p, hp⟩ :=
    exists_external_root (G := gridGraph) (ω := η) hU hx
  have horig (w : GridV)
      (hw : OpenConnected gridGraph η (Set.univ \ incidence gridGraph U) z w) :
      OpenConnected gridGraph rayConfig (Set.univ \ incidence gridGraph U) z w := by
    apply OpenConnected.congr hw
    intro e he
    exact (rayConfig_eq_updateFinset_of_not_mem_incidence j rayConfig he.2).symm
  have hzrange : z ∈ Set.range rayVertex := by
    by_contra hz
    apply hzinf
    apply (Set.finite_singleton z).subset
    intro w hw
    exact eq_self_of_openConnected_of_not_mem_range hz (horig w hw)
  let early : Finset GridV := (Finset.range (patchBound j)).image rayVertex
  obtain ⟨y, hy, hyearly⟩ := hzinf.exists_notMem_finset early
  change OpenConnected gridGraph η (Set.univ \ incidence gridGraph U) z y at hy
  have hyorig := horig y hy
  have hyrange : y ∈ Set.range rayVertex := mem_range_of_openConnected hzrange hyorig
  obtain ⟨N, rfl⟩ := hyrange
  have hN : patchBound j ≤ N := by
    by_contra hlt
    have hNlt : N < patchBound j := by omega
    apply hyearly
    exact Finset.mem_image.mpr ⟨N, Finset.mem_range.mpr hNlt, rfl⟩
  have hzN : OpenConnected gridGraph η Set.univ z (rayVertex N) :=
    hy.mono_edges (Set.subset_univ _)
  have hxz : OpenConnected gridGraph η Set.univ x z := ⟨p, hp⟩
  exact ⟨N, hN, hxz.trans hzN⟩

/-- Finite modification preserves existence of an infinite cluster on the ray. -/
lemma hasInfiniteCluster_update_rayConfig (j : PatchIndex gridGraph.edgeSet) :
    HasInfiniteCluster gridGraph (Function.updateFinset rayConfig j.1 j.2) := by
  let A : Set (Sym2 GridV) := Subtype.val '' (j.1 : Set gridGraph.edgeSet)
  have hA : A.Finite := Set.Finite.image Subtype.val j.1.finite_toSet
  apply (hasInfiniteCluster_congr (G := gridGraph) hA (ω := rayConfig)
    (ω' := Function.updateFinset rayConfig j.1 j.2) ?_).mp
    hasInfiniteCluster_rayConfig
  intro e he
  have hej : e ∉ j.1 := by
    intro hej
    apply he
    exact ⟨e, by simpa using hej, rfl⟩
  simp [Function.updateFinset, hej]

/-- Arbitrary finite coordinate changes preserve at most one infinite cluster
on the one-ended positive ray. -/
theorem globalAtMostOne_update_rayConfig (j : PatchIndex gridGraph.edgeSet) :
    GlobalAtMostOne gridGraph (Function.updateFinset rayConfig j.1 j.2) := by
  intro x y hx hy
  obtain ⟨a, ha, hxa⟩ := exists_tail_connection_of_infinite_update j hx
  obtain ⟨b, hb, hyb⟩ := exists_tail_connection_of_infinite_update j hy
  let c := max a b
  have hac : OpenConnected gridGraph (Function.updateFinset rayConfig j.1 j.2)
      Set.univ (rayVertex a) (rayVertex c) :=
    openConnected_update_rayVertex j ha (le_max_left a b)
  have hbc : OpenConnected gridGraph (Function.updateFinset rayConfig j.1 j.2)
      Set.univ (rayVertex b) (rayVertex c) :=
    openConnected_update_rayVertex j hb (le_max_right a b)
  exact (hxa.trans hac).trans (openConnected_symm (hyb.trans hbc))

/-- Every finite patch of the explicit primal ray still has exactly one
infinite open cluster. -/
theorem globalExactlyOne_update_rayConfig (j : PatchIndex gridGraph.edgeSet) :
    GlobalExactlyOne gridGraph (Function.updateFinset rayConfig j.1 j.2) :=
  ⟨hasInfiniteCluster_update_rayConfig j, globalAtMostOne_update_rayConfig j⟩

/-- Inverse crossing sends a horizontal dual edge to a vertical primal edge. -/
lemma uncross_dualHoriz (m n : ℤ) :
    gridCrossEquiv.symm
      (⟨s((m, n), (m + 1, n)), gridAdj_fst_add m n⟩ : gridDual.edgeSet) =
      (⟨s((m + 1, n), (m + 1, n + 1)), gridAdj_snd_add (m + 1) n⟩ :
        gridGraph.edgeSet) := by
  apply Subtype.ext
  change uncrossVal s((m, n), (m + 1, n)) = s((m + 1, n), (m + 1, n + 1))
  rw [uncrossVal_mk]
  simp only [uncrossPair,
    uncrossLo_horiz (f := (m, n)) (g := (m + 1, n)) rfl (Or.inr (by omega)),
    uncrossHi_horiz (f := (m, n)) (g := (m + 1, n)) rfl (Or.inr (by omega))]
  have hm : min m (m + 1) = m := by omega
  rw [hm]
  simp

/-- Every horizontal dual edge is open. -/
lemma dual_horiz_open (m n : ℤ) :
    dualConfig gridCrossEquiv rayConfig
      (⟨s((m, n), (m + 1, n)), gridAdj_fst_add m n⟩ : gridDual.edgeSet) = true := by
  rw [dual_rayConfig_apply, uncross_dualHoriz]
  exact vert_open (m + 1) n

/-- Inverse crossing sends a vertical dual edge to a horizontal primal edge. -/
lemma uncross_dualVert (c n : ℤ) :
    gridCrossEquiv.symm
      (⟨s((c, n), (c, n + 1)), gridAdj_snd_add c n⟩ : gridDual.edgeSet) =
      (⟨s((c, n + 1), (c + 1, n + 1)), gridAdj_fst_add c (n + 1)⟩ :
        gridGraph.edgeSet) := by
  apply Subtype.ext
  change uncrossVal s((c, n), (c, n + 1)) = s((c, n + 1), (c + 1, n + 1))
  rw [uncrossVal_mk]
  simp only [uncrossPair,
    uncrossLo_vert (f := (c, n)) (g := (c, n + 1)) rfl (Or.inr (by omega)),
    uncrossHi_vert (f := (c, n)) (g := (c, n + 1)) rfl (Or.inr (by omega))]
  have hc : min c c = c := by omega
  have hn : min n (n + 1) = n := by omega
  rw [hc, hn]

/-- On a negative column, every vertical dual edge is open. -/
lemma dual_vert_open_of_neg {c : ℤ} (hc : c < 0) (n : ℤ) :
    dualConfig gridCrossEquiv rayConfig
      (⟨s((c, n), (c, n + 1)), gridAdj_snd_add c n⟩ : gridDual.edgeSet) = true := by
  rw [dual_rayConfig_apply, uncross_dualVert]
  exact horiz_open (Or.inr hc)

/-- Off the slit between rows `-1` and `0`, every vertical dual edge is open. -/
lemma dual_vert_open_of_ne {c n : ℤ} (hn : n ≠ -1) :
    dualConfig gridCrossEquiv rayConfig
      (⟨s((c, n), (c, n + 1)), gridAdj_snd_add c n⟩ : gridDual.edgeSet) = true := by
  rw [dual_rayConfig_apply, uncross_dualVert]
  exact horiz_open (Or.inl (by omega))

/-- Inverse crossing sends a safe-column vertical dual edge to a horizontal
primal edge on the negative part of its row. -/
lemma uncross_dualSafeVert (n : ℤ) :
    gridCrossEquiv.symm
      (⟨s((-1, n), (-1, n + 1)), gridAdj_snd_add (-1) n⟩ : gridDual.edgeSet) =
      (⟨s((-1, n + 1), (0, n + 1)), gridAdj_fst_add (-1) (n + 1)⟩ :
        gridGraph.edgeSet) := by
  apply Subtype.ext
  change uncrossVal s((-1, n), (-1, n + 1)) = s((-1, n + 1), (0, n + 1))
  rw [uncrossVal_mk]
  simp only [uncrossPair,
    uncrossLo_vert (f := (-1, n)) (g := (-1, n + 1)) rfl (Or.inr (by omega)),
    uncrossHi_vert (f := (-1, n)) (g := (-1, n + 1)) rfl (Or.inr (by omega))]
  have hm : min (-1 : ℤ) (-1) = -1 := by omega
  have hn : min n (n + 1) = n := by omega
  rw [hm, hn]
  norm_num

/-- Every vertical dual edge on the column `x = -1` is open. -/
lemma dual_safeVert_open (n : ℤ) :
    dualConfig gridCrossEquiv rayConfig
      (⟨s((-1, n), (-1, n + 1)), gridAdj_snd_add (-1) n⟩ : gridDual.edgeSet) = true := by
  rw [dual_rayConfig_apply, uncross_dualSafeVert]
  exact horiz_open (Or.inr (by norm_num : (-1 : ℤ) < 0))

/-- Every dual vertex is openly joined to the safe-column origin `(-1,0)`. -/
theorem dual_connected_to_safe_origin (x : GridV) :
    OpenConnected gridDual (dualConfig gridCrossEquiv rayConfig) Set.univ x ((-1, 0) : GridV) := by
  obtain ⟨m, n⟩ := x
  have hrow : OpenConnected gridDual (dualConfig gridCrossEquiv rayConfig) Set.univ
      ((m, n) : GridV) ((-1, n) : GridV) :=
    row_open (fun j => dual_horiz_open j n) m (-1)
  have hcol : OpenConnected gridDual (dualConfig gridCrossEquiv rayConfig) Set.univ
      ((-1, n) : GridV) ((-1, 0) : GridV) :=
    col_open dual_safeVert_open n 0
  exact hrow.trans hcol

/-- The complementary dual has exactly one infinite open cluster. -/
theorem globalExactlyOne_dual_rayConfig :
    GlobalExactlyOne gridDual (dualConfig gridCrossEquiv rayConfig) := by
  constructor
  · refine ⟨((-1, 0) : GridV), ?_⟩
    rw [clusterAvoid_empty_eq]
    exact Set.infinite_univ.mono (fun y _ =>
      openConnected_symm (dual_connected_to_safe_origin y))
  · intro x y _ _
    exact (dual_connected_to_safe_origin x).trans
      (openConnected_symm (dual_connected_to_safe_origin y))

/-- Patched horizontal dual edges are open above the patch bound. -/
lemma update_dual_horiz_open (j : PatchIndex gridDual.edgeSet) (m n : ℤ)
    (hn : patchBound j ≤ n.natAbs) :
    Function.updateFinset (dualConfig gridCrossEquiv rayConfig) j.1 j.2
      (⟨s((m, n), (m + 1, n)), gridAdj_fst_add m n⟩ : gridDual.edgeSet) = true := by
  rw [updateFinset_eq_of_vertex_bound j (dualConfig gridCrossEquiv rayConfig)
    (v := (m, n)) (by simp)
    (hn.trans (le_max_right m.natAbs n.natAbs))]
  exact dual_horiz_open m n

/-- Patched vertical dual edges on a sufficiently far negative column are open. -/
lemma update_dual_vert_open_of_neg (j : PatchIndex gridDual.edgeSet)
    {c n : ℤ} (hb : patchBound j ≤ c.natAbs) (hc : c < 0) :
    Function.updateFinset (dualConfig gridCrossEquiv rayConfig) j.1 j.2
      (⟨s((c, n), (c, n + 1)), gridAdj_snd_add c n⟩ : gridDual.edgeSet) = true := by
  rw [updateFinset_eq_of_vertex_bound j (dualConfig gridCrossEquiv rayConfig)
    (v := (c, n)) (by simp)
    (hb.trans (le_max_left c.natAbs n.natAbs))]
  exact dual_vert_open_of_neg hc n

/-- On any sufficiently far column, patched vertical edges away from the slit
between rows `-1` and `0` are open. -/
lemma update_dual_vert_open_of_ne (j : PatchIndex gridDual.edgeSet)
    {c n : ℤ} (hb : patchBound j ≤ c.natAbs) (hn : n ≠ -1) :
    Function.updateFinset (dualConfig gridCrossEquiv rayConfig) j.1 j.2
      (⟨s((c, n), (c, n + 1)), gridAdj_snd_add c n⟩ : gridDual.edgeSet) = true := by
  rw [updateFinset_eq_of_vertex_bound j (dualConfig gridCrossEquiv rayConfig)
    (v := (c, n)) (by simp)
    (hb.trans (le_max_left c.natAbs n.natAbs))]
  exact dual_vert_open_of_ne hn

/-- A row beyond the patch bound, reached vertically without crossing the slit. -/
def farRow (M : ℕ) (y : ℤ) : ℤ := if 0 ≤ y then y + (M : ℤ) else y - (M : ℤ)

lemma farRow_abs (M : ℕ) (y : ℤ) : M ≤ (farRow M y).natAbs := by
  unfold farRow
  split_ifs with h
  · have hnn : ((M : ℕ) : ℤ) ≤ ((y + (M : ℤ)).natAbs : ℤ) := by
      rw [Int.natAbs_of_nonneg (show 0 ≤ y + (M : ℤ) by omega)]
      omega
    exact_mod_cast hnn
  · rw [← Int.natAbs_neg]
    have hnn : ((M : ℕ) : ℤ) ≤ ((-(y - (M : ℤ))).natAbs : ℤ) := by
      rw [Int.natAbs_of_nonneg (show 0 ≤ -(y - (M : ℤ)) by omega)]
      omega
    exact_mod_cast hnn

/-- From a far enough column, the patched dual reaches `farRow` vertically. -/
lemma update_dual_vertical_farRow (j : PatchIndex gridDual.edgeSet) {x : GridV}
    (hx : patchBound j ≤ x.1.natAbs) :
    OpenConnected gridDual
      (Function.updateFinset (dualConfig gridCrossEquiv rayConfig) j.1 j.2)
      Set.univ x (x.1, farRow (patchBound j) x.2) := by
  obtain ⟨a, b⟩ := x
  by_cases ha : a < 0
  · exact col_open (fun n => update_dual_vert_open_of_neg j hx ha) b _
  · by_cases hb : 0 ≤ b
    · simp only [farRow, hb, ite_true]
      exact col_open_of_le_on_interval (show b ≤ b + (patchBound j : ℤ) by omega)
        (fun n hnlo hnhi => update_dual_vert_open_of_ne j hx (by omega))
    · simp only [farRow, hb, ite_false]
      apply openConnected_symm
      exact col_open_of_le_on_interval (show b - (patchBound j : ℤ) ≤ b by omega)
        (fun n hnlo hnhi => update_dual_vert_open_of_ne j hx (by omega))

/-- Vertices of bounded coordinates form a finite set. -/
lemma finite_vertexBound_lt (M : ℕ) : {v : GridV | vertexBound v < M}.Finite := by
  have hfin : (Set.Icc (-(M : ℤ)) (M : ℤ) ×ˢ
      Set.Icc (-(M : ℤ)) (M : ℤ)).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  apply hfin.subset
  rintro ⟨a, b⟩ hab
  change max a.natAbs b.natAbs < M at hab
  have ha : a.natAbs < M := (le_max_left _ _).trans_lt hab
  have hb : b.natAbs < M := (le_max_right _ _).trans_lt hab
  simp only [Set.mem_prod, Set.mem_Icc]
  constructor <;> omega

/-- Every sufficiently large dual vertex reaches the common far-left anchor. -/
lemma update_dual_to_anchor (j : PatchIndex gridDual.edgeSet) {x : GridV}
    (hx : patchBound j ≤ vertexBound x) :
    OpenConnected gridDual
      (Function.updateFinset (dualConfig gridCrossEquiv rayConfig) j.1 j.2)
      Set.univ x (-(patchBound j : ℤ), 0) := by
  obtain ⟨a, b⟩ := x
  have hMpos : 0 < patchBound j := by unfold patchBound; omega
  have hanchorNeg : -(patchBound j : ℤ) < 0 := by
    have hMpos' : (0 : ℤ) < (patchBound j : ℤ) := by exact_mod_cast hMpos
    omega
  have hsafe (n : ℤ) := update_dual_vert_open_of_neg j
    (c := -(patchBound j : ℤ)) (n := n) (by simp) hanchorNeg
  by_cases ha : patchBound j ≤ a.natAbs
  · have hv := update_dual_vertical_farRow j (x := (a, b)) ha
    have hrow : OpenConnected gridDual
        (Function.updateFinset (dualConfig gridCrossEquiv rayConfig) j.1 j.2)
        Set.univ (a, farRow (patchBound j) b)
        (-(patchBound j : ℤ), farRow (patchBound j) b) :=
      row_open (fun m => update_dual_horiz_open j m _ (farRow_abs _ _)) _ _
    have hcol : OpenConnected gridDual
        (Function.updateFinset (dualConfig gridCrossEquiv rayConfig) j.1 j.2)
        Set.univ (-(patchBound j : ℤ), farRow (patchBound j) b)
        (-(patchBound j : ℤ), 0) := col_open hsafe _ _
    exact hv.trans (hrow.trans hcol)
  · have hb : patchBound j ≤ b.natAbs := by
      change max a.natAbs b.natAbs ≥ patchBound j at hx
      omega
    have hrow : OpenConnected gridDual
        (Function.updateFinset (dualConfig gridCrossEquiv rayConfig) j.1 j.2)
        Set.univ (a, b) (-(patchBound j : ℤ), b) :=
      row_open (fun m => update_dual_horiz_open j m b hb) _ _
    have hcol : OpenConnected gridDual
        (Function.updateFinset (dualConfig gridCrossEquiv rayConfig) j.1 j.2)
        Set.univ (-(patchBound j : ℤ), b) (-(patchBound j : ℤ), 0) :=
      col_open hsafe _ _
    exact hrow.trans hcol

/-- Every infinite component of the patched dual reaches the same far-left
anchor. -/
lemma exists_anchor_connection_of_infinite_update_dual
    (j : PatchIndex gridDual.edgeSet) {x : GridV}
    (hx : ExteriorInfiniteCluster gridDual
      (Function.updateFinset (dualConfig gridCrossEquiv rayConfig) j.1 j.2)
      Set.univ x) :
    OpenConnected gridDual
      (Function.updateFinset (dualConfig gridCrossEquiv rayConfig) j.1 j.2)
      Set.univ x (-(patchBound j : ℤ), 0) := by
  let η := Function.updateFinset (dualConfig gridCrossEquiv rayConfig) j.1 j.2
  let U : Set GridV := ↑(patchVertices j)
  have hU : U.Finite := (patchVertices j).finite_toSet
  obtain ⟨z, hzU, hzinf, p, hp⟩ :=
    exists_external_root (G := gridDual) (ω := η) hU hx
  obtain ⟨y, hy, hylarge⟩ := hzinf.exists_notMem_finite
    (finite_vertexBound_lt (patchBound j))
  have hyb : patchBound j ≤ vertexBound y := by simpa using hylarge
  have hxz : OpenConnected gridDual η Set.univ x z := ⟨p, hp⟩
  have hzy : OpenConnected gridDual η Set.univ z y :=
    hy.mono_edges (Set.subset_univ _)
  exact hxz.trans (hzy.trans (update_dual_to_anchor j hyb))

/-- Finite modification preserves existence of an infinite cluster in the dual. -/
lemma hasInfiniteCluster_update_dual_rayConfig (j : PatchIndex gridDual.edgeSet) :
    HasInfiniteCluster gridDual
      (Function.updateFinset (dualConfig gridCrossEquiv rayConfig) j.1 j.2) := by
  let A : Set (Sym2 GridV) := Subtype.val '' (j.1 : Set gridDual.edgeSet)
  have hA : A.Finite := Set.Finite.image Subtype.val j.1.finite_toSet
  apply (hasInfiniteCluster_congr (G := gridDual) hA
    (ω := dualConfig gridCrossEquiv rayConfig)
    (ω' := Function.updateFinset (dualConfig gridCrossEquiv rayConfig) j.1 j.2) ?_).mp
    globalExactlyOne_dual_rayConfig.1
  intro e he
  have hej : e ∉ j.1 := by
    intro hej
    apply he
    exact ⟨e, by simpa using hej, rfl⟩
  simp [Function.updateFinset, hej]

/-- The slit dual remains exactly-one after every finite coordinate patch. -/
theorem globalExactlyOne_update_dual_rayConfig (j : PatchIndex gridDual.edgeSet) :
    GlobalExactlyOne gridDual
      (Function.updateFinset (dualConfig gridCrossEquiv rayConfig) j.1 j.2) := by
  refine ⟨hasInfiniteCluster_update_dual_rayConfig j, ?_⟩
  intro x y hx hy
  exact (exists_anchor_connection_of_infinite_update_dual j hx).trans
    (openConnected_symm (exists_anchor_connection_of_infinite_update_dual j hy))

/-- Transport a finite primal patch to the corresponding face-dual coordinates. -/
def dualPatch (j : PatchIndex gridGraph.edgeSet) : PatchIndex gridDual.edgeSet :=
  ⟨j.1.map gridCrossEquiv.toEmbedding, fun e =>
    !(j.2 ⟨gridCrossEquiv.symm e.1, by
      obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp e.2
      rw [← hae]
      change gridCrossEquiv.symm (gridCrossEquiv a) ∈ j.1
      simpa using ha⟩)⟩

lemma mem_dualPatch_iff (j : PatchIndex gridGraph.edgeSet) (e : gridDual.edgeSet) :
    e ∈ (dualPatch j).1 ↔ gridCrossEquiv.symm e ∈ j.1 := by
  change e ∈ j.1.map gridCrossEquiv.toEmbedding ↔ _
  constructor
  · intro h
    obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp h
    rw [← hae]
    change gridCrossEquiv.symm (gridCrossEquiv a) ∈ j.1
    simpa using ha
  · intro h
    exact Finset.mem_map.mpr ⟨gridCrossEquiv.symm e, h, Equiv.apply_symm_apply _ _⟩

lemma dualPatch_apply (j : PatchIndex gridGraph.edgeSet) (e : (dualPatch j).1) :
    (dualPatch j).2 e =
      !(j.2 ⟨gridCrossEquiv.symm e.1, (mem_dualPatch_iff j e.1).mp e.2⟩) := by
  rfl

/-- Face complementation commutes with transported finite patching. -/
lemma dual_updateFinset (j : PatchIndex gridGraph.edgeSet) :
    dualConfig gridCrossEquiv (Function.updateFinset rayConfig j.1 j.2) =
      Function.updateFinset (dualConfig gridCrossEquiv rayConfig)
        (dualPatch j).1 (dualPatch j).2 := by
  funext e
  by_cases h : gridCrossEquiv.symm e ∈ j.1
  · have hd : e ∈ (dualPatch j).1 := (mem_dualPatch_iff j e).mpr h
    simp only [dualConfig, Function.updateFinset, h, hd, dite_true]
    rw [dualPatch_apply]
  · have hd : e ∉ (dualPatch j).1 := by
      intro he
      exact h ((mem_dualPatch_iff j e).mp he)
    simp [dualConfig, Function.updateFinset, h, hd]

/-- **Robust finite-patch obstruction.**  Every finite coordinate change of
this deterministic configuration still satisfies the full primal/dual
exactly-one coexistence predicate.  This is a statement about one explicit
configuration, not about a stationary law. -/
theorem criticalCoexistence_update_rayConfig (j : PatchIndex gridGraph.edgeSet) :
    CriticalCoexistence (Function.updateFinset rayConfig j.1 j.2) := by
  refine ⟨globalExactlyOne_update_rayConfig j, ?_⟩
  rw [dual_updateFinset]
  exact globalExactlyOne_update_dual_rayConfig (dualPatch j)

/-- The actual positive-ray configuration satisfies the public deterministic
coexistence predicate used in the critical reduction. -/
theorem criticalCoexistence_rayConfig : CriticalCoexistence rayConfig :=
  ⟨globalExactlyOne_rayConfig, globalExactlyOne_dual_rayConfig⟩

end

end FK.CriticalSelfDuality.RayCoexistenceObstruction

#check @FK.CriticalSelfDuality.RayCoexistenceObstruction.rayConfig
#check @FK.CriticalSelfDuality.RayCoexistenceObstruction.globalExactlyOne_rayConfig
#check @FK.CriticalSelfDuality.RayCoexistenceObstruction.globalExactlyOne_update_rayConfig
#check @FK.CriticalSelfDuality.RayCoexistenceObstruction.globalExactlyOne_dual_rayConfig
#check @FK.CriticalSelfDuality.RayCoexistenceObstruction.globalExactlyOne_update_dual_rayConfig
#check @FK.CriticalSelfDuality.RayCoexistenceObstruction.dual_updateFinset
#check @FK.CriticalSelfDuality.RayCoexistenceObstruction.criticalCoexistence_rayConfig
#check @FK.CriticalSelfDuality.RayCoexistenceObstruction.criticalCoexistence_update_rayConfig

#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.vertexBound
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.symBound
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.vertexBound_le_symBound
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.patchVertices
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.patchBound
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.vertexBound_rayVertex
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.updateFinset_eq_of_vertex_bound
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.patch_edge_mem_incidence
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.rayConfig_eq_updateFinset_of_not_mem_incidence
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.rayConfig
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.rayConfig_eq_true_iff
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.rayConfig_eq_false_iff
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.dual_rayConfig_apply
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.rayVertex
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.rayVertex_injective
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.rayVertex_zero
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.rayVertex_succ
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.rayEdge_endpoints
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.openConnected_rayVertex
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.hasInfiniteCluster_rayConfig
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.mem_range_of_open_left
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.mem_range_of_open_right
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.mem_range_of_openConnected
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.eq_self_of_openConnected_of_not_mem_range
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.mem_range_of_infinite
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.globalAtMostOne_rayConfig
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.globalExactlyOne_rayConfig
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.col_open_of_le_on_interval
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.update_rayConfig_staircaseEdge
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.openConnected_update_rayVertex
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.exists_tail_connection_of_infinite_update
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.hasInfiniteCluster_update_rayConfig
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.globalAtMostOne_update_rayConfig
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.globalExactlyOne_update_rayConfig
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.uncross_dualHoriz
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.dual_horiz_open
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.uncross_dualVert
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.dual_vert_open_of_neg
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.dual_vert_open_of_ne
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.uncross_dualSafeVert
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.dual_safeVert_open
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.dual_connected_to_safe_origin
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.globalExactlyOne_dual_rayConfig
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.update_dual_horiz_open
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.update_dual_vert_open_of_neg
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.update_dual_vert_open_of_ne
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.farRow
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.farRow_abs
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.update_dual_vertical_farRow
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.finite_vertexBound_lt
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.update_dual_to_anchor
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.exists_anchor_connection_of_infinite_update_dual
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.hasInfiniteCluster_update_dual_rayConfig
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.globalExactlyOne_update_dual_rayConfig
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.dualPatch
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.mem_dualPatch_iff
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.dualPatch_apply
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.dual_updateFinset
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.criticalCoexistence_update_rayConfig
#print axioms FK.CriticalSelfDuality.RayCoexistenceObstruction.criticalCoexistence_rayConfig
