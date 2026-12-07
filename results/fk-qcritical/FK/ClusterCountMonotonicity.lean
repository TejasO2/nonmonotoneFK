import FK.SquareLatticeStar
import FK.StrongUniqueness
import FK.ConventionTransport

/-!
# Cluster-count monotonicity on the square lattice: what domination does and does not transfer

This file settles, at genuine configuration level on the actual square lattice
`gridGraph` of `FK.PlaneTopology.GridFrontier`, the exact order-theoretic
behaviour of the two percolation predicates that Theorems 1.10 and 1.11 of
Beffara--Faipeur--Oke (arXiv:2512.16486v1) consume:

* `FK.NonPercolating G` -- "every open cluster is finite";
* `FK.InfiniteVolume.ConventionTransport.GlobalAtMostOne G` -- "any two vertices
  carrying infinite open clusters are openly connected".

The proof of Theorem 1.10 uses coordinatewise domination by a nonpercolating
law exactly once: from a coupling `ω ≤ η` with `η` nonpercolating it concludes
that `ω` is nonpercolating, i.e. the *upper* configuration has no infinite
cluster and therefore every finite boundary is eventually all-closed.  Theorem
1.11 needs the much stronger one-cluster statement, and the paper obtains it
from plane duality, not from domination.

The results below make that asymmetry exact.

* `nonPercolating_of_le` : `NonPercolating` is **downward** closed under the
  coordinatewise order.  (This is the transfer Theorem 1.10 really uses.)
* `not_globalAtMostOne_rowConfig` / `globalAtMostOne_rowConfig_singleton` and
  `globalAtMostOne_not_downward` : `GlobalAtMostOne` is **not** downward closed:
  a law supported on a single configuration with exactly one infinite cluster
  can dominate a law supported on a configuration with two.
* `globalAtMostOne_not_upward` : it is not upward closed either.
* `exists_many_disconnected_infinite_clusters` : for every `N` a single
  sub-configuration of the all-open configuration has `N` pairwise
  non-connected infinite clusters, so no "at most `N`" variant transfers.

Consequently the one-cluster clause of Theorem 1.11 cannot be obtained by the
domination mechanism of Theorem 1.10, and must come from the planar/dual
argument (or from an independent Burton--Keane type theorem).
-/

namespace FK.ClusterCount

open Set MeasureTheory
open scoped Classical ENNReal

open CurvatureVariance.Infra.Percolation
open FK.PlaneTopology.GridFrontier
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.ConventionGeometry

noncomputable section

/-! ## 1. Downward transfer of nonpercolation

The only order-theoretic fact the Theorem 1.10 argument needs about
percolation.  It is stated for an arbitrary graph. -/

section General

variable {V : Type*} {G : SimpleGraph V}

/-- Coordinatewise domination shrinks open components. -/
theorem openComponent_subset_of_le {ω ω' : G.edgeSet → Bool} (h : ω ≤ ω') (x : V) :
    {y | OpenConnected G ω Set.univ x y} ⊆ {y | OpenConnected G ω' Set.univ x y} :=
  fun _ hy => hy.mono_config h

/-- **Downward transfer of nonpercolation.** -/
theorem nonPercolating_of_le {ω ω' : G.edgeSet → Bool} (h : ω ≤ ω')
    (h' : ω' ∈ FK.NonPercolating G) : ω ∈ FK.NonPercolating G :=
  fun x => (h' x).subset (openComponent_subset_of_le h x)

/-- The same transfer at the level of a pointwise dominant configuration: the
dominator's nonpercolation is what Theorem 1.10 feeds into the closed-frontier
exhaustion. -/
theorem nonPercolating_of_le_dominator {ω η : G.edgeSet → Bool} (h : ω ≤ η)
    (hη : ∀ x, {y | OpenConnected G η Set.univ x y}.Finite) :
    ∀ x, {y | OpenConnected G ω Set.univ x y}.Finite :=
  fun x => (hη x).subset (openComponent_subset_of_le h x)

/-- In a connected graph, coordinatewise domination by the all-open
configuration is automatic.  Recorded so the instances below are visibly of the
paper's shape `ω ≤ η` with `η` the all-open configuration. -/
theorem le_allTrue (ω : G.edgeSet → Bool) : ω ≤ (fun _ => true) :=
  fun _ _ => rfl

end General

/-! ## 2. Walk reversal for open walks

`OpenConnected` is defined by existence of an open walk, so symmetry of the
relation is a walk-reversal statement. -/

section Reverse

variable {V : Type*} {G : SimpleGraph V}

/-- A dart has the same underlying edge as its reverse. -/
theorem dart_symm_edge (d : G.Dart) : d.symm.edge = d.edge := by
  cases d with
  | mk p h => exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)

/-- Reversing a walk preserves openness. -/
theorem isOpenIn_reverse {ω : G.edgeSet → Bool} {A : Set (Sym2 V)} {u v : V}
    {p : G.Walk u v} (hp : IsOpenIn ω A p) : IsOpenIn ω A p.reverse := by
  intro d hd
  rw [SimpleGraph.Walk.darts_reverse, List.mem_reverse, List.mem_map] at hd
  obtain ⟨d', hd', rfl⟩ := hd
  obtain ⟨hA, hω⟩ := hp d' hd'
  refine ⟨?_, ?_⟩
  · rwa [dart_symm_edge]
  · have hsub : (⟨d'.symm.edge, d'.symm.edge_mem⟩ : G.edgeSet) =
        ⟨d'.edge, d'.edge_mem⟩ := Subtype.ext (dart_symm_edge d')
    rw [hsub]
    exact hω

theorem openConnected_symm {ω : G.edgeSet → Bool} {A : Set (Sym2 V)} {u v : V}
    (h : OpenConnected G ω A u v) : OpenConnected G ω A v u := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, isOpenIn_reverse hp⟩

end Reverse

/-! ## 3. Row configurations on the square lattice

`rowConfig R` opens exactly the horizontal lattice edges whose row lies in `R`.
Its open components are therefore exactly the rows in `R` (infinite) and the
remaining isolated vertices (finite). -/

/-- The symmetric pair function underlying `rowConfig R`. -/
theorem rowSymm (R : Set ℤ) (p q : GridV) :
    (decide (p.2 = q.2) && decide (p.2 ∈ R)) =
      (decide (q.2 = p.2) && decide (q.2 ∈ R)) := by
  by_cases h : p.2 = q.2
  · simp [h]
  · have h' : q.2 ≠ p.2 := fun hh => h hh.symm
    simp [h, h']

/-- `rowConfig R` on raw pairs. -/
noncomputable def rowSymbol (R : Set ℤ) : Sym2 GridV → Bool :=
  Sym2.lift ⟨fun p q : GridV => decide (p.2 = q.2) && decide (p.2 ∈ R), rowSymm R⟩

/-- Open exactly the horizontal edges whose row belongs to `R`. -/
noncomputable def rowConfig (R : Set ℤ) : gridGraph.edgeSet → Bool :=
  fun e => rowSymbol R e.1

theorem rowConfig_mk (R : Set ℤ) (p q : GridV) (h : gridGraph.Adj p q) :
    rowConfig R ⟨s(p, q), h⟩ = (decide (p.2 = q.2) && decide (p.2 ∈ R)) := by
  unfold rowConfig rowSymbol
  exact Sym2.lift_mk _ p q

/-- A lattice edge is open in `rowConfig R` exactly when it is horizontal and
its row lies in `R`. -/
theorem rowConfig_open_iff (R : Set ℤ) (p q : GridV) (h : gridGraph.Adj p q) :
    rowConfig R ⟨s(p, q), h⟩ = true ↔ p.2 = q.2 ∧ p.2 ∈ R := by
  rw [rowConfig_mk, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]

/-- Widening the set of open rows is monotone. -/
theorem rowSymbol_mono {R R' : Set ℤ} (h : R ⊆ R') (z : Sym2 GridV) :
    rowSymbol R z = true → rowSymbol R' z = true := by
  induction z using Sym2.ind with
  | _ p q =>
    simp only [rowSymbol, Sym2.lift_mk, Bool.and_eq_true, decide_eq_true_eq]
    exact fun hh => ⟨hh.1, h hh.2⟩

theorem rowConfig_mono {R R' : Set ℤ} (h : R ⊆ R') : rowConfig R ≤ rowConfig R' :=
  fun e he => rowSymbol_mono h e.1 he

/-! ## 4. An open walk stays in its row -/

/-- Every step of an open walk in `rowConfig R` keeps the second coordinate. -/
theorem row_eq_of_isOpenIn {R : Set ℤ} {u v : GridV} {p : gridGraph.Walk u v}
    (hp : IsOpenIn (rowConfig R) Set.univ p) : u.2 = v.2 := by
  induction p with
  | nil => rfl
  | @cons a b c hab q ih =>
    rw [isOpenIn_cons] at hp
    exact ((rowConfig_open_iff R a b hab).mp hp.1.2).1.trans (ih hp.2)

/-- Two openly connected vertices of `rowConfig R` lie in the same row. -/
theorem row_eq_of_openConnected {R : Set ℤ} {u v : GridV}
    (h : OpenConnected gridGraph (rowConfig R) Set.univ u v) : u.2 = v.2 := by
  obtain ⟨p, hp⟩ := h
  exact row_eq_of_isOpenIn hp

/-! ## 5. Row connectivity and infinitude

Inside a row of `R` every two vertices are openly connected.  Only the forward
direction of the integer line is needed at each induction, reversal being
supplied by `openConnected_symm`. -/

theorem row_openConnected_add (R : Set ℤ) {r : ℤ} (hr : r ∈ R) (i : ℤ) :
    ∀ n : ℕ, OpenConnected gridGraph (rowConfig R) Set.univ (i, r) (i + n, r)
  | 0 => by simpa using OpenConnected.refl (rowConfig R) Set.univ (i, r)
  | n + 1 => by
      have h1 := row_openConnected_add R hr i n
      have hstep : OpenConnected gridGraph (rowConfig R) Set.univ (i + (n : ℤ), r)
          (i + (n : ℤ) + 1, r) :=
        OpenConnected.of_adj (gridAdj_fst_add (i + (n : ℤ)) r) (by simp)
          ((rowConfig_open_iff R _ _ _).mpr ⟨rfl, hr⟩)
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h1.trans hstep

/-- Inside a row of `R` every two vertices are openly connected. -/
theorem row_openConnected (R : Set ℤ) {r : ℤ} (hr : r ∈ R) (i j : ℤ) :
    OpenConnected gridGraph (rowConfig R) Set.univ (i, r) (j, r) := by
  rcases le_total i j with hij | hij
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, j = i + n := ⟨(j - i).toNat, by omega⟩
    rw [hn]
    exact row_openConnected_add R hr i n
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, i = j + n := ⟨(i - j).toNat, by omega⟩
    rw [hn]
    exact openConnected_symm (row_openConnected_add R hr j n)

/-- A row of `R` carries an infinite open cluster. -/
theorem infinite_row (R : Set ℤ) {r : ℤ} (hr : r ∈ R) :
    {y : GridV | OpenConnected gridGraph (rowConfig R) Set.univ (0, r) y}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n : ℤ), r)) ?_ ?_
  · intro m n hmn
    have : (m : ℤ) = (n : ℤ) := (Prod.ext_iff.mp hmn).1
    exact_mod_cast this
  · intro n
    simpa using row_openConnected_add R hr 0 n

/-! ## 6. `GlobalAtMostOne` for a single row, and its failure for two

For `R = {r₀}` the configuration has exactly one infinite cluster, hence
satisfies `GlobalAtMostOne`.  For `R` containing two distinct rows it does not.
Every such configuration is below the all-open configuration, to which every
configuration on a connected graph is below. -/

/-- A vertex whose row is not open has no open edge, hence only the trivial
open walk. -/
theorem eq_of_openConnected_row_notMem (R : Set ℤ) {x : GridV} (hx : x.2 ∉ R) {y : GridV}
    (h : OpenConnected gridGraph (rowConfig R) Set.univ x y) : y = x := by
  obtain ⟨p, hp⟩ := h
  cases p with
  | nil => rfl
  | cons hab q =>
    rw [isOpenIn_cons] at hp
    exact absurd (((rowConfig_open_iff R _ _ hab).mp hp.1.2).2) hx

/-- Vertices whose row is not open are isolated open-wise. -/
theorem rowComponent_subset_singleton (R : Set ℤ) {x : GridV} (hx : x.2 ∉ R) :
    {y : GridV | OpenConnected gridGraph (rowConfig R) Set.univ x y} ⊆ {x} :=
  fun _ hy => eq_of_openConnected_row_notMem R hx hy

/-- **Exact cluster structure of `rowConfig R`.**  A vertex carries an infinite
open cluster exactly when its row is one of the opened rows.  Hence the infinite
open clusters of `rowConfig R` are precisely the rows in `R`. -/
theorem infiniteComponent_iff (R : Set ℤ) (x : GridV) :
    {y : GridV | OpenConnected gridGraph (rowConfig R) Set.univ x y}.Infinite ↔
      x.2 ∈ R := by
  constructor
  · intro hinf
    by_contra hx
    exact hinf (Set.Finite.subset (Set.finite_singleton x)
      (rowComponent_subset_singleton R hx))
  · intro hx
    have hrow : x = (x.1, x.2) := Prod.ext rfl rfl
    rw [hrow]
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n : ℤ), x.2)) ?_ ?_
    · intro m n hmn
      have h2 : (m : ℤ) = (n : ℤ) := (Prod.ext_iff.mp hmn).1
      exact_mod_cast h2
    · intro n
      exact row_openConnected R hx x.1 (n : ℤ)

/-- **A single open row has at most one infinite cluster.** -/
theorem globalAtMostOne_rowConfig_singleton (r₀ : ℤ) :
    GlobalAtMostOne gridGraph (rowConfig {r₀}) := by
  intro x y hx hy
  have hxr : x.2 = r₀ := (infiniteComponent_iff {r₀} x).mp hx
  have hyr : y.2 = r₀ := (infiniteComponent_iff {r₀} y).mp hy
  have hxy : x = (x.1, r₀) := Prod.ext rfl hxr
  have hyy : y = (y.1, r₀) := Prod.ext rfl hyr
  rw [hxy, hyy]
  exact row_openConnected {r₀} (Set.mem_singleton r₀) x.1 y.1

/-- **Two distinct open rows break `GlobalAtMostOne`.** -/
theorem not_globalAtMostOne_rowConfig {R : Set ℤ} {r₀ r₁ : ℤ}
    (h₀ : r₀ ∈ R) (h₁ : r₁ ∈ R) (hne : r₀ ≠ r₁) :
    ¬ GlobalAtMostOne gridGraph (rowConfig R) := by
  intro h
  have hi₀ : ExteriorInfiniteCluster gridGraph (rowConfig R) Set.univ (0, r₀) :=
    infinite_row R h₀
  have hi₁ : ExteriorInfiniteCluster gridGraph (rowConfig R) Set.univ (0, r₁) :=
    infinite_row R h₁
  have hconn := h (0, r₀) (0, r₁) hi₀ hi₁
  exact hne (row_eq_of_openConnected hconn)

/-- The all-open configuration of the square lattice. -/
def allOpenConfig : gridGraph.edgeSet → Bool := fun _ => true

/-- On a connected graph the all-open configuration openly connects every pair
of vertices. -/
theorem openConnected_allTrue (x y : GridV) :
    OpenConnected gridGraph allOpenConfig Set.univ x y := by
  obtain ⟨p⟩ := FK.SquareLatticeStar.grid_connected x y
  exact ⟨p, fun d _ => ⟨Set.mem_univ _, rfl⟩⟩

/-- **The all-open configuration has exactly one infinite cluster.** -/
theorem globalAtMostOne_allTrue : GlobalAtMostOne gridGraph allOpenConfig :=
  fun x y _ _ => openConnected_allTrue x y

theorem rowConfig_le_allOpen (R : Set ℤ) : rowConfig R ≤ allOpenConfig :=
  fun _ _ => rfl

/-- The all-open configuration has an infinite cluster. -/
theorem allTrue_infinite_cluster :
    ExteriorInfiniteCluster gridGraph allOpenConfig Set.univ (0, 0) :=
  (infinite_row Set.univ (Set.mem_univ (0 : ℤ))).mono
    (openComponent_subset_of_le (rowConfig_le_allOpen Set.univ) (0, 0))

/-! ## 7. Neither monotonicity direction holds -/

/-- `GlobalAtMostOne` is **not** downward closed under coordinatewise order:
the all-open configuration has one infinite cluster and dominates every
configuration, in particular one with two. -/
theorem globalAtMostOne_not_downward :
    ¬ (∀ (ω ω' : gridGraph.edgeSet → Bool), ω ≤ ω' →
        GlobalAtMostOne gridGraph ω' → GlobalAtMostOne gridGraph ω) := by
  intro h
  exact not_globalAtMostOne_rowConfig (R := Set.univ) (r₀ := 0) (r₁ := 1)
    (Set.mem_univ (0 : ℤ)) (Set.mem_univ (1 : ℤ)) (by norm_num)
    (h (rowConfig Set.univ) allOpenConfig (rowConfig_le_allOpen Set.univ)
      globalAtMostOne_allTrue)

/-- `GlobalAtMostOne` is **not** upward closed either: a single row is below two
rows. -/
theorem globalAtMostOne_not_upward :
    ¬ (∀ (ω ω' : gridGraph.edgeSet → Bool), ω ≤ ω' →
        GlobalAtMostOne gridGraph ω → GlobalAtMostOne gridGraph ω') := by
  intro h
  exact not_globalAtMostOne_rowConfig (R := ({0, 1} : Set ℤ)) (r₀ := 0) (r₁ := 1)
    (by simp) (by simp) (by norm_num)
    (h (rowConfig {0}) (rowConfig ({0, 1} : Set ℤ)) (rowConfig_mono (by simp))
      (globalAtMostOne_rowConfig_singleton 0))

/-! ## 8. No "at most `N`" variant transfers either -/

/-- **Sharpness.**  For every `N` a single configuration below the all-open
configuration carries `N + 1` pairwise non-connected infinite open clusters, so
domination transfers no bound on the number of infinite clusters. -/
theorem exists_many_disconnected_infinite_clusters (N : ℕ) :
    ∃ ω : gridGraph.edgeSet → Bool, ω ≤ allOpenConfig ∧
      ∃ f : Fin (N + 1) → GridV, Function.Injective f ∧
        (∀ i, ExteriorInfiniteCluster gridGraph ω Set.univ (f i)) ∧
        (∀ i j, i ≠ j → ¬ OpenConnected gridGraph ω Set.univ (f i) (f j)) := by
  classical
  set R : Set ℤ := ((Finset.range (N + 1)).image (fun n : ℕ => (n : ℤ)) : Set ℤ) with hR
  refine ⟨rowConfig R, rowConfig_le_allOpen R, fun i => (0, (i : ℤ)), ?_, ?_, ?_⟩
  · intro i j hij
    have h2 : (i : ℤ) = (j : ℤ) := (Prod.ext_iff.mp hij).2
    have : (i : ℕ) = (j : ℕ) := by exact_mod_cast h2
    exact Fin.ext this
  · intro i
    apply infinite_row R
    rw [hR]
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨(i : ℕ), i.isLt, rfl⟩
  · intro i j hij hconn
    have hrow : ((fun i : Fin (N + 1) => (0, (i : ℤ))) i).2 =
        ((fun i : Fin (N + 1) => (0, (i : ℤ))) j).2 := row_eq_of_openConnected hconn
    have hrow' : (i : ℤ) = (j : ℤ) := hrow
    have hval : (i : ℕ) = (j : ℕ) := by exact_mod_cast hrow'
    exact hij (Fin.ext hval)


/-! ## 8b. `GlobalAtMostOne` is not invariant under a single-edge change

Unlike the existence of an infinite cluster, which `FK.ClusterCover` proves
invariant under finite modifications of the configuration, the one-cluster
property is destroyed by adding a single edge: two infinite rows become one
infinite component.  So `GlobalAtMostOne` is not a tail event, and no
finite-change or tail-measure argument can supply it. -/

/-- The vertical lattice edge between `(0,0)` and `(0,1)`. -/
def verticalEdge0 : gridGraph.edgeSet :=
  ⟨s(((0 : ℤ), (0 : ℤ)), ((0 : ℤ), (0 : ℤ) + 1)), gridAdj_snd_add 0 0⟩

/-- `rowConfig {0,1}` with that single extra open edge. -/
noncomputable def rowConfigWithVertical : gridGraph.edgeSet → Bool :=
  fun e => if e = verticalEdge0 then true else rowConfig ({0, 1} : Set ℤ) e

theorem rowConfigWithVertical_agree (e : gridGraph.edgeSet) (he : e ≠ verticalEdge0) :
    rowConfigWithVertical e = rowConfig ({0, 1} : Set ℤ) e := by
  simp [rowConfigWithVertical, he]

theorem rowConfigWithVertical_vertical :
    rowConfigWithVertical verticalEdge0 = true := by
  simp [rowConfigWithVertical]

theorem rowConfig_le_withVertical :
    rowConfig ({0, 1} : Set ℤ) ≤ rowConfigWithVertical := by
  intro e he
  rw [rowConfigWithVertical]
  split
  · rfl
  · exact he

/-- `(0,0)` and `(0,1)` are openly connected after adding the vertical edge. -/
theorem openConnected_origin_vertical :
    OpenConnected gridGraph rowConfigWithVertical Set.univ (0, 0) (0, 1) :=
  OpenConnected.of_adj (gridAdj_snd_add 0 0) (by simp)
    rowConfigWithVertical_vertical

/-- Every open lattice edge of `rowConfigWithVertical` has its first endpoint in
row `0` or row `1`.  (The single vertical edge is the only non-horizontal one.) -/
theorem rowConfigWithVertical_row_of_open (p q : GridV) (h : gridGraph.Adj p q)
    (hop : rowConfigWithVertical ⟨s(p, q), h⟩ = true) :
    p.2 = 0 ∨ p.2 = 1 := by
  rw [rowConfigWithVertical] at hop
  split at hop
  · rename_i hve
    have hsym : s(p, q) = s(((0 : ℤ), (0 : ℤ)), ((0 : ℤ), (0 : ℤ) + 1)) := by
      have hv := congrArg Subtype.val hve
      simpa [verticalEdge0] using hv
    rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; exact Or.inl rfl
    · rw [h1]; exact Or.inr rfl
  · exact ((rowConfig_open_iff ({0, 1} : Set ℤ) p q h).mp hop).2

/-- Every vertex whose row is `0` or `1` is openly connected to the origin. -/
theorem openConnected_origin_of_row (x : GridV) (hx : x.2 = 0 ∨ x.2 = 1) :
    OpenConnected gridGraph rowConfigWithVertical Set.univ (0, 0) x := by
  have hmember : x.2 ∈ ({0, 1} : Set ℤ) := by
    rcases hx with h | h <;> simp [h]
  have hbase : OpenConnected gridGraph rowConfigWithVertical Set.univ (0, x.2) x :=
    (openConnected_symm (row_openConnected ({0, 1} : Set ℤ) hmember x.1 0)).mono_config
      rowConfig_le_withVertical
  rcases hx with h0 | h1
  · rw [h0] at hbase
    exact hbase
  · rw [h1] at hbase
    exact openConnected_origin_vertical.trans hbase

/-- Vertices off both open rows stay isolated. -/
theorem eq_of_openConnected_withVertical_offRow {x : GridV}
    (hx : x.2 ∉ ({0, 1} : Set ℤ)) {y : GridV}
    (h : OpenConnected gridGraph rowConfigWithVertical Set.univ x y) : y = x := by
  obtain ⟨p, hp⟩ := h
  cases p with
  | nil => rfl
  | cons hab q =>
    rw [isOpenIn_cons] at hp
    exact absurd (rowConfigWithVertical_row_of_open _ _ hab hp.1.2) hx

/-- **The one-cluster property survives the extra vertical edge.** -/
theorem globalAtMostOne_rowConfigWithVertical :
    GlobalAtMostOne gridGraph rowConfigWithVertical := by
  intro x y hx hy
  have hxr : x.2 = 0 ∨ x.2 = 1 := by
    by_contra h
    push_neg at h
    refine hx (Set.Finite.subset (Set.finite_singleton x) ?_)
    exact fun z hz => eq_of_openConnected_withVertical_offRow (by simp [h]) hz
  have hyr : y.2 = 0 ∨ y.2 = 1 := by
    by_contra h
    push_neg at h
    refine hy (Set.Finite.subset (Set.finite_singleton y) ?_)
    exact fun z hz => eq_of_openConnected_withVertical_offRow (by simp [h]) hz
  exact (openConnected_symm (openConnected_origin_of_row x hxr)).trans
    (openConnected_origin_of_row y hyr)

/-- **`GlobalAtMostOne` is not invariant under a single-edge modification.** -/
theorem globalAtMostOne_not_singleEdge_invariant :
    ¬ (∀ (ω ω' : gridGraph.edgeSet → Bool),
        (∀ e, e ≠ verticalEdge0 → ω e = ω' e) →
        (GlobalAtMostOne gridGraph ω ↔ GlobalAtMostOne gridGraph ω')) := by
  intro h
  have hiff := h (rowConfig ({0, 1} : Set ℤ)) rowConfigWithVertical
    (fun e he => (rowConfigWithVertical_agree e he).symm)
  have hnot : ¬ GlobalAtMostOne gridGraph (rowConfig ({0, 1} : Set ℤ)) :=
    not_globalAtMostOne_rowConfig (R := ({0, 1} : Set ℤ)) (r₀ := 0) (r₁ := 1)
      (by simp) (by simp) (by norm_num)
  exact hnot (hiff.mpr globalAtMostOne_rowConfigWithVertical)

/-! ## 8c. `NonPercolating` *is* invariant under a single-edge change

The complementary positive half of the dichotomy: opening one extra edge
preserves finiteness of every cluster.  An open walk under the changed
configuration either avoids the changed edge, in which case every edge of it is
already open before the change, or it meets the changed edge, in which case the
meeting point is one of that edge's two endpoints and the remainder of the walk
is again a walk under the changed configuration.  Hence the new open component
of a vertex is contained in the union of at most three old open components. -/

section SingleEdge

variable {V : Type*} {G : SimpleGraph V}

/-- An `eta`-open walk ending at `y` either has `y` already `omega`-connected to
its start, or `y` is `omega`-connected to one of the two endpoints of the single
edge on which `omega` and `eta` differ. -/
theorem openConnected_or_of_singleEdge {ω η : G.edgeSet → Bool} {e₀ : G.edgeSet}
    (hagree : ∀ e : G.edgeSet, e ≠ e₀ → ω e = η e) {p₀ q₀ : V}
    (he₀ : e₀.1 = s(p₀, q₀)) {x y : V} {w : G.Walk x y}
    (h : IsOpenIn η Set.univ w) :
    OpenConnected G ω Set.univ y x ∨ OpenConnected G ω Set.univ y p₀ ∨
      OpenConnected G ω Set.univ y q₀ := by
  induction w with
  | nil => exact Or.inl (OpenConnected.refl _ _ _)
  | @cons a b c hab rest ih =>
    rw [isOpenIn_cons] at h
    obtain ⟨⟨-, hhead⟩, htail⟩ := h
    rcases ih htail with hrest | hrest | hrest
    · by_cases hsp : (⟨s(a, b), hab⟩ : G.edgeSet) = e₀
      · have hsym : s(a, b) = s(p₀, q₀) := (congrArg Subtype.val hsp).trans he₀
        rcases Sym2.eq_iff.mp hsym with ⟨-, h2⟩ | ⟨-, h2⟩
        · rw [h2] at hrest
          exact Or.inr (Or.inr hrest)
        · rw [h2] at hrest
          exact Or.inr (Or.inl hrest)
      · have hopen : η ⟨s(a, b), hab⟩ = ω ⟨s(a, b), hab⟩ := (hagree _ hsp).symm
        rw [hopen] at hhead
        exact Or.inl (hrest.trans (openConnected_symm
          (OpenConnected.of_adj hab (Set.mem_univ _) hhead)))
    · exact Or.inr (Or.inl hrest)
    · exact Or.inr (Or.inr hrest)

/-- **`NonPercolating` is invariant under a single-edge change.** -/
theorem nonPercolating_of_singleEdge {ω η : G.edgeSet → Bool} {e₀ : G.edgeSet}
    (hagree : ∀ e : G.edgeSet, e ≠ e₀ → ω e = η e) {p₀ q₀ : V}
    (he₀ : e₀.1 = s(p₀, q₀)) (hω : ∀ x, {y | OpenConnected G ω Set.univ x y}.Finite) :
    ∀ x, {y | OpenConnected G η Set.univ x y}.Finite := by
  have hsymm : ∀ (z : V), {y | OpenConnected G ω Set.univ y z} =
      {y | OpenConnected G ω Set.univ z y} := by
    intro z
    ext y
    exact ⟨fun h => openConnected_symm h, fun h => openConnected_symm h⟩
  intro x
  have hsub : {y | OpenConnected G η Set.univ x y} ⊆
      {y | OpenConnected G ω Set.univ y x} ∪
        ({y | OpenConnected G ω Set.univ y p₀} ∪
          {y | OpenConnected G ω Set.univ y q₀}) := by
    intro y hy
    rcases hy with ⟨w, hw⟩
    rcases openConnected_or_of_singleEdge hagree he₀ hw with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rw [hsymm x, hsymm p₀, hsymm q₀] at hsub
  exact Set.Finite.subset ((hω x).union ((hω p₀).union (hω q₀))) hsub

end SingleEdge

/-! ## 8d. The dichotomy on one concrete single-edge pair -/

/-- On the one-edge pair `rowConfig {0,1}` / `rowConfigWithVertical`,
nonpercolation agrees. -/
theorem rowConfigWithVertical_nonPercolating_iff :
    ((∀ x, {y : GridV | OpenConnected gridGraph (rowConfig ({0, 1} : Set ℤ))
        Set.univ x y}.Finite) ↔
      (∀ x, {y : GridV | OpenConnected gridGraph rowConfigWithVertical
        Set.univ x y}.Finite)) := by
  constructor
  · intro h
    exact nonPercolating_of_singleEdge (p₀ := ((0 : ℤ), (0 : ℤ)))
      (q₀ := ((0 : ℤ), (0 : ℤ) + 1)) (he₀ := rfl)
      (fun e he => (rowConfigWithVertical_agree e he).symm) h
  · intro h
    exact nonPercolating_of_singleEdge (p₀ := ((0 : ℤ), (0 : ℤ)))
      (q₀ := ((0 : ℤ), (0 : ℤ) + 1)) (he₀ := rfl) rowConfigWithVertical_agree h

/-- On the same one-edge pair, the one-cluster property does **not** agree. -/
theorem rowConfigWithVertical_not_atMostOne_iff :
    ¬ (GlobalAtMostOne gridGraph (rowConfig ({0, 1} : Set ℤ)) ↔
        GlobalAtMostOne gridGraph rowConfigWithVertical) := by
  intro h
  have hnot : ¬ GlobalAtMostOne gridGraph (rowConfig ({0, 1} : Set ℤ)) :=
    not_globalAtMostOne_rowConfig (R := ({0, 1} : Set ℤ)) (r₀ := 0) (r₁ := 1)
      (by simp) (by simp) (by norm_num)
  exact hnot (h.mpr globalAtMostOne_rowConfigWithVertical)

/-! ## 9. The measure-level layer: the eliminated inference schema

Theorem 1.10 consumes domination in exactly one shape: a measure `mu`
dominated by a nonpercolating law `nu` is itself nonpercolating.  The theorem
below records that valid schema, and the pair of Dirac measures after it shows
that the same schema with `NonPercolating` replaced by `GlobalAtMostOne` is
false.  This is the precise sense in which the one-cluster clause of Theorem
1.11 is not available by domination. -/

section MeasureLayer

variable {V : Type*} {G : SimpleGraph V}

/-- A configuration carrying an infinite open cluster keeps one after edges are
added. -/
theorem isIncreasing_not_nonPercolating :
    FK.Configuration.IsIncreasing {ω : G.edgeSet → Bool | ω ∉ FK.NonPercolating G} := by
  intro ω η hωη hω hη
  exact hω fun x => (hη x).subset (openComponent_subset_of_le hωη x)

/-- **Valid domination transfer: nonpercolation.**  If `nu` stochastically
dominates `mu` and is almost surely nonpercolating, so is `mu`. -/
theorem ae_nonPercolating_of_stochDom {μ ν : Measure (G.edgeSet → Bool)}
    (hmeas : MeasurableSet (FK.NonPercolating G))
    (h : FK.Configuration.StochDom μ ν) (hν : ∀ᵐ ω ∂ν, ω ∈ FK.NonPercolating G) :
    ∀ᵐ ω ∂μ, ω ∈ FK.NonPercolating G := by
  rw [MeasureTheory.ae_iff] at hν ⊢
  exact le_antisymm
    (le_trans (h _ hmeas.compl isIncreasing_not_nonPercolating) (le_of_eq hν)) zero_le

end MeasureLayer

section Dirac

/-- The all-open Dirac law stochastically dominates the two-row Dirac law. -/
theorem stochDom_dirac_twoRows :
    FK.Configuration.StochDom
      (MeasureTheory.Measure.dirac (rowConfig Set.univ) :
        Measure (gridGraph.edgeSet → Bool))
      (MeasureTheory.Measure.dirac allOpenConfig) := by
  intro A _ hAinc
  by_cases h2 : allOpenConfig ∈ A
  · calc (MeasureTheory.Measure.dirac (rowConfig Set.univ) :
          Measure (gridGraph.edgeSet → Bool)) A
        ≤ (MeasureTheory.Measure.dirac (rowConfig Set.univ) :
            Measure (gridGraph.edgeSet → Bool)) univ := measure_mono (subset_univ A)
      _ = 1 := measure_univ
      _ = (MeasureTheory.Measure.dirac allOpenConfig) A := by
          rw [MeasureTheory.Measure.dirac_apply, Set.indicator_of_mem h2]
          simp
  · have h1 : rowConfig Set.univ ∉ A :=
      fun h1 => h2 (hAinc (rowConfig_le_allOpen Set.univ) h1)
    rw [MeasureTheory.Measure.dirac_apply, MeasureTheory.Measure.dirac_apply,
      Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

/-- The dominating Dirac law is almost surely at most one cluster. -/
theorem ae_globalAtMostOne_dirac_allOpen :
    ∀ᵐ ω ∂(MeasureTheory.Measure.dirac allOpenConfig :
      Measure (gridGraph.edgeSet → Bool)), GlobalAtMostOne gridGraph ω := by
  rw [MeasureTheory.ae_dirac_iff (measurableSet_globalAtMostOne gridGraph)]
  exact globalAtMostOne_allTrue

/-- The dominated Dirac law is almost surely **not** at most one cluster. -/
theorem not_ae_globalAtMostOne_dirac_twoRows :
    ¬ ∀ᵐ ω ∂(MeasureTheory.Measure.dirac (rowConfig Set.univ) :
      Measure (gridGraph.edgeSet → Bool)), GlobalAtMostOne gridGraph ω := by
  intro h
  have h' : GlobalAtMostOne gridGraph (rowConfig Set.univ) :=
    (MeasureTheory.ae_dirac_iff (measurableSet_globalAtMostOne gridGraph)).mp h
  exact not_globalAtMostOne_rowConfig (R := Set.univ) (r₀ := 0) (r₁ := 1)
    (Set.mem_univ (0 : ℤ)) (Set.mem_univ (1 : ℤ)) (by norm_num) h'

/-- **The eliminated inference schema.**  The domination transfer that is valid
for `NonPercolating` fails for `GlobalAtMostOne`, so Theorem 1.11's
exactly-one-cluster input cannot be obtained from the enhanced comparison and
the Theorem 1.10 domination mechanism. -/
theorem domination_route_fails :
    ¬ (∀ (μ ν : Measure (gridGraph.edgeSet → Bool)), FK.Configuration.StochDom μ ν →
        (∀ᵐ ω ∂ν, GlobalAtMostOne gridGraph ω) →
        ∀ᵐ ω ∂μ, GlobalAtMostOne gridGraph ω) := by
  intro h
  exact not_ae_globalAtMostOne_dirac_twoRows
    (h _ _ stochDom_dirac_twoRows ae_globalAtMostOne_dirac_allOpen)

end Dirac

#print axioms FK.ClusterCount.nonPercolating_of_le
#print axioms FK.ClusterCount.openConnected_symm
#print axioms FK.ClusterCount.rowConfig_open_iff
#print axioms FK.ClusterCount.row_eq_of_isOpenIn
#print axioms FK.ClusterCount.row_openConnected
#print axioms FK.ClusterCount.infinite_row
#print axioms FK.ClusterCount.infiniteComponent_iff
#print axioms FK.ClusterCount.globalAtMostOne_rowConfig_singleton
#print axioms FK.ClusterCount.not_globalAtMostOne_rowConfig
#print axioms FK.ClusterCount.globalAtMostOne_allTrue
#print axioms FK.ClusterCount.globalAtMostOne_not_downward
#print axioms FK.ClusterCount.globalAtMostOne_not_upward
#print axioms FK.ClusterCount.exists_many_disconnected_infinite_clusters
#print axioms FK.ClusterCount.ae_nonPercolating_of_stochDom
#print axioms FK.ClusterCount.stochDom_dirac_twoRows
#print axioms FK.ClusterCount.globalAtMostOne_rowConfigWithVertical
#print axioms FK.ClusterCount.globalAtMostOne_not_singleEdge_invariant
#print axioms FK.ClusterCount.nonPercolating_of_singleEdge
#print axioms FK.ClusterCount.rowConfigWithVertical_nonPercolating_iff
#print axioms FK.ClusterCount.rowConfigWithVertical_not_atMostOne_iff
#print axioms FK.ClusterCount.domination_route_fails

end

end FK.ClusterCount
