# What coordinatewise domination transfers for infinite-cluster counts

Swarm `smxdl1srs`, member `m4`, direction `d5`.
Files: `ClusterCountMonotonicity.lean` (source), `ClusterCountMonotonicity.log`
(exact `lake env lean` output, exit 0, no errors, no warnings other than library
deprecation notes for `push_neg`/`if_pos`).

Build command used (from `results/fk-qcritical`, pinned toolchain, no `LEAN_PATH`):

```
ELAN_HOME=$ROOT/.scratch/elan PATH=$ELAN_HOME/bin:$PATH unset LEAN_PATH
TMPDIR=<own scratch> lake env lean <abs path>/ClusterCountMonotonicity.lean
```

## Result in one paragraph

Theorem 1.10 consumes stochastic domination by a nonpercolating law in exactly
one way: a law dominated by a nonpercolating law is itself nonpercolating.
Theorem 1.11 needs the strictly stronger statement "at most one infinite
cluster", and the paper obtains it from plane duality, not from domination.
This module proves that the asymmetry is real and sharp, on the actual square
lattice `gridGraph` of `FK.PlaneTopology.GridFrontier`. Nonpercolation is
downward closed under the coordinatewise order **and** invariant under a
single-edge change; the one-cluster property `GlobalAtMostOne` is closed under
**neither** direction of the coordinatewise order, is **not** invariant under a
single-edge change (so it is not a tail event), and admits no bound on the
number of infinite clusters under a fixed dominator. Consequently the
one-cluster input of Theorem 1.11 cannot be obtained by the Theorem 1.10
domination mechanism, and no finite-change/tail argument can supply it.

## Principal declarations

All in namespace `FK.ClusterCount`. Every `#print axioms` in the log
reports exactly `[propext, Classical.choice, Quot.sound]`.

### A. What does transfer (arbitrary graph, `V`, `G : SimpleGraph V`)

```lean
theorem openComponent_subset_of_le {ω ω' : G.edgeSet → Bool} (h : ω ≤ ω') (x : V) :
    {y | OpenConnected G ω Set.univ x y} ⊆ {y | OpenConnected G ω' Set.univ x y}

theorem nonPercolating_of_le {ω ω' : G.edgeSet → Bool} (h : ω ≤ ω')
    (h' : ω' ∈ FK.NonPercolating G) : ω ∈ FK.NonPercolating G

theorem nonPercolating_of_le_dominator {ω η : G.edgeSet → Bool} (h : ω ≤ η)
    (hη : ∀ x, {y | OpenConnected G η Set.univ x y}.Finite) :
    ∀ x, {y | OpenConnected G ω Set.univ x y}.Finite
```

### B. Single-edge change: `NonPercolating` invariant, `GlobalAtMostOne` not

```lean
theorem openConnected_or_of_singleEdge {ω η : G.edgeSet → Bool} {e₀ : G.edgeSet}
    (hagree : ∀ e : G.edgeSet, e ≠ e₀ → ω e = η e) {p₀ q₀ : V}
    (he₀ : e₀.1 = s(p₀, q₀)) {x y : V} {w : G.Walk x y} (h : IsOpenIn η Set.univ w) :
    OpenConnected G ω Set.univ y x ∨ OpenConnected G ω Set.univ y p₀ ∨
      OpenConnected G ω Set.univ y q₀

theorem nonPercolating_of_singleEdge {ω η : G.edgeSet → Bool} {e₀ : G.edgeSet}
    (hagree : ∀ e : G.edgeSet, e ≠ e₀ → ω e = η e) {p₀ q₀ : V}
    (he₀ : e₀.1 = s(p₀, q₀)) (hω : ∀ x, {y | OpenConnected G ω Set.univ x y}.Finite) :
    ∀ x, {y | OpenConnected G η Set.univ x y}.Finite
```

The mechanism: an `η`-open walk either avoids `e₀` (then every one of its edges
is already `ω`-open) or meets `e₀` (then the meeting point is an endpoint of
`e₀` and the remainder is again an `η`-open walk). So the new open component of
any vertex is contained in the union of at most three old ones.

Instantiated on `gridGraph` and the edge `verticalEdge0 : s((0,0),(0,1))`:

```lean
def verticalEdge0 : gridGraph.edgeSet
noncomputable def rowConfigWithVertical : gridGraph.edgeSet → Bool

theorem rowConfigWithVertical_agree (e : gridGraph.edgeSet) (he : e ≠ verticalEdge0) :
    rowConfigWithVertical e = rowConfig ({0, 1} : Set ℤ) e

theorem rowConfigWithVertical_nonPercolating_iff :
    ((∀ x, {y : GridV | OpenConnected gridGraph (rowConfig ({0, 1} : Set ℤ)) Set.univ x y}.Finite) ↔
     (∀ x, {y : GridV | OpenConnected gridGraph rowConfigWithVertical Set.univ x y}.Finite))

theorem globalAtMostOne_rowConfigWithVertical :
    GlobalAtMostOne gridGraph rowConfigWithVertical

theorem rowConfigWithVertical_not_atMostOne_iff :
    ¬ (GlobalAtMostOne gridGraph (rowConfig ({0, 1} : Set ℤ)) ↔
        GlobalAtMostOne gridGraph rowConfigWithVertical)

theorem globalAtMostOne_not_singleEdge_invariant :
    ¬ (∀ (ω ω' : gridGraph.edgeSet → Bool),
        (∀ e, e ≠ verticalEdge0 → ω e = ω' e) →
        (GlobalAtMostOne gridGraph ω ↔ GlobalAtMostOne gridGraph ω'))
```

`rowConfig R` opens exactly the horizontal lattice edges whose row lies in `R`.
Its cluster structure is determined exactly:

```lean
theorem rowConfig_open_iff (R : Set ℤ) (p q : GridV) (h : gridGraph.Adj p q) :
    rowConfig R ⟨s(p, q), h⟩ = true ↔ p.2 = q.2 ∧ p.2 ∈ R

theorem row_eq_of_openConnected {R : Set ℤ} {u v : GridV}
    (h : OpenConnected gridGraph (rowConfig R) Set.univ u v) : u.2 = v.2

theorem row_openConnected (R : Set ℤ) {r : ℤ} (hr : r ∈ R) (i j : ℤ) :
    OpenConnected gridGraph (rowConfig R) Set.univ (i, r) (j, r)

theorem infiniteComponent_iff (R : Set ℤ) (x : GridV) :
    {y : GridV | OpenConnected gridGraph (rowConfig R) Set.univ x y}.Infinite ↔ x.2 ∈ R

theorem globalAtMostOne_rowConfig_singleton (r₀ : ℤ) :
    GlobalAtMostOne gridGraph (rowConfig {r₀})

theorem not_globalAtMostOne_rowConfig {R : Set ℤ} {r₀ r₁ : ℤ}
    (h₀ : r₀ ∈ R) (h₁ : r₁ ∈ R) (hne : r₀ ≠ r₁) :
    ¬ GlobalAtMostOne gridGraph (rowConfig R)

theorem globalAtMostOne_allTrue : GlobalAtMostOne gridGraph allOpenConfig

theorem rowConfig_le_allOpen (R : Set ℤ) : rowConfig R ≤ allOpenConfig
```

### C. Neither monotonicity direction, and no quantitative bound

```lean
theorem globalAtMostOne_not_downward :
    ¬ (∀ (ω ω' : gridGraph.edgeSet → Bool), ω ≤ ω' →
        GlobalAtMostOne gridGraph ω' → GlobalAtMostOne gridGraph ω)

theorem globalAtMostOne_not_upward :
    ¬ (∀ (ω ω' : gridGraph.edgeSet → Bool), ω ≤ ω' →
        GlobalAtMostOne gridGraph ω → GlobalAtMostOne gridGraph ω')

theorem exists_many_disconnected_infinite_clusters (N : ℕ) :
    ∃ ω : gridGraph.edgeSet → Bool, ω ≤ allOpenConfig ∧
      ∃ f : Fin (N + 1) → GridV, Function.Injective f ∧
        (∀ i, ExteriorInfiniteCluster gridGraph ω Set.univ (f i)) ∧
        (∀ i j, i ≠ j → ¬ OpenConnected gridGraph ω Set.univ (f i) (f j))
```

So no "at most `N` infinite clusters" predicate is transferred downward from a
dominator, for any `N`.

### D. The measure-level schema that is eliminated

`FK.Configuration.StochDom μ ν` is the paper's increasing-event domination
(arXiv:2512.16486v1 Section 1).

```lean
theorem isIncreasing_not_nonPercolating :
    FK.Configuration.IsIncreasing {ω : G.edgeSet → Bool | ω ∉ FK.NonPercolating G}

theorem ae_nonPercolating_of_stochDom {μ ν : Measure (G.edgeSet → Bool)}
    (hmeas : MeasurableSet (FK.NonPercolating G))
    (h : FK.Configuration.StochDom μ ν) (hν : ∀ᵐ ω ∂ν, ω ∈ FK.NonPercolating G) :
    ∀ᵐ ω ∂μ, ω ∈ FK.NonPercolating G

theorem stochDom_dirac_twoRows :
    FK.Configuration.StochDom
      (Measure.dirac (rowConfig Set.univ)) (Measure.dirac allOpenConfig)

theorem ae_globalAtMostOne_dirac_allOpen :
    ∀ᵐ ω ∂(Measure.dirac allOpenConfig), GlobalAtMostOne gridGraph ω

theorem not_ae_globalAtMostOne_dirac_twoRows :
    ¬ ∀ᵐ ω ∂(Measure.dirac (rowConfig Set.univ)), GlobalAtMostOne gridGraph ω

theorem domination_route_fails :
    ¬ (∀ (μ ν : Measure (gridGraph.edgeSet → Bool)), FK.Configuration.StochDom μ ν →
        (∀ᵐ ω ∂ν, GlobalAtMostOne gridGraph ω) →
        ∀ᵐ ω ∂μ, GlobalAtMostOne gridGraph ω)
```

## The eliminated route, stated exactly

**Route R (refuted).** "In Theorem 1.11, every source FK law is dominated by an
inhomogeneous Bernoulli product (Proposition 4.2 with the empty device family,
`FK.HighParameterExactOne.bernoulliConst_dominatedBy_sourceFKMeasure_q_lt_one`,
or with a device family `E'`); the product law used in Theorem 1.10 is
nonpercolating there, so the same downward-domination step that yields
nonpercolation should also yield at most one infinite cluster."

This is false as an inference schema: `domination_route_fails`. The dominator in
the countermodel is a single configuration with **exactly** one infinite
cluster, and the dominated law almost surely has **infinitely many**
(`exists_many_disconnected_infinite_clusters`). What is true, and all that
Theorem 1.10 actually uses, is `nonPercolating_of_le` /
`ae_nonPercolating_of_stochDom`.

Consequence for the swarm: Theorem 1.11's one-cluster clause must come from the
plane/dual argument (as in the paper: dual nonpercolation plus
`FK.PlaneTopology.SignedGridGlobalUniqueness.globalAtMostOne_of_dualNonpercolation`
on the square lattice, or a general Jordan-type theorem), or from an independent
Burton–Keane-type theorem. It cannot be assembled from the enhanced comparison
plus domination. `globalAtMostOne_not_singleEdge_invariant` additionally rules
out any finite-change or tail-measurability shortcut: the one-cluster event is
not a tail event, whereas `NonPercolating` is single-edge-change invariant by
`nonPercolating_of_singleEdge`.

## Honest scope and non-claims

* Everything is at raw configuration level plus Dirac measures. **No** FK
  measure, DLR specification, source convention, equation (12), AG shift,
  sharpness or critical-point input is used, instantiated or claimed.
* `GlobalAtMostOne` and `FK.NonPercolating` are used with their public
  definitions, unchanged; nothing is redefined.
* `rowConfig`, `rowConfigWithVertical` are **not** claimed to be FK/DLR measures
  or weak limits of any FK family. The measure-level statements are about Dirac
  measures only.
* This is a delimitation (success category (b) of the task: a verified
  countermodel eliminating a specific tempting route). It is **not** a proof of
  Theorem 1.10, Theorem 1.11 or Theorem 5.1, and it proves nothing new about
  `SourceFKMeasures`.
* The paper's p.23 phrase "`S_n` connected subgraphs" is not needed; the
  closed-frontier exhaustion is `ae_packagedRegion_data` in
  `FK/SourceRegions.lean`. See finding `f1` on the board for the associated
  structural note on the Theorem 5.1 proof.

## Verification

* `ClusterCountMonotonicity.log`: exact output of
  `lake env lean ClusterCountMonotonicity.lean`, exit status 0, zero `error`
  lines, 21 `#print axioms` lines, each `[propext, Classical.choice,
  Quot.sound]`.
* No `sorry`, `admit`, `axiom`, `constant`, `unsafe`, `native_decide`,
  `implemented_by`, and no `set_option` of any kind in the source.
* Namespace `FK.ClusterCount` does not occur anywhere in the public
  tree, so no public name is shadowed or redefined.
