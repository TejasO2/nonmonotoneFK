# Exact classical window for the Theorem 1.11 cluster conclusion on `Z^2`, `q < 1`

Member `m2`, swarm `smxdl1srs`. Direction `d7` (subcritical/window side of the
source program), reported as a parameter/window assembly whose only cited
inputs are Harris and Kesten.

Files:

- `SharpWindow.lean` — the development (self-contained module, namespace
  `FK.SharpWindow`, imports only public modules).
- `SharpWindow.log` — exact `lake env lean` output: empty of errors, plus
  `#print axioms` for all fourteen principal results (only `propext`,
  `Classical.choice`, `Quot.sound`).

Verified with the pinned toolchain

```
cd <repo>/results/fk-qcritical
ELAN_HOME=<repo>/.scratch/elan PATH=<repo>/.scratch/elan/bin:$PATH \
  TMPDIR=<repo>/.ultramath/smxdl1srs/m2/scratch \
  lake env lean <repo>/.ultramath/smxdl1srs/m2/SharpWindow.lean
```

## What was open, and what this file changes

The public development proves the cluster conclusion of Theorem 1.11 on the
square grid only in a **first-moment** window: `FK.HighParameterExactOne`,
`FK.HighParameterStageUniqueness` and
`FK.PlaneTopology.GeneralSourceHighWindow.ae_globalAtMostOne_sourceFKMeasure`
all need the complementary Bernoulli law at rate `1 - p` to satisfy
`4 (1 - p) < 1`, i.e. `p > 3/4`. That bound is only a sufficient condition for
non-percolation.

Replacing it by the critical value turns the hypothesis into the paper's
Theorem 1.11 window at `δ'' = 0`:

* primal existence: `p_c (Z^2) < p`,
* dual non-percolation: `1 - p < p_c (Z^2)`  (for `q < 1`, `p' > p`, so
  `min (p, p') = p` and `max (p*, p'*) = 1 - p`),

and on `Z^2` these two conditions are `p > 1/2`.

## Main statements (all fully proved, no placeholders)

Let `gridGraph` be the square lattice and `gridDual` the square-grid dual with
the public edge equivalence `gridCrossEquiv`.

1. `complement_percolationProb_eq_zero`,
   `percolation_gridDual_complement_eq_zero`: if `1 - p < p_c (gridGraph)` then
   the complementary Bernoulli product at rate `1 - p` has no infinite cluster
   on `gridDual` (all roots, not just the origin).
2. `sourceFKMeasure_stochDom_bernoulliConst`: every member of
   `SourceFKMeasures` at `0 < q < 1`, `0 < p < 1` stochastically dominates the
   uniform Bernoulli product at rate `p` (public empty-device Proposition 4.2,
   re-exposed in the exact form used below).
3. `ae_exactlyOneInfiniteCluster_of_lowerDomination_of_window` (reusable
   engine) and `ae_exactlyOneInfiniteCluster_of_window`: **for every
   `μ ∈ SourceFKMeasures` and every `p` with `p_c < p < 1` and
   `1 - p < p_c`, `μ`-a.s. there is exactly one infinite open cluster.**
4. `ae_dual_noInfiniteCluster_of_window`: the actual face-dual
   `Measure.map (dualMeasurableEquiv gridCrossEquiv) μ` is a.s. non-percolating
   on `gridDual` in the same window — the paper's "`ω*` has a.s. no infinite
   cluster" step with the exact rate `1 - p`.
5. `ae_globalAtMostOne_of_window`: at-most-one in the same window, without any
   primal supercriticality premise.
6. `ae_globalAtMostOne_of_half_le`: **Harris form** — from
   `FK.Literature.HarrisCriticalNonpercolation` alone, every source FK law has
   a.s. at most one infinite cluster for all `p ≥ 1/2`, *including the critical
   parameter itself*, where no value of `p_c` is used.
7. `ae_exactlyOneInfiniteCluster_of_half_lt`, `ae_dual_noInfiniteCluster_of_half_lt`,
   `ae_infiniteClusterCount_eq_one_of_half_lt`: **Kesten form** — from
   `FK.Literature.KestenCriticalProbability` alone, every source FK law has
   a.s. exactly one infinite cluster (and infinite-cluster count `1`) for all
   `1/2 < p < 1`.
8. `exists_sourceFKMeasure_half_lt`: non-vacuity — at every `0 < q < 1` and in
   that window there is an actual source FK law with the conclusion.
9. `mem_sourceDLRMeasures_of_half_le`: **the convention has no effect.** For
   every coherent geometric source convention `Φ` on the grid and every source
   FK law in the window `p ≥ 1/2`, `q < 1`, that law satisfies the
   all-finite-region DLR equations of `Φ` (public source-scope Proposition
   1.8(2) applied to statement 6).
10. `theorem_1_11_cluster_conclusion_grid`: headline conjunction of 6 and 7.

## Honest scope and remaining obligations

Not proved here, and not implied by the file:

- **Strong uniqueness** (the main clause of Theorem 1.11). This needs the dual
  measure identification: finite equation (12) with the exterior-component
  boundary condition (`hfreeDual`), a dual source family singleton, and the
  primal all-box conclusion. None of these are constructed here.
- **The enhanced part of the window.** The paper's `δ'' > 0` improvement
  applies the Aizenman–Grimmett shift on the dual graph; it is not used. The
  window `q/(1+q) < p ≤ 1/2` (where the complementary rate `1 - p ≥ 1/2` is
  supercritical) remains open for this route.
- **`q > 1`.** Only the `q < 1` empty-device *lower* comparison is available
  publicly; for `1 < q` the same comparison gives an upper bound, so primal
  existence (at least one infinite cluster) is not obtained from it.
- **Graph class.** Only `G = Z^2` with the public square-grid dual. The
  deterministic input `DualNonpercolationForcesPrimalAtMostOne` is instantiated
  by the public grid theorem
  `FK.HighParameterExactOne.dualNonpercolationForcesPrimalAtMostOne_grid`; no
  general plane graph, no Jordan geometry, no equation (12) is touched.
- **Cited inputs.** Exactly `FK.Literature.HarrisCriticalNonpercolation`
  (Harris' critical non-percolation) and
  `FK.Literature.KestenCriticalProbability` (`p_c (Z^2) = 1/2`). These are
  ordinary Bernoulli statements on `gridGraph`, not FK statements.

## Relation to the rest of the swarm

The result is a strict strengthening of the public first-moment window
(`p > 3/4` → `p > 1/2`, and at-most-one at `p = 1/2` itself). It does not
overlap the occupied directions: no stopped-fibre selection, no Theorem 5.1
uniqueness engine, and no construction of the planar dual or of equation (12).
