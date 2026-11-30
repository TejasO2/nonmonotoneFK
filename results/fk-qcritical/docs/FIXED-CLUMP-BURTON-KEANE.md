# Fixed-clump first moment and three-cluster exclusion

Public modules: `FK.FixedClumpFolner` and `FK.FixedClumpBurtonKeane`.

These modules complete the fixed-clump/Følner composition for the stated measure
classes on the actual square grid. They do not prove full at-most-one-cluster
uniqueness or instantiate an FK measure.

## Direct fixed-clump normalization

`GridTranslationInvariant μ` requires only measure preservation under actual
grid translations, not reflection invariance or ergodicity. Every translated
fixed preconnected clump has the unshifted clump mass. Positive mass of
`TrifurcationBoxEvent` selects a finite, nonempty, open-connected clump `D` and
a sparse scale `N`, with positive fixed mass, equal positive translation masses
and pairwise-disjoint sparse translates.

`measure_preconnectedTrifurcationAt_eq_zero_of_clump_affine_bound` applies the
Følner first-moment theorem directly to the centered event
`a ↦ clumpTileEvent D (tileCenter N a)` on `squareWindow n`. The marked events
are measurable and each has mass at least the fixed positive clump mass. An
affine marked-count bound therefore forces that fixed mass to be zero.

The real count produced by `FixedClumpMarkedCount` is
`8 * tileBound N n + 12`. The proof explicitly expands it as

```text
(8 * (2*N+2)) * n + (8*N+12),
```

so its ratio to square area tends to zero instead of incorrectly treating
`tileBound` as `n`.

## Final measured conclusions

`FixedClumpBurtonKeane.measure_trifurcationBoxEvent_eq_zero` discharges the count
using the constructed fixed-clump data and proves, for every probability measure
with `GridTranslationInvariant`,

```text
μ (TrifurcationBoxEvent gridGraph) = 0.
```

With finite-pattern insertion tolerance as well, positive three-cluster mass
would give positive mass of that box event. Hence
`measure_threeInfiniteClusters_eq_zero` proves

```text
μ {ω | ThreeInfiniteClusters gridGraph ω} = 0
```

for every translation-invariant probability measure satisfying
`FinitePatternInsertionTolerance`. An additional corollary uses the repository's
all-graph-automorphism invariance interface.

## What remains outside this theorem

There is no residual clump/count/first-moment premise in those displayed general
measure results. But excluding three clusters is not proving at most one:
count constancy still needs ergodicity and the exactly-two/zero-one analysis in
the setting where it is used. No existence of an infinite cluster, enhanced FK
phase, planar dual result, or application to a particular FK `(p,q)` law is
supplied. Such an application must verify probability normalization, actual
translation invariance and finite-pattern insertion tolerance for that law. The subsequent [classical count assembly](CLASSICAL-BURTON-KEANE.md)
uses exactly-two exclusion and actual ergodicity to complete at-most-one for
interior Bernoulli percolation and the stated ergodic square-grid class.
