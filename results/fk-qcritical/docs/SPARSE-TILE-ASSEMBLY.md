# Sparse-tile terminal forests and affine boundary counting

Public module: `FK.SparseTileAssembly`, namespace
`FK.BurtonKeane.SparseTileAssembly`.

This package completes the configurationwise simultaneous-contraction and
boundary-counting layer between finite clump certificates and the existing
sparse-tile Følner estimates. The finite clump certificate itself is not yet
constructed.

## Simultaneous clump contraction

`ThreeClumpBoundaryTerminals` records three terminals outside a clump `U`, all
reachable from its representative, with every pair's connection forced to meet
the incidence of `U`. The strengthened marked-only terminal count requires
injectivity only on actually marked indices.

`markedCount_le_card_of_clump_terminals` contracts every clump simultaneously.
Equality of two marked representative classes would place one representative in
both disjoint clumps, so the contracted marked representatives are injective.
The existing `MultiClump.threeBoundaryTerminals_contract` transports all three
arms, including paths passing through other clumps. The result is
`markedCount A F ω ≤ B.card`; no original-tile containment, clump radius or
one-box contraction substitute is used.

## Actual infinite-arm truncation

`exists_regionBoundary_prefix` extracts a first-exit prefix while preserving the
allowed open edges. `exists_regionBoundary_terminal_of_infinite_arm` applies
this to a genuinely infinite incidence-avoiding arm, producing an outside-clump
terminal on `IsRegionBoundary` with both its avoiding connection and its ambient
connection retained.

On the square grid, `mem_squareBoundary_of_isRegionBoundary` identifies the
region boundary with the actual four-side `squareBoundary`. Consequently
`threeClumpBoundaryTerminals_openGraph_rooted` turns a rooted genuine
trifurcation and three ambient joins into three separated global-open-graph
square-boundary terminals. This is a one-clump global theorem, not a simultaneous
clump construction.

## The exact certificate and count

`SparseTileClumpCertificate N n ω` is the sole remaining finite geometric input
for the count. It supplies a finite ambient set containing
`squareWindow (tileBound N n + 1)`, indexed pairwise-disjoint open-preconnected
clumps, marked representatives and their three separated boundary terminals.
The `+1` enlargement avoids the degenerate `n = 0` trapped-boundary problem.
Clumps may be larger than their original tiles and have no assumed radius or
cardinality bound.

Given such a certificate,
`markedCount_le_squareBoundary_of_certificate` proves the actual sparse-tile
count is at most `(squareBoundary (tileBound+1)).card`, and
`markedCount_le_affine_of_certificate` converts this to

```text
markedCount ≤ 8 * tileBound + 12
```

using the proved square-boundary cardinality bound. The final three theorems
feed this to the existing first-moment results with `C=8,D=12`, retaining their
all-automorphism invariance and, for three-cluster exclusion, finite-pattern
insertion tolerance.

## What remains open

No `Nonempty (SparseTileClumpCertificate ...)` is constructed for genuine
trifurcation configurations. In particular, the global-to-finite packaging of
all disjoint clumps, connectors and arm supports is still missing. The positive
mass and first-moment arguments are not hidden in the certificate, but its
geometry is genuinely substantial. Therefore this is not unconditional
Burton–Keane, `GlobalAtMostOne`, or a completed three-infinite-cluster theorem.
