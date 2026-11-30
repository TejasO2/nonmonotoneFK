# Trifurcation-box enlargement and disjoint-tile normalization

`FK.TrifurcationBoxFolner` normalizes positive genuine-box mass into positive
probability at every translate of a fixed square with pairwise disjoint tiles.

## Configuration and probability normalization

`TrifurcationBoxAt.mono` proves finite enlargement preserves genuine
trifurcation. Closing the larger incidence set cuts each old infinite cluster
into complexity components. Connectedness/local finiteness lets a finite cover
with root links choose an infinite descendant in each; the additional
incident edges are finite. Those descendants stay in their old separated
classes and retain their ambient connections.

Countable additivity selects one fixed finite box from positive global box
mass. Enlarging it to a centred square and translating by $(2N+2)a$ gives
pairwise-disjoint square tiles, all with the same positive mass under
measure-preserving automorphisms. The proof bounds a tile at
`tileCenter N a` by `squareWindow (tileBound N n)` for any centre
`a ∈ squareWindow n`, with centres `(tileSpacing N)a` distinct and tile
carriers disjoint.

`tileIndexWindow` has exactly $(2n+1)^2$ centres. The first-moment theorem
shows that any configurationwise affine perimeter bound for these explicit
sparse trifurcation events makes the selected square event and the global box
event null. Under insertion tolerance and automorphism invariance it excludes
three separated infinite clusters.

## Exact residual input

The displayed `hcount` is still required: a uniform affine-in-`tileBound N n`
configurationwise bound on the **number of successful disjoint tiles**. The
one-box contraction theorem does not by itself supply simultaneous disjoint-
clump counting. Pairwise-disjoint boxes can have paths through other boxes,
so connectedness and terminal-window pruning must not be assumed from tile
disjointness alone.

This package proves useful normalization, not the combinatorial clump-count or
almost-sure uniqueness of infinite clusters. Finite energy and invariance remain
explicit hypotheses in the final comparison.
