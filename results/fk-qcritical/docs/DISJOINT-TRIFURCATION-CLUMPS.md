# Disjoint open-connected trifurcation clumps

Public module: `FK.DisjointTrifurcationClumps`, namespace
`FK.BurtonKeane.DisjointTrifurcationClumps`.

This module constructs finite connected trifurcation geometry that earlier
one-box and naïve-pruning attempts lacked. It does not yet perform the final
marked-event/Følner assembly and is not Burton–Keane.

## Connected finite trifurcation hulls

`rootedTrifurcationBoxAt_restrict_openCluster` restricts a genuine box to the
ambient open cluster of its first arm. Because every step of a walk between
cluster vertices remains in that cluster, all original incidence separations
survive. A finite hull of chosen open walks then gives
`exists_preconnected_rootedTrifurcationBoxAt`: a finite, internally
open-preconnected enlargement with an explicit genuine rooted trifurcation.
The some-box event is exactly the existence of such a connected clump.

## Positive fixed witness and sparse translates

Countability of finite subsets selects one fixed clump type of positive measure
from positive mass of the some-box event. Its event is genuinely measurable and
covariant under graph automorphisms. Enclosing it in a square and applying the
existing sparse-square construction gives pairwise-disjoint translated clumps
with the same positive event mass. The selected clump is fixed, so there is no
unproved bound on a configuration-dependent original core.

## Finite arm data and simultaneous contraction

Open last-exit attachments connect the clump to its three infinite arms even
when old arm roots lie outside the finite counting window. First-exit prefixes
then produce outside-clump terminals on the actual inner square boundary,
retaining both incidence avoidance and support in the window. The induced-graph
version works directly in `(openGraph …).induce S` and lifts avoidance back to
the global graph before applying the original pairwise separation.

`nonempty_fixedClumpTileData` constructs all finite tile data. Marked tiles use
their disjoint translated open-preconnected clumps; unmarked tiles use the empty
clump. Representatives are constructed inside the actual finite subtype window
`squareWindow (tileBound+1)`, and marked representatives satisfy genuine
`ThreeClumpBoundaryTerminals`. Simultaneous contraction uses the real
`MultiClump` lift and therefore permits paths through other clumps.

## Delimited handoff

The marked event is `clumpTileEvent D (tileCenter N a)` for the selected fixed
clump, **not** the earlier `squareTileTrifurcationEvent N` used by the generic
sparse-tile Følner corollaries. This module does not identify those events,
reindex the marked count, normalize its first moment, or prove the final
probabilistic contradiction. An adapter to `SparseTileAssembly` and a positive
fixed-clump first-moment/Følner argument were therefore still required at that handoff. The subsequent
[fixed-clump Burton–Keane composition](FIXED-CLUMP-BURTON-KEANE.md) now proves
those three-cluster exclusion results for its explicitly displayed measure
classes. Full at-most-one/count constancy and particular FK-law instantiation
remain open.
