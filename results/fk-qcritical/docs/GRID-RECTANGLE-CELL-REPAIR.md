# Arbitrary rectangular exterior-wired finite duals

`FK.GridRectangleCellRepair` generalizes the unit-square cell repair to a full
rectangular grid with `m+1` by `n+1` interior cells, for arbitrary natural
numbers `m,n`. It works entirely with explicit finite coordinate types and
whole-grid labels.

## A proved cellular sphere and finite normalized duality

The primal vertex type is `Fin (m+2) × Fin (n+2)`. Horizontal and vertical
bond types cover every necessary segment, including the four boundary sides.
The face type contains all interior cells and one spherical exterior face.
Transparent horizontal/vertical paths prove both primal and spherical-dual
connectivity, and the cardinality calculation proves Euler's relation.

For each interior cell, the F2 face coboundary is exactly the sum of its four
side edges. Those four edges have zero boundary as an F2 cycle. Subtracting a
constant exterior potential then reduces every cell-complex boundary condition
to those explicit cycles, proving `boundary_boundary`. Hence
`rectangleCellularSphere` and its derived graphic-dual certificate are genuine
geometry, not postulated Euler facts.

This gives `componentCount_rectangle` and
`fkPMF_rectangle_duality`: complementation transports normalized FK weights and
the actual dual parameter through the genuine finite rectangle at every
$q>0$ and $0<p<1$.

## Distinct exterior cells and the required collapse

`ExteriorCell` separately indexes bottom, top, left and right **boundary-edge**
families. `RepairedFace = Cell ⊕ ExteriorCell` keeps these exterior centres
distinct. The repaired dual graph is embedded into the actual global grid dual
with those cells, while the primal grid uses the actual full rectangle labels.
`globalEmbedding` is the corresponding compatible
`LabelledDualPairEmbedding ... gridGraph gridDual gridCrossEquiv`.
`cellCentre_injective` and `globalEmbedding_dual_vertex_injective` prove that
interior and exterior centres remain distinct, including at corners.

Collapsing all exterior cells to the single spherical exterior yields a
surjection. Pulling back spherical free boundary gives the exterior block. The
supplied collapse yields exact component, weight, partition and normalized-mass
identities on the same local edge-index type. In particular,
`repaired_fkPMF_apply` holds for $q>0$, $p\le1$, and
`repaired_fkPMF_map` for $0<p<1$. These identities use the exterior-wired
boundary; changing it to free boundary does not use the proved mapping.
Ambient global restriction/complementation is also computed.

## The remaining global problem

The arbitrary finite sizes are currently origin-anchored. The package does not
yet make translated, monotone cofinal windows, fit every external finite
configuration under at-most-one-infinite-cluster data, or prove weak-limit
equation (12) and dual uniqueness. No strict critical parameter bound,
continuous arbitrary embedding, or enhanced phase theorem is asserted.

Thus this is a verified rectangular toolkit for equation (12) and global
planar programs, not Theorem 1.11 and not a spurious claim that arbitrary real
conventions are singletons. Fifteen main declarations are project-audited.
