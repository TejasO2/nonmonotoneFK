# Adjacent-side exterior-cell obstruction

`FK.GridCellularRectangleObstruction` gives a precise reason the usual finite
spherical rectangle cannot simply embed into the whole square-lattice cell
dual through an endpoint-preserving `LabelledDualPairEmbedding`.

## The exact contradiction

At any integer corner $(a,b)$, the bottom bond has global dual endpoints
$\{(a,b-1),(a,b)\}$, while the left bond has
$\{(a-1,b),(a,b)\}$. Those are distinct unordered endpoint sets.

On a standard finite spherical rectangle, these adjacent sides have the same
unordered pair of oriented faces: the inside cell and the single exterior
face. Any endpoint-preserving dual-pair embedding would now send the two
rotation faces to endpoints of the appropriate global dual bonds. If their
unordered face pairs agree, that would force the two distinct global endpoint
pairs above to coincide, which is impossible for integers. The theorem is
written and proved using actual `RotationSystem.faceOf` maps, not a Boolean or
geometric incidental equivalence.

The ordinary unit square in `gridGraph` supplies a concrete instance. The
established eight-dart rotation identifies faces on all four sides by
`faceOf_eq_iff_snd`, so its two adjacent bonds also have the same face pair.
Consequently there is no `LabelledDualPairEmbedding` of the checked spherical
square into the full grid cell dual preserving the explicit primal embedding.
A fortiori, no `DualRegionWindow` can exist there for any represented region.

## Scope and required repair

This is a finite spherical-window/cell-dual obstruction, independent of open
configurations, geometric cofinality, chosen regions, external dual
nonpercolation, `InteriorEdgeCoverage`, and even whether the dual vertex map
is injective. It does not refute `SealedRegion`, another concrete seal,
abstract cellular separation, or an eventual planar theorem.

A repair would have to split the exterior face in the finite cellular model,
quotient or change the global cell-dual correspondence, or use a different
sealing interface. None of those is constructed in this module, and the
counterexample does not assert that a particular new interface necessarily
works. All three principal declarations are axiom-clean under the standard
Lean 4.35 default heartbeats.

The specific bounded-square repair is now in `FK.GridSquareCellRepair`: four
distinct global exterior cells embed in `gridDual`, followed by exterior
wiring. This exactly preserves the spherical dual FK weights and normalized
PMF. It does not produce a free `GraphicDualCertificate`, an arbitrary
rectangle or global planar theorem. See
[the five-cell repair guide](GRID-SQUARE-CELL-REPAIR.md).
