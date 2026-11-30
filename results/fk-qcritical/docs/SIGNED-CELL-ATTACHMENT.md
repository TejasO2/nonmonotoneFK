# Quadrilateral attachment and signed one-cell-wide rectangles

Public module: `FK.SignedCellAttachment`.

This is supplementary combinatorial infrastructure and an inductive construction
for one-cell-wide rectangles. It is independent of, and does not replace, the
already-proved [complete all-rectangle rotation family](SIGNED-GRID-GLOBAL-UNIQUENESS.md).
No infinite-volume FK theorem, nonempty strict-interior assertion, or enhanced
phase follows from this module alone.

## Attaching a quadrilateral to a non-loop edge

For a finite labelled multigraph `G` and an old edge `e` with distinct source
and target, `attachGraph G e` adds two vertices and three edges forming a path
from `target e` to `source e`. With the fourth side supplied by `e`, this is a
quadrilateral attachment rather than merely a graph pushed into a face.

`rotationSystem` inserts the six new oriented darts into the old vertex cycles.
The proof gives the inverse pointwise, preserves the incident vertex at each
local rotation step, and proves that the darts at any vertex form a single local
cycle. The six explicit new-dart formulas also identify the modified face
traversals.

`FaceAttachment.faceEquiv` is an exact equivalence between the new face quotient
and `Option R.Face`. `none` labels the new bounded cell. Old faces not incident
to the attachment lift unchanged. On the face containing the shared edge, old
darts are lifted until their first hit of the distinguished dart, using
`Nat.find`; the lift then enters the new-cell splice and returns to that old
face's label. This yields an actual quotient equivalence, not just an arithmetic
assertion about face counts. `card_face` consequently gives one additional face.

`FaceAttachment.sphere` uses those local rotation and face identities, explicit
connectivity paths through the two new vertices, and Euler arithmetic to obtain
a genuine `RotationSphere` on the attached graph.

## Flip-compatible graph reindexing

`Reindex.GraphIso` consists of vertex and edge equivalences together with one
orientation-reversal bit per edge and source/target compatibility. Its induced
dart equivalence commutes with reversal and transports local rotations, full
face quotients and primal connectedness. `Reindex.faceEquiv` and
`Reindex.sphere` are exact constructions; the transported sphere includes the
Euler and primal-preconnected fields, not only a relabelled permutation.

## Induction on one-cell-wide rectangles

`SignedColumn.SignedData n` packages a `RotationSphere` on the actual
`rectanglePrimal 0 n`, an equivalence to its cell-plus-exterior `Face 0 n`, and
both signed source/target identities.

The base is constructed from the existing one-edge spherical rotation by cell
attachment and exact coordinate relabelling. The step attaches a square to the
old top horizontal edge, then uses explicit vertex/edge bijections and two
required edge-flip bits to reindex to `rectanglePrimal 0 (n+1)`. The face map
retains all old bounded cells, adds the new top cell, and carries one exterior
face. The complete horizontal/vertical `step_source`/`step_target` cases prove
that signed incidence is preserved, including the shared-edge and new-boundary
faces.

For every `n`, `SignedColumn.data`, `sphere`, `faceEquiv`,
`faceEquiv_signedDualSource`, and `faceEquiv_signedDualTarget` expose this
inductive result. The `m=0` restriction is essential to the claim: no general
width induction or all-`m,n` alternative proof is asserted here.
