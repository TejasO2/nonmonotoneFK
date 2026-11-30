# Signed rectangular incidence and exterior-avoiding coverage

Public module: `FK.SignedRectangleCoverage`.

This implements the side-oriented coverage part of the repair to the
`GridDualExteriorAssembly` orientation inconsistency. It is not a compatible
rotation-family construction or a uniqueness theorem.

## Signed face conventions

For rectangular edges, `dualSide` is `false` horizontally and `true`
vertically. The corrected representatives are

```text
signedDualSource R e = R.faceOf (e, dualSide e)
signedDualTarget R e = R.faceOf (e, !dualSide e).
```

They retain the concrete `horizontalLower`/`verticalLeft` and
`horizontalUpper`/`verticalRight` source/target faces, but choose the dual dart
according to edge type. `nominatedExterior R faceEquiv` is the face sent to
`none`. All subsequent results are conditional on the exact signed source and
target formulas; no `RotationSphere` or face equivalence satisfying those
formulas is constructed here.

## Exact strict-interior characterization

`strict_coordinates_of_avoids_exterior` constructs an exterior dart on each of
the four local boundary sides, so a vertex with no exterior dart must be strict
inside. Conversely `avoids_exterior_of_strict_coordinates` proves, by the same
signed formulas, that every strictly interior local vertex avoids the
exterior. Hence the coverage condition is nonvacuous for `m,n ≥ 1` via the
explicit vertex `(1,1)`.

## Whole-grid coverage

For any supplied compatible `R, faceEquiv`,
`exteriorAvoidingCoverage_of_signed_faces` proves actual
`ExteriorAvoidingCoverage` for every integer-translated primal embedding. At a
strict vertex, each of its four whole-grid neighbours is represented by an
explicit local horizontal or vertical rectangle edge. The proof handles both
source/target orientations of the join and transports the canonical subtype
label exactly, including reversed unordered endpoints.

## Remaining planar inputs

This module proves only signed coverage and its nonvacuity. The compatible
rectangular rotation/face family is still an input. A signed version of
`SplitDualRegionWindow`, its saturation and exterior cuts, strict-vertex
cofinality and the sealed-region assembly must still be rebuilt; the unsigned
assembly cannot simply be renamed. Actual configurationwise dual
nonpercolation, `GlobalAtMostOne`, enhanced phases and Theorem 1.11 are not
asserted.

For a nonvacuous instantiation of this interface, see the subsequent
[actual two-by-two-cell signed rotation](SIGNED-RECTANGLE-TWO-BY-TWO.md). The
arbitrary-rectangle and split/sealed requirements were addressed by the later
[direct all-rectangle family and global assembly](SIGNED-GRID-GLOBAL-UNIQUENESS.md).
The separate FK phase arguments remain open.
