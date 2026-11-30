# Actual one-cell and domino split dual windows

Public module: `FK.GridSquareSplitWindow`, with namespaces
`FK.PlaneTopology.GridSquareSplitWindow` and
`FK.PlaneTopology.GridDominoSplitWindow`.

These are explicit finite split-window realizations in the whole square-grid
cell dual. They instantiate the existing genuine spherical rotation systems,
not the impossible global free adjacent-side cell embedding.

## Unit squares

For every integer vector `a`, `translatedPrimalEmbedding a` embeds the four sides
of the unit square with exact whole-grid labels. `splitDualWindow a` represents
its one bounded rotation face by `{a}`. Each side has its exact global crossed
label and ordered dual endpoints. Adjacent boundary sides retain distinct
outside endpoints rather than forcing one exterior vertex.

Bottom exterior-cut incidence and whole-grid `ExteriorAvoidingCoverage` are
proved. The singleton interior face is preconnected. Closed-frontier saturation
is also available via
`interior_openComponentSaturated_of_closedBoundary`, but only with the actual
global `ClosedBoundary` premise.

## Horizontal dominoes

The domino version uses the existing seven-sided spherical domino embedding.
Its two bounded faces are represented by `{a, a+(1,0)}`, with exact exterior
endpoints on all six boundary sides and global endpoints `a` and `a+(1,0)` on
the shared side. That shared side is actual local edge `6`; the window's
`internal` axiom is discharged by this literal endpoint and label calculation.

Consequently `shared_joins` gives the local dual joining edge and
`interior_preconnected` proves genuine two-cell connectivity. Exterior-cut
incidence, exterior-avoiding coverage and conditional closed-frontier saturation
are proved here as well.

## The crucial limitation

Both families have only one row of cells. Every primal vertex has an exterior
dart, and both modules prove `FacesInside ... = ∅`. Thus the primal covering
arguments do not provide any nonvacuous strict-interior witness. There is no
strict-vertex cofinality, larger-rectangle construction, cofinal sealed-window
family, dual nonpercolation assembly, `GlobalAtMostOne` result or Theorem 1.11
claim. The next required geometry also needs an orientation repair:
`RectangleRotationObstruction` proves that the exact rectangular source/target
formulas used by `GridDualExteriorAssembly` cannot hold for any rotation system.
A compatible side-oriented interface, larger spherical rectangles with nonempty
strict primal interiors and cofinal closed-boundary instantiations remain open.
