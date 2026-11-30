# Cofinal square-grid exterior assembly

Public module: `FK.GridDualExteriorAssembly`.

The final theorem
`MetricAssembly.globalAtMostOne_of_dualNonpercolation_of_rectangularRotations`
has conclusion `GlobalAtMostOne gridGraph ω`, but its exact rectangular
source/target premises are now **proved inconsistent** by
`FK.RectangleRotationObstruction`. Consequently this implication has no
available instantiation and is not a route to planar uniqueness. Its local
combinatorial lemmas remain valid.

## Split restrictions and extremal rectangles

`SplitDualRegionWindow.restrictRegion` restricts a full split representation to
any `U' ⊆ U`, retaining exact global endpoints, coherence and internal
adjacency lifts.

Every nonempty finite cell region has a `RightExitBounds`: explicit square
bounds and a rightmost cell. Its enclosing translated rectangle represents the
whole original region, while the next cell right of the distinguished cell is
outside. The actual `rightSide` label therefore gives an exterior-incident cut.
`RectangleCellFacts.exists_joins_of_interiorCentre_adj` prove every one-step
interior-cell adjacency in all four coordinate directions lifts to a concrete
rectangular face-dual label.

## Full rectangular split representations

For a supplied rectangular `RotationSphere` and an exact face enumeration with
source/target formulas, `fullSplitWindow` represents every bounded rotation face
by its actual global cell centre. It proves face coherence/injectivity,
surjectivity on the full cell range, split outside endpoints, exact global
crossed edges, and internal adjacency lifting. No global exterior vertex is
identified across incompatible boundary sides.

Restricting to the metric exhaustion's finite region supplies `regionWindow`.
The selected right-exit edge is proved to meet its vertex cut and to have the
nominated spherical exterior as endpoint. Strict vertices are placed by direct
source/target incidence calculations, not inferred from metric containment.
The cofinality argument chooses one genuine exhaustion region containing both
vertices' three-cell incidence certificates and inserts both strictly into one
split window.

## Why the rectangular inputs are impossible

`RectangleRotationObstruction.no_rotationSystem_faceEquiv_rectanglePair` proves
that **no** `RotationSystem (rectanglePrimal m n)` admits a face equivalence
satisfying both source and target formulas expected by `fullSplitWindow`. At the
lower-left corner every rotation identifies the bottom edge's upper face with
the left edge's exterior face; `rectanglePair` demands distinct faces there.
The full-family version rules out `R`, `faceEquiv`, `hsource` and `htarget`
simultaneously, already for `m=n=0`.

Therefore the earlier "remaining inputs" cannot be constructed; recording them
as merely unfinished was too optimistic. A positive repair must decouple primal
edge orientation from dual side orientation, then rebuild the compatible
rectangular face-cycle and exterior-coverage data. See
[the orientation obstruction](RECTANGLE-ROTATION-OBSTRUCTION.md). There is no
unconditional uniqueness, projective-limit/FK law, enhanced phase or completed
Theorem 1.11 from the present wrapper.
