# Cofinal square-grid exterior assembly

Public module: `FK.GridDualExteriorAssembly`.

The final theorem
`MetricAssembly.globalAtMostOne_of_dualNonpercolation_of_rectangularRotations`
proves the genuine configurationwise `GlobalAtMostOne gridGraph ω` from actual
square-grid dual nonpercolation **and** explicitly supplied arbitrary-rectangle
rotation/face/coverage data. The latter are not constructed here.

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

## Exact remaining inputs

The theorem still takes:

- `R : ∀ m n, RotationSphere (rectanglePrimal m n)`;
- exact `faceEquiv m n` and source/target endpoint formulas;
- `ExteriorAvoidingCoverage` for every translated primal embedding and the
  exterior `faceEquiv.symm none`.

The accepted unit-square and domino modules do not instantiate this family:
their strict primal interiors are empty. Constructing the larger rectangular
rotation and incidence family remains the key planar geometry task. The theorem
is not an unconditional uniqueness result, projective-limit/FK law, enhanced
phase or completed Theorem 1.11.
