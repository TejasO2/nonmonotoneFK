# A genuine signed rotation on the two-by-two-cell rectangle

Public module: `FK.SignedRectangleTwoByTwo`.

This constructs a real `RotationSphere (rectanglePrimal 1 1)`: the two-by-two-cell,
three-by-three-vertex rectangle. It uses the repaired `dualSide` convention, not
the inconsistent unsigned incidence formulas and not an externally-wired F2
certificate.

## Explicit rotation and face quotient

All twelve rectangular bonds and twenty-four darts are enumerated. `dartRotation`
has an explicit inverse. Local rotation-path/base calculations prove vertex
preservation and the required local one-cycle property of `RotationSystem`.

Face labels are shown invariant under actual powers of `facePerm`. For every dart,
`facePath_faceSteps` gives a path to the nominated representative among one
exterior 8-cycle and four bounded 4-cycles. Consequently `combFaceEquiv` identifies
the genuine face quotient with `Face 1 1`, and `card_face = 5`. Together with
primal connectedness and nine vertices/twelve edges, `sphere` proves Euler's
relation

$$5+9=12+2.$$

This is a direct finite planar/combinatorial construction, not a relabelling of
`rectanglePair`.

## Signed incidence and instantiated coverage

`faceEquiv_signedDualSource` and `faceEquiv_signedDualTarget` compute every one of
the twelve edge formulas using horizontal `false/true` and vertical `true/false`.
They are compatible with `SignedRectangleCoverage`, rather than with the refuted
unsigned formulas.

The module then proves an actual exterior-avoiding vertex and, for every integer
grid translation, actual whole-grid `ExteriorAvoidingCoverage` by applying that
previously proved interface to this constructed rotation and face equivalence.

## Scope

This is a fully nonvacuous example with a nonempty strict primal interior, but
only at `m=n=1`. The subsequent [generic signed split assembly](SIGNED-SPLIT-ASSEMBLY.md)
can use these signed data at that size, but the all-rectangle family required by
its final theorem and actual dual nonpercolation remain unsupplied. No
configurationwise `GlobalAtMostOne` or Theorem 1.11 follows from this example.

The later [all-rectangle construction](SIGNED-GRID-GLOBAL-UNIQUENESS.md)
now provides the remaining family and proves the actual dual-to-primal
`GlobalAtMostOne` theorem.
