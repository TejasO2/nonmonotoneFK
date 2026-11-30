# All-rectangle signed rotations and global primal cluster uniqueness

Public modules: `FK.SignedRectangleGeneral` and `FK.SignedGridGlobalUniqueness`.

These close the all-rectangle geometric input to the repaired signed assembly and
use it to prove **global at-most-one primal infinite open cluster from actual
square-grid dual nonpercolation**. This is not yet the full discrete FK
Theorem 1.11, which also requires its phase/measure assembly.

## Direct all-rectangle rotation and face quotient

For every `m,n`, `next` and `prev` implement east/north/west/south cyclic rotation
with boundary directions omitted. Forward/backward identities prove inversion
and incidence, while local base paths prove one rotation cycle at each vertex.
`faceLabel` assigns the geometric lower/upper/left/right face, and its invariance
under `facePerm` is established by the directional computations.

Four-step bounded-cell paths classify each interior face. Separate inductions
around the bottom, right, top and left sides classify every exterior-labelled
dart. Thus `combFaceEquiv m n` identifies the real quotient of face traversals
with `Face m n`, giving the cardinality
$(m+1)(n+1)+1$. Plugging into Euler's formula yields the genuine
`RotationSphere (rectanglePrimal m n)`, not a renamed F2 or externally-wired
smart-pair certificate.

Signed source/target formulas hold on every edge, with horizontal `false/true`
and vertical `true/false`. They do not use the inconsistent unsigned convention.
Strict interior witnesses exist for `1≤m,n`, and every integer translation has
whole-grid `ExteriorAvoidingCoverage`.

## Completed configurationwise cluster theorem

The new adapter supplies this family directly to
`MetricAssembly.globalAtMostOne_of_dualNonpercolation_of_signedRectangularRotations`.
The named private extremal/right-exit rectangles, four-cell strict interiors,
closed-frontier saturation and existing exterior-forced sealed circuits carry
through precisely as proved in the generic interface. The final declaration
`globalAtMostOne_of_dualNonpercolation` has only the actual inputs
`ω` and `NoInfiniteOpenCluster gridDual (dualConfig gridCrossEquiv ω)` plus a
metric centre, and returns `GlobalAtMostOne gridGraph ω`. No all-rectangle
family, face-equivalence or coverage premise remains.

This is an actual deterministic configurationwise dual-to-primal uniqueness
argument, not finite trapping or finite duality alone. The discrete FK phase,
crossed free-DLR singleton, primal strong uniqueness/exact-one and overall
Theorem 1.11 remain separate; the new theorem does not manufacture an infinite
primal cluster or identify `criticalProb = 1/2`.

The subsequent [crossed-DLR singleton](CROSSED-FREE-DLR-UNIQUENESS.md) supplies
its prime-subcritical uniqueness/primal-limit window. Enhanced supercritical
phase and full Theorem 1.11 outside that window remain separate.

## Reverse primal-to-dual orientation

The follow-up [DualGlobalUniqueness](DUAL-GLOBAL-UNIQUENESS.md) computes that
squaring `gridCrossEquiv` is translation by $(-1,-1)$. After proving invariance
of nonpercolation and at-most-one under arbitrary graph automorphisms, it applies
the forward theorem to the complementary configuration and proves that primal
nonpercolation implies dual at-most-one. It discharges the reversed pairing
predicate; primal existence and all measure/phase obligations remain separate.
