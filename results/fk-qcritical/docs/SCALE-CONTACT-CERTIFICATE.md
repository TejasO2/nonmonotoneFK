# Scale-bounded alternating contacts

Public module: `FK.ScaleContactCertificate`.

The literal all-box robust-arm predicates are known to be null. This module
replaces them by arms in **one fixed translated box** and proves positive
critical mass at every finite scale. The estimate degenerates exponentially;
it is not uniform RSW or an alternative proof of Harris nonpercolation.

## One explicit box and four arms

Write $L=N+2$. The construction uses the rectangle with southwest corner
$(-L,-L)$, width parameter $2L+1$, and height parameter $2L$. The event
`ScaleAlternatingArms N` requires:

- an open primal path from $(0,0)$ to the left wall;
- an open primal path from $(2,0)$ to the right wall;
- a complementary-dual path from $(1,-1)$ to the bottom exterior row; and
- a complementary-dual path from $(1,0)$ to the top exterior row.

Every path is supported in the stated primal or corresponding cell box. The
predicates quantify only over a path in this one box, not over all boxes
containing the contact. The primal arms use `OpenGraph gridGraph` and the
other two use the actual complementary `dualConfig gridCrossEquiv`.

## Explicit finite cylinder and mass bound

Four explicit coordinate rays control the paths. Walking to finite
`walkEdges`/`dualWalkPrimalEdges` supports gives the necessary coordinate-
locality lemmas. Two horizontal gap edges connect the primal ray segments in
the constructed witness. The proof verifies directly that the dual path
coordinates do not include either gap, using the actual `gridCrossEquiv`
computation.

The patch agrees with the public split-ray configuration on the path support
and opens the two gaps. Its critical mass is exactly
$$

 P_{1/2}(\operatorname{scaleContactCylinder}\;N)
 =\left(\operatorname{ofReal}\frac12\right)^{
 |\operatorname{scaleContactSupport}(N)|}.
$$

Since that support has at most $4L+2$ bond coordinates, the main bound is
$$

 P_{1/2}(\operatorname{ScaleAlternatingArms}\;N)
 \ge \left(\operatorname{ofReal}\frac12\right)^{4L+2},
$$

equivalently a lower bound $2^{-(4N+10)}$ in finite real terms.

## Existential infinite-contact witness

A finite patch of the exact-one primal/dual ray remains a
`CriticalCoexistence` configuration. With the two forced gap bonds, both
primal contacts belong to the same infinite positive horizontal-ray cluster.
All vertical dual edges in column one except the slit between rows $-1$ and
$0$ are open in this witness, so the two dual contacts likewise lie in
infinite dual clusters.

The package proves that the positive event contains such a configuration.
It does **not** say that every configuration in the cylinder coexists, that
its bounded arms extend to infinity, or that coexistence has positive
probability. It also does not control exact-one connectors inside the same
box.

Consequently this is not a proof of Harris critical nonpercolation,
$\operatorname{criticalProb}=1/2$, Kesten supercriticality, uniform crossing
bounds, or any FK/source theorem. For the known null literal predicate see
[the robust-arm degeneration guide](ROBUST-ARM-NULL.md), and for the distinct
critical one-quarter four-wall event see [the four-wall contact guide](FOUR-WALL-CONTACT.md).
