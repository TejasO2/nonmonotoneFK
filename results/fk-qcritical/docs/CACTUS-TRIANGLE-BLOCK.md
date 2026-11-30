# Exact triangle-block stratum on the infinite cactus

Public module: `FK.CactusTriangleBlock`.

This module evaluates one genuine random-region stratum on the infinite
Husimi triangle cactus, including its exterior law. It is an explicit defect
calculation, not a proof that the stratum terms have unit total.

## The actual three-edge region

Fix an edge $e$ of the underlying reduced-word tree. The corresponding cactus
triangle consists of the two old endpoints and the new midpoint. The base is
the set of its two old vertices. The induced finite region has **exactly**
three coordinates: the direct old-endpoint edge and the two midpoint spokes.

`edge_cases` constructs the complete edge classification without forgetting
induced adjacency. Explicit vertex and edge equivalences connect this region
to the public finite triangle. Because an extended interior configuration is
closed outside the region, arbitrary global open walks cannot secretly use a
detour. The connection event is exactly attachment of the midpoint to the
base in the finite free connection graph.

The transport of the already-normalized finite FK calculation gives midpoint
attachment probability $20/23$ under the free FK law at $q=p=1/2$.

## Literal upper product and exterior

At $q=p=1/2$, the exact `cactusSourceDevices.upperLaw` has direct-bond rate
$5/8$ and auxiliary-spoke rate $2/3$. This uses the actual cycle family and
cycle length three. It is not a replacement reference law unrelated to the
configured enhancement.

Under this independent product, attachment fails precisely when both spokes
are closed, hence has probability
$$

 1-\left(1-\frac23\right)^2=\frac89.
$$

The exterior marginal is the original infinite product on every complement
coordinate, not a point mass. An explicit closed incident-frontier cylinder
shows that the exterior frontier event has positive mass $F$ (the value
depends on the selected triangle and is not evaluated explicitly).

An exact interior/exterior product split for the random-region event then
gives
$$

 \operatorname{stratumTerm}=F\frac{20}{23},\qquad
 P(\operatorname{region}=T)=F\frac89.
$$

Consequently
$$

 \operatorname{stratumTerm}+F\frac4{207}
 =P(\operatorname{region}=T),
$$

and the stratum term is strictly less than the actual region probability,
because $F>0$.

## Scope

The earlier finite-triangle calculation did not retain an infinite exterior;
this result does. Nevertheless, one exact block does not determine the global
unit-total question. Larger regions may have different defects. The module
neither sums nor controls them.

The displayed $q=p=1/2$ is not claimed to lie in an enhanced subcritical
window. No source uniqueness, DLR membership, enhanced nonpercolation or
general AG phase conclusion follows. For a proved, separate nonpercolation
interval see [the explicit cactus gate](EXPLICIT-CACTUS-GATE.md); for the
finite cyclic obstruction see [the cyclic literal-upper guide](CYCLIC-LITERAL-UPPER.md).
