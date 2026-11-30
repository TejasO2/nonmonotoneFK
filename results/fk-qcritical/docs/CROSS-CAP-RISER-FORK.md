# Cross-cap two-sided riser forks

Public module: `FK.CrossCapRiserFork`.

A finite cap now supports both left and right riser branches with pairwise
disjoint coordinates. Their joint open event and capped attachment version have
exact product and conditional masses, and they contain an actual simple path from
one branch tip to the other through the cap roof. This is finite supported
joining, not an infinite arm or RSW theorem.

## Three disjoint finite supports

For $j<m$, the left risers are `capLeftEdge i (r+1+j)`; for $j<n$, the right
risers are `capRightEdge i (r+1+j)`. Horizontal coordinates distinguish the two
vertical supports. Both are fresh above the cap, and the right branch is also
disjoint from the attachment box and the full old capped support, whose finite
box-plus-cap support had already been proved.

The increasing three-piece open event has exact support cardinality $3+m+n$ and
Bernoulli mass $p^{3+m+n}$. At $p>0$ this mass is positive. All-open
configurations supply an explicit realization for every $m,n$.

For the capped attachment $C$ intersected with both branches, actual
product-measure independence on the proved disjoint supports gives
$$\mu(\operatorname{CappedRiserFork})=\mu(C)p^{m+n},$$
and, if $\mu(C)\ne0$, the enlarged fork itself has conditional probability
$p^{m+n}$. The explicit top-two cap at $k=0,r=1$ discharges the denominator and
proves positivity at all interior $p$ and all $m,n$.

## Actual cross-cap connection

The right tower has injective upper-right vertices and is itself a path of length
$n$. Reversing the left tower, adding the cap roof, and appending the right tower
produces `crossCapWalk`. Its support is the reversed left vertex list followed by
the right vertex list, with `append` dropping the duplicated roof contact. The two
vertical lines occupy distinct horizontal coordinates, so this is an `IsPath` of
length exactly $m+1+n$ between the two prescribed branch tips.

Every cross-cap open cylinder and every full capped fork contains this path.
One capped fork also contains the previously constructed genuine simple open
four-cycle. Cycle/path edge-disjointness is not claimed: they may share the cap.

## Scope

The probabilistic law is ordinary square-grid Bernoulli only. The capped fork
contains non-open attachment history and is not claimed increasing. There is no
normalized FK ($q\ne1$) measure, arbitrary random-contour independence, infinite
arm, disjoint infinite arms, uniform joining estimate, RSW, source-DLR or
criticality result. Finite branch mass decays with $m+n$. See
[the one-sided tower](RISER-TOWER.md) and the
[simple cap cycle](FIRST-CROSSING-EXTERIOR-SIMPLE-CYCLE.md).
