# Finite exterior riser towers after a capped attachment

Public module: `FK.RiserTower`.

The one-stage cap now has an arbitrary finite open continuation above its roof.
Each added riser is proved disjoint from the attachment box and the original cap,
so the enlarged event factors with exact $p^n$ mass against the already capped
stratum. This is finite supported joining, not an infinite-arm or RSW result.

## Post-cap disjoint support

For $j<n$, the fresh coordinates are the left risers
`capLeftEdge i (r+1+j)`. Their stage map is packaged as an embedding, so the
support has exactly $n$ distinct bonds. Height monotonicity excludes every fresh
coordinate from the original attachment box, and coordinate arithmetic excludes
it from all three original cap bonds.

Therefore the $n$ fresh coordinates are disjoint from the explicit finite
support $B\cup C$ of the already capped event $C(i,r)$, comprising its attachment
box and original cap. The resulting cylinder has exact unconditional mass $p^n$.

## Exact mass and conditional-resampling identities

Bernoulli independence on those proved supports yields
$$\mu(C(i,r)\cap R_n)=\mu(C(i,r))p^n,$$
hence also $\mu(A_i)p^3p^n$ relative to the original attached stratum $A_i$.
When the already capped event has nonzero mass, both
$$\mu[R_n\mid C(i,r)]=p^n,\qquad
\mu[C(i,r)\cap R_n\mid C(i,r)]=p^n$$
are proved. The second is the enlarged joining event itself rather than just an
off-support cylinder.

The public `topTwoCappedConfig` realization is patched only on the new disjoint
risers, preserving its exact original capped event at every $n$. Interior finite-
support positivity discharges the conditioning denominator and proves positive
mass of the enlarged event as well.

## Actual simple vertical paths

`towerVertex i r j` enumerates the vertical line above the cap's left roof
contact. It is injective by height. The fresh open adjacencies concatenate to
`towerWalk`, whose support is exactly these $n+1$ vertices, with length $n$ and
`IsPath`. This gives an actual open simple walk of length $n$ from the original
upper-left roof contact. Prepending the original cap riser gives a simple walk of
length $n+1$ from the selected top-dart row. At $n=0$ the fresh walk is empty and
the full walk is the single original riser.

## Scope

All results concern deterministic finite supports. For fixed interior $p$, $p^n$
tends to zero, so there is no uniform positive joining probability and no infinite
arm, disjoint infinite arms, coarse-grained percolation, RSW, FK/DLR or criticality
claim. No independence for an arbitrary random contour is asserted. See the
underlying [cap](FIRST-CROSSING-EXTERIOR-CAP.md) and its
[simple-cycle strengthening](FIRST-CROSSING-EXTERIOR-SIMPLE-CYCLE.md).

## Two independent riser branches joined across the cap

The follow-up [CrossCapRiserFork](CROSS-CAP-RISER-FORK.md) adds fresh right
risers disjoint from the left risers, box and cap. A three-piece cylinder has
exact mass $p^{3+m+n}$, and $p^{m+n}$ after the capped attachment. Realizing a
genuine cross-cap path uses the reversed left tower, cap roof and right tower,
not another one-branch tower; the exact old four-cycle can coexist with it.
Finite support masses still decay, so no uniform RSW or infinite arms follow.
