# First-height exterior caps with exact Bernoulli factorization

Public module: `FK.FirstCrossingExteriorCap`.

For each rightmost first-height attachment column, this module constructs three
exterior cap edges above the selected top dart. Their coordinates are completely
outside the original attachment box. Ordinary Bernoulli independence therefore
gives an exact $p^3$ selected-stratum formula, rather than an assumed random-
contour independence statement.

## Explicit cap and disjoint support

At column $i$ and height parameter $r$, the cap consists of the left and right
vertical risers from row $r+1$ to row $r+2$, plus the roof joining their upper
endpoints. The three edge coordinates are distinct and have their usual signed-
grid adjacency proofs.

Every cap edge has an upper endpoint outside the box underlying
`boxEdges k (r+1)`. Thus the cap support is disjoint from the whole attachment-
box support, and `capCylinder i r`—all three edges open—has exact mass $p^3$.
The all-open finite-cylinder product bound is also proved for arbitrary countable
edge types.

The attachment column identity identifies the oriented top dart's endpoints
with the two lower cap contacts. The cap gives a length-three detour between
them in the actual infinite open subgraph; adding the top dart gives a closed
walk of length four. No simplicity or `IsCycle` assertion is made.

## Exact selected-stratum and first-height identities

`CappedAttachedStratum i r` is the intersection of the existing
`AttachedStratum i` with its cap cylinder. Disjoint coordinate support yields
$$\mu(A_i\cap\mathrm{Cap}_i)=\mu(A_i)p^3,$$
and, for a positive-mass stratum, the conditional cap probability is exactly $p^3$.

Capped strata at distinct rightmost columns are disjoint. Summing them against
the existing exact first-height decomposition gives, for $r>0$,
$$\mu(\mathrm{CappedFirstHeight}(k,r))
 =\mu(\mathrm{FirstCrossingHeight}(k,r+1))p^3.$$
The capped event is included in that first-height event. If the latter has
nonzero mass, the conditional probability of the capped event is exactly $p^3$.

The public `topTwoOnly` configuration is patched only on the three coordinates
outside its original box. Hence it preserves the precise attached stratum while
opening the cap, giving a concrete element of `CappedFirstHeight 0 1`.

## Scope

This is finite selected geometry and ordinary Bernoulli-product independence on
proved deterministic support relative to each selection, not arbitrary random-
contour independence. No first-height lower bound, new crossing recursion,
fixed-aspect RSW, infinite arm, block percolation, FK/DLR, criticality or
Harris–Kesten statement follows. See the underlying
[first-crossing contour](FIRST-CROSSING-CONTOUR.md).

## The cap walk is also simple

The follow-up [FirstCrossingExteriorSimpleCycle](FIRST-CROSSING-EXTERIOR-SIMPLE-CYCLE.md)
proves all four vertices of the canonical detour distinct and excludes the base
edge from its edge list. `Walk.cons_isCycle_iff` therefore upgrades the closed
four-walk above to an actual `IsCycle`, settling the simplicity gap left in this
package without changing its exact $p^3$ mass identity.

## Arbitrary finite post-cap continuations

The follow-up [RiserTower](RISER-TOWER.md) adds $n$ fresh risers above the cap.
They avoid both its attachment box and original cap, yielding exact $p^n$ joint
and conditional masses against the already capped event. The tower is an actual
simple open path, with a preserved public nonvacuity configuration and positive
finite-support mass. No uniform-$n$ probability or infinite-arm conclusion follows.
