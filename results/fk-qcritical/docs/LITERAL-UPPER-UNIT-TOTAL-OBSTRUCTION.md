# A finite literal-upper unit-total obstruction

Public module: `FK.LiteralUpperUnitTotalObstruction`.

This computes an exact **positive-parameter** failure of
`HasUnitStratumTotals` for the real `SourceWindow.upperLaw`. It is not a
surrogate generic upper law. It is finite and does not decide the separate
infinite triangle-cactus enhanced hypothesis in `CactusEnhancedUnitTotal`.

## The complete two-vertex instance

Consider the complete graph on `Bool` with one edge, parameters $q=p=1/2$,
$S_{\mathrm{star}}=\varnothing$, $S_{\mathrm{cycle}}=\operatorname{Set.univ}$,
$\Delta=0$, and $L=1$. Both auxiliary exponents are zero.

The explicit upper-weight formula then gives rate $1/2$ to the unique edge.
This is a genuine value of the configured product, with positive $q<1$ and
$0<p<1$; no $q=1$ degeneration or zero-rate choice is involved.

At root base `{false}`, there are exactly two nonzero stratum terms:

1. **Singleton root region.** The finite free-region full connection factor is
   one and the exterior-frontier event is equivalent to closing the unique
   external edge. Under the half-rate upper product this has mass $1/2$.
2. **Full two-vertex region.** There are no exterior vertices, so the
   exterior-frontier measure is one. The interior connection event is exactly
   the all-open singleton. An explicit graph/isomorphism transport takes its
   free FK probability from the verified one-edge computation, which equals
   $2/3$ at $q=p=1/2$.

The two intermediate region choices do not contain the base and contribute
zero. Hence the literal summation is

$$\sum_s\operatorname{stratumTerm}(\rho,\{\mathrm{false}\},s)
 =\frac12+\frac23=\frac76>1.$$

Consequently `HasUnitStratumTotals` is false for this particular literal upper
law, although it is a real product at positive FK parameters.

## Scope of the obstruction

This rules out a universal coefficient-normalization argument asserting that
every enhanced literal upper law has unit stratum totals. It warns against
taking ordinary nonpercolation or domination to deliver normalization without
a computation. It also demonstrates why free-region FK centre connections,
closed external edges, and external component homogeneities must be separated
carefully in a replacement proof.

It does **not** refute the special enhanced upper law on the infinite triangle
cactus, its positive $pc0+\delta'$ window, or any source-DLR uniqueness
result. The finite model and the infinite cactus have different region and
specification structure. No enhanced equation (9), source-family singleton,
rate enhancement, or phase theorem is proved here.

For a contrasting positive proof by exact fibre computation, see
[the acyclic-forest zero-defect theorem](FOREST-UPPER-ZERO-DEFECT.md).
