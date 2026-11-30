# First crossing height, its dual predecessor and reflection

Public module: `FK.FirstCrossingHeight`.

This is a deterministic extremal-height construction on actual square-grid
bond boxes, with precise reflection and off-support probability facts. It is
not the standard lowest/rightmost crossing contour and not an RSW proof.

## First height and top contact

`FirstCrossingHeight ω k m` says that a left-to-right primal open crossing
exists in the rectangle $[0,k+1]	imes[0,m]$ but in no shorter rectangle of
the same width. `Nat.find` selects its unique minimum whenever such a
crossing exists, and graph embeddings prove monotonicity in height.

At first successor height $r+1$, an open left-to-right walk avoiding the top
would map through `BelowTopHom` into the previous box, contradicting
minimality. Therefore **every** such walk touches the new top, and
`Walk.toPath` chooses a self-avoiding one.

If $r>0$, absence of a primal crossing at the preceding height says by the
public finite-box XOR theorem that a `DualBoxCrossing` exists there. It can
also be made a simple dual walk between its specified exterior rows $-1$ and
$r$. This predecessor barrier is actual closed-cell geometry, but is not
proved to abut any selected primal path.

## Reflection, supports and finite resampling

The map $(x,y)\mapsto(k+1-x,y)$ induces a genuine involutive graph
automorphism and a finite open-box isomorphism exchanging side walls. Thus
crossings and first-height strata are invariant under reversal, and
homogeneous Bernoulli measure-preservation gives exactly equal stratum
masses at every parameter.

The union of all lower box supports is precisely `boxEdges k m`, so the
first-height stratum is finite-cylinder measurable. If an event $B$ is
measurable and supported on disjoint finite coordinates, independent bond
resampling gives
$$

 P(H_{k,m}\cap B)=P(H_{k,m})P(B).
$$

This is deterministic disjoint-support independence. It is not conditional
independence given a random contour or revealed region.

For every measure $\mu$, the crossing at height $n$ is the disjoint union of
first-height strata at $0,\ldots,n$, giving
$$

 \mu(C_{k,n})=\sum_{m=0}^n\mu(H_{k,m}).
$$

## Non-vacuity and scope

The configuration `topTwoOnly` opens only the horizontal bond from $(0,2)$ to
$(1,2)$. It has first height $2$ and hence an actual predecessor dual crossing
at height $1$, so the positive-predecessor construction is not vacuous.

For true RSW work, still needed are a contour-valued crossing whose
above/below regions have matching adjacency to a reflected dual barrier, and
the resulting positive box-gluing estimate. There is no hard-aspect uniform
probability bound, conditional branching theorem, Harris/Kesten threshold,
$p_c=1/2$ or enhanced FK claim here.

See [the known naive-junction obstruction](WIDE-CROSSING-JUNCTION-OBSTRUCTION.md),
which remains consistent with these deterministic extensions.
