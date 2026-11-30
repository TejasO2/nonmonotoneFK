# Picket-fence source boundaries on wide rectangles

Public module: `FK.PicketFenceSource`.

This module constructs one explicitly computable source schedule for the
actual $2k\times4k$ wide boxes and proves a source/free limit theorem for it.
There are no additional probabilistic hypotheses beyond the previous wide
free-limit theorem.

## Its geometry

At each top-row vertex $(x,2k+1)$ with $-k\le x\le k+1$, the configuration
opens every vertical north bond from that row upward. All other bonds are
closed. These ray bonds are genuinely exterior to the wide box: identifying
their upper endpoint would violate the rectangle bound.

One arbitrary open-step induction proves an open walk on this configuration
is either trivial or stays on a single north ray. Therefore two represented
rectangle vertices joined by `OpenConnected` must be equal. After closing
box bonds, the same condition proves `DetourFree` for the real
`widePrimalSourceData` canonical exterior-component partition.

The exact source/free result is
$$

 (wideBox\,k).conditionalLaw
   (widePrimalSourceData.free.partition\,k)(picketExterior\,k)
 = (wideBox\,k).conditionalLaw
   (fun _ => rectanglePrimal.freeBoundary)(picketExterior\,k)
$$

at every $0<q$ and $p\le1$. This is one explicit detour-free exterior, not a
constant-free replacement schedule.

For $0<q<1$, $0<p<1$ and $4(1-p)<1$, the imported full-sequence arbitrary-
exterior wide convergence immediately gives that the whole canonical picket
sequence converges to `highPrimalStageLaw`.

## Explicit nondegenerate infinite branches

Every ray vertex belongs to an infinite exterior cluster, witnessed by its
actual vertical `rayWalk`. Two distinct top-row attachments have disjoint
infinite components: an open connection would force equality of the two
represented top-row vertices. In particular columns $0$ and $1$ exhibit two
unconnected infinite branches at every $k$, including zero. Consequently the
exterior is literally different from `closedExterior`.

These facts show lack of closeness does not force a nontrivial boundary
partition. They say nothing about survival of several infinite branches in
the high-primal limit.

## Exact scope

There is no arbitrary source-schedule result, arbitrary vertex-exhaustion
identification, tail-trim agreement or `SourceFKMeasures` singleton. The
picket construction does not establish a new `SourceWeakLimits` membership
claim. It gives no AG, Theorem 1.10/1.11, RSW, Harris/Kesten or $p_c=1/2$
consequence. The imported wide convergence theorem is the probabilistic
input, not a renaming of a source uniqueness theorem.

See [the general detour-free bridge](SOURCE-DETOUR-BRIDGE.md) and
[the non-square free-limit theorem](WIDE-RECTANGLE-GEOMETRY.md).
