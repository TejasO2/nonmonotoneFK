# A non-square free-limit exhaustion

Public module: `FK.WideRectangleGeometry`.

This module extends the high-parameter free-limit theorem from square stages
to a genuinely different, fixed non-square exhaustion. It is not an
arbitrary-exhaustion or `SourceFKMeasures` uniqueness theorem.

## Actual grid geometry

At stage $k$, the rectangle has $2k$ horizontal and $4k$ vertical cells, with
lower-left corner $(-k,-2k)$. The represented primal vertices are exactly
$$

 [-k,k+1]\times[-2k,2k+1].
$$

Explicit arbitrary-$m,n$ vertex and edge reconstructions establish that the
bond carriers are nested and cofinal. Each square stage embeds in the wide
stage of the same index; conversely the wide stage embeds in the square stage
of doubled index. The module also identifies the global face-centre data and
its nesting, rather than merely using dimension arithmetic.

The wide dual boxes use the repaired exterior-wired boundary. Genuine
`NestedBox` endpoint compatibility is proved from the actual global primal
labels. External singleton-boundary support uses an explicit outward dual
step for each exterior side face. No source geometry is assumed as a
proposition about an arbitrary boundary assignment.

## Duality and comparison with square stages

The finite arbitrary-m,n rectangle duality is transported to these actual
global finite boxes. Complementing a free-primal limit therefore gives an
exterior-wired dual limit at the true `dualParameter`. Prime-product
dominance and its first-moment subcriticality give the almost-sure global
at-most-one input required for crossed free-DLR closure.

Every strict reindexing is treated, not just the original sequence. Each
fixed original square crossed box embeds weakly in every sufficiently large
wide crossed box, with matching global cell-centre data. DLR restriction
through these weak embeddings puts the crossed wide limit in the original
square crossed free-DLR class, whose singleton identifies the law.

For every $0<q<1$, $0<p<1$ satisfying $4(1-p)<1$, the exact parameter identity
$$

 \operatorname{prime}(q,p_D)=1-p
$$

then gives full-sequence convergence for **every** arbitrary
exterior-configuration schedule to the already public
`highPrimalStageLaw`. Weak compactness supplies cluster points; uniqueness
along each strict reindexing supplies convergence. Closed exteriors witness
nonemptiness, so `WideFreePrimalLimitMeasures` is the corresponding nonempty
singleton.

If additionally $\operatorname{criticalProb}<p$, the selected law has the
already established exact-one-cluster property. A simultaneous nonvacuous
parameter is constructed for every $0<q<1$.

## Remaining boundary

The theorem is about the displayed **fixed free rectangular exhaustion**. It
does not cover arbitrary `VertexExhaustion`s, arbitrary source outer-boundary
schedules, or the whole geometric source-DLR union. It does not resolve the
actual constant-free versus exterior-component mismatch, for which a separate
finite detour obstruction exists. The square and this wide exhaustion sharing
a limit does not establish that all exhaustions do.

No enhanced AG window, literal stratum total, uniform RSW, Harris/Kesten or
$p_c=1/2$ conclusion is supplied. For the square-stage result see
[HIGH-PARAMETER-STAGE-UNIQUENESS.md](HIGH-PARAMETER-STAGE-UNIQUENESS.md), and
for the source-DLR membership of the selected law see
[HIGH-PARAMETER-SOURCE-DLR.md](HIGH-PARAMETER-SOURCE-DLR.md).
