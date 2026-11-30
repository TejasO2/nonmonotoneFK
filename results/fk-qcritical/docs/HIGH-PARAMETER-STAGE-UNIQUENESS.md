# High-rate free square-stage convergence and singleton

Public module: `FK.HighParameterStageUniqueness`.

This proves convergence and nonempty uniqueness of the **actual arbitrary-
exterior free square-stage weak-limit branch**, not merely identification of a
limit when it is separately assumed. The fixed-stage restriction and the free
primal boundary convention are essential. It is not arbitrary-exhaustion
`SourceFKMeasures`, arbitrary all-region source-DLR, all-box strong uniqueness,
or general Theorem 1.11.

## The dual parameter calculation

For $0<q<1$ and $0<p<1$, let $p_D$ be the actual dual FK parameter used in the
finite rectangle duality theorem. Then

$$\operatorname{prime}(q,p_D)=1-p.$$

Consequently $4(1-p)<1$ puts the dual prime-upper product in the proved
first-moment-dominated crossed free-DLR uniqueness class. This is an actual
parameter computation; it does not use an enhanced AG window or its strict shift.

`highPrimalStageLaw` is the selected primal Bernoulli/FK law represented by
complementing the unique crossed free-DLR law and identifying its global edge
labels by `gridCrossEquiv`.

## Reindexing and restoring all omitted stages

A strict subsequence $\varphi$ induces a genuine finite-box exhaustion. A
source-boundary dual limit after this reindexing is inserted into the original
changing-face crossed free-DLR class by genuine growing-family DLR closure.
Prime-product domination and nonpercolation supply the required global at-most-
one input. The proof restores arbitrary omitted boxes using nested free
compatibility; it does not discard them.

The arbitrary-exterior free-primal limit, transported through actual finite
rectangle duality, is therefore identified along **every** strict reindexing.
It is the selected `highPrimalStageLaw`.

For any given exterior schedule, `tendsto_stage_free_primal_conditionalLaw_of_
complement_first_moment` then proves full-sequence convergence using weak
compactness and uniqueness of map cluster points. No convergence premise is
placed on the initial sequence. `StageFreePrimalLimitMeasures` packages exactly
the resulting limits, and the final singleton theorem uses a closed-exterior
sequence to establish nonemptiness externally rather than simply unpacking two
given cluster points.

## Exact-one for the selected stage law

`stagePrimalData` is the actual global square-grid embedding data for these
stages. Empty star/cycle devices specialize source Proposition 4.2 to uniform
ordinary Bernoulli-$p$ lower domination of the selected law.

At the additional parameter condition $\operatorname{criticalProb}<p$, that
lower product percolates. The complementary dual first-moment condition and the
completed all-rectangle planar theorem give at most one infinite open cluster.
Hence this selected stage law has almost-sure `ExactlyOneInfiniteCluster`,
equivalently full `infiniteClusterCount=1`. The exact-one theorem adds this
ordinary supercritical premise explicitly; it is not part of the simpler 4(1-p)
singleton criterion. Nonempty simultaneous parameters are constructed from the
proved $\operatorname{criticalProb}<1$ statement, at every $0<q<1$.

## Remaining boundary

The result has no `hAG`, `hunit`, zero-defect, all-box-duality, source-to-
canonical-membership, or Harris/Kesten hypothesis. It still must be extended
beyond the fixed square exhaustion and free stages to arbitrary exhaustions,
boundary schedules and canonical all-region source conventions. Pairwise
convention membership from at-most-one is separate and alone cannot deduce
equality of arbitrary source laws. The strengthened phase conclusions do not
identify $\operatorname{criticalProb}=1/2$ or prove enhanced uniqueness.

See [the fixed crossed free-DLR uniqueness](CROSSED-FREE-DLR-UNIQUENESS.md)
and [the broader existence-only high-parameter phase](HIGH-PARAMETER-EXACT-ONE.md).
