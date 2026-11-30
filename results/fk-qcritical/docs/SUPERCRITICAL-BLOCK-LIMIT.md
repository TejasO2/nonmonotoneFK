# Supercritical common-cluster block limits

Public module: `FK.SupercriticalBlockLimit`.

This module gives exact common-cluster contact and exit events and proves
their probabilities approach one whenever infinite-cluster existence has full
measure. These are contact probabilities, not rectangle crossings.

## Common infinite contacts

`CommonInfiniteContacts G s k` selects a root $r$ with an infinite open
cluster and a finite $t\subseteq s$ of cardinality $k$ with actual open paths
from $r$ to every $x\in t$. The finite contacts are all in the one component
at $r$.

An infinite open cluster has finite subsets of every cardinality $k$. Along a
monotone exhaustive sequence $s_n$, a fixed one is eventually included in
$s_n$. For every fixed $k$ therefore
$$

 \bigcup_n CommonInfiniteContacts(G,s_n,k)
 =\{\omega\mid HasInfiniteCluster(G,\omega)\}.
$$

Continuity from below gives both $\mathbb E\mathbb N$ and real versions: if
infinite-cluster existence has mass one, contact-block mass tends to one.
No FKG, cluster uniqueness, independence, translation, or local finiteness is
used at this step.

## Contact and exit block certificate

For finite ambient $S$, `BlockClusterCertificate G s S k` chooses $k+1$ such
contacts, each connected to a common $z\notin S$. Since $z$ belongs to the
same infinite open cluster at $r$, every ambient path $x\leftrightarrow z$ is
inside it. Infinitude forces such a point outside finite $S$; conversely the
certificate immediately forgets that escape witness and recovers $k+1$ common
contacts. Thus it is **exactly** `CommonInfiniteContacts G s (k+1)`.

For any finite blocks $S_n$ whatsoever, the certificate mass therefore tends
to one with the same full-existence assumption, while its complementary bad-
block real mass tends to zero. The result needs only countable vertices.

The ordinary Bernoulli specialization uses the exact existing threshold input
$\operatorname{criticalProb}(G,o)<p$; `ReferenceBaseline` discharges infinite-
cluster existence with full probability. Actual square-grid centered
`squareWindow n=[-n,n]^2$` is proved monotone and cofinal, with both standard
limits and the bad-block complement supplied.

## Scope

This is not a crossing-side event. An escape vertex is not claimed on a
geometric boundary, paths are not asserted disjoint, and cluster uniqueness
is never used. There is no RSW/Harris/Kesten/critical amplification,
$p_c=1/2$, FK/source/DLR, enhanced AG or tail triviality statement.

See [the ordinary two-point collision bounds](ORDINARY-TWO-POINT.md) for a
different consequence of spatial cluster uniqueness above the actual root
threshold.

## Anchored exterior-arm refinement

The follow-up [AnchoredBlockLimit](ANCHORED-BLOCK-LIMIT.md) replaces the
common-exit witness by a finite connected core with an actual open attachment
and infinite arm avoiding every core-incident edge. It retains the exact
cofinal mass-one limit and adds fixed-support Bernoulli factorization, not an
adaptive factorization or RSW estimate.
