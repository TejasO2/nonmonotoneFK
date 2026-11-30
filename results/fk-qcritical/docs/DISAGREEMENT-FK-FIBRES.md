# Finite FK fibre interchange, with a bypass counterexample

Public module: `FK.DisagreementFKFibres`.

This module proves an exact regional interchange for two actual **sealed** FK
conditional fibres. A matching unsealed triangle computation shows why the
condition cannot simply be removed. It is a finite fixed-exterior result,
not general infinite-volume DLR uniqueness.

## Positive sealed-fibre theorem

Let $G$ be any finite labelled multigraph and $U$ a vertex set. Take two
boundary setoids that are trivial on $U$, and two exterior configurations
whose open external labels have neither endpoint in $U$. Type/endpoint labels
and the two exterior values may otherwise differ.

The public `RegionSeal` theorem identifies both actual ambient FK conditional
interior PMFs with the same free-region FK law. Therefore exchanging the two
interiors preserves their independent fibre product at every interior point;
no external-component symmetry or $q\ge1$ comparison is invented.

Glue these fibres with their respective exteriors and use the Boolean join as
upper configuration. Public `swapInside` on all internal labels is precisely
the full readout of exchanging the two interiors. Consequently it preserves
both the ordered PMF and its probability measure. Every first/second
candidate event supported on internal labels has identical real mass.

The two indefinite premises are explicit:

1. $\alpha(v,w)$ has no relation beyond equality when $v\in U$; and
2. every open external label has both endpoints outside $U$.

Without these, bypasses can change connection counts and normalized FK rates.

## Exact free-triangle counterexample

Use the free triangle with region $\{0,1\}$ and direct interior edge $01$.
The other two edges form an exterior bypass. At $q=p=1/2$:

- with the bypass open, the vertices are connected in either interior state;
  each interior point has normalized mass $1/2$ and the normalizer is $1/8$;
- with the bypass closed, there are three clusters when the direct edge is
  closed and two when it is open; their conditional masses are $1/3$ and $2/3$,
  with normalizer $3/64$.

Take the independent product of these two actual exterior fibres. At the
distinguished pair (open, closed), interchange changes mass
$$

 1/6\longmapsto1/3.
$$

The full interior/condition readout is injective, so the same noninvariance
holds for the complete ordered triple under public `swapInside`. This is a
precise normalized-conditional-law failure, not a bookkeeping discrepancy.

## What this does not establish

The negative example does not refute general DLR uniqueness. The positive
sealed case does not construct the random-region conditional coupling needed
for Theorem 5.1. One must still select closed disagreement regions, obtain
the independent two-fibre conditional law on each attained stratum, prove all
relevant disintegration/measurability facts and pass to convergence. Ordered
marginals alone supply none of that.

See [the disagreement-cluster interface](DISAGREEMENT-CLUSTERS.md), whose
independence example is not an FK theorem and is now complemented by this
actual sealed FK case.
