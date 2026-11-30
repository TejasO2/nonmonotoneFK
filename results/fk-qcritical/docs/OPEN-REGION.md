# An open/empty FK region with an exact residual calculation

Public module: `FK.OpenRegion`.

This is a genuine configuration-dependent instantiation of the quantitative
stopped-interchange estimate on the shared-latent normalized finite FK model.
Its residual is computed exactly as $1/9$, not asserted to tend to zero.

## Sealed/free open-component selection

For disjoint finite labelled multigraphs $G,H$ and a distinguished edge
$e_0\in G$, `openComponentSelection` takes the **whole left summand** when the
dominant value of $e_0$ is open and the empty region otherwise. In the first
case, sealing follows because any incident open label is internal to the left
summand and every right label is disjoint; in the second, the region is empty.
The proof imposes no graph-connectedness assumption.

If the left boundary setoid is discrete, the selection is free for the summed
boundary setoid at either left region and no region. A singleton left support
is enclosed exactly when the distinguished dominant edge is open. This is not
the deterministic `leftSelection`: when the dominant left edge is closed, the
selection region is empty.

Actual disjoint-sum normalized FK projection identifies the left marginal with
its left FK factor. Finite independent-product PMFs factor exact masses on
rectangles. Failure of singleton enclosure therefore has mass equal to the
product of the two closed-coordinate probabilities: the dominant join is closed
precisely when **both** candidates are closed there.

## Normalized shared-latent FK instance

The construction is instantiated on the existing three disconnected one-edge
components at $q=p=1/2$. A shared latent bit chooses free/wired boundary on a
right component, while the left boundary is free and the exterior branches
retain their distinct conventions. Sealed/free normalized FK factorization
proves componentwise interchange under the new open/empty region, and the
shared-latent mixture inherits it exactly.

Each candidate has free-left closed-coordinate mass exactly $1/3$, independently
of the latent regime and the other exterior convention. Consequently both the
component residual and mixed residual are
$$\left(\frac13\right)^2=\frac19.$$
The coefficient-one quantitative estimate therefore holds on the left-open
cylinder:
$$|\mathbb P(\operatorname{first}A)-\mathbb P(\operatorname{second}A)|
 \le\frac19.$$
Global interchange pushforward is exactly the original mixed law, so the raw
interchange defect is zero on every measurable test event. The residual is
also proved nonzero.

## Scope

This is one finite model with one fixed singleton support. The constant residual
$1/9$ does **not** satisfy the vanishing-residual uniqueness criterion. No
asymptotic enclosure, candidate-measure equality, approximate-defect construction,
infinite-volume DLR, source singleton or Theorem 5.1 conclusion follows. The two
full mixed candidate marginals remain distinct. See the general
[quantitative stopped mixture](QUANTITATIVE-STOPPED-MIXTURE.md) and the
[dependent mixed FK model](DEPENDENT-STOPPED-MIXTURE.md).

## Repeated triggers with vanishing residual

The follow-up [RepeatedOpenRegion](REPEATED-OPEN-REGION.md) replaces one trigger
by $n$ independent free one-edge FK components and selects the whole left graph
when any trigger opens. Exact sigma-disjoint factorization and candidate joins
make residual $(1/9)^n$, with zero defect. Arbitrary left-supported cylinder
discrepancies then tend to zero across growing graph types. It still does not
construct fixed-space equality or infinite volume.
