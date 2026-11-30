# Explicit quantitative Peierls supercriticality

Public module: `FK.ExplicitPeierls`.

This makes the finite-shell estimate numerical for ordinary square-lattice bond
percolation. It is a scoped high-rate supercritical theorem, not an RSW,
Harris–Kesten or $\operatorname{criticalProb}=1/2$ argument.

## Finite-shell geometric-series subtraction

The module constructs the public finite cluster-shell family for a finite open
origin cluster. Exact independent-site cylinder formulas give each all-closed
shell event its closed probability. The public `BBR.conn2_count` cardinal bound
turns these into a dominated infinite series.

For dimension $d\geq2$, let the shell coefficient be
$D^2=(2d(d+1)+1)^2$ and $r=D^2(1-p)$. Provided $r\geq0$ and $\lVert r\rVert<1$,
the geometric sum is convergent, and the numerical subtraction takes the form

$$p-\frac{r}{(1-r)^2}\le \operatorname{BBR.theta0}(d,p).$$

The proof subtracts this from the exact probability that the origin is open;
it does not simply cite the earlier existential nonzero threshold result.
At $d=2$, the shell coefficient is $169$, and the explicit exhibited rate lies
at distance $1/2704$ from one. The computed positive numerical lower bound at
the chosen site parameter is $564911/608400$.

## Exact site-to-bond transport

`ofReal_theta0_square_le_percolationProb` pushes the BBR site root event through
the already-proved exact two-bond east/north block map. An infinite coarse site
component embeds into the corresponding actual open bond component, so the root
law inequality carries actual probability values, not merely zero versus nonzero.

At the explicit ordinary bond parameter $\sqrt{2703/2704}$, the squareRate
construction recovers the selected BBR site parameter $2703/2704$ exactly.
Therefore

$$\operatorname{ENNReal.ofReal}(564911/608400)
 \le \operatorname{percolationProb}_{\mathbb Z^2}(\text{explicitBondRate}).$$

In particular the root percolation probability is nonzero at that strictly
interior rate, giving $\operatorname{criticalProb}\le\text{explicitBondRate}$.
Ordinary square-grid Burton–Keane then gives almost-sure global exact-one at
the same rate.

## Scope

This is not an optimized critical inequality and neither direction of
$\operatorname{criticalProb}=1/2$ is asserted. The existing $1/4\le p_c$ bound,
critical high-source phase and unique-limits results are not sharpened by numeric
promotion. No RSW, Harris critical nonpercolation, enhanced FK window or source
DLR singleton is claimed.

For the earlier existential construction, see
[the coarse block/site exact-one guide](ORDINARY-EXACT-ONE.md). The new
contribution here is an explicit numerical lower bound and an exhibited high
bond parameter at which it holds.

## Forced-axis tail improvement

The follow-up [PeierlsTail](PEIERLS-TAIL.md) forces an open finite axis, so the
shell union starts only beyond its length. Comparing the exact geometric tail
with the axis mass gives site-root positivity whenever $0\le r<p$ and
$\lVert r\rVert<1$. At dimension two this proves ordinary bond positivity for
site rates above $169/170$ and $p_c\le\sqrt{169/170}$, strictly stronger
than the explicit bound above. It does not claim positivity at that endpoint
or replace any Harris–Kesten input.
