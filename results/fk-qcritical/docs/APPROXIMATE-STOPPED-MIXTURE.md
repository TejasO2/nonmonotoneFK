# Approximate stopped interchange through shared-latent mixtures

Public module: `FK.ApproximateStoppedMixture`.

This module fills the explicit “No approximate-mixture extension” gap in the
quantitative stopped package. Component interchange defects are averaged with
their latent weights, and progressive pointwise defects suffice under dominated
convergence; a latent-uniform rate is not needed.

## Real mass expansion and weighted TV estimate

For a PMF latent law $\tau$, real `bind` mass expands as
$$(\tau\mathbin{\mathrm{bind}}L)(B)
 =\sum_i\tau_i(L_i B)$$
in real form. Absolutely summable weighted errors therefore satisfy a triangle
inequality between any two mixtures. Comparing a mixed PMF with its pushforward
under a measurable $\sigma$, using `PMF.map_bind`, gives
$$|\gamma(B)-((\sigma_*\gamma)B)|
 \le\sum_i\tau_i\delta_i,$$
provided each displayed component defect is at most $\delta_i$ and their latent
weighted sum converges.

Applying this to the actual `adaptiveSwap` and existing quantitative stopped
split yields
$$|\gamma(\operatorname{first}A)-\gamma(\operatorname{second}A)|
 \le\gamma(\text{nonenclosure})+\sum_i\tau_i\delta_i.$$
No candidate independence or exact component invariance is required. Mixed
marginals agree if residual vanishes for every finite support and weighted
interchange defects tend to zero. If $0\le\delta_{n,i}\le1$ and
$\delta_{n,i}\to0$ in each latent fibre $i$, dominated convergence with the
fixed PMF weights supplies the required weighted-defect limit without any
uniform-in-$i$ rate.

## Sharp fixed-stage example

A fair latent PMF controls two one-bit Dirac fibres. The good fibre is
identically all open and exactly invariant under the full one-bit swap. The
defective visible later is an open/closed test point where the full swap is
full candidate exchange and genuinely changes the law. The defective fibre is
bounded by total variation one.

For the single open cylinder, mixed first and second masses are $1$ and $1/2$,
and full support is always enclosed, so nonenclosure is zero. Discrepancy,
weighted defect and the complete residual-plus-weighted-defect bound all equal
exactly $1/2$. The latent weighting therefore strictly improves the worst-fibre
bound 1 and the estimating coincidence is attained, certifying sharpness.

## Scope

The candidate-equality theorem still requires residual convergence and component
interchange defect bounds; it does not create them from nonpercolation. It also
does not construct normalized FK approximations, an arbitrary dominant, source
singleton, infinite-volume DLR uniqueness or Theorem 5.1. The sharp example is an
analytic stopped-interchange example, not a normalized FK realization. See the
[exact residual theorem](QUANTITATIVE-STOPPED-MIXTURE.md).
