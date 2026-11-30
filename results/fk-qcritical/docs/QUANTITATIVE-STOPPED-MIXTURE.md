# Quantitative stopped interchange and nonmonotone convergence

Public module: `FK.QuantitativeStoppedMixture`.

This module turns adaptive interchange into a direct fixed-stage estimate:
candidate-cylinder disagreement costs no more than nonenclosure plus the
interchange defect. Under exact interchange the coefficient of nonenclosure is
one. Convergence requires no monotonicity or pointwise-cofinal selection, but
still needs vanishing residual mass and, in the approximate version, vanishing
interchange defect.

## Good-event identity and residual estimate

For a probability law $\gamma$ on `(first, second, dominant)`, let a region
$R$ be read from the dominant coordinate and let $A$ depend on finite support
$S$. The event
$$C(S,R)=\{z\mid S\subseteq R(z_{dominant})\}$$
is measurable and preserved by `adaptiveSwap R`. On this event, the second
candidate event pulls back exactly to the first candidate event under that
swap.

Consequently the two enclosed masses are equal after an exact
measure-preserving swap. Off the enclosure event, the absolute difference is
bounded by $\gamma(C^c)$, giving
$$|\gamma(\operatorname{first}A)-\gamma(\operatorname{second}A)|
 \le \gamma(C^c).$$
More generally, without exact invariance,
$$|\gamma(\operatorname{first}A)-\gamma(\operatorname{second}A)|
 \le \gamma(C^c)+|\gamma(B)-((\operatorname{adaptiveSwap}\,R)_*\gamma)(B)|,$$
where $B=\operatorname{second}A\cap C$. A uniform total-variation bound
$\varepsilon$ for this defect therefore gives residual plus $\varepsilon$.

The one-bit Dirac example with first open, second closed and empty selection has
both discrepancy and residual equal to one, so coefficient one is sharp.

## Nonmonotone candidate equality

For a fixed cylinder, residual mass tending to zero and uniform defect tending
to zero imply equal first and second masses. The same conclusion holds for the
two exact original candidate marginals. If this residual condition holds for
**every** finite support, the two candidate `ProbabilityMeasure`s are equal.

There is no nesting assumption on the sequence of selected regions and no
reverse-martingale limit step. Exact interchange is the defect-zero special
case. Conversely, these analytical hypotheses remain substantial: the module
does not derive residual convergence from nonpercolation or from merely naming
a family of regions.

For finite shared-latent PMF mixtures, the previously proved componentwise
interchange supplies the same mixed residual bound and mixed-marginal equality
criterion. Conditional independence and full-source exchangeability are not
assumed; componentwise invariance still is.

## Scope

This advances the analytic target for Theorem 5.1 by replacing a qualitative
monotone wrapper with a quantitative nonmonotone/approximate criterion. It does
not construct an arbitrary-dominant FK realization, sealed/free regions with
residual tending to zero, approximate-defect estimates, infinite-volume DLR,
source singleton, phase window or critical threshold. No approximate-mixture
extension or numbered paper theorem is claimed. See the underlying
[dependent stopped mixture](DEPENDENT-STOPPED-MIXTURE.md) and
[stopped FK assembly](STOPPED-FK-ASSEMBLY.md).

## A genuine FK region residual: exactly 1/9

The follow-up [OpenRegion](OPEN-REGION.md) instantiates the residual calculation
on the shared-latent three-component normalized FK model with a whole-left/empty
region selected by the dominant left edge. The region is sealed/free, exact
component and mixed interchange hold, and the singleton nonenclosure mass is
$(1/3)^2=1/9$. This is a real nonzero example with zero interchange defect, not
a vanishing-residual uniqueness construction.

## Approximate shared-latent interchange now supplied

The previous “No approximate-mixture extension” boundary is removed by
[ApproximateStoppedMixture](APPROXIMATE-STOPPED-MIXTURE.md). Actual weighted
component defects and PMF.map_bind give residual plus latent-weighted-TV-error.
Nonuniform-in-latent pointwise defects are enough by dominated convergence, and a
fair Dirac example attains the exact bound with zero nonenclosure and total error
$1/2$. Normalized FK approximate realization and model-dependent residuals remain
open.
