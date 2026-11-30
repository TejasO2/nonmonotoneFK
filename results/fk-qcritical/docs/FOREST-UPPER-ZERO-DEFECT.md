# Exact zero adaptive-frontier defect on forests

Public module: `FK.ForestUpperZeroDefect`.

This proves zero defect for a literal positive-parameter prime Bernoulli upper
law on acyclic graphs. It is a direct region-fibre computation, not another
conditional unit-total criterion. Cyclic graphs and the inhomogeneous enhanced
cactus product remain outside its scope.

## Free finite-region factors are prime products

For a countable locally finite acyclic graph $G$, every finite vertex region
embeds a labelled forest. The existing empty-cutset certificate proves this
region geometry, so the exact finite forest FK/Bernoulli theorem gives

$$\operatorname{regionFreeMeasure}(s)
 = \prod_{e\in s}\operatorname{bernoulli}(p'_e),$$

with $p'_e=p/(p+q(1-p))$ at interior $0<q$, $0<p<1$. This identity works in
both $q$ regimes; it does not assume $q=1$ or replace a cyclic graph with a
proxy model.

For every finite base $T$ and region $s$ containing $T$, exact interior/
exterior product splitting identifies the corresponding frontier/full-interior
factor product with the actual probability that the random region is $s$.
When $T$ is not contained in $s$, both sides vanish from `subset_region`.
The resulting key statement, for the literal prime Bernoulli law $\rho$, is

$$\operatorname{stratumTerm}(\rho,T,s)
 = \rho\{\omega\mid \operatorname{region}(\omega,T)=s\}.$$

## Unit totals and zero defect

Almost-sure nonpercolation of $\rho$ makes every finite region almost surely
finite on every finite base. These disjoint region strata exhaust probability
one. Summing the pointwise equality therefore yields
`HasUnitStratumTotals_primeLaw`: the literal prime product has total full
stratum mass one at every finite base.

The new adaptive-frontier total defect is defined as one minus that real total,
so `totalDefect_primeLaw_eq_zero` proves it is really zero. This input is not
carried by assumption. The only probabilistic hypothesis is actual
nonpercolation of the prime product itself. DLR membership of $\rho$ at
arbitrary exterior boundaries is not required.

## Connection to actual source-FK measures and nonvacuity

At $q<1$, `primeLaw_eq_globalBernoulli_upperRate_q_lt_one` identifies the
literal prime product with the public ordinary upper-rate product. The public
q<1 upper comparison then gives domination of **every** actual source-FK law,
not a mere independent-product comparison.

On the infinite reduced-word tree, set $q=1/2$ and $p=1/8$. Then

$$p'=\frac{(1/8)}{(1/8)+(1/2)(7/8)}=\frac29<\frac14.$$

The established exact tree threshold proves this prime product nonpercolating.
`UltraExample.totalDefect_zero` and `UltraExample.unitTotals` therefore give the
strict-interior $q<1$ zero-defect mechanism. `exists_sourceFK_dominating_pair`
also constructs a genuine source weak limit from actual source compactness and
proves membership/domination for the same prime law at those parameters.

This is **not** the positive-$q<1$ enhanced cyclic-cactus identity, a general
source-FK singleton, an arbitrary-dominant replacement, general Theorem 5.1, or
an amplification of the underlying ordinary tree critical value. The limiting
ingredient is precisely that finite free FK no longer equals prime Bernoulli
once an ambient cycle is allowed. For the general defect bound it enables, see
[the adaptive-frontier guide](ADAPTIVE-FRONTIER-DEFECT.md).
