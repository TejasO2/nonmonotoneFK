# Conditional independence and stopped-history likelihood selection

`FK.StoppedSelection` proves a finite obstruction to repairing stopped-frontier
uniqueness simply by imposing conditional independence on the two candidates.
It also gives general normalized-fibre and joint-conditional machinery, and
the exact reweighting hypothesis needed for further work. It is not a
counterexample to DLR uniqueness or Theorem 5.1.

## A real conditionally independent ordered triple

For `(a,b,\eta)` the two candidates are independent given the dominant.
The nonzero joint weights are

| `(1,1,1)` | `(1,0,1)` | `(0,1,1)` | `(0,0,1)` | `(0,0,0)` |
|---|---|---|---|---|
| $1/3$ | $1/6$ | $1/6$ | $1/12$ | $1/4$ |

All other states have weight zero. `weight_eq_dominant_mul_fibres` and
`conditional_independence_integral` prove non-superficial conditional
independence. Given $\eta=1$, each candidate opens independently with rate
$2/3$; given $\eta=0$, both are closed. Both original candidate marginals are
fair, the dominant opens with probability $3/4$, and both order relations are
proved almost surely.

## Genuine stopped conditionals and null fibres

On $\eta=1$, the full region reveals neither candidate; on $\eta=0$, both are
revealed. The open stopped fibre has mass $3/4$, and its conditional open mass
for either candidate is $(1/2)/(3/4)=2/3$. This is proved pointwise and by
evaluating genuine conditional measures, not inferred from the free
full-region marginal.

For either candidate the actual stopped joint conditional expectation has
tower integral $1/2$. Replacing it by the naive free value $1/2$ on the open
fibre instead gives $3/8$. The exact defect is

$$1/2-3/8=1/8.
$$

All six null histories use exactly the zero-measure conditional convention.
The two attained conditionals are genuine probability measures, while null
fibres are never replaced by an arbitrary normalized choice. Conditional
independence therefore fails to restore the intended free conditional law:
selection reweights the fibres.

`historyCond` applies the standard normalized conditional measure on nonempty
finite-mass fibres, and `measure_sum_weighted_historyCond` gives the complete
countable decomposition, including null fibres. Equality on every attained
fibre is enough to compare two event masses.

The separate cofinal criterion
`integral_eq_of_joint_stopped_deviation_tendsto_zero` requires that each stage
is the actual joint conditional expectation for its observable, with
integrability, and that their joint $L^1$ deviation tends to zero. These are
actual unproved-in-general prerequisites, not a repackaged fixed-stage claim.

## Exact required likelihood ratio

If the base open probabilities are $(2/3,1/3)$ and the intended probabilities
are fair $(1/2,1/2)$, a likelihood weight $\ell$ recovers the intended law
exactly when

$$2\ell(1)=\ell(0),$$

provided its normalizer is nonzero (`open_selection_likelihood_ratio_iff`).
Normalization to expectation one selects $(3/4,3/2)$, the respective ratios
$(1/2)/(2/3)$ and $(1/2)/(1/3)$. The actual normalized PMF is constructed and
proved fair by `selectedOpenLaw_eq_fairLaw`. Under a conditionally independent
joint selection, normalization by the open-history mass gives four weights
$1/4$, exactly fair times fair.

This correction is local. `original_marginal_history_mixture_iff` shows that a
two-history average with values $1/2$ and zero reaches the original total open
mass $1/2$ only with mixture weights $(1,0)$. The actual stopped mixture
weights $(3/4,1/4)$ instead give $3/8$. Global history weighting remains an
independent missing hypothesis, not something automatically solved by the
likelihood-corrected fibres.

## Verification and scope

All 68 declarations were freshly rebuilt with Lean 4.35/default heartbeats,
one axiom report each, using only `propext`, `Classical.choice`, and
`Quot.sound`. No DLR classes, enhanced phase, infinite-volume coupling,
cofinal convergence or general Theorem 5.1 follow from the example alone.
