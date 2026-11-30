# Complete finite closed residual with the noncofinal term retained

Public module: `FK.GlobalClosedResidual`, in the long-standing namespace
`FKLimit.JointStoppedKernel.NonexchangeableFinite.TwoEdgeFK.Numeric.GlobalResidual`.

All results concern the explicit finite nonexchangeable two-component FK
product--join coupling. They do not form an infinite-volume, reverse-limit or
uniqueness theorem.

## Exhaustive finite partition

The open full-mask history and the closed full-mask history exhaust the closed
dominant stratum. `selected_histories_noncofinal_partition` adds the actual
noncofinal event and proves that this three-way partition covers every joint
event, with the needed disjointness and exact measure-additivity identity.

For each candidate independently, `pairLaw_mul_historyCond` identifies raw
history-fibre mass times its genuine history conditional with joint mass on the
fibre intersected with the observed event. The same conditional-multiplication
identity is applied separately to the noncofinal event. Thus
`global_raw_residual_first_event` and `global_raw_residual_second_event`
reconstruct every source-event mass from the two complete history terms **plus**
the noncofinal contribution. No mass is renormalized away.

The positive-stage `_event_succ` forms use the proved stability of the two full
masks and their conditionals. They are stationary finite-history formulas, not
reverse-martingale convergence or fixed-stage averaging over an arbitrary
product coupling.

## Exact numerical correction

Both raw closed-stratum interior-open numerators are $1/9$ and both noncofinal
numerators are $5/9$. Since the noncofinal event has mass $5/6$, both candidate
posteriors on that event are $2/3$. The resulting identity is

$$
(4/27)(3/4) + (1/54)0 + (5/6)(2/3) = 2/3.
$$

The final theorems prove that each candidate's retained noncofinal contribution
is strictly positive. This prevents interpreting the selected closed-stratum
agreement as a full-mass or tail argument.

## What remains open

The explicit example has noncofinal mass $5/6$ and two genuinely different
source laws. The new formulas recover those original laws; they do not make them
equal. A general Theorem 5.1 assembly still needs a genuine residual tail law,
positive-cofinality/full-mass mechanism and infinite-volume DLR realization. No
reverse limit, tail triviality, global exchangeability or source uniqueness is
asserted.
