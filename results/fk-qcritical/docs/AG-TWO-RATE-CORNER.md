# The full-activation corner and complete two-rate tree criterion

Public module: `FK.AGTree.TwoRateCorner`.

The existing two-rate critical theorem for the reduced-word tree left the single
critical parameter $(b,s)=(0,1)$ undecided. This module proves that the actual
open-percolation event has probability **one** there and upgrades the criterion
to an exact positive-probability characterization on the entire parameter square.

## An almost-sure activation ray

At activation rate $s=1$, `law_coord` makes each activation edge open almost
surely. The edge type is countable, so a countable almost-everywhere
intersection opens **all** activation edges simultaneously; this does not use
an unsupported coordinatewise limit of probabilities.

Choose the two distinct activation letters `Sum.inr 0` and `Sum.inr 1`. Their
alternating words are reduced, so `activationVertex n` really describes the
length-$n$ prefix of a ray. `chainOpen_activationWord` proves by induction that
the prefix is `ChainOpen` from the root whenever all activation edges are open.
Those prefixes establish `Cluster ω V.root` at every depth, and the existing
`cluster_infinite` interface gives actual `Perc`.

Thus `percolation_one_of_activation_one` proves, for **every base rate**,
$$s=1\quad\Longrightarrow\quad \Pr(\mathrm{Perc})=1.$$
In particular `percolation_at_degenerate_corner` gives probability one at
$(b,s)=(0,1)$, not merely a positive lower bound.

## Complete criterion

Combining the new endpoint with the public subcritical, supercritical and
positive-base critical results proves
$$
0<\Pr(\mathrm{Perc})
\iff D>1\ \text{or}\ (D=1\text{ and }b=0),
\qquad D=2b+s+4bs.
$$
In unit-interval parameters the second disjunct is exactly $(0,1)$; on every
other point of the critical curve the probability is zero. The package exports
`two_rate_criterion_complete` and `percolation_pos_iff_two_rate`.

## Scope

This completes the criterion for the **explicit Bernoulli two-rate tree model**.
The enhanced-versus-base strict shift was already proved; this module removes
only its critical endpoint exception. It supplies no new general strict shift,
positive-density `hAG`, FK/DLR statement, lattice result, or proof of Theorem
1.4/1.10/1.11/5.1, and does not solve Harris–Kesten $p_c=1/2$.
See [the original two-rate critical curve](AG-TWO-RATE-CRITICAL.md) for the
branching recursion and the strict shift.

## Finite-level generating iteration

The follow-up [TwoRateIteration](AG-TWO-RATE-ITERATION.md) proves exact finite-
level class and root recursions. Finite class extinctions are the iterates of the
two-type generating map from zero, monotone to actual infinite-time extinction,
which is its least nonnegative fixed point. Actual class survival is greatest
among survival fixed points bounded by one; there is no supercritical uniqueness
or closed-form nonzero survival formula claimed.
