# Normalized stopped histories on the projective common space

Public module: `FK.RepeatedOpenStoppedHistory`.

For the actual `RepeatedOpenProjective.commonMeasure`, the finite left prefix
is independent of the latent/right base together with the shifted infinite
future. The theorem `map_commonMeasure_historyRestart` gives an exact product
law: normalized finite history × the unchanged restarted common law.
Consequently, after conditioning on any measurable finite-history event, the
conditional history has its ordinary normalized law and, if that event has
positive mass, `map_restart_cond` restores **exactly** `commonMeasure`.

Conditioning on the positive all-closed residual gives a Dirac prefix and this
exact restart identity. The module does not condition on the null intersection
of all these residuals.

For the event that the first open dominant pair occurs at coordinate `n`, the
exact mass is `(1/9)^n * (8/9)`. Each such event is represented both as a
rectangular finite-history event and as consecutive residual difference.
The normalized history consists of closed point masses before `n` and one
normalized `openPairLaw`. Restarting after coordinate `n` again gives the
original common law on this positive-mass fibre.

The normalized open-pair law is candidate-swap invariant. Hence the actual
finite stopped-history law is too, and the first and second stopped candidate
histories have exactly equal pushforwards. This is finite stopped-history
equality and renewal at the given fixed strata, not an arbitrary adaptive-time
kernel or strong Markov theorem for a more general stopping rule.

There is no conditioning on a null infinite-all-closed branch, no global
pointwise adaptive simulation, no right/exterior or ordered-triple equality,
and no DLR/tail/source uniqueness or Theorem 5.1 conclusion. See
[the projective realization](REPEATED-OPEN-PROJECTIVE.md) and its separate
[left-exterior nonidentification example](PROJECTIVE-EXTERIOR-OBSTRUCTION.md).
