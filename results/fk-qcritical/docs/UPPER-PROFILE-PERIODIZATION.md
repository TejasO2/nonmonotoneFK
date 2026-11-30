# Periodization of the upper path coupling

`FK.UpperProfilePeriodization` constructs a finite-tile random-translation
coupling from the existing upper open-path ordered pair law. It proves a
non-trivial one-sided stationary comparison without pretending to retain the
raw inhomogeneous upper product or to prove a critical-point shift.

## Construction and exact marginals

For a finite additive group $G$ acting on edges $E$, the law enumerates a
uniform translation $g$ and then samples the translated genuine
`OpenPath.upperPathPairLaw`. The lower marginal is exactly the independent
ordinary product at a constant $p$, since that law is invariant under every
coordinate translation. The upper marginal is instead the uniform mixture of
the translated actual upper product laws. Full formulas are proved, not
guessed.

The joint pair is invariant under every further translation, has supportwise
order at every coordinate, and therefore gives real stochastic domination of
the ordinary lower product by the exact averaged upper product for every
increasing finite-tile event. `periodizedOrderedCoupling` packages these two
marginals and an underlying ordered product law.

A non-invariant one-edge rate implies that the unshifted upper product cannot
be stationary, so the averaged upper marginal is an essential change of
model, not an evasion of the literal BBR/FK bridge no-go.

## Strict enhancement at a selected bond

The singleton open event is evaluated exactly: lower probability is $p$ and
the upper probability is the uniform sum of the translated configured upper
parameters. When $0<p<p'<1$, an enhanced edge is selected and every admissible
path is nonempty, the all-closed witness has positive probability at product
rate $p$. This makes the open-path probability below one, hence gives a
strictly increased rate at the selected coordinate and a strict stationary
weighted average in the other upper direction.

If an empty admissible path exists, the path event is certain and the
enhanced upper parameter collapses back to $p$. This is why nonempty paths
are needed; mere possession of an empty list of alternatives would not work.

The construction specializes to genuine periodic square-grid tiles
`ZMod n × ZMod n`, with oriented east/north bonds translated by vertices while
preserving orientation and endpoint incidence. No infinite-volume limit,
percolation probability, activation/deactivation phase shift, general BBR
adapter or `hAG` conclusion is asserted. All nine principal declarations were
independently rebuilt and audit to the standard three axioms.

## Infinite-volume actual-profile stationary phases

`FK.UpperRowPeriodization` now supplies a separate infinite-volume uniform
phase mixture of actual `FK.Phases.upperWeights`, under all grid translations.
See [the upper-row guide](UPPER-ROW-PERIODIZATION.md). Its exact mean decrement
is $p'-k^{-1}\varepsilon$, but this is not a critical-point decrement: the
valid phase conclusions retain $p'<p_c$ and $p_c<p'-\varepsilon$, with the
intermediate range explicitly unresolved. This is a Bernoulli-majorant model,
not phase-averaged FK-law DLR transport.
