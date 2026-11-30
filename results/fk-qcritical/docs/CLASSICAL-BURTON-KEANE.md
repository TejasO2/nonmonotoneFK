# Classical Burton–Keane cluster-count assembly

Public module: `FK.ClassicalBurtonKeane`, namespace
`FK.BurtonKeane.CountAssembly`.

This completes the deterministic and measure-theoretic Burton–Keane assembly
for the actual extended natural-number infinite-cluster count.

## Exact count/event equivalences

Finite separated-root lists prove

- `TwoInfiniteClusters` iff `AtLeastInfiniteClusters 2`;
- `ThreeInfiniteClusters` iff `AtLeastInfiniteClusters 3`;
- `ExactlyTwoInfiniteClusters` iff `infiniteClusterCount = 2`;
- `GlobalAtMostOne` iff `infiniteClusterCount ≤ 1`.

Consequently nullity of exactly-two and three-cluster events implies nullity of
at-least-two, hence almost-sure at-most-one. This implication itself needs no
ergodicity or count constancy.

## Ergodic full-count and square-grid classes

With one actual ergodic automorphism and insertion tolerance, the existing
exactly-two exclusion combines with the fixed-clump three-cluster exclusion to
prove `GlobalAtMostOne` almost surely. Combining at-most-one with the previously
proved almost-sure constancy of the full count gives a deterministic constant
`κ = 0` or `κ = 1`.

For square-grid probability measures the precise class is finite-pattern
insertion tolerance, invariance under every lattice translation, and ergodicity
of one graph automorphism. Translation invariance alone is not claimed to be
sufficient for at-most-one.

The actual Bernoulli bond law discharges all three inputs: interior-rate product
insertion tolerance, invariance under every grid translation and east-shift
ergodicity. For every `0 < p < 1`,
`ae_globalAtMostOne_percolation` proves a.s. at-most-one infinite open cluster
on $\mathbb Z^2$, and `exists_infiniteClusterCount_zero_or_one_percolation`
proves a.s. constant full count in `{0,1}`.

## Scope

This is classical Burton–Keane for interior Bernoulli percolation and the stated
ergodic square-grid class. It does not decide which of `0` or `1` occurs in a
particular phase or deterministic endpoints `p=0,1`. Separate
[source-DLR and subcritical windows](SOURCE-CLUSTER-CONSEQUENCES.md) cover other
measure classes, including `q≠1`; enhanced/supercritical source phases, general
dynamics and planar arguments remain separate.
