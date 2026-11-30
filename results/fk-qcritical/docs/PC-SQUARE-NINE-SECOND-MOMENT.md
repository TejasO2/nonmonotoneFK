# The second raw open-cluster moment

Public module: `FK.PcSquareNineSecondMoment`, under `SquareNineSecondMoment`.

`gridOriginCluster` is the actual set of vertices openly connected to the origin.
`gridOriginClusterSize` is its `Measure.count` cardinality, so an infinite cluster
has cardinality infinity, not a suppressed finite-cardinality value. The actual
second raw moment is the ENNReal integral of this cardinality squared.

Countable Tonelli proves exactly

    sum_{x,y} μ(gridConnectionEvent x ∩ gridConnectionEvent y)
      = gridExpectedSecondClusterSize μ,

including infinite cluster cardinalities. The real ordered-pair series and the
extended moment are also linked directly, so summability of the ordered-pair mass
forces the raw second moment to be finite.

For intersection monotonicity alone (no independence or FKG), probabilities obey
`P(A∩B) <= sqrt(P(A)P(B))`. Taking the square root of the product of two
nine-block one-point bounds yields the ordered-pair estimate

    K * sigma^(lvl x) * sigma^(lvl y),   sigma = sqrt(nineBlockDecay).

The exact double-lattice sum is `K * ((1+sigma)/(1-sigma))^4`. This gives
actual pair summability, closed-form real bounds, real conversion, extended-
nonnegativity bounds, and finiteness of the raw second cluster moment.

For every actual square-grid source-FK member, the same results hold in the strict
window `11025 * upperRateNN(q,p)^9 < 1`, using the previously proved literal
Bernoulli comparison. At `q=1/2, p=711/3289`, the explicit instance includes pair
summability and finite second cluster moment for every actual source law. There
is no new source-uniqueness mechanism.

This is a second moment only, not higher moments, an endpoint or sharp correlation
length, a critical-value theorem, RSW, enhanced phase, or Harris/Kesten claim.
See [PcSquareNineExponent](PC-SQUARE-NINE-EXPONENT.md).
