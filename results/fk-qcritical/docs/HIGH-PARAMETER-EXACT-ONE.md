# High-rate primal FK exact-one phase on the square grid

Public module: `FK.HighParameterExactOne`.

This proves a genuine almost-sure exact-one phase for **every** measure in the
public square-grid `SourceFKMeasures` family, under explicit high-rate parameter
conditions. The family includes arbitrary-exhaustion source weak limits and all
compatible source-DLR branches. It does not prove that this family is a
singleton, and it is not the complete enhanced-window Theorem 1.11.

## Parameter range and lower comparison

Fix nonnegative real parameters with

$$0 < q < 1, \qquad 0 < p < 1, \qquad
\operatorname{criticalProb}(\mathbb Z^2,0) < p, \qquad 4(1-p)<1.$$

`bernoulliConst_dominatedBy_sourceFKMeasure_q_lt_one` specializes source
Proposition 4.2 to empty star and cycle device families. The lower enhanced
parameters therefore reduce to ordinary homogeneous Bernoulli-$p$. This is an
actual lower stochastic domination theorem for every source FK law on any
connected locally finite graph carrying the required source model, not a source
law existence or singleton assertion.

The first condition puts the lower Bernoulli law above its **actual** ordinary
root critical probability, giving full probability that an infinite primal open
component exists. No exact value of that critical probability is assumed.

## Completed dual-to-primal cluster argument

The complementary dual product law is Bernoulli $1-p$. The condition
$4(1-p)<1$ is the explicit first-moment bound giving zero root percolation.
Connectedness transfers this to all roots, hence zero probability of an infinite
open dual component.

`dualNonpercolationForcesPrimalAtMostOne_grid` feeds the completed
`SignedGridGlobalUniqueness.globalAtMostOne_of_dualNonpercolation` into the
planar measure assembly. There is no residual all-rectangle construction or
rotation-family premise. Together with lower-product existence, this establishes
`ae_exactlyOneInfiniteCluster_of_supercritical_complement_first_moment`:
almost surely there is exactly one infinite primal open cluster.

The companion theorem
`ae_infiniteClusterCount_eq_one_of_supercritical_complement_first_moment`
states the same conclusion for `infiniteClusterCount`: it equals $1$ almost
surely. These are almost-sure, not pathwise, assertions.

## Nonvacuity and precise boundary

`exists_supercritical_complement_first_moment_rate` constructs a real interior
`p` greater than both the actual ordinary root threshold and $3/4$. It uses only
the already-proved strict bound $\operatorname{criticalProb}<1$ from the coarse
block/site embedding, never the unproved threshold equality $p_c=1/2$.

`exists_sourceFKMeasure_exactlyOne_q_lt_one` supplies a genuine source FK law in
this phase for every $0<q<1$, using nonempty source weak-limit existence.
`exists_sourceFKMeasure_exactlyOne_q_oneHalf` specializes this to $q=1/2$ with
no outer mathematical hypothesis. These existence statements demonstrate that
the parameter and measure assumptions are not vacuous; they do not collapse the
family to one law.

The module does **not** prove:

- source-FK or general DLR singleton/strong uniqueness;
- the general enhanced AG comparison or Theorems 1.4/1.10;
- the ordinary threshold value $p_c=1/2$ or any improved threshold bound;
- an application at $q\geq1$, arbitrary common-dominant uniqueness, or a
  source-wide exact-one conclusion outside the displayed high-rate window;
- the full positive-width supercritical Theorem 1.11, whose duality,
  unique-measure and enhanced-window obligations remain.

For the separate ordinary Bernoulli exact-one theorem, see
[the coarse block/site guide](ORDINARY-EXACT-ONE.md). The geometric input is
[all-rectangle global primal uniqueness](SIGNED-GRID-GLOBAL-UNIQUENESS.md).

## Existence separated from uniqueness

The later [GeneralSourceHighWindow](GENERAL-SOURCE-HIGH-WINDOW.md) makes the
role of `criticalProb < p` above explicit: it is needed only by the lower
Bernoulli product to force cluster **existence**. Dualizing the same lower
comparison gives every source dual a `Ber(1-p)` majorant, hence primal
at-most-one throughout the complementary first-moment window without the
primal critical premise. Exact-one in the original combined window is unchanged;
no zero/one branch is decided outside it.
