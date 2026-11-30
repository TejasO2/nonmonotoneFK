# Source-DLR and subcritical cluster consequences

Public module: `FK.SourceClusterConsequences`.

This applies the fixed-clump three-cluster and existing exactly-two exclusion
to genuine source-FK/DLR laws without asserting dynamics from DLR or
quasi-transitivity. It also makes the strict ordinary subcritical source
uniqueness window non-vacuous and constructs at-most-one conclusions for the
whole source family.

## Dynamic hypotheses kept separate

An all-finite-region source-DLR law supplies actual finite-pattern insertion
tolerance. That alone rules out an almost-sure exactly-two **phase**, not mass
zero of the exactly-two event. Translation invariance on the square grid then
supplies fixed-clump three-cluster nullity, with no ergodicity requirement.

An additional genuinely ergodic graph automorphism supplies zero exactly-two
mass. The resulting source-DLR `ae_globalAtMostOne` holds at `0<q` and `0<p<1`
when those separate inputs are supplied. There is no general theorem that DLR
source laws are translation invariant or ergodic.

## Actual strict subcritical source window

For `upperRateNN q p < criticalProb G o`, every member of the total source-FK
family has almost-sure `GlobalAtMostOne`, from the proved singleton and
nonpercolation of `SourceTheorem19`. Weak-limit specialization is included and
does not require a dynamical hypothesis.

The constructive theorem `exists_sourceFK_globalAtMostOne_window` proves this
window is nonempty on every connected locally finite countable graph with
vertex degree bounded by positive `d`: for every `q>0` there is `0<p₀<1` such
that for every `0<p<p₀` one has

- `SourceFKMeasures hq hp = {μ}`;
- that unique law belongs to `SourceWeakLimits`;
- `GlobalAtMostOne` almost surely under it.

The proof uses the first-moment `PcPos` bound for both the ordinary and primed
rates and invokes `sourceWeakLimits_nonempty`. The square-grid specialization
uses its genuine degree-four bound and covers `q≠1` as well as `q=1`.

## Scope

The strict subcritical conclusion follows from nonpercolation; it is not a
supercritical or enhanced-window uniqueness theorem. General `q≠1`
translation/ergodicity results are not provided. Full count constancy is
covered separately by the classical Bernoulli Burton–Keane assembly, not by
these source-DLR corollaries alone.
