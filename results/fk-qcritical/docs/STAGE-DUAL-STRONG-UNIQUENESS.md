# Dual-stage strong uniqueness and crossed source geometry

Public module: `FK.StageDualStrongUniqueness`.

This completes strong uniqueness on the actual `StageDualLimits` exhaustion at
`q=1`, identifies the primal Bernoulli limit, and develops the edge-relabel/source
geometry needed for the separate `q<1` source bridge. The general `q<1`
strong-DLR assertion is not completed.

## Ordinary dual line and primal limit

`stageDual_fkLimitMeasures_q_one` and `stageDual_fkFamily_q_one` prove that the
actual exterior-wired dual stage FKLimitMeasures and full FKFamily classes are
singleton for every `p≤1`. `map_bernoulliConst_dualParameter_q_one_cfgDual`
identifies the complemented dual Bernoulli law with primal Bernoulli-`p`, so
`stage_free_primal_limit_q_one` identifies every convergent arbitrary-exterior
free-primal limit at `0<p<1` without a remaining dual-uniqueness hypothesis.

`stageDual_fkFamily_q_one_nonpercolating_of_three_quarters_lt` additionally uses
ordinary first-moment subcriticality. For `3/4<p<1`, the singleton dual law has
almost-sure `GlobalAtMostOne`/nonpercolation from its actual dual rate
`1-p<1/4`.

## Real nesting and crossed source compatibility

`stageDualNested` and `stageDualGrowingFamily` construct genuine growing boxes
with exact source/target-compatible cell-centre injections, not merely nested
carriers. `CrossStarContained` asks whether all ambient crossed dual edges at a
cell belong to its stage. `crossStarContained_iff_isInterior` proves this is
precisely interior-cell membership. Exterior wiring supplies the corresponding
`CrossSourceBoundaryClass` and external support.

The generic `EdgeRelabel` layer transports finite boxes, gluing, normalized FK
finite-volume measures, exhaustions, nested/growing families, weak limits,
Bernoulli products and stochastic domination. It also proves round trips and
injectivity of pushforwards along global edge equivalences.

`stageDualCrossData` is the actual cell-centre `SimpleGraphBoxData` after
`gridCrossEquiv`, with literal endpoint formulas, nesting compatibility and
external support. Nothing uses the inconsistent unsigned rotation convention.

## `q<1` source/subcritical assembly

For a `CrossSourceBoundaryClass` schedule and a prime-subcritical majorant,
`mem_dlr_stageDualCross_of_subcritical_prime` constructs DLR membership of the
crossed limit in the canonical geometric free class. The ordinary finite prime
comparison is transported through the exact edge equivalence, and global
at-most-one follows internally. Standard weak-limit inequalities are not
assumed.

`StageDualSourceFKLimitMeasures` deliberately restricts to these source
schedules. A singleton canonical crossed free-DLR class gives source-limit
uniqueness, and `eq_map_of_unique_dual_stage_source_generalExterior` supplies
the source-compatible arbitrary-exterior bridge. The combined theorem retains
precisely

```text
DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free ... = {νd₀}
```

as its remaining premise.

## What remains open

The canonical crossed free-DLR singleton is now supplied for prime-subcritical
`q<1` parameters by [the subsequent construction](CROSSED-FREE-DLR-UNIQUENESS.md). The
closed-boundary/fixed-exhaustion obstruction means nonpercolation alone cannot
remove it. The smaller source-limit class is not equated with all arbitrary
boundary weak limits, and there is no general `q≠1` strong-uniqueness, enhanced
phase or completed Theorem 1.11 claim. Ordinary-lattice `SourceTheorem19` is
not silently applied to non-induced changing-face boxes; all needed transport
is explicit.

The enhanced supercritical phase and the full `q<1` Theorem 1.11 outside that
proved prime-subcritical window remain open; this module's `q=1` conclusions and
that proof are not interchangeable.
