# High-source normalized frontier collisions and exterior fibres

Public module: `FK.HighSourceFrontierCollision`.

Assume `0 < q < 1`, interior `p` with ordinary `pc < p`, and `4(1-p) < 1`.
Every actual square-grid source-FK law has, for every finite vertex set `s`,

* the ordinary Bernoulli product-arm lower bound for `JointInfinite s`;
* strictly positive `JointInfinite s`, hence a nonnull conditioning normalizer;
* the same product lower bound for `PairwiseConnected s`, which is positive;
* `μ(JointInfinite s ∩ PairwiseConnected s) = μ(JointInfinite s)`; and
* on the genuine normalized conditional `μ[|JointInfinite s]`,
  `PairwiseConnected s` has both ENNReal and real probability exactly one.

The bounds come from the actual lower Bernoulli comparison, ordinary FKG and
root positivity, followed by the proved exact-one phase. No independence of
arms is assumed under the source law. The empty root set is handled directly;
no null event is conditioned on.

The `HighSourceExteriorFibre` section gives, on every finite induced region,
almost-everywhere exterior at-most-one for the actual exterior-component graph.
Every compatible source convention's partition therefore agrees with
`sourceComponents` on almost every exterior fibre, and its actual normalized
conditional `ProbabilityMeasure` is the canonical exterior-component FK law.
This uses the real fixed-region DLR equation and full positive support of finite
FK interior configurations, not a selected source law or external uniqueness
hypothesis.

These results do not identify two different source laws, exterior-tail trims,
or adaptive common posterior limits. Identical conditional FK conditionals still
integrate against possibly different exterior marginals, so they do not yield a
tail or singleton theorem by themselves. There is no completed strong high-source
uniqueness, crossed dual-DLR transport, Theorem 1.10/1.11/5.1, RSW or Harris–Kesten
claim. Compare [HighParameterSourceFamily](HIGH-PARAMETER-SOURCE-FAMILY.md) and
[HighSourceDLRTransport](HIGH-SOURCE-DLR-TRANSPORT.md).
