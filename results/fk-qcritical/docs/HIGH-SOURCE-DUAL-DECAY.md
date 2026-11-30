# Exponential decay for every high-source dual

Public module: `FK.HighSourceDualDecay`.

For arbitrary actual `ν ∈ SourceFKMeasures gridDual q r`, with `0 < q < 1`,
`0 < r < 1` and `4(1-r) < 1`, let `dualSourceLaw` denote its genuine
`ProbabilityMeasure.map` under `dualMeasurableEquiv gridCrossEquiv`.
No low-source or crossed-DLR membership is assumed.

The arbitrary-law stochastic upper comparison bounds actual dual connection
and arm events by the complementary Bernoulli law. If `R = 1-r`, positivity
follows from `r < 1`, and `R <= 1/4` implies
`eightBlockRate R = 4067 R^8 <= 4067/4^8 < 1`. The checked eight-block
all-distance theory therefore gives

* `dualSourceLaw(0 connected to x).toReal <= K * rho^(lvl x)`;
* `dualSourceLaw(arm_n).toReal <= K * rho^n`, with squeeze-zero as `n` grows;
* finite real origin susceptibility; and
* explicit majorant `K * ((1+rho)/(1-rho))^2` for that total,
  with `K = eightBlockPrefactor R` and `rho = eightBlockDecay R`.

This is stronger quantitative content than zero nonpercolation alone, but does
not provide normalized finite-region DLR equations. It does not put the dual in
the low primal family or crossed free class, identify high-source laws or tail
trims, prove RSW or Harris/Kesten, or complete Theorems 1.4/1.10/1.11/5.1. See
[the source localization](HIGH-SOURCE-DLR-TRANSPORT.md) and
[eight-block exponent theory](PC-SQUARE-EIGHT-EXPONENT.md).
