# Eight-block exponential decay and finite susceptibility

Public module: `FK.PcSquareEightExponent`, declarations under
`SquareEightExponent`.

Write `r = 4067 p^8`, `rho = r^(1/8)`, and `K = max(1, 4p/r)`. The genuine
eight-block estimate and antitonicity of `armEvent` give, for every positive
distance `n`,

    P(Arm_n) <= 4p * r^floor((n-1)/8).

At `r < 1` and positive `p`, writing `n = 8k + (j+1)` with `j < 8` yields the
all-distance bound `P(Arm_n).toReal <= K rho^n`; distance zero is handled by
the maximum in `K`. The proof uses the checked identity `rho^8 = r` and does
not invoke the six-block bound.

An actual open origin-to-`x` path, in diamond level `lvl x`, belongs to the arm
at that level because every unit grid step changes the level by at most one.
Consequently point-to-point mass is bounded by `K rho^(lvl x)`. The exact
identity `sum_{z in Z} rho^|z| = (1+rho)/(1-rho)` and its product over two
coordinates give finite real point-to-point susceptibility, with explicit
majorant `K * ((1+rho)/(1-rho))^2` (written as a product of two sums in Lean).
No higher cluster-moment or expectation identity is asserted.

For every actual `SourceFKMeasures` member, the same conclusions hold in the
strict window `4067 * upperRateNN(q,p)^8 < 1`. They use the established
stochastic upper comparison for `q != 1` and the exact `q = 1` Bernoulli
identification. This is not a new DLR singleton or uniqueness theorem.
At `q = 1/2, p = 1769/8231`, the upper rate is `1769/5000`; the eight-block
hypothesis holds while the preceding six-block hypothesis fails, supplying a
nonvacuous new source-FK summability instance.

The threshold remains strict. There is no endpoint, critical value, sharp
correlation length, prefactor uniform near zero, RSW, enhanced phase, or
Harris/Kesten conclusion. See [PcSquareEight](PC-SQUARE-EIGHT.md) and
[the six-block analogue](PC-SQUARE-SIX-EXPONENT.md).
