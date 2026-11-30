# Nine-block exponential decay and finite susceptibility

Public module: `FK.PcSquareNineExponent`, under `SquareNineExponent`.

For `r = 11025 p^9`, `rho = r^(1/9)` and `K = max(1, 4p/r)`, the genuine
nine-block estimate and arm antitonicity give

    P(Arm_n) <= 4p * r^floor((n-1)/9)       (n >= 1).

The decomposition `n = 9k + (j+1)` with `j < 9` and the checked identity
`rho^9 = r` give the all-distance real bound `P(Arm_n).toReal <= K rho^n`.
Distance zero is covered by `K >= 1`. No uniform-in-small-`p` prefactor is
claimed.

An open origin-to-`x` path belongs to `armEvent (lvl x)` because unit grid steps
change the diamond level by at most one. Thus point-to-point mass is bounded by
`K rho^(lvl x)`. The exact two-sided geometric series and its product over two
lattice coordinates give finite real connection susceptibility with explicit
majorant `K * ((1+rho)/(1-rho))^2`. This is not a higher cluster moment or a
sharp correlation length.

Every actual `SourceFKMeasures` member inherits the same pointwise, summability
and closed-form bounds in the strict window
`11025 * upperRateNN(q,p)^9 < 1`, using the existing stochastic upper
comparison for `q != 1` and exact Bernoulli identification at `q = 1`. This is
not a new DLR singleton mechanism. At `q = 1/2, p = 711/3289`, the upper rate
is exactly `711/2000`; the new test holds while the eight-block test fails,
and every actual source law has summable origin connection probabilities.

No endpoint, ten-block kernel certificate, new critical-point lower bound,
critical identity, RSW, enhanced phase or numbered main theorem is asserted.
The evaluator-only depth-10 experiment is not part of this result. See
[PcSquareNine](PC-SQUARE-NINE.md) and [the eight-block version](PC-SQUARE-EIGHT-EXPONENT.md).
