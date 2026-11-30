# Finite-level iteration for the two-rate Bernoulli tree

Public module: `FK.AGTree.TwoRateIteration`.

The completed two-rate tree criterion now has an exact finite-level generating-
function formulation. Actual class extinction is the least nonnegative fixed
point of the explicit offspring map, while actual class survival dominates every
survival fixed point bounded above by one. This is not a uniqueness assertion in
a supercritical regime.

## Exact finite-level recursions

Let $b=r_0$ and $s=r_1$. The class offspring counts $(2,2)$ and $(3,1)$ give
$$\Phi(q)_0=(1-b+bq_0)^2(1-s+sq_1)^2,\qquad
\Phi(q)_1=(1-b+bq_0)^3(1-s+sq_1).$$
The probability that a class vertex fails to reach forward level $n$ is exactly
$\Phi^n(0)$. At level zero failure is zero; each extra level applies one step of
the independent two-type recursion.

The root instead has three base and two activation children. Its one-level
extinction recursion is
$$q\mapsto(1-b+bq_0)^3(1-s+sq_1)^2,$$
with the two class extinction values inserted on the right. These finite-level
formulas are actual statements about `Fwd ω` at $n$, not just the infinite-time
interface.

## Limits and extremal fixed points

Level survival is antitone and level extinction monotone. Their limits agree
with the actual infinite forward-cluster survival/extinction probabilities.
The limiting class extinction vector is a fixed point of $\Phi$.

For any coordinatewise nonnegative fixed point $q$ of $\Phi$, monotonicity of
$\Phi$ shows every finite iterate is below $q$. Passing to the level limit gives
`clusterExtinction_isLeast`: actual extinction is the least nonnegative fixed
point. Complementing the survival recursion similarly shows actual class
survival dominates every fixed point $e$ with $e_j\le1$.

The finite-level and infinite-time root equations are also proved. No nonzero
closed-form survival formula, uniqueness of nonzero fixed points, or finite-
level error rate follows; in a supercritical regime the zero-survival vector
may remain another fixed point.

## Scope

Everything concerns the existing explicit independent two-rate Bernoulli tree.
No FK/DLR, grid/planar, threshold-sharpness or numbered paper theorem is proved.
See the preceding [full critical-corner completion](AG-TWO-RATE-CORNER.md).
