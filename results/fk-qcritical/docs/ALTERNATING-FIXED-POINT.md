# Alternating-tree finite iteration and complete survival fixed points

Public module: `FK.AlternatingFixedPoint`.

The alternating independent reference tree now has exact finite-level generating
iterates and a complete classification of every unit-square survival fixed point.
This selects the actual infinite-cluster vector among all solutions of the
recursion, rather than merely establishing that a nonzero solution exists.

## Exact finite-level and extremal fixed points

Class zero has two class-one children and class one three class-zero children,
so survival satisfies $x=1-(1-sy)^2$ and $y=1-(1-px)^3$.
Failure probabilities satisfy the two-type offspring generating map obtained by
complementation. Induction on the actual forward-level events proves
$$Q_{n+1}=\Phi(Q_n),\qquad Q_0=0,$$
and root recursion uses three class-zero children. Level survival is antitone,
failure monotone, and both converge to the actual `AltCluster` probabilities.

Every nonnegative failure fixed point bounds the finite-level failures by an
inductive monotonicity argument. Hence actual extinction is the least nonnegative
fixed point. Complementing gives greatest actual survival among fixed points
bounded by one. The actual survival vector is itself a fixed point, and the root
infinite-time equation uses the same three-child recursion.

## Strict convexity and complete classification

Eliminating the class-one failure coordinate gives
$$F(t)=(1-s+s(1-p+pt)^3)^2.$$
For $0<p,s\le1$, affine cubic and square maps are strictly convex and strictly
increasing on the nonnegative line. Their composition is strictly convex with the
appropriate images retained in its domain. Moreover $F(1)=1$.

Suppose $x<y<1$ are two fixed points. Strict convexity on the chord from $x$ to
$1$ gives
$$y=F(y)<\left(\frac{1-y}{1-x}\right)F(x)+\frac{y-x}{1-x}F(1)=y,$$
a contradiction. Hence there is only one scalar fixed point below one.

A nonzero survival fixed point is positive in both coordinates, because each
recursion makes one zero coordinate force the other to vanish. The already proved
critical/subcritical zero-solution theorem therefore forces $6ps>1$. There the
actual failure coordinates are strictly less than one by positivity at every
fixed vertex, and the scalar uniqueness identifies every unit-square extinction
fixed point with the actual one.

Consequently
$$
S_r:=\{e\in[0,1]^2\mid \operatorname{survivalStep}_r(e)=e\}
 =\{0,\operatorname{clusterSurvival}_r\}.
$$
In the known supercritical range they are distinct; for $6ps\leq1$ the actual
survival vector is zero and the set collapses to $\{0\}$. No uniqueness of
nonzero-fixed-point argument is smuggled into the earlier different two-rate
tree theorem: this classification is directly proved for `altConfig`.

## Scope

No closed-form radical survival formula, finite-level convergence rate,
differentiation result, new threshold beyond $6ps$, normalized FK comparison,
FK/DLR statement, general hAG, transitivity, RSW, grid threshold or numbered main
theorem follows. See the underlying
[alternating phase and zero–one law](ALTERNATING-ZERO-ONE.md) and the separate
[ordinary two-rate iteration](AG-TWO-RATE-ITERATION.md).
