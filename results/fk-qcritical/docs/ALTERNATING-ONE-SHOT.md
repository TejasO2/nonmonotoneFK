# One-shot activation on the class-alternating tree

Public module: `FK.AlternatingOneShot`.

This is a new independent-product enhancement model on retained edges of the
reduced-word tree, with a sharp two-period percolation criterion and a strict
one-shot comparison. It is not the original two-rate model and is not an FK/DLR or
general AG result.

## Retained geometry and exact recursions

At the root, `KeepLetter` retains class-zero children. Elsewhere it retains the
class opposite to the parent letter. Every other coordinate is closed by
`altConfig`. Consequently a class-zero parent has **two** class-one children and
a class-one parent has **three** class-zero children. All-open reduced-word paths
witness an actual infinite component at every vertex, without asserting that the
entire restriction is connected.

The forward activities and independent child-failure products are constructed
using the ambient reduced-word supports. Finite-horizon and infinite-class
probabilities satisfy the actual survival equations
$$x=1-(1-sy)^2,\qquad y=1-(1-px)^3.$$
Their two-period mean is $6ps$.

## Sharp independent-product phase

For $6ps\le1$, the linear inequalities $x\le2sy$ and $y\le3px$ force $x=y=0$.
At criticality the quadratic remainder in the first equation vanishes, also
forcing zero. Counting all root classes turns this into global nonpercolation.
For $6ps>1$, an explicit positive sub-fixed point and a finite-horizon induction
give a uniform positive lower bound and hence positive root and global
percolation. Therefore
$$\Pr(\operatorname{AltPerc})>0\quad\Longleftrightarrow\quad 6ps>1,$$
including critical nonpercolation and with no leftover endpoint case. This is a
different model and criterion from the original $2b+s+4bs$ tree theorem.

## Mandatory unenhanced class zero and per-edge OR on class one

`oneShotRate p δ` keeps ordinary rate $p$ on mandatory class-zero edges and uses
the independent per-coordinate OR rate $p+(1-p)\delta$ on class-one edges.
`oneShotJointLaw` is the actual independent infinite product of bond/activation
bits; activation is zero on class zero and has rate $\delta$ on class one.
`oneShotJointLaw_map_or` proves that applying per-edge OR yields exactly the
independent law `law (oneShotRate p δ)`, and the genuine alternating-percolation
mass agrees with this effective marginal.

The unenhanced condition is $6p^2$, and the enhanced condition is
$6p(p+(1-p)\delta)$. At $p=1/3$, $\delta=0$ gives $6p^2=2/3$ and hence zero
percolation. At $\delta=1/2$ the effective class-one rate is $2/3$, so the
enhanced discriminant is $4/3$ and percolation is positive. There is no parallel
or shared activation bank.

## Scope

No normalized FK comparison, enhanced FK/source phase, quasi-transitivity claim,
or general hAG is supplied. The results do not substitute into the original
two-rate tree criterion, prove square-grid thresholds or Theorem
1.4/1.10/1.11/5.1, or compute $p_c=1/2$. Global connectedness of the retained
forest and derivative/interchange results are not asserted.
See the separate [two-rate tree criterion](AG-TWO-RATE-CORNER.md).

## Probability-one supercriticality and every fixed vertex

The follow-up [AlternatingZeroOne](ALTERNATING-ZERO-ONE.md) shows that finite
ambient changes cannot alter `AltPerc`, so Kolmogorov upgrades positive
supercritical probability to probability one. It also proves each fixed vertex
has positive infinite-cluster probability exactly when $6ps>1$, by passing the
same two class sub-fixed lower bounds to their infinite limits, with no
transitivity or simultaneous all-vertex assertion.
