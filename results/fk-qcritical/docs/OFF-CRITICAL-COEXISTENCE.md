# Primal/dual coexistence off the critical point

Public module: `FK.OffCriticalCoexistence`.

The `CriticalCoexistence` condition splits exactly into `GlobalExactlyOne` of
ordinary primal bonds and `GlobalExactlyOne` for the genuine complementary
`gridDual` configuration. For arbitrary interior $p$, its mass is controlled
by the two root probabilities at $p$ and its complement $\sigma p$.

## Root characterization and zero-one dichotomy

When both root probabilities are nonzero, the ordinary positive-root branch
forces almost-sure exact-one primal and exact-one dual, separately. The dual
exact-one assertion is transported through actual `Measure.map` of `dualConfig`
using the genuine `map_dual_percolation` law. Taking their intersection shows
almost-sure coexistence.

If the primal root probability is zero, primal infinite-cluster existence is
null, so coexistence is null. Nonzero is necessary in the other direction too;
if the dual root probability is zero, its mapped-in dual infinite-cluster
existence is null as well.

Therefore coexistence has full mass **iff** both root probabilities are
nonzero; its mass is 0 **iff** either is zero. In particular at every interior
parameter the mass is 0 or 1. No explicit independence or unique-special-source
phase assumption is added.

## Threshold diagram

Since positive root mass means parameter above `criticalProb`, one obtains

\[
 p_c<\min(p,1-p)\implies P_p(\text{exact-one primal/dual coexistence})=1
\]

and, by the same characterization on the complementary side,

\[
 \min(p,1-p)<p_c\implies
 P_p(\text{exact-one primal/dual coexistence})=0.
\]

The common threshold is the actual grid's root `criticalProb` at the public
origin, not a guessed value like $1/2$.

## Off-centre phase equivalence

Suppose $p$ is interior, $p\ne1/2$, and coexistence has full mass. Both roots
are positive, so $p_c\le p$ and $p_c\le 1-p$. Because $p\ne1/2$,
$\min(p,1-p)<1/2$, forcing $p_c<1/2$ strictly.

In the other direction, if $p_c<1/2$, the file chooses
$$

 x=\frac{p_c+\frac12}{2}.
$$

Then $p_c<x<1/2$, and also $p_c<1-x$. The strict common-threshold theorem
gives full coexistence at that interior off-centre point.

Hence exactly
$$

 p_c<1/2\iff \exists p\in(0,1)\setminus\{\tfrac12\},
 \quad P_p(\text{exact-one primal/dual coexistence})=1.
$$

Consequently proving that *no* off-centre interior parameter has full-mass
coexistence suffices for $1/2\le p_c$. At $p=1/2$ itself, that argument only
gives the non-strict bound and does not decide critical percolation.
Points with $\min(p,1-p)=p_c$ remain precisely the cases covered by the root
characterization rather than the strict-window typography.

## Scope

This is ordinary independent Bernoulli percolation on the infinite square
lattice, not an FK/source law or a finite patch replacement. It does not give
RSW, critical nonpercolation, a Kesten supercritical theorem, $p_c=1/2$, any FK
planar cluster theorem, or general Theorem 5.1. It maps self-duality to an
off-centre phase equivalence without resolving that remaining critical case.

See [the earlier critical coexistence and collision analysis](ROBUST-CONTACT-NULLITY.md)
and [the upper ordinary one-quart threshold estimates](EXPLICIT-PEIERLS.md).
