# Ordinary supercritical two-point and collision estimates

Public module: `FK.OrdinaryTwoPoint`.

This module gives lower bounds for actual ordinary-open paths between
vertices on the square lattice. It uses ordinary-product FKG, almost-sure at
most one infinite cluster, and lattice symmetries. It does not improve $p_c$.

## Two-point bound

Let $\theta_x(p)$ be the ordinary Bernoulli probability that the open cluster
at $x$ is infinite. Positive association gives
$$

 \theta_x(p)\theta_y(p)\le P_p(A_x\cap A_y),
$$

where $A_x$ is that rooted infinite-cluster event. These events need not be
independent; FKG—not independence—is the input.

On an almost-everywhere at-most-one sample, two infinite clusters coincide.
Hence their roots are joined by actual `OpenConnected gridGraph`, so
$$

 \theta_x(p)\theta_y(p)\le P_p(x\leftrightarrow y).
$$

Every graph automorphism preserves the constant-rate Bernoulli law and the
rooted infinite-cluster event in the corresponding transported root.
Specializing to lattice translation verifies $\theta_x(p)=\theta_0(p)$.
Consequently
$$

 \theta_0(p)^2\le P_p(x\leftrightarrow y),
$$

with **no dependence on the distance between $x$ and $y$**. This is a theorem
about global clusters, not a finite-box crossing estimate.

## Arbitrary finite families

For a finite vertex set $s$, let
`JointInfinite gridGraph s` require every root in $s$ to lie in an infinite
open cluster, and `PairwiseConnected gridGraph s` require every two roots to
be openly connected. These are measurable increasing events through finite
intersections of the actual infinite-cluster and path predicates.

A Finset induction combines the individual rooted-arm events using FKG,
establishing
$$

 \prod_{x\in s}\theta_x(p)\le P_p(\text{every root in $s$ has an infinite arm}).
$$

With the at-most-one hypothesis, all roots in that joint event share one
infinite cluster, and therefore every pair is openly connected:
$$

 \theta_0(p)^{|s|}
 \le P_p(\forall x,y\in s,\ x\leftrightarrow y).
$$

The empty family case correctly gives $1\le1$.

Above the repository's actual root critical parameter, Burton–Keane supplies
the at-most-one property unconditionally for interior $p$. Both the two-point
and finite-family bounds have this specialized unconditional form; the more
general statements retain `GlobalAtMostOne` explicitly.

## Explicit numerical instance

At the previously constructed `FK.ExplicitPeierls.explicitBondRate`, the
verified ordinary rooted probability lower bound is
$c=564911/608400$. The new corollaries are
$$

 c^2\le P_p(x\leftrightarrow y),\qquad
 c^{|s|}\le P_p(\text{all pairs in $s$ openly connected}),
$$

with `ENNReal.ofReal c` retained in the Lean statements. In particular, every
fixed pair has strictly positive connection probability at that rate.

This is an instance of an already obtained supercritical root estimate; it is
not a new bound for that root estimate and not a strict threshold shift.

## Scope

The results do not address $p=1/2$, Harris nonpercolation, Kesten's threshold,
uniform RSW or enhanced FK. They also do not assert a critical block coupling
or any of Theorems 1.4/1.10/1.11/5.1. The accepted content is the checked
ordinary FKG-to-collision inequality, its automorphism/translation version,
and its scoped numerical corollaries.

See [the explicit quantitative Peierls estimate](EXPLICIT-PEIERLS.md) for the
underlying numerical root parameter and [the wide crossing results](WIDE-CROSSING.md)
for the separate finite-box machinery.
