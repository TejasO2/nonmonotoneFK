# State-dependent dynamics on disjoint devices

Public module: `FK.DisjointParallelStateDependent`.

The exact state-dependent parallel-pair enhancement extends to every finite
disjoint family of those devices. The graph is an actual sigma-disjoint sum
with free boundary; enhanced and FK laws stay explicitly distinct.

## Own-component cutsets

On a parallel pair, connection of the first edge's endpoints without that edge
requires exactly openness of its auxiliary. The new component-locality theorem
shows that no other component can supply a detour on the sigma-disjoint graph.
Therefore a selected edge's own auxiliary singleton is a permitted cutset, and
a closed-cutset certificate exists **iff** that auxiliary is closed.

The certificate event is an actual finite closed cylinder. For every product
reference law its mass is $1-r_\mathrm{aux}$, yielding exact selected lower
rate
$$

 p+(p'-p)(1-p'),
$$

while every auxiliary retains rate $p$. For $p<p'$ and $0<p'<1$, the selected
rate lies strictly between $p$ and $p'$. At half parameters it is $5/9$ on all
selected edges.

## Stationary and FK dynamics

For nonempty finite families and every $p\le p'$, the actual ordered lower
closed-cutset pair law is invariant for the configured certificate-dependent
`Glauber.modifiedJump`. This uses the family's uniform edge clocks and actual
auxiliary list. It is not a constant-maximum-rate update.

For every positive $q$ and $p\le1$, currying identifies the actual normalized
family FK law with the product of its component normalized FK measures. Every
genuine singleton FK conditional refresh leaves it invariant. This uses full
FK normalization and leaves no lower-rate substitution hidden.

## Joint cylinders and strict separation

For every $p\le p'$, the enhanced all-selected-open cylinder has exact mass
$$

 \bigl(p+(p'-p)(1-p')\bigr)^{|C|}.
$$

At half parameters this is $(5/9)^{|C|}$. Actual normalized FK factorization
instead gives $(4/7)^{|C|}$. For nonempty $C$ these satisfy strict
$$

 (5/9)^{|C|}<(4/7)^{|C|},
$$

and on two devices they are exactly $25/81$ and $16/49$. Thus the lower
enhanced law cannot be identified with the actual FK law. The library's
lower-cutset comparison also instantiates at all interior $q<1$ and $r$,
retaining the direction $\operatorname{lower}\preceq\operatorname{FK}$.

## Scope

The family is finite and every component is a parallel pair. No coupling
between devices is included. Clock invariance and comparison at total-family
level require nonempty $C$. There is no infinite-volume, arbitrary-connected
device, FK equality, enhanced percolation phase, DLR singleton or general AG
critical-shift result.

See [the original parallel-edge calculation](PARALLEL-CUTSET-STATE-DEPENDENT.md)
and [the explicit cactus phase interval](EXPLICIT-CACTUS-GATE.md), which concern
different model scopes.
