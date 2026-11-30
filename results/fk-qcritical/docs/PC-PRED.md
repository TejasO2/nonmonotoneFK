# Nonbacktracking first moments and the $1/(d-1)$ bound

Public module: `FK.PcPred`.

This module discharges the nonbacktracking refinement previously identified as
missing from `FK.PcPos`. It sharpens the ordinary Bernoulli lower critical bound
and immediately enlarges the controlled source-FK window.

## Counting self-avoiding paths without backtracking

If every neighbourhood has at most $b+1$ vertices, the first step of a
self-avoiding path has at most $b+1$ choices. After a nonempty prefix, its
penultimate vertex is an already visited neighbour of its endpoint. That
predecessor may be removed from the available neighbourhood, leaving at most
$b$ extensions. Induction on the existing exact `walkLists` family yields
$$\#(\text{self-avoiding lists of }n+1\text{ steps})\le(b+1)b^n.$$

Opened paths with $n+1$ edges have probability $p^{n+1}$; a finite union bound,
with no independence assumption, therefore gives
$$P(\mathrm{Arm}_{n+1})\le p(b+1)(pb)^n.$$
For a connected locally finite graph, $pb<1$ gives geometric decay and zero
root percolation. Including every rate below $1/b$ in the critical supremum and
closing the inequality gives
$$p_c\ge1/b.$$
If the degree bound is $d\ge2$, take $b=d-1$: $1/(d-1)\le p_c$.

## Square grid and source-family consequences

On the real square grid this proves
$$P(\mathrm{Arm}_{n+1})\le4p(3p)^n,\qquad3p<1\Rightarrow\theta(p)=0,
\qquad 1/3\le p_c,$$
improving the public $1/4$ lower estimate. The unique Bernoulli source law at
$q=1$ is also globally nonpercolating whenever $3p<1$.

The existing zero-upper-root source theorem directly enlarges from
$4\,\mathrm{upperRateNN}<1$ to $3\,\mathrm{upperRateNN}<1$. It gives the entire
actual square-grid `SourceFKMeasures` family as a singleton whose unique law is
globally nonpercolating and at-most-one. At $0<q<1$ the same applies with
$3\,\mathrm{primeNN}<1$.

A newly covered explicit instance is $q=1/2,p=1/6$: the prime rate is $2/7$,
so $3p'=6/7<1$ while the former criterion $4p'>1$ did not apply. This is a real
full-source uniqueness/nonpercolation conclusion inside that explicit regime,
not a general critical theorem.

The result is only a first-moment bound, not exponential decay throughout the
subcritical phase or a sharp threshold computation. It gives $1/3\le p_c$, not
$p_c=1/2$, no improved upper bound, Harris critical nonpercolation, Kesten,
RSW, enhanced AG or numbered main-theorem result. See
[the earlier $1/d$ bound](BERNOULLI-PC-POSITIVE.md).

## Four-block square-closure refinement

The follow-up [PcSquareFour](PC-SQUARE-FOUR.md) groups four-step self-avoiding
extensions and kernel-checks 75 codes after a fixed incoming direction, excluding
six square closures. This proves $4p(75p^4)^k$ arm bounds,
$339/1000\le p_c$, and further source singleton/nonpercolation when
$75\,upperRateNN^4<1$. The explicit $(q,p)=(1/2,169/831)$ instance lies beyond
the criterion above but inside the four-block window. Sharp criticality remains
open.
