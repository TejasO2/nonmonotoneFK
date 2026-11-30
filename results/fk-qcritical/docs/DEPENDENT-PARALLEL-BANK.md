# Exact enhancement on a dependent parallel bank

Public module: `FK.DependentParallelBank`.

A finite nonempty label set $E$ carries parallel edges between the same two
vertices, with exactly one designated enhanced edge $e$. Every other edge
offers an alternative connection, unlike the finite disjoint family already
published.

## Certificate and positive rate

The endpoint connection event for $e$ is
$$

 K_e(\omega)\iff \exists a\ne e,\quad\omega_a=true.
$$

A permitted closed cutset exists exactly when every auxiliary edge is closed.
Its reference probability is $\prod_{a\ne e}(1-r_a)$, hence
$(1-r)^{|E|-1}$ for a constant reference rate. The selected lower enhanced
rate is therefore
$$

 p+(p'-p)(1-p')^{|E|-1},
$$

while auxiliaries have base rate $p$. The genuine FK heat-bath rate is $p$ at
an off-$e$ configuration with an open auxiliary and
$\operatorname{prime}(q,p)$ otherwise.

## Actual FK normalization

Every configuration with an open edge has one free component; the unique
all-closed configuration has two. The actual partition function is
$$

 Z=q(1-(1-p)^m)+q^2(1-p)^m,\qquad m=|E|.
$$

Unnormalized selected-open weight is $qp$. For every $0<q$ and $0\le p\le1$,
the normalized FK selected-open mass is thus
$$

 \frac{p}{1-(1-p)^m+q(1-p)^m}.
$$

At $q=p=1/2$ this reduces to
$$

 \frac{2^m}{2^{m+1}-1},
$$

whereas the lower enhanced rate reduces to
$$

 \frac{3^m+1}{2\cdot3^m}.
$$

They agree when $m=1$. For $m\ge2$, the lower rate is **strictly** smaller.
The explicit three-edge example is $14/27<8/15$. The original pair calculation
$5/9<4/7$ is the $m=2$ case. The lower product is never silently replaced by
an FK law.

The certificate-dependent IID lower ordered pair is invariant for the actual
modified jump on a nonempty bank at every ordered $p\le p'$. True singleton
FK conditional refresh is separately invariant at all admissible $q,p$, and
the established lower cutset-to-FK comparison instantiates at all interior
$q<1$ and $r$.

## Scope

This is a finite bank with exactly one enhanced edge. It makes no
multiple-enhanced-edge, essential-enhancement, infinite-volume, AG reference
or DLR uniqueness claim. Extending the normalized computations to additional
shared vertices or several enhanced labels remains separate work.

See [the disjoint-family results](DISJOINT-PARALLEL-STATE-DEPENDENT.md) for
the prior factorized model with different geometry and product FK factorization.
