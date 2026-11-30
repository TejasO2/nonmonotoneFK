# Strict source-level FK phase contrast on the reduced-word tree

Public module: `FK.ForestStrictQShift`.

For interior $0<q<1$ and one original edge parameter $p$ strictly between
$q/(q+3)$ and $1/4$, the normalized projective free q-FK law is an actual
`SourceFKMeasures` member with positive global percolation mass, while the entire
classical $q=1$ source family is the nonpercolating free-forest singleton. This is
a normalized FK theorem on an acyclic tree, not an independent replacement model.

## Exact effective-rate phase and genuine source membership

The acyclicity of `Ultra.G` is discharged by
`Ultra.ReducedWordTree.G_isAcyclic`. The free labelled-forest FK identities become
the actual projective `ForestProjective.freeForestLaw`, with every acyclic vertex
exhaustion supplying real `SourceFKMeasures` membership. Thus the positive phase
below concerns a named measure, not merely an existence-form percolation comparison.

The original-parameter critical surface is $p=q/(q+3)$, exactly where the
effective FK open rate is $1/4$. If $q/(q+3)<p<1/4$, the normalized free q-FK law
gives positive real mass to the genuine global `Percolating Ultra.G` event. At
that same original $p$, the already proved source uniqueness/classification makes
the entire $(q=1)$ family singleton at its free forest law, with almost-sure
`FK.NonPercolating Ultra.G`.

The comparison is source-faithful, but it does not assert uniqueness of the
percolating q-FK family. Classical uniqueness supplies the nonpercolating branch
separately.

## Nonempty window and explicit instance

For every $0<q<1$,
$$0<q/(q+3)<1/4,$$
and `midpointOriginal q = (5q+3)/(8(q+3))` is a proved midpoint between them.
The module verifies positivity, the two strict inequalities and
$0<\operatorname{midpointOriginal}<1$, so the result is nonvacuous without choosing
an external rate.

At $q=1/2,p=11/56$, exact normalized FK parameter algebra gives effective prime
rate $22/67>1/4$, while $1/7<11/56<1/4$. Hence the q=1/2 projective source-FK
member percolates positively, whereas the full $q=1$ family is the nonpercolating
free-forest singleton.

## Scope

There is no supercritical q<1 uniqueness or source-family singleton proof, no
cyclic/enhancement/AG result, ordinary grid threshold or Theorem
1.4/1.10/1.11/5.1 claim. The contrast is at one original $p$ on this particular
acyclic reduced-word tree, with real normalized FK weights and actual percolation,
not just a stochastic lower bound or renamed Bernoulli law.
See [the projective forest law](FOREST-PROJECTIVE.md) and
[forest cluster distinctions](FOREST-SUPERCRITICAL-CLUSTERS.md).
