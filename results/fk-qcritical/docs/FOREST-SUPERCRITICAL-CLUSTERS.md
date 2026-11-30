# Separated supercritical clusters on the free tree law

Public module: `FK.ForestSupercriticalClusters`.

On the reduced-word degree-five tree `Ultra.G`, the exact projective free
source law gives positive probability to two **distinct** infinite clusters
in the supercritical regime. This is a source-phase computation for that law,
not a cluster-uniqueness or planar theorem.

## Isolated subtrees and independent branches

To construct one branch, require the child's parent edge closed and the
corresponding forward subtree infinite. The event depends on that parent edge
plus only descendant edges. Hence its product mass is exact:
$$

 P(\text{isolated }a\text{-branch})
 =(1-r_{a^{\mathrm{cl}}})\,P(\text{forward subtree at }a\to\infty).
$$

Branches starting with different first letters have disjoint descendant
supports. Plain independent product measure then factors the two isolated-
branch events exactly. No stochastic monotonicity or FKG shortcut replaces
independence.

The released forward-survival theorem relies on the existing two-class
sub-fixed-vector bounds. At homogeneous $t>1/4$, every forward vertex has
strictly positive survival probability. It is not confused with escape through
the parent vertex, and ordinary homogeneous-cluster homogeneity alone is not
used for this purpose. The further condition $t<1$ keeps each closed parent
edge positive in measure.

## Why the two clusters really differ

The product event contains infinite open clusters starting at two distinct
root children, each with its own parent edge closed. If these clusters were
connected, their open connection would share a common open ancestor. Comparing
two root-prefix branches forces that ancestor to be the root (otherwise the
distinct first labels would coincide). Every open descent from the root to such
a child therefore uses the child's parent edge, which is closed—a
contradiction.

So the intersection is contained in the actual `TwoInfiniteClusters` event.
It has strictly positive probability from the exact branch factorization and
forward positivity. For the projective `freeForestLaw`, this means
$$

 P_{\rm free}(\text{TwoInfiniteClusters})>0
$$

whenever the interior parameters satisfy $p'>1/4$, equivalent to
$q/(q+3)<p$. The source membership provided by `ForestProjective` packages an
actual source-FK member with this signature. The free law is necessarily not
almost surely `GlobalAtMostOne`.

## Scope

This concerns `Ultra.G` only and the selected projective free source law—not
arbitrary trees, the square grid, arbitrary wired limits, or every source
measure. It proves **positive probability of at least two separated infinite
clusters**, not probability one or exactly two, and no identified cluster
count. No general source uniqueness, FK/DLR/BBR/AG, RSW, Harris/Kesten or
$p_c=1/2$ assertion is made. Finite patch work could alter the connecting
edges, so no tail zero-one inference is inferred for the separation event.

See [the projective free forest phase](FOREST-PROJECTIVE.md) for the law it
instantiates and strict/non-strict consequences at $p'\le1/4$.
