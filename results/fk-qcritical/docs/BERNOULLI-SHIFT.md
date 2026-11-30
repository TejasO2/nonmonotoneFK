# Actual Bernoulli horizontal-shift ergodicity

`FK.BernoulliShift` proves an explicit ergodic transformation on the square-
grid Bernoulli bond model. This a genuine dynamical theorem about independent
product measures, not an assumption hidden in a DLR statement or in a named
`SourceModel` quotient. It does not finish the separate three-cluster/Følner
argument.

## Generic wandering-coordinate argument

For independent measurable $X$-valued coordinates indexed by a type `ι`, the
module proves measure preservation under every equivalence `coordShift e`.
A cylinder analogue of `coordShift` is given by index reindexing, and disjoint
finite supports yield the corresponding independent cylinder intersections.

The crucial condition is **wandering**: every finite coordinate set has some
iterate under `e.symm` disjoint from it. For any strictly invariant
measurable event $A$, measurable-cylinder approximation at arbitrary
$\varepsilon>0$ then gives a near-cylinder $B$. By preserving measures and
invariance, the shifted cylinder is independent from the unshifted one.
Consequently its intersection with $A$ is approximated by a product of near-
cylinder measures, forcing $\mu A=\mu A\cdot\mu A$ up to arbitrarily small
error. A careful real-valued algebraic bound yields $\mu A\in\{0,1\}$.

This is not the erroneous argument that finite modifications leave every
invariant event tail measurable: the approximation and disjoint-support
independence are used at full positive measure, with strict invariance under
the equivalence. `ergodic_coordShift` converts this zero–one conclusion to
Mathlib's `Ergodic` interface.

## Actual square-grid shift

`gridTranslationIso a` maps vertices $(x,y)\mapsto a+(x,y)$ and is proved to
preserve all grid adjacencies, hence is a graph automorphism. The induced
`edgeTranslation a` on `gridGraph.edgeSet` is a permutation whose reindexing
coincides exactly with the repository's `permConfig` configuration map.
`bondMinX` records the least first coordinate of an unordered bond's endpoints,
and translation adds the appropriate lattice vector to it.

For east translation by $(1,0)$, every finite bond set has bounded absolute
minimum-$x$ values. Iteration by more than twice that bound shifts all bonds
so far that their new minimum-$x$ values are incompatible with the original
finite set. That proves `wandering_eastEdgeTranslation`, and hence

```lean
SquareGrid.ergodic_eastTranslation_percolation :
  Ergodic (permConfig (gridTranslationIso (1,0))) (percolation gridGraph p)
```

for every Bernoulli parameter $p$. `measure_eq_zero_or_one_of_eastInvariant`
is the resulting exact zero/one theorem on every measurable east-invariant
event.

## Application and boundary

At $0<p<1$, actual constant-rate Bernoulli insertion tolerance was already
proved. The genuine ergodic east shift now gives
`measure_exactlyTwoInfiniteClusters_eq_zero_percolation`, so the explicit
exactly-two event for i.i.d. square-grid bonds has probability zero. This uses
the separate deterministic finite-patch merge theorem in the correct place.

This does neither establish three-cluster exclusion nor global Burton–Keane
uniqueness/cluster-count constancy. Those require the separate exterior-
separated encounter/forest, marked-count and Følner/dynamical inputs. Nor does
it infer an FK nonpercolation phase or a bound for every $q$.

The module was recovered by the coordinator after an unfinished worker's budget
ended. I freshly rebuilt its entire source with Lean 4.35/default heartbeats
and audited the six principal declarations above. Every report contains only
`propext`, `Classical.choice`, and `Quot.sound`; the file has no placeholder,
custom axiom or proof/timing override.

`FK.ArbitraryGridTranslation` now extends the east-shift argument to every
nonzero square-grid translation. See [the arbitrary translation guide](ARBITRARY-GRID-TRANSLATION.md).
The stronger extension still does not supply third-cluster exclusion or repair
the raw patched-encounter Følner obstruction.
