# Ergodicity of arbitrary nonzero grid translations

`FK.ArbitraryGridTranslation` extends the genuine square-grid Bernoulli shift
theorem from east translation to every nonzero lattice vector. It uses the
existing measure-preserving edge permutation and wandering-coordinate
ergodicity theorem; no source-DLR or FK uniqueness assumption is introduced.

## Translation-sensitive endpoint coordinates

For an additive functional $c:\mathbb Z^2\to\mathbb Z$, `bondMinHom c e` is the
minimum of $c$ at the two endpoints of the unoriented bond $e$. Translation by
$a$ changes this exactly to

$$\operatorname{bondMinHom}(c,\operatorname{edgeTranslation}(a,e))
=c(a)+\operatorname{bondMinHom}(c,e).$$

For a finite bond set, its absolute values have a bound $K$. After
$n=2K+1$ inverse-translation iterates, an element cannot return to the
original set when $c(a)\ne0$. The proof treats positive and negative $c(a)$
separately and casts the natural-number displacement bound to integers. This
gives `wandering_edgeTranslation_of_hom_ne_zero`.

Taking the first coordinate when $a_x\ne0$ and the second otherwise proves
`wandering_edgeTranslation_of_ne_zero` for every nonzero vector. Hence, for
every Bernoulli rate `p`,

```lean
SquareGrid.ergodic_translation_percolation p ha :
  Ergodic (permConfig (gridTranslationIso a)) (percolation gridGraph p)
```

every measurable event strictly invariant under the prescribed nonzero shift
has measure zero or one. At $0<p<1$, the existing insertion-tolerance and
finite-patch merge argument gives probability zero of exactly two infinite
clusters under any such shift.

## Delimitations

The zero vector is not included: the identity translation is not ergodic and
does not wander. Invariance of number of clusters implies that every
particular finite count is a zero/one event, but this does not by itself prove
an all-cluster-count constancy theorem or exclude three or more clusters.
The raw patched-encounter Følner obstruction remains separate and unaffected.
These are independent ordinary Bernoulli bond-shift results, not FK-phase,
enhanced-window, or general Burton–Keane conclusions.

The full integration gate supplies the source scan and the six fully qualified
principal axiom audits in `Audit.lean`.
