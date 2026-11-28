# Square-grid scalar phase obstruction

`FK.SquareLatticePhaseObstruction` proves what is possible using only
homogeneous Bernoulli comparison against the literal upper product. It does
not prove an enhanced FK phase window, and it does not refute an
inhomogeneous or BBR-based deactivation theorem.

## Homogeneous sandwich

For $p\le p'$, the upper weights are $p'-\varepsilon$ on the enhanced set and
$p'$ everywhere else. Hence, in the repository's genuine stochastic-order
notation,

$$\operatorname{Bernoulli}(p'-\varepsilon)\preceq\operatorname{upperProduct}
  \preceq\operatorname{Bernoulli}(p').$$

The ordinary percolation baselines now yield:

* $p'<p_c$ implies **zero** percolation mass of the upper product;
* $p_c<p'-\varepsilon$ implies **full, mass-one** percolation of the upper
  product, since it dominates the percolating lower homogeneous law.
  Thus zero percolation forces $p'-\varepsilon\le p_c$;
* if $p_c<p'$ and some edge is outside the enhanced set, then a homogeneous
  product majorant must itself have full percolation mass. There is no
  subcritical constant-rate majorant.

These strict statements deliberately do not assign a phase at the equality
boundaries. Although the phase proof requires connectedness/local finiteness
for the graph form, the rate comparison itself is independent cylinder
algebra on the literal variables.

## Why every unthinned edge matters

For an unthinned edge $e$, apply domination to the increasing event
$\{e\text{ open}\}$. Exact singleton evaluation forces $r\ge p'$ in any
constant majorant of rate $r$. Consequently if $p'>p_c$, no strictly
subcritical constant product majorant exists through that edge. The alter ego
`const_majorant_percolates` proves that the forced majorant has mass one for
the actual global `Percolating` event.

The remaining probabilistic input for source $D.Scycle$ is therefore exactly
the genuine inhomogeneous deactivation statement

```lean
FK.AGShift.DeactivationShift
  (FK.EssentialWindow.Percolating gridGraph)
  (criticalProb gridGraph origin)
  D.Scycle
```

rather than a constant-product bound. This is a constraint on a particular
shortcut, not a no-go theorem for the deactivation statement or for an
activation representation built from local geometry.

## Exact grid example

At $p=3/5$, $q=1/2$, and device exponent $m=3$,

$$p'=3/4,\qquad \varepsilon=81/2500.
$$

Selecting the horizontal edge `(0,0)--(1,0)` and leaving the vertical edge
`(0,0)--(0,1)` unthinned gives exact open probabilities $897/1250$ and $3/4$.
The independent infinite-product two-coordinate cylinder gives the genuinely
computed joint mass

$$(897/1250)(3/4)=2691/5000.$$

This verifies the stochastic comparison against the configured grid measure,
not just scalar notation.

## Verification and scope

All 13 declarations were freshly rebuilt with Lean 4.35/default heartbeats and
use only `propext`, `Classical.choice`, and `Quot.sound`. No BBRP result,
Direction-A bridge, general-coupling theorem, or whole-paper claim is hidden
in this package.
