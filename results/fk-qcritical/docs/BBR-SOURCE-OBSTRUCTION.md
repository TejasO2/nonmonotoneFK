# BBR cell overlays are not subcritical FK source measures

Public module: `FK.BBRSourceObstruction`.

This module proves an exclusion at the probability/mechanism level—not merely
an unequal product formula. The percolating BBR cell overlay cannot belong to
the subcritical FK source family, and no member of that family can dominate it
on increasing events. Other enhanced mechanisms remain possible.

## A normalized positive BBR overlay

The four-bond cell enhanced BBR bond law is packaged as a probability measure
using total mass one of its underlying joint law. If
$$

 0<\theta(\mathrm{bridgeAtOrigin},b,s),
$$

then its root-percolating event has positive probability and by inclusion its
whole-grid percolating event has positive probability. This holds for every
inhomogeneous base bond profile. There is no asserted independence of its
coordinates or identification of its marginal with an FK law.

## Zero global percolation for the whole source family

Let $0<q<1$, $0<p<1$ and
$$


 p'=\operatorname{fkPrime}(p,q)<
   \operatorname{criticalProb}(\text{grid},\mathbf0).
$$

The existing ordinary-upper theorem gives nonpercolation of the standard
Bernoulli prime law at these exactly computed parameters. Its stochastic
domination over every full `SourceFKMeasures` member then shows each such
member has zero mass of global percolation. This includes source weak-limit
schedules and compatible geometric all-region DLR laws; no source uniqueness
is used.

## Membership AND order exclusions

The mass-zero/mass-positive contradiction at the **same** $(q,p)$ proves the
overlay is not an actual FK source measure. It also proves more: if an actual
source law stochastically dominates the overlay on increasing events, positive
percolation mass would have to go backward from the source law's zero measure,
also impossible.

This is a new membership/comparison-level obstruction. It is not merely saying
the overlay is unequal to a homogeneous enhanced product or inventing a fake
FK-source membership to disprove it.

The synchronized wrapper starts from the already-proved nonempty diagonal BBR
seed interval. It uses homogeneous exact-prime base rates for the overlay and
ordinary upper critical comparison in the same subwindow. It also constructs
an actual source weak limit, hence a nonempty source family, so the exclusion
and nondomination are not statements about an empty hypothesis context.

## Scope

The wrapper's conclusions concern the same $(q,p)$ and the premises
$\pi<p'<p_c$. It does not discuss overlays under different FK parameters,
reverse domination, alternatives to a corner cell, or arbitrary FK/DLR laws
outside the specified source union. No global enhanced critical window,
source uniqueness, general hAG/AG, Harris/Kesten, or $p_c=1/2$ follows.

See [the synchronized BBR-cell reference window](BBR-CELL-CRITICAL-WINDOW.md)
for the marginal comparison from which this obstruction is further derived.
