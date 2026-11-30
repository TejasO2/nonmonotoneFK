# Matched quasi-transitive orbit covers and finite pivot bounds

`FK.QuasiTransitiveOrbitCover` constructs a finite vertex-orbit-star cover for
every edge orbit, plus finite-product pivot estimates for shared-support
activation models.

## Orbit covers, bounded range and essential support

The union of the incidence stars at one representative of each vertex orbit
has cardinality bounded by degree sum. For any edge, a supplied automorphism
taking that representative to one endpoint puts the edge in its translated
copy. A second covering automorphism then names a translated template
containing the distinguished edge. On a connected quasi-transitive graph,
the bound is `Nat.card vertexOrbitQuotient * Delta` for a uniform degree
bound. There is an explicit uniform line-graph distance about every chosen
edge supports; overlapping supports are allowed.

The family `coveringSupport G hqt e` therefore contains `e` itself. With the
actual `OnDoubleRay e` property separately given, activation of that support
is proved essential for actual infinite open double rays. Pointwise choices
of covering automorphisms are not claimed to be equivariant.

For any increasing enhanced event and independent finite product law,
closing a bond and activating its containing support reopens it. This gives
the deterministic `ActivationPivotal` bridge and the likelihood/fibre estimate
$\delta P(\text{bond pivot})\le2P(\text{activation pivot})$. Summing over a
self-covering support family gives the global sum comparison without
disjointness or an annular rerouting theorem.

## Exactly covariant vertex-star variant

The separate support $v\mapsto\operatorname{starDevice}(v)$ uses exact
translation covariance, with line-graph distance at most one within a star
and the explicit `translateSupport_starDevice` identity. An activation at
the first endpoint of its bond gives the finite comparison

$$\delta\sum_e P(\operatorname{EdgePivotal}(e))
\le (2\Delta)\sum_vP(\operatorname{ActivationPivotal}(v)),$$

where $\delta$ lower-bounds every bond and activation coordinate mass.
Nonnegativity of all summands and the degree-bound fibre count are explicit.
Quasi-transitivity and connectedness provide $\Delta$.

These are finite-product, increasing-event results, not a proof of the
general Aizenman–Grimmett sphere surgery or BBR phase-shift theorem. Flexible
whole-support choices may break equivariance, the double-ray premise is
retained where required, and infinite-volume reference-law construction,
derivative-limit interchange and the ordinary supercritical baseline remain
open. No FK weak-limit/DLR or main-paper critical theorem is claimed.
