# Centred square Følner windows

`FK.FolnerSquareGrid` constructs actual square windows on $\mathbb Z^2$,
and `FolnerSquareGridThreeClusters` transports their asymptotics to the
existing three-infinite-cluster interface. This supplies the analytic Følner
window computation, not the remaining configurationwise forest or dynamical
invariance input.

## Exact finite geometry

The centred window is $[-n,n]\times[-n,n]$, hence has exactly $(2n+1)^2$
vertices and always contains the origin. Its genuine four-side boundary is
contained in the window. Simple product-cardinality bounds, allowing overlap
at corners, show that the boundary has at most $8n+4$ vertices. Thus

$$\frac{|\text{boundary}|}{|\text{window}|}\le
  \frac{8n+4}{(2n+1)^2}\longrightarrow0.
$$

More generally, `tendsto_affine_div_card_squareWindow` proves
$(C n+D)/|\text{window}|\to0$ in `ENNReal`. The proof uses finiteness of the
ratios explicitly and compares to $(C+D)/(n+1)$ in the reals, so there is no
infinite-to-real degeneration.

## Consequences at the first-moment interface

`HomogeneousEvents.measure_root_eq_zero_of_square_affine_bound` discharges the
window and limit hypotheses of the existing Følner theorem. Perimeter-linear
and literal boundary-cardinality versions are included. Consequently
`measure_threeInfiniteClusters_eq_zero_of_square_affine_bound` and its
perimeter/boundary variants specialize three-separated-cluster exclusion on
any connected locally finite graph with vertices `ℤ × ℤ`.

Those three-cluster theorems still explicitly require finite-pattern insertion
tolerance, all-automorphism measure preservation, and a root-transitive family
of graph automorphisms. They also require the actual patched multi-centre
bound uniformly for every configuration at each scale: either an affine
$C,D$ linear bound, the standard $8n+4$ bound, or the exact boundary-card
bound. None of those is derived from the window construction.

## Remaining obligations

The central geometry requires more than a configuration-dependent multi-centre
forest: the follow-up [actual-grid density obstruction](SQUARE-ENCOUNTER-OBSTRUCTION.md)
proves that every vertex has patched arms at every scale in the all-open
configuration, with marked count $(2n+1)^2$. Thus no such zero-density, affine
or square-boundary bound for this patched event exists at all. A viable
replacement requires genuine exterior-cluster separation or an explicitly
proved support/a.e. argument, not merely routine forest pruning. Edge
translations are proved separately in `FK.BernoulliShift`; there is still no
cluster-count constancy, no new $q\ne1$ assertion, and no closed ordinary-BK
conclusion. All 19 declarations across both modules
pass the standard-three-axiom audit at default Lean 4.35 heartbeats.
