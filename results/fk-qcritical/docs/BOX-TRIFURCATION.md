# Genuine finite-box trifurcations and finite-energy positivity

`FK.BoxTrifurcation` replaces the failed ray-encounter condition by true
exterior splitting. A finite box is a trifurcation if forbidding every edge
incident to it leaves three infinite, pairwise disconnected open clusters
whose representatives are connected in the original configuration. Nothing
requires those edges to be bridges or the arms to be disjoint rays.

## Configurationwise patch

Starting with three genuinely infinite separated open clusters on a connected
locally finite graph, choose a finite connected box containing their original
root triples and exterior assembly stems. `boxPatch U A ω` opens every internal
edge of `U`, keeps the three selected attachment edges open, closes all other
incident edges, and changes nothing outside the incidence set. Connections
avoiding that set are therefore preserved exactly, while the opened connected
box joins the three stems.

This produces a true trifurcation configuration. Local finiteness makes the
changed coordinates finite, and an explicit `PatchIndex` plus
`Function.updateFinset` realizes the patch. Under the actual
`FinitePatternInsertionTolerance` hypothesis, positive probability of three
separated infinite clusters consequently gives positive probability of the
measurable some-finite-box event. An interior Bernoulli specialization is
included.

The event and its `TrifurcationBoxTouchingAt y` local version have exact
automorphism covariance. Given all-automorphism invariance and explicit graph
shifts taking a root to every vertex, every root has positive probability of
belonging to a trifurcation box. That event is packaged as the existing
`Folner.HomogeneousEvents` structure, not as a new invariance axiom.

## A necessary sanity check

`not_trifurcationBoxAt_grid_allOpen` shows the all-open square grid satisfies
no finite-box predicate. Avoiding its finite incidence set is exactly closing
precisely that finite coordinate set; the repository's finite-closed-cut
theorem leaves at most one infinite exterior cluster, contradicting three-way
separation. This is how the old all-open ray marker is excluded.

## Remaining, central obligation

No configurationwise finite-window boundary count for the new boxes is
provided. Consequently this package cannot yet be fed to the square-grid
Følner contradiction. The positive three-cluster probability and automorphism/
root-transitivity assumptions remain genuine inputs. This is the finite-energy
and local-geometry part of Burton–Keane, not almost-sure uniqueness of infinite
clusters or an FK main theorem.
