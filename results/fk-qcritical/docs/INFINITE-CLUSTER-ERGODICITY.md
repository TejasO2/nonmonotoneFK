# Ergodic constancy of the full number of infinite clusters

`FK.InfiniteClusterErgodicity` defines the genuine number of infinite open
clusters as an extended natural number in $\mathbb N\cup\{\infty\}$. It is not
just an existence predicate or an `ExactlyTwoInfiniteClusters` event.

## Exact component transport

`OpenGraph G ω` is the repository's open subgraph. Its infinite connected
components form `infiniteOpenComponents`, and their `Set.encard` is
`infiniteClusterCount G ω : ℕ∞`. A graph automorphism induces an actual graph
isomorphism between the open graph of a configuration and its `permConfig`
image. The proof uses adjacency directly, not an invalid inference from
reachability. Consequently the infinite components and their full cardinal
transport exactly, pointwise, with no null set.

For each natural $n$, the threshold event is characterized by roots: `Fin n`
points with infinite open clusters pairwise not connected by open paths.
Countable graph types then make every finite threshold event measurable;
consecutive thresholds isolate each finite cardinal and hence also the top
stratum. No local finiteness or connectedness assumption is required for these
measurability statements.

## Ergodicity and the square lattice

Under one genuine `Ergodic (permConfig φ) μ` hypothesis on a probability law
over any countable graph, there is $\kappa\in\mathbb N\cup\{\infty\}$ such that
`infiniteClusterCount` equals $\kappa$ almost surely. For standard square-grid
Bernoulli bond percolation every nonzero translation instantiates this via
`FK.ArbitraryGridTranslation`, including diagonal translations and endpoint
parameters.

Stationarity without ergodicity is insufficient as a hypothesis here, and the
FK measures in the paper have not been shown ergodic. This major remaining
qualification is intentional: the result does not show $\kappa\le1$, exclude a
finite number greater than one or infinitely many infinite clusters, or
replace finite energy and the genuine trifurcation-box argument. It is a
measure-theoretic component of Burton–Keane, not Burton–Keane itself.
