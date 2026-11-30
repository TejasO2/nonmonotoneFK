# Exterior-separated bridge trifurcations

`FK.ExteriorSeparatedTrifurcation` is a deterministic graph-theoretic adapter:
three adjacent edges that are ambient bridges, rather than merely three open
arms, supply a simultaneous encounter forest. It is not a proof of the
Burton–Keane or FK-encounter input in the paper.

## Stronger arms and the centre argument

`ThreeBridgeArms G y` supplies three distinct neighbours `a,b,c` of `y`, with
ambient adjacency and `G.IsBridge` for each incident edge. A proof that any
walk between two arm endpoints contains `y` follows from prepending `y` to
another bridge arm and appealing to the other arm's bridge property. Expressed
without vertex-deleted graph notation, `mem_support_ab`, `mem_support_ac` and
`mem_support_bc` give genuine exterior separation.

This is stronger than the old `ThreeWayArms` predicate, which itself is
reconstructed at scale one. An arbitrary triple of distinct incident edges in
an acyclic graph constructs the stronger witness using
`ThreeBridgeArms.of_isAcyclic`, and `fourStar_threeBridgeArms` gives an
explicit four-star example. Hence these hypotheses are not vacuous.

## A canonical simultaneous forest

The subgraph `bridgeSubgraph G` retains exactly the ambient bridges. It is
acyclic for arbitrary vertex types, without a connectedness finiteness
premise: each retained edge is still a bridge after taking a subgraph. Local
finiteness follows by retaining neighbours.

Every bridge-arm centre has degree at least three in this same forest.
Consequently one canonical graph serves an arbitrary set of centres, and a
configuration-indexed version keeps every marked centre simultaneously. The
four-star concrete model proves `fourStar_degree ≥ 3`.

The result therefore unblocks the simultaneous forest argument only when the
exterior-separated bridge property is actually available. It does not claim
a non-isolated-vertex forest, a particular nominated leaf boundary, or
a global marked-count bound; those are separate requirements of
`markedCount_le_of_encounterForest`. Nor does it produce positive-density FK
bridge events, a first-moment expectation bound, root invariance, or a Følner
sequence by itself.

## Central cycles are incompatible

At ambient degree at most three, three bridge arms preserve all incident edges
in the forest. Hence one cannot have an ambient cycle at such a centre. This
proves a single-centre exclusion, not just a simultaneous geometric statement.
It applies directly to the finite lollipop and to `core 0` of the infinite
triangle-with-rays all-scales example: those centres cannot carry three bridge
arms at all. The ordinary all-scale counterexamples remain intact; they merely
show how much stronger this noncyclic bridge-separation requirement is.

All 22 principal declarations were rebuilt with the complete finite
encounter/counting dependencies from the pinned source on Lean 4.35 at default
heartbeats. Every axiom list contains only `propext`, `Classical.choice`, and
`Quot.sound`. No general multi-centre or cluster-count conclusion follows
until the further FK/geometric and probability inputs are supplied.
