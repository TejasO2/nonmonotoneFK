# One-box contraction for genuine trifurcations

`FK.BoxComponentContraction` constructs an arbitrary finite or disconnected
box's graph quotient without requiring internal connectivity or bridge edges.
The vertex `none` stands for the whole box, while `some` preserves each
exterior vertex.

## Exact incidence avoidance and attachments

Every original adjacency maps into the contraction up to reachability. Both
directions for walks avoiding the contracted vertex are constructed
inductively: `incidenceAvoids_iff_avoids_contractBox` gives exactly the
original walks using no dart in the box's incidence set, and
`incidenceAvoids_openGraph_iff` specializes it to actual open-edge connection.

If two exterior roots are openly connected in the ambient configuration but
separated after closing incidence, every original connection meets the box.
Its last exit provides an open attachment: a parent in the box, an exterior
stem with its open edge, and a suffix avoiding incidence back to the root.

Consequently a genuine `TrifurcationBoxAt` supplies three separated
attachments. In every subgraph preserving reachability from the contracted
vertex, its degree is at least three. The stronger local form needs
reachability only from that vertex, not preconnectedness of the entire graph.
This is genuine vertex-cut/quotient geometry, not a bridge-subgraph condition.

## Infinite reachability-preserving forest

The contraction is locally finite whenever the box is finite and the original
graph locally finite. Open subgraphs, finite-box contractions and their
prescribed subforests therefore have the required neighbor sets. The module
constructs an acyclic spanning forest preserving the contraction's entire
reachability relation, including every disconnected infinite component, and
proves degree at least three at the contracted vertex.

That is not a finite-window tree bound. It does not construct a simultaneous
disjoint-clump forest or merge overlapping boxes. Pairwise-disjoint tiles
need not be internally open-connected: simultaneous contraction must not
introduce artificial shortcuts. Terminal pruning, non-isolation, boundary
leaves and the final first-moment boundary estimate remain required before
applying the earlier forest-counting inequality or Burton–Keane.
