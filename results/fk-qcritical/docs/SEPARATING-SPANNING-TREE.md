# Genuine vertex separation survives every spanning tree

`FK.SeparatingSpanningTree` addresses the specific combinatorial defect in
using three disjoint rays as if they were a three-way cut. The corrected
condition is about **walk avoidance**, not bridge-only arms.

## Avoidance and first-edge transport

`Avoids G x u v` says that a `G`-walk from `u` to `v` has its complete support
outside `x`. Concatenation and reversal preserve it. If `T ≤ G` is connected
on the full vertex type and `a` is a `G`-neighbour of `x`, take a simple
`T`-path from `x` to `a`. Its first edge leads to some `u` with `T.Adj x u`,
and its remaining support avoids `x`; mapping that tail to `G` yields
`Avoids G x u a`.

Consequently, if three original neighbours of `x` are pairwise non-avoiding,
their nominated first neighbours in `T` are distinct. The theorem
`three_le_degree_of_three_separated_neighbours` concludes degree at least
three at `x` in **every** connected spanning subgraph `T`, even if `G` has
cycles. It does not require the three original edges to be bridges.

## Marked-count adapter

`markedCount_le_of_spanningSubgraph` applies this preservation to the existing
finite-forest theorem. Configurationwise connected acyclic spanning subgraphs
still have to be supplied, along with non-isolated and leaf-boundary
bookkeeping. Marked vertices must have three genuine pairwise separated
neighbours. The conclusion is the real marked-count bound by the nominated
boundary cardinality.

This is not a new arbitrary three-arm forest construction. In a cyclic example
where deletion of the centre does not split the three original neighbours into
separate components, the new premise is correctly absent. An all-open grid with
a single infinite cluster likewise does not by itself give the required
three-way exterior split.

The remaining Burton–Keane tasks are to produce the genuine finite-box
exterior-splitting trifurcations with positive probability under finite energy,
and to realize the required open trees or box contraction with the actual
boundary bound. This module solves none of those probability, planar or
infinite-volume steps.
