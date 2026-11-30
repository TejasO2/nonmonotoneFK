# Finite minimum-edge terminal forests and disjoint clumps

`FK.TerminalForest` provides a genuine multi-marked terminal graph count. It
does not finish the disjoint-tile `hcount` or Burton–Keane.

## Minimal terminal-preserving subgraphs

Start with any finite graph and finite mark/boundary sets $M,B$. An
edge-minimal subgraph preserving reachability between $B\cup M$ is acyclic.
Every nonterminal leaf can be deleted while keeping terminal connections, so
in a minimal example every leaf belongs to $B\cup M$.

A `ThreeBoundaryTerminals G B x` certificate supplies three endpoints in $B$,
reachable from $x$ but unequal to it, with pairwise no walk avoiding `x`.
The first edge of a simple path from $x$ to each terminal witnesses the three
separated incident neighbours in any terminal-preserving subgraph, and these
neighbours are distinct. Thus marked degrees are at least three. Restricting
to the support removes all isolated vertices without losing that property,
and marked vertices themselves cannot be leaves under the certificate.
The finite forest branch/leaf inequality therefore gives $M.card≤B.card$.

There are both configurationwise `Folner.markedCount` forms and reindexed
forms, where target vertices may be a different type from the finite tile index.
The latter needs injectivity only on that index window.

## Simultaneous clump contraction

For pairwise disjoint clump carriers, `SameClump` is proved to be a setoid.
`contract` identifies each clump to a vertex and retains edges between distinct
classes, while singleton outsiders remain singleton. When each induced clump
is internally preconnected, original paths avoiding a class lift exactly to
incidence-avoiding walks. Consecutive representatives are joined inside their
common clump, so walks through other clumps are included rather than ignored.
This yields `incidenceAvoids` and a simultaneous three-boundary-arm transfer.

Its genuine next-step requirements remain: open-connected disjoint clumps from
`TrifurcationBoxAt`, incidence-separated boundary arms, injectivity of the
sparse index mapping, and a nominated boundary finset with an affine bound.
None is silently instantiated. No square-window count or global uniqueness
conclusion follows from the generic terminal theorem alone.
