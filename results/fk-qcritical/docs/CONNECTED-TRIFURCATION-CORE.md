# Finite open-connected cores behind a trifurcation box

`FK.ConnectedTrifurcationCore` exposes the root witnesses of the actual
`TrifurcationBoxAt`, and gives a rooted strengthening of its finite-enlargement
construction. The original finite box may be disconnected and its infinite
roots are outside it; a smaller connected core is kept separately.

## Rooted enlargement and a genuine open core

`RootedTrifurcationBoxAt` is exactly equivalent to the public predicate with
three explicit roots. In addition to the separated infinite descendants after
enlargement, `rootedTrifurcationBoxAt_mono` returns their connections to the
old roots avoiding only the old incidence set. This is stronger than retaining
only existential replacement roots.

The two original ambient open connections join all three original roots. The
union of their supports is finite and *internally open-connected*: any two of
its vertices are openly joined using edges internal to that support. The
construction uses actual open prefixes—not arbitrary adjacency in an ambient
box—and transports exactly under graph automorphisms.

`exists_openConnectedCore_trifurcationBoxAt` therefore produces finite $W,C$
with the original box inside $W$, an enlarged genuine rooted trifurcation at
$W$, $C\subseteq W$ internally open-connected, three distinct nominated
$c_i\in C$, and three ambient open attachments from distinct exterior roots
$z_i$ to these $c_i$. The $z_i$ are distinct and outside $W$.

`TrifurcationBoxAt.exists_connectedCore` is the unrooted projection: a finite
rooted trifurcation box carries a finite open-connected core inside an enlarged
trifurcation box.

## What the theorem does not bound

The two original ambient paths are finite at each input, but can have
arbitrarily large length and can leave the original box. Hence there is no
uniform radius or cardinality estimate in terms of that box and no guarantee
that the core lies in the original sparse tile. Attachments to the core may
also traverse other clumps.

This is the local refinement only. Simultaneous open-connected clumps,
terminal pruning, nominated boundary sets and the actual sparse-tile count
remain independent obligations. The terminal-count interface must not be
invoked as if the radius or global boundary bound were supplied here.
