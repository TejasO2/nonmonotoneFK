# Ordinary exact-one bond percolation on the square lattice

Public module: `FK.CoarseBondSite`, namespace `FK.OrdinaryExactOne`.

This proves exact-one ordinary Bernoulli bond percolation above the actual root
threshold, and count-zero below it. It does not identify `criticalProb = 1/2`
or prove an enhanced FK phase.

## Exact two-bond blocks to BBR sites

`orientedEdgeEquiv` is a bijection between `BBR.Site 2 × Fin 2` and the actual
square-lattice bonds. At each site, its outgoing east/north bonds form one
two-bond block; the blocks are disjoint and cover all bonds. The AND map of one
block has exact Bernoulli law at `p²`, with the full infinite-product
computation, and the whole `activeConfig` map pushes ordinary bond percolation to
BBR independent site percolation at `p²`.

Finite occupied coarse walks become genuine ordinary open-bond walks. Every
infinite coarse cluster injects into the actual ordinary open-bond cluster of
the corresponding root. Consequently nonzero site percolation at `p²` gives
nonzero root percolation at `p`; no domination substitution is required. The
existing Peierls site theorem then supplies an interior positive root parameter,
proving `criticalProb < 1`, while the first-moment theorem supplies `1/4` as a
lower bound.

## Exact-one above the threshold and zero below

`GlobalExactlyOne` is literally `HasInfiniteCluster ∧ GlobalAtMostOne`, and is
proved equivalent to `infiniteClusterCount = 1`. Positive root percolation uses
the ordinary zero-one law to imply almost-sure existence, while classical
Burton–Keane gives almost-sure at-most-one; their conjunction is actual
exact-one, not merely positive probability of it.

For `0<p<1` strictly above `criticalProb`, both count-one and full mass of the
count-one event follow. Below it, strict nonpercolation gives count-zero and
full mass of the zero event, with an unconditional explicit instance at
`baseRate = 1/8`. Separate constructed examples show an interior exact-one
parameter and an interior parameter strictly above the actual threshold.
Equality with the threshold and its exact numerical value are not asserted.

## Scope

All results are ordinary Bernoulli bond percolation (`q=1`). They do not prove a
general FK/DLR singleton, all-rectangle rotation family, canonical crossed free-
DLR singleton or enhanced phase theorem.
