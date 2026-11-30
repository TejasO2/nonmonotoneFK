# Exterior first-height caps are simple four-cycles

Public module: `FK.FirstCrossingExteriorSimpleCycle`.

The cap's length-four closed walk is now proved to be a genuine
`SimpleGraph.Walk.IsCycle` in the infinite open grid. Every capped first-height
configuration contains such a simple cycle through its selected top dart.

## Explicit path and excluded base edge

The left riser, roof and reversed right riser form `capDetour`, with support
`[LL, UL, UR, LR]`. Coordinate contradictions prove all four vertices distinct,
so `capDetour_isPath` establishes not only distinct edges but the required path
property.

The base `s(LR, LL)` is horizontal. Exhausting `Sym2.eq_iff` proves it equals
none of the left riser, roof or right riser; a reverse-edge version is also
provided. Hence `Walk.cons_isCycle_iff` closes the detour by its base dart to a
simple cycle of length four.

For an attached selected top dart, `topDart_endpoints_eq_cap` puts the endpoints
in either order at the two lower cap contacts. One orientation uses the canonical
cycle directly; the other uses the reversed path. `exists_simple_cap_cycle`
returns a walk at `A.topDart.fst.1` with both `w.IsCycle` and `w.length = 4`.
Every `CappedFirstHeight` realization has such an attachment and cycle.

## Scope

The original exact cap mass $p^3$ is unchanged; there is no new probability
factorization here. No RSW, fixed-aspect crossing, random-contour resampling,
FK/DLR or criticality claim follows, and no numbered paper theorem is proved.
See the underlying [exterior-cap probability and geometry](FIRST-CROSSING-EXTERIOR-CAP.md).
