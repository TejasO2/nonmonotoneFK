# Strict midpoint-stratum defect on the enhanced cactus

Public module: `FK.CactusMidpointDefect`.

For every parameter in the explicit enhanced cactus interval, the literal
upper common dominant fails `HasUnitStratumTotals`. This is a negative result
about that particular normalization input, not a source-FK nonuniqueness
theorem.

## A coherent exterior-component convention

`FreeSourceConvention` constructs genuine canonical source data for an
arbitrary countable locally finite simple graph at $0<q$ and $0<p<1$. Each
induced finite vertex box has its explicit global embedding, and nested boxes
retain all endpoint maps.

The compatibility field is instantiated from the proved nested free-FK DLR
identity. The convention is the exterior-component partition itself, not a
constant-free replacement; it satisfies `IsSourceGeometry`. Its members
therefore satisfy the actual `CanonicalRegionDLR` equations on every finite
region. No uniqueness or nonpercolation hypothesis is introduced to make this
convention coherent.

## One-spoke FK conditional rates

Consider a triangle over a tree edge and its midpoint. The two spokes incident
to it are the left and right edges to the old endpoints. Each one-spoke support
is an actual induced box with its one bond inside and the other spoke outside.

The exact conditional law gives rate $p$ when the off-edge connection event
fails and $p'=\operatorname{prime}(q,p)$ otherwise. The canonical specification
event is identified with the genuine ambient off-spoke path event.

At $q<1$, the alternate two-edge path through the left spoke and direct edge
is a positive finite patch under every canonical DLR law, by finite-pattern
insertion tolerance. Its off-right event $C$ therefore has positive mass.
The one-edge integral formula gives $\mu(\text{right closed})>1-p'$, rather
than merely equality to the independent closed probability.

With the right spoke closed, every off-left path from the midpoint is
impossible: the only two incident edges are the closed left and right spokes.
The exact integral calculation therefore yields
$$

 \mu(\text{both spokes closed})
 =(1-p')\,\mu(\text{right closed})>(1-p')^2.
$$

This is a DLR conditional probability calculation; it does not infer
independence between the two coordinates.

## Singleton frontier and global defect

The ambient closed frontier of a singleton midpoint is exactly its two closed
spokes. In the literal enhanced upper product both auxiliary rates are exactly
$p'$, so the independent closed boundary mass is precisely $(1-p')^2$.

For the singleton base, `stratumTerm` reduces to that closed-frontier
probability (the free FK attachment factor is one). Thus the literal upper
singleton summand is strictly smaller than the corresponding canonical-DLR
summand. For the other regions, stochastic domination gives summand-by-
summand ordering. The canonical DLR/finite-region total is one, so
`ENNReal.tsum_lt_tsum` establishes a strict defect:
$$

 \sum_s\operatorname{stratumTerm}(\operatorname{upperLaw},T_{\mathrm{mid}},s)<1.
$$

At every $q=1/2$ and original $p\in[43/357,21501/178499]$,
source weak-limit compactness supplies a genuine candidate. The previously
proved cactus interval theorem supplies its upper dominance, nonpercolation
(and therefore finite regions), and canonical source-DLR membership. Hence the
final inequality is unconditional at those parameters and disproves
`HasUnitStratumTotals` for the literal upper common dominant.

## Consequences and scope

The unit-total sufficiency theorem remains valid as a conditional statement,
but this exact literal common dominant cannot meet its hypothesis anywhere in
the displayed enhanced interval. A different mechanism would now be needed:
a replacement dominant with vanished defect, a direct conditional-mass
argument, or another uniqueness route. None is supplied here.

There is no assertion that source laws are nonunique, no strict defect estimate
at every base, and no evaluation of the upper total. The theorem is neither
Theorem 5.1 nor a general enhanced/source result. Nor is it obtained by
interpreting the earlier one-triangle coefficient $F(4/207)$ as a global
defect; the singleton-midpoint finite-energy calculation is independent and
what lets the defect propagate through the series.

See [the enhanced cactus interval](EXPLICIT-CACTUS-GATE.md),
[the conditional unit-total mechanism](CACTUS-ENHANCED-UNIT-TOTAL.md), and
[the separate one-triangle computation](CACTUS-TRIANGLE-BLOCK.md).
