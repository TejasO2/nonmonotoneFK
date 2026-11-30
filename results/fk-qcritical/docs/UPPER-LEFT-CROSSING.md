# Uniform upper/lower-contact square crossings

Public module: `FK.UpperLeftCrossing`.

On the actual even-height public box, `UpperLeftCrossing k m` selects horizontal
open crossings whose left-wall witness has second coordinate at least `m`;
`LowerLeftCrossing` uses the opposite inequality. The midline belongs to both.
Their union—not a disjoint partition—is exactly
`PrimalOpenCrossing ω k (2*m)`. Both selected events are proved measurable
through finite dependence on `boxEdges` and monotone under opening edges.

The explicit graph automorphism `(x,y) -> (x, 2m-y)` preserves left and right
walls, transports open reachability, and exchanges the upper and lower events.
It preserves every homogeneous Bernoulli law, so the two selected masses agree
exactly at every rate.

For equal-mass increasing events of probability `a`, FKG gives intersection
mass at least `a^2`; union/intersection accounting then gives
`(1-a)^2 <= 1 - P(A union B)`. Therefore

    1 - sqrt(1 - P(Cross(k,2*m)).toReal) <= P(UpperLeftCrossing).toReal.

The established self-dual square-crossing mass `>= 1/2` then gives both
selected probabilities at least `1 - sqrt(1/2)`, and hence at least `1/4`, on
every actual `(2*m) x (2*m)` even square with `m > 0`. This is a strictly
selected subevent with a positive bound uniform in scale.

The remaining classical lowest-crossing arguments—path-indexed strata,
off-stratum support and conditioning, and joining the reflected crossing with
the required vertical connection—are not supplied. No hard/wide-aspect RSW,
adaptive independence, Kesten block supercriticality, Harris/Kesten threshold,
critical nonpercolation, FK source or DLR statement follows. See
[WideCrossing](WIDE-CROSSING.md) and [the cap/rise support constructions](CROSS-CAP-RISER-FORK.md).
