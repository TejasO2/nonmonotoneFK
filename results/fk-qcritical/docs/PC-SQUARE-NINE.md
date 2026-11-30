# Nine-block square-lattice first moments

Public module: `FK.PcSquareNine`.

The generic path-coverage theorem represents every actual finite self-avoiding
extension, at every depth, by the existing local DFS candidates. Consecutive
vertex displacements are inverted by `stepCode`/`appendCode`; predecessor,
endpoint and all appended vertices are transported by translation. The proof
uses real `Nodup` and grid adjacency, not a finite list of guessed collision
patterns. As a regression check it recovers the older depth-eight bound `4067`.

Four independent default-heartbeat `decide +kernel` calculations certify
`localCount = 11025` in each incoming direction. This gives

    #walkLists(9k+1) <= 4 * 11025^k,
    P(Arm_(9k+1)) <= 4p * (11025 p^9)^k.

Hence ordinary root and global nonpercolation hold whenever
`11025 p^9 < 1`, and `grid_critical_lower_711_2000` proves

    711/2000 = 0.3555 <= pc(square lattice).

This strictly improves `1769/5000 = 0.3538`; the eight-block test fails at
`711/2000`. These are block-range inequalities at distances `9k+1`, not an
all-distance exponent or an exact critical value.

The established source comparison assembly also gives an actual
`SourceFKMeasures` singleton, almost-sure nonpercolation and global at-most-one
when `11025 * upperRateNN(q,p)^9 < 1`. At `q = 1/2, p = 711/3289`, the prime
rate is exactly `711/2000`; the new hypothesis holds and the previous
eight-block source test fails. No new source-uniqueness mechanism is used.
No connective constant, endpoint result, RSW, general enhanced phase or
Harris/Kesten theorem follows. See [PcSquareEight](PC-SQUARE-EIGHT.md).
