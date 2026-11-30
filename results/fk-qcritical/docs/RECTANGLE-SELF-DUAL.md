# Arbitrary-rectangle self-dual crossing transport

Public module: `FK.RectangleSelfDual`.

This generalizes the actual rotated complement construction from square grid
boxes to arbitrary dimensions. It establishes two kinds of statements: the
swapped-rectangle Bernoulli inequality and a separate **long-orientation**
critical lower bound. Neither is a wide-rectangle RSW theorem or Kesten proof.

## General dimension matching and walk transport

For public rectangle vertices and cells, the new maps

- `rectCellOfBox k n : BVert k n → DCell n k` and
- `rectBoxOfCell k n : DCell n k → BVert k n`

use the global quarter-turn $(x,y)\mapsto(y,k-x)$. Membership and inverse
formulas are proved on the actual box subtypes, not on a schematic square.

`rotatedRectCellHom` transports every honest closed-cell adjacency to an open
primal bond after complementation and the inverse quarter-turn. It gives a
genuine graph homomorphism and maps a closed bottom-to-top dual crossing of
$(n,k)$ to an open left-to-right primal crossing of $(k,n)$, with endpoint
coordinatization proved explicitly.

The exact rotated complement already sends Bernoulli-$p$ to Bernoulli $1-p$.
Thus the event inclusion has a valid probability inequality. Coupled with the
existing finite-box XOR, it yields for $k>0$ and every ordinary rate $p$,

$$1\le P_p(\operatorname{Cross}_{n,k})
 + P_{1-p}(\operatorname{Cross}_{k,n}).$$

At $p=1/2$, the two rectangle crossing probabilities have sum at least one.
These event dimensions are genuinely swapped; no lower bound on each factor is
inferred from two positive-dimensional events alone.

## Long-orientation bound and its limitation

For $0<k\le n$, a square crossing at parameters $(k,k)$ embeds into the taller
rectangle $(k,n)$ by the existing deterministic path monotonicity theorem.
Consequently

$$P_{1/2}(\operatorname{Cross}_{k,n})\ge\frac12.$$

The genuinely nonsquare family with $n=2k$ is an explicit corollary. This is a
long orientation **inclusion**, not a hard wide-aspect RSW amplification.

No reverse crossing equivalence, fixed-aspect wide-box lower bound, standardized
RSW/gluing, block first/second moment, critical percolation, threshold equality,
exploratory FK law or enhanced-window theorem is supplied. The other missing
Harris coexistence and Kesten-supercritical ingredients remain unchanged.

See also [the square-case transport](SELF-DUAL-CROSSING.md).
