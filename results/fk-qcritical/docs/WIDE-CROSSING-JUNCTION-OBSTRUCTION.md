# Obstruction to naive wide-crossing gluing

Public module: `FK.WideCrossingJunctionObstruction`.

Two touching square horizontal crossings and a vertical crossing of the
corresponding wide rectangle do **not** suffice to produce a horizontal
crossing of that wide rectangle. This is a scale-parametric lattice
counterexample to that exact inclusion, not a counterexample to RSW.

## The actual configuration

For $n>0$, `obstacleConfig n` opens precisely the bonds in three paths:

1. the left half-box bottom segment from $(0,0)$ to $(n+1,0)$;
2. the right half-box top segment from $(n+1,n)$ to $(2n+2,n)$; and
3. the far-right vertical segment from $(2n+2,0)$ to $(2n+2,n)$.

The first path witnesses `PrimalOpenCrossing (obstacleConfig n) n n`. The
second, after horizontal translation by $(n+1,0)$, witnesses the right
half-box square horizontal crossing in the same height. The third gives a
vertical crossing of the complete wide box of cell-width parameter $2n+1$
and height $n$, namely the rectangle with horizontal endpoints $0$ and
$2n+2$.

Finite top/bottom-row and wall-walk inductions construct these three actual
events. The target horizontal event is over the same actual wide box.

## Why the three crossings fail to join

`obstacle_bondOpen_ends` proves that every open adjacency has both endpoints
on one of these three segments. For positive $n$, any open reachable
component starting on the left bottom segment stays in it. A left-wall vertex
outside that segment cannot take any open step, so its reachable component is
a single vertex.

Consequently there is no open horizontal crossing of the wide box. In
particular,
$$

 \operatorname{NaiveGluingPremise}(n)\not\subseteq
 \operatorname{PrimalOpenCrossing}(2n+1,n)
$$

for every positive $n$. The wide vertical crossing touches the right-hand
horizontal crossing, which is irrelevant to a horizontal path starting on the
left; an arbitrary vertical crossing need not touch the selected left path.

## Positive mass of the same failed premise

Shifted horizontal crossings depend on finitely many translated bonds and are
increasing under pointwise Boolean order. This supplies genuine finite
cylinder measurability and monotonicity, rather than treating translated
events as if measurability were automatic from symmetries alone.

Ordinary-product FKG bounds their intersection by a product of probabilities.
The public horizontal and vertical critical $\ge1/2$ bounds then yield, for
$n\ge2$,
$$

 P_{1/2}(\operatorname{NaiveGluingPremise}(n))\ge
 \left(\frac12\right)^3=\frac18.
$$

The obstruction therefore persists on an event of uniformly positive
probability in this scale range. It is not repaired by claiming a zero-mass
exception.

## Scope and required extra selection

Nothing here disproves rightmost-crossing selection, reflection, RSW,
Harris/Kesten, any ordinary passage-time threshold, or any FK-source result.
It shows precisely that a gluing proof needs additional restrictions such as
selected paths with dual-boundary control: the three displayed crossing
events alone cannot provide a deterministic junction. The verified planar
cell-chain junction operates with extra geometric data, not these three
unrestricted crossings.

See [the verified wide-crossing junction](WIDE-CROSSING.md) and
[the connected four-wall event](FOUR-WALL-CONTACT.md), neither of which is
refuted by this example.
