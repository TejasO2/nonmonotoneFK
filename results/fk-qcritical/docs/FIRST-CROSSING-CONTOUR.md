# Attached contours at first crossing height

Public module: `FK.FirstCrossingContour`.

This module explicitly attaches a genuine closed-cell dual path to a cut dart
in a first-successor open crossing. It goes beyond a bare predecessor dual box,
but is not a standard lowest-rightmost-crossing or RSW theorem.

## Projection and top-cut existence

Let $0<r$ and $H$ be first crossing height $r+1$. For a primal walk on the outer
box, clamp all vertex heights to the predecessor height $r$. A walk induction
proves one of two possibilities:

1. it contains a top horizontal dart whose immediately-below bond is an
   $hCut$ of predecessor left-reachability; or
2. all projected vertices remain left-reachable.

Allowed adjacency cases—including collapsed projections and horizontal top
steps—are checked directly. If the second case holds throughout a left-to-right
crossing, its left and right endpoints provide an open predecessor crossing,
contradicting minimality. Therefore a top dart occurs.

## Attached dual contour with remembered start row

`DualExteriorReach` records a genuine path in the closed-cell graph from either
exterior row. A cut-lifting induction (`AnchoredInv`) restarts at each new
exterior visit, so bottom-to-top components and top-to-top arcs are never
collapsed carelessly. In particular, a cut top cell need not connect to the
bottom exterior; it may have a top-to-top arc.

`FirstHeightAttachment` packages a self-avoiding primal left-to-right crossing,
one of its top darts at that cut, and the dual path with remembered starting
row. The dual endpoint has exact coordinates
$$

 (\min(x_0,x_1),r)
$$

for dart endpoints $x_0,x_1$. In square-grid incidence form,
$$

 A.dualEnd=dualLo(A.topDart.fst,A.topDart.snd).
$$

The public predecessor `DualBoxCrossing` is supplied separately. It is not
asserted to be the attached dual path. The attached path's starting row is an
explicit piece of the data, not hidden under a bottom-to-top claim.

## Rightmost attachment column and strata

There are finitely many possible attachment columns. `rightmostAttachmentColumn`
chooses their maximum and an actual package attaining it. This is a rightmost
**attachment column**, not a lexicographic maximum over arbitrary crossing
paths.

`AttachedStratum i` combines firstness with existence at $i$ and the maximality
requirement that every other attached column is at most $i$. Maximality is
essential: mere existence columns may overlap. The refined strata are unique
and disjoint, and cover the first-height event exactly. Consequently every
configuration measure decomposes into their finite sum over $i$.

Each attachment state depends only on genuine finite `boxEdges k (r+1)`
coordinates, giving finite-cylinder measurability. An ordinary Bernoulli event
supported on disjoint deterministic coordinates factors against each refined
stratum: $P(H_i\cap B)=P(H_i)P(B)$. This is off-support resampling, not
conditional independence given a random contour.

The attached interface is also constructed under horizontal reflection using
only firstness, deliberately with no assertion that the chosen rightmost
contour is pathwise equivariant.

## Example and scope

The public `topTwoOnly` one-open-edge configuration supplies nonempty attachment
data at positive height, with rightmost column zero and the established exact
dual face attachment.

There is still no prescribed lower start row, standard lowest/rightmost
primal path, simple dual contour everywhere, conditional free-region law above
or below a random path, fixed-aspect uniform crossing bound, RSW, Harris,
Kesten, $p_c=1/2$, FK/DLR or enhanced theorem.

See [the first-height roots](FIRST-CROSSING-HEIGHT.md) and
[the naive crossing-gluing obstacle](WIDE-CROSSING-JUNCTION-OBSTRUCTION.md)
for what already exists and what remains missing.

## An explicit capped exterior attachment

The follow-up [FirstCrossingExteriorCap](FIRST-CROSSING-EXTERIOR-CAP.md) supplies
three actual exterior bonds above each selected top dart. Because all their
coordinates avoid the whole attachment box, there is exact Bernoulli $p^3$
independence per stratum and after summing the disjoint column strata. It also
constructs an actual closed length-four walk, but not an `IsCycle`, RSW or
infinite-arm statement, and it does not create arbitrary random-contour
independence.
