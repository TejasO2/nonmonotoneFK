# Six-block square-lattice first moments

Public modules: `FK.PcSquareSixCodes` and `FK.PcSquareSix`.

The six-block refinement rejects both square closures and six-step hexagon
closures, including those through the predecessor. It strictly improves the
previous four-block 75-code bound, yielding $p_c\ge350/1000$ and a larger genuine
source-FK uniqueness window. It is not a $75^2$ wrapper.

## Exact finite code enumeration

For each fixed incoming direction, the Boolean six-code rejects that direction's
reversal, all later immediate reversals, each of the four possible four-edge
closures, and each of the two possible six-edge closures.

The accepted codes are partitioned by sixteen two-step prefixes. Four incoming
orientations and $4^4=256$ suffixes per prefix are computed independently by kernel
`decide` at default options. Sixteen pairwise-disjoint append families give the
six-prefix-count table, whose totals are **543 for every incoming unit
direction**. This is a real finite computation, not an external numeric claim or
an enumeration of all $4^6$ codes in one opaque constant.

Public theorem: `FK.PlaneTopology.OrdinaryPrimalSubcritical.card_goodSixCodes`.

## Real self-avoiding path coverage

A realized prefix plus six new edges gives a seven-edge path. The source proves
noduplicity of actual `walkExtensions` by induction and identities the two anchor
vertices with the predecessor and current endpoint. Its finite-position noduplicity
then implies every rejection in the code, without assuming a classification of
loop shapes. Earlier prefix history may remove more paths, but the candidates are
a proved superset of the real six-step extensions.

Prefix/suffix decomposition therefore gives
$$\#\operatorname{walkLists}(6k+1)\le4\,543^k,$$
and ordinary independent-path cylinders give
$$\mathbb P(\mathrm{Arm}_{6k+1})\le4p(543p^6)^k.$$
Convergence of that geometric subsequence when $543p^6<1$ forces ordinary root
nonpercolation. An explicit rational instance proves
$$350/1000\le\operatorname{criticalProb}(\mathbb Z^2),$$
strictly beyond $339/1000$. It is not a connective-constant evaluation, an
endpoint statement, or sharp critical threshold.

## Full source-FK window and exact new instance

The existing zero-upper-root source theorem transports this to total square-grid
`SourceFKMeasures` singleton, a.s. nonpercolation and a.s. `GlobalAtMostOne`
whenever $543\,upperRateNN^6<1$; interior $q<1$ uses the exact prime rate form.

At $q=1/2,p=7/33$, the prime rate is exactly $7/20$. Then
$$543(7/20)^6=0.998178234375<1,$$
whereas the previous four-block $75(7/20)^4$ inequality fails. Hence there is a
fully explicit genuinely new full source-family singleton/nonpercolating/global-
at-most-one instance.

## Scope and build

No connective-constant computation, eight-block claim, sharp critical value,
$p_c=1/2$, eight-block or dual/DLR identification is implied. No endpoint
nonpercolation or FK enhancement theorem follows. See the preceding
[four-block enumeration](PC-SQUARE-FOUR.md).

The finite enumeration is expensive; `PcSquareSixCodes` must be built before
`PcSquareSix`. Both principal finite-cardinality and path/probability/source
declarations are included in the public axiom audit.

## Eight-block refinement

The follow-up [PcSquareEight](PC-SQUARE-EIGHT.md) extends the exact local
self-avoiding-code search to eight steps, checking all genuine collisions in the
predecessor/endpath window. Independently checked 4067 codes yield arm estimate
$4p(4067p^8)^k$ and improve the critical lower bound to $1769/5000=0.3538$.
At $q=1/2,p=1769/8231$, actual prime is $1769/5000$, so there is a new source
singleton while the previous six-block criterion fails. No critical identity or
endpoint result is added.

## All-distance decay and finite susceptibility

The continuation [PcSquareSixExponent](PC-SQUARE-SIX-EXPONENT.md) fills all
residue classes, proving an ordinary sixth-root exponential bound rather than a
subsequence-only arm bound. Point-to-point connection events are contained in the
corresponding diamond-level arms, giving finite susceptibility and an explicit
product of two geometric series. Upper Bernoulli domination transports the same
pointwise and aggregate bounds to every actual source-FK law inside the six-block
window, including $q=1/2,p=7/33$ when its proved arithmetic premise is supplied.
