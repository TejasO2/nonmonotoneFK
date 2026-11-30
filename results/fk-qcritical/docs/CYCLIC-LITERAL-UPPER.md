# A positive simple-cycle stratum-total obstruction

Public module: `FK.CyclicLiteralUpper`.

This computes an exact cyclic counterexample to a universal
`HasUnitStratumTotals` principle for the literal upper product. It is finite,
with a genuine simple triangle and positive parameters; the infinite-cactus
hypothesis is a separate question.

## Literal inhomogeneous rates

The ambient graph is the complete simple graph on `Fin 3`, with $q=p=1/2$,
one direct edge in the cycle family, no star edges, and auxiliary path exponent
$2$. At these parameters, the upper enhancement subtracts $1/24$ from $p'=2/3$.
Consequently the direct upper rate is

$$2/3-\frac1{24}=\frac58,$$

while each auxiliary edge has rate $2/3$. They are proved to be the rates in the
configured `SourceWindow.upperLaw`, not chosen for a simplified test model.

## Base-pair stratum from independent closed auxiliaries

For base $R=\{0,1\}$, the other two edges lead outside the base. The base-
pair exterior-frontier event therefore asks that both be closed. Under the
literal independent upper product, the closed version of the actual product
marginals gives

$$(1-2/3)^2=1/9.$$

The base-pair stratum term is exactly this probability.

## Full-triangle attachment probability

The full region admits only its two usual extrema. The full exterior frontier is
univ, so the remaining term is the free FK probability of
`interiorConnects {0,1}` in the actual region box: every region vertex attaches
to the base.

The two base vertices connect to themselves. Therefore the only nontrivial
requirement is that vertex 2 reach either base vertex. In the free triangle
connection graph, this fails exactly for all-closed configuration (weight
$1/64$) and direct-edge-only-open (weight $1/32$). Those weights sum to $3/64$.

`tri_free_partitionFunction` also enumerates all eight configurations with
their actual component counts and proves $Z=23/64$. The full attachment mass
is therefore

$$1-\frac{3/64}{23/64}=\frac{20}{23}.$$

The computation does not presuppose an orientation from `Sym2.out`. An explicit
free-transport scheme compares the region's own endpoint orientations with a
representative labelled triangle through unordered `Joins`; labels like `01`,
`02`, `12` are tracked throughout. This is what establishes that the literal
`regionBoxOf` attachment mass equals the enumerated canonical-triangle mass.

## The exact below-unit total

The only finite vertex subsets containing the base are the base pair itself and
the full triangle, so all other strata have zero term. The exact total is

$$\frac19+\frac{20}{23}
 = \frac{23+180}{207}=\frac{203}{207}=1-\frac4{207}.$$

Thus `not_hasUnitStratumTotals_enhancedUpperLaw` holds for the literal
configured enhanced product, at strictly positive $q<1$ and $0<p<1$. This is a
cyclic below-unit counterpart to the separate over-unit two-vertex $7/6$
obstruction. It does not contradict domination-dependent defect bounds, nor does
it prove that cactus unit totals vanish or are deficient.

It proves no source-DLR singleton, strict enhanced critical interval, milestone
Theorems 1.4/5.1, or critical threshold identity. What it rules out is relying on
a universal coefficient-normalization proof that does not use the graph's actual
closed-frontier and geometric selection information.

For the over-unit small counterexample see
[that finite obstruction](LITERAL-UPPER-UNIT-TOTAL-OBSTRUCTION.md).
