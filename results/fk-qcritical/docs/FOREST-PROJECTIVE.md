# Projective free-FK limits and sharp tree phase

Public module: `FK.ForestProjective`.

The finite identity $FK(q,p)=\operatorname{Bernoulli}(p')$ on labelled forests,
with $p'=p/(p+q(1-p))$, converges exactly to a genuine ordinary-product law
on every induced vertex exhaustion of a locally finite acyclic graph. On the
reduced-word tree this determines a sharp phase and a source singleton in the
specified regime.

## Exactly projective cylinders

For every finite box whose graph is a labelled forest, the normalized
free-boundary FK finite-volume measure and the prime-rate $p'$ product have
identical real masses for every cylinder inside that box. The proof uses the
finite forest FK=Bernoulli identity and the product's exact internal-restriction
identity; it is not an unidentified compactness argument with a chosen
cluster point.

Along any `BoxExhaustion` whose finite boxes are forests, every fixed finite
support is eventually contained in a box. Its cylinder masses therefore become
**literally constant** at large enough boxes, yielding `isFKLimit_free_forest`
for the homogeneous $p'$ product.

Every induced region of an acyclic locally finite simple graph is a labelled
forest. The free boundary has the correct singleton source outer-boundary
class, so `freeForestLaw` is an `IsSourceFKLimit` on every induced
`VertexExhaustion`. Consequently it belongs to actual `SourceFKMeasures` for
all $0<q$ and $0<p<1$, rather than merely dominating some weak-limit member.

## Sharp reduced-word-tree phase

On `Ultra.G`, this law is the homogeneous Bernoulli product underlying the
existing explicit criticality theorem. No square-grid or arbitrary-tree claim
is made. Algebra carries the rate normalization:
$$

 p'<\frac14\iff p<\frac{q}{q+3},\qquad
 p'=\frac14\iff p=\frac{q}{q+3},\qquad
 \frac14<p'\iff \frac{q}{q+3}<p.
$$

Hence the same free source law is almost-surely nonpercolating whenever
$p\le q/(q+3)$, **including equality**. For $q/(q+3)<p$, its global
percolating event has strictly positive real measure.

If $0<q\le1$, the classical ordinary upper rate is exactly the same prime
rate. At/below the threshold, classical upper nonpercolation thus supplies
the proved classical source-uniqueness input and
$$

 SourceFKMeasures=\{freeForestLaw\}.
$$

Membership is witnessed constructively in the same parameters, not inferred
from having one known common member.

## Scope

The phase and source singleton are not asserted for $q>1$, arbitrary graphs,
above threshold, enhanced enhancements, or the square lattice. The finite
projective law is valid in much broader interior $q,p$; it is only the sharp
critical/singleton application that is specialized. This is not general
Theorem 1.4/1.10/1.11/5.1, enhanced AG, or Harris/Kesten, nor tail-triviality or
unique cluster inference.

See [the forest-zero-defect machinery](FOREST-UPPER-ZERO-DEFECT.md) and
[the exact tree deactivation theorem](TREE-DEACTIVATION.md).

## At one original parameter, q<1 percolates while q=1 does not

The subsequent [ForestStrictQShift](FOREST-STRICT-Q-SHIFT.md) compares the actual
projective FK law against the classical singleton at one original $p$, not just one
effective rate or independent sample. Whenever $q/(q+3)<p<1/4$, the genuine
projective q-FK source member has positive percolation mass while classical
$(q=1,p)$ is the nonpercolating free-forest singleton. The explicit
$q=1/2,p=11/56$ instance has effective rate $22/67$. This is detailed comparison of
actual normalized FK models, not a claim of supercritical q<1 uniqueness.
