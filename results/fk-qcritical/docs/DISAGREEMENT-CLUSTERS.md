# Disagreement clusters and regional interchange

Public module: `FK.DisagreementClusters`.

Below a nonpercolating common upper configuration, disagreement clusters are
finite. The module also proves what measure preservation of a finite regional
interchange would imply. It leaves the actual FK interchange invariance open.

## Disagreement percolation geometry

`FK.Disagreement.config ω ξ` opens an edge exactly when two Boolean
configurations differ. If both lie below $η$, then every disagreement edge is
open in $η$: a disagreement between one open and one closed lower coordinate
forces the upper coordinate to be open. Thus every disagreement walk is an
actual upper-open walk.

Configurationwise, if $η$ is nonpercolating, for every root $o$ the set of
vertices connected to it by disagreement edges is finite. This statement is
about components in the disagreement graph. It does not claim that the total
union of all disagreement components must be finite.

The ordered-triple theorem retains the exact two candidate marginals and
upper-dominant marginal, both upper-order almost-everywhere statements, and
almost-sure finiteness of every disagreement component. The upper nonpercolation
hypothesis is transported through the dominant projection of the coupling;
no unconditional acyclicity or coupling independence is asserted.

## Finite regional interchange

For finite $R$, `swapInside R` exchanges the two candidates on $R$ and retains
the dominant verbatim. This map:

- is an involution with an explicit equivalence;
- preserves both candidate-below-upper inequalities;
- leaves the disagreement configuration unchanged;
- on pairs agreeing outside $R$, is the full exchange of the candidates; and
- transports a first-candidate event to the second-candidate event whenever
  the event depends only on $R$.

That last transport uses `DependsOnCoordinates A R`, not agreement outside
$R$; the sealed form is an additional specialization.

If regional interchange is measure preserving, these facts identify the real
mass of the coupled second-candidate event with the first. Marginal projection
produces equality of the corresponding masses under $\mu_1,\mu_2$. If every
finite region has the invariance, equality on all finitely supported measurable
events yields $\mu_1=\mu_2$.

These implications neither construct that invariance for FK strata nor infer
it from finite disagreement clusters.

## Nonvacuous independent example

On doubled coordinates $w\times\mathrm{Bool}$, take independent inhomogeneous
Bernoulli coordinates with the same rate on both copies of an edge. The
candidates are read from the two sides and the dominant is their Boolean join.

The regional coordinate permutation is explicitly involutive, and preserves
raw independent-product law. It commutes with the join, proving every finite
regional interchange invariant. Exact marginal computations identify both
candidate marginals with the original Bernoulli product, and order holds
pointwise. The general conditional equality theorem applies consistently to
this example (whose two candidate marginals are of course already equal).

This is not an FK/DLR/source pair and has no nonpercolation or critical-range
theorem. It verifies that the abstract interface has a real probabilistic
model rather than an empty hypothesis.

## Remaining FK step

For the actual closed disagreement stratum, one still needs interchange
invariance of the FK conditional law, including finite $q$-weights and
boundary handling. The package does not prove general Theorem 5.1, arbitrary
source uniqueness, finite FK weights on a switching island, a DLR singleton,
RSW or Harris/Kesten. See [the countable-carrier argument](COUNTABLY-SUPPORTED-DOMINATOR.md),
a different and restricted route.
