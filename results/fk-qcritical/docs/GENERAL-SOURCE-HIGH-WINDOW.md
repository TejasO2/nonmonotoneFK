# General-source dual domination and the high-primal window

Public module: `FK.GeneralSourceHighWindow`.

This module enlarges the complementary first-moment window from the selected
high-primal law to **every actual square-grid source-FK law**, without assuming
$\operatorname{criticalProb}<p$. Throughout,
$$0<q<1,\qquad 0<p<1,$$
and the at-most-one conclusions additionally require $4(1-p)<1$.

## Dual Bernoulli domination for every source law

The empty-device case of source Proposition 4.2 gives the uniform lower
comparison
$$\mathrm{Ber}(p)\preceq\mu$$
for any $\mu\in\mathrm{SourceFKMeasures}$. This comparison does not require
cluster existence, primal supercriticality or source uniqueness.

Open/closed complementation and the actual edge equivalence `gridCrossEquiv`
reverse stochastic order and complement product rates. Therefore
`stochDom_dual_bernoulliComplement_sourceFKMeasure` proves
$$\mu^*\preceq\mathrm{Ber}(1-p)$$
on the actual dual grid. This is only a domination result: no identification
of $\mu^*$ with the selected dual FK law is used or claimed.

The first-moment hypothesis implies that $\mathrm{Ber}(1-p)$ has zero
percolation at every dual root, so $\mu^*$ is almost surely nonpercolating.
The completed signed all-rectangle planar implication then gives almost-sure
`GlobalAtMostOne` for $\mu$ itself. The advantage of factoring the old
exact-one proof this way is that $\operatorname{criticalProb}<p$ was needed
only for existence; it is not needed here.

`exists_sourceFKMeasure_globalAtMostOne` uses actual source weak-limit
compactness to supply a law in the stated window, so the all-source conclusion
is nonvacuous.

## Common all-region source-DLR class

Source Proposition 1.8(2) now applies to every source law in the enlarged
window. Consequently `mem_sourceDLRMeasures_of_sourceFKMeasure` and its source
weak-limit form put every such law in every compatible all-region
`SourceDLRMeasures Φ`. The already-standard reverse inclusion gives
$$\mathrm{SourceFKMeasures}=\mathrm{SourceDLRMeasures}\;\Phi,$$
and any two compatible conventions have equal total classes.

These are set equalities of **classes**, not equalities of their members and
not a singleton theorem. They enlarge the preceding
[high-parameter common-specification result](HIGH-PARAMETER-SOURCE-FAMILY.md)
beyond the additional primal-supercritical regime.

## Exact remaining uniqueness input

With a supplied induced vertex exhaustion `E`, every source law $\mu$ and the
selected law now lie in the same restricted DLR specification. The general
tail-determination theorem therefore proves that $\mu$ equals
`highPrimalStageLaw` exactly when their exterior-tail trims agree.
Strong source uniqueness at the selected law is equivalent to every source
law sharing that tail trim.

That tail agreement remains **open**. Also unresolved are cluster existence
where $\operatorname{criticalProb}\ge p$ and the selected law's zero/one
branch. No source singleton, arbitrary dual FK identification, Theorem
1.4/1.10/1.11/5.1, RSW, enhanced AG or $p_c=1/2$ result is asserted.
See the selected-law predecessor [HighParameterCountWindow](HIGH-PARAMETER-COUNT-WINDOW.md).
