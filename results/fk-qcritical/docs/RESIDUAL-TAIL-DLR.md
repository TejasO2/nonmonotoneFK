# Residual tail agreement determines a common-specification DLR law

Public module: `FK.ResidualTailDLR`.

This module supplies the step **after** a residual argument establishes equality
on every exterior-tail event. It is not a general construction of that residual
and not a source-FK or general Theorem 5.1 uniqueness proof.

## A tail-measurable specification integrand

Fix countable edge coordinates, an actual `BoxExhaustion`, one boundary
assignment $\Phi$, and FK parameters $0<q$, $p\le1$. For any measurable event
$A$, `exteriorConditionalReal` is the real probability assigned to $A$ by the
finite FK conditional law at stage $n$. The assignment is fixed; this random
variable does not depend on whichever DLR law is later integrated.

The stage-$n$ value is measurable for the exterior of the stage-$n$ box. Since
any finite coordinate set eventually lies inside the growing boxes, discarding
the corresponding finite initial stages proves that
`exteriorConditionalLiminf`, the liminf of these stage values, is measurable for
the exterior tail sigma-field.

For a DLR law $\mu$, the public reverse-martingale result gives almost-sure
convergence of the stage conditional values. All values lie in $[0,1]$, so
dominated convergence applies. The exact DLR integral identities eventually
give the constant integral $\mu(A)$ for a finitely supported event $A$. Thus
`integral_exteriorConditionalLiminf_real` recovers that mass by integrating
the same tail-measurable specification integrand.

## Tail trims and the source-DLR corollary

For two laws $\mu,\nu$ of this **same** DLR specification, equal restrictions
to the exterior tail therefore imply equality of all finite-cylinder masses
and hence equality $\mu=\nu$. The converse is immediate, yielding the precise
`eq_iff_tail_trim_of_dlr` equivalence. Separate ENNReal and real-valued
interfaces give equality from equality on every measurable tail event.

No tail triviality, extremality, dominant, ordered coupling, closed boundary,
exchangeability, or additional regional-cofinality hypothesis is assumed by
this bridge. It does not show the tail trims are themselves equal.

`SourceUniqueness.eq_sourceDLR_of_tail_measureReal_eq` applies the same proof
to two members of one all-finite-region `SourceDLRMeasures Φ`. One arbitrary
`VertexExhaustion` is used only to express the reverse-martingale filtration;
source geometry is not a new hypothesis of this replacement step.

## Application to the existing nonexchangeable product residual

The doubled independent-product construction supplies tail equality when two
rate profiles differ only on the named finite set and the first rate profile
has a strictly positive lower bound. The wrapper
`...NonexchangeableInfiniteResidual.sourceLaw_eq_of_residual_tail_of_dlr` adds
actual membership of **both product sources in the same FK-DLR class** and
concludes that their laws are equal.

These hypotheses remain essential. The concrete product pair differing at
coordinate zero is not thereby claimed to belong to a common fixed-parameter
FK-DLR class. To close general source uniqueness one still needs the residual
for an arbitrary source pair, its full-mass tail event agreement, and the
common DLR requirements; the new theorem discharges only the subsequent
 tail-to-cylinder substitution. It does not solve all-cylinder noncofinality
by assuming it away.

See [the underlying residual construction](NONEXCHANGEABLE-INFINITE-RESIDUAL.md).
