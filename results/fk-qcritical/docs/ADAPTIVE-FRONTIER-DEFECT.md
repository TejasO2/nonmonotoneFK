# Adaptive-frontier defects and approximate replacement

Public module: `FK.AdaptiveFrontierDefect`.

This supplies quantitative replacements for two inputs still needed in the
source uniqueness argument: actual joint stopped conditional agreement and
unit totals for an arbitrary common upper law. It does not construct those
inputs from nonpercolation or compactness.

## One sufficient joint stopped stage

If the **actual joint** stopped conditional expectations of the first and
second event agree almost-surely at one stage index, the tower property gives
equality of their integrated real masses. No monotone region family, cofinal
limit or tail-triviality argument is needed for that single implication.

Hence a joint probability law's first two marginals are equal if, for each
finite-support cylinder, one suitable stage has this selective conditional
agreement. The stage may be a deterministic natural number chosen for that
cylinder. This is an analytic reorganization, not a proof that the conditional
agreement is supplied by FK DLR; selection likelihood bias remains a genuine
input.

## Exact upper-law stratum defect

For finite base $T$, define the actual full-region stratum total using
`ComparableNonpercolating.stratumTerm`. Then

$$\operatorname{totalDefect}(\rho,T)
 = 1-\mathbb E[\textstyle\sum_s \operatorname{stratumTerm}(\rho,T,s)]
 = 1-\left(\sum_s \operatorname{stratumTerm}(\rho,T,s)\right).\text{toReal}.$$

The module decomposes an event's DLR mass into exact event-valued terms over the
finite random regions. Finitely supported cylinders are enclosed once the base
covers their coordinates. Under stochastic domination of two canonical
finite-region DLR laws $\mu,\nu$ by any common probability law $\rho$,
frontier mass is ordered and the full upper stratum total is at most one.
The event-free FK mass is at most the whole connection term, so the per-stratum
event gap is bounded by the full mass gap.

Combining these facts with absolute summability gives the main quantitative
estimate, for each cylinder supported by the relevant base:

$$|\mu(A)-\nu(A)|\le\operatorname{totalDefect}(\rho,T).$$

Neither $\rho$ nor its conditional fibres must be DLR, exchangeable, tail
trivial, or a product. However, the lower laws and their finite-region-on-
finite-bases conditions are real hypotheses. The source-geometric wrapper
additionally requires the named nonpercolation hypotheses used to recover the
canonical-region specification.

## Remaining probabilistic content

A sequence of upper laws with defects tending to zero at one base identifies the
laws on every cylinder covered by that base. Zero defects at every finite base
give full canonical-region equality and, with the listed source hypotheses,
geometric source-DLR equality.

The following is **not** proved: nonpercolation of arbitrary $\rho$ alone gives
zero or asymptotically vanishing defect, nor does fixed-region conditioning
give the actual joint stopped agreement. To finish general Theorem 5.1 one
still must construct the adaptive replacement/appropriate sequence or prove
that agreement, then add source existence. This package replaces one global
unproved condition by a clear quantitative estimate; it is not a completion of
source-family singleton or enhanced uniqueness.

For the exact unit-total version on cactus geometry, see
[the enhanced unit-total guide](CACTUS-ENHANCED-UNIT-TOTAL.md).
