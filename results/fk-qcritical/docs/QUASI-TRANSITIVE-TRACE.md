# Pair-closed traces and finite dependent-window derivatives

Public module: `FK.QuasiTransitive.Trace`, in `FK/QuasiTransitiveTrace.lean`.

This package proves finite pivotal-coordinate comparisons and their actual
infinite-product differential forms for an independent bond/activation reference
model. It is not an FK/DLR law comparison or a critical-point theorem.

## Pair-closed pivotal transport

For a support family with the essential self-covering condition
`e ∈ support e`, closing a pivotal bond and activating its matched support makes
the matched activation pivotal. The trace is closed under the involution swapping
`Sum.inl e` and `Sum.inr e`. Consequently
`paired_trace_pivotal_event_mul_le` gives
$\delta P(\text{bond pivot})\le 2P(\text{activation pivot})$.
The paired involution reindexes the activation sum exactly, so
`paired_trace_sum_pivotal_event_mul_le` introduces no orbit multiplicity or
hidden degree factor and does not require disjoint supports.

The affine Margulis–Russo theorem then yields two genuine derivatives in
`paired_trace_deviceEvent_differential_comparison`, with
$(\delta/2)D_p\le D_s$. The comparison is finite-trace and the independent
product is a reference law, not an enhanced FK block law.

## Finite dependence and actual infinite-product derivatives

`eventWeight_tracePivotal` identifies a finite-trace pivotal probability with the
corresponding actual infinite-product probability when the original event has
that finite dependent trace. At interior parameters the proof-free clamp equals
the unclamped parameter on a neighborhood of the differentiation point. Thus
`infiniteProduct_deviceEvent_differential_comparison` differentiates the actual
infinite-product event probabilities by eventual equality to finite trace
polynomials; there is no exchange of differentiation with an infinite-volume
limit.

For the matched quasi-transitive covering support,
`coveringActivationWindow` is the finite union of radius-`R` line-graph balls
around the metric arm bonds. The declaration
`dependsOn_deviceArmEvent_coveringSupport` constructs its finite dependent trace,
and the two final `coveringSupport_..._differential_comparison` theorems prove the
same differential comparison for actual covering-support arm probabilities. The
`_pos` form supplies the strictly positive interior `AGGadget.orMinorant`.

## Delimited scope

Self-covering is essential to the implant-close transport. This is not the
Aizenman–Grimmett sphere/rerouting argument for non-self-covered enhancements.
The paired window can grow with arm radius: no uniform-volume bound,
infinite-window derivative, parameter integration, positivity propagation or
strict critical shift follows. No stationarity, essentiality of arbitrary
enhancements, FK phase window, or Theorem 1.4/1.10/1.11 is claimed.
