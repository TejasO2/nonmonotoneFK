# Nondegenerate full-mass closed-stage instances

Public modules: `FK.FullMassClosedStages` and `FK.FullMassTwoEdgeStages`.

These instantiate the analytic `WeightedResidualReverse` hypotheses on two finite
FK examples. They do not provide the general infinite adaptive source-DLR
construction required by Theorem 5.1.

## Actual finite-box DLR example for every cylinder

`FullMassClosedStages`, namespace
`FKLimit.JointStoppedKernel.PositiveCofinalFiniteFK`, uses the real free one-edge
FK law at `q=p=1/2`. `freeDLR_actual` proves the actual finite-volume DLR
equation, and `freeDLR_interior_marginal` identifies its source with that law's
interior marginal. The all-open/all-closed masses are exactly `2/3` and `1/3`.

Two independent copies are recorded with their Boolean join. The resulting
product–join law is exchangeable by actual point-mass computation. At stage zero
the full-mask selection is full only for the all-open dominant, so its mass is
`8/9` and its complement `1/9`; every positive stage is universal. The stages are
measurable, increasing, and exhaust the universal joint-tail event. Both stopped
readouts are closed on every full-mask stage.

Source exchange fixes stages and swaps raw first/second intersections, so
`condReal_first_eq_second` proves exact selected-posterior equality for **every**
source event before normalization. Full-mass residual recovery consequently
applies at its proved scope. This example concerns two copies of the same source;
it does not prove uniqueness of distinct all-region source laws.

## Distinct finite sources on one cylinder

`FullMassTwoEdgeStages`, namespace
`FKLimit.JointStoppedKernel.PositiveCofinalTwoEdgeFK`, uses the actual distinct
nonexchangeable two-edge finite FK sources, only for `interiorOpenEvent`.
Stage zero equals the original closed dominant event with mass `1/6`; its
complement is the original noncofinal event with mass `5/6`, explicitly retained
rather than declared null. Positive stages are universal.

At stage zero selected-posterior agreement is the proved closed-stratum identity.
At positive stages it reduces to both original interior-open marginals being
`2/3`, with their full closed and noncofinal contributions. Selected deviation
is identically zero and full-mass residual recovery gives the corresponding
interior-open mass identity. No all-cylinder agreement or source DLR assertion
is supplied for this model.

## Limitations

Both stage families are universal from stage one and both exhausted tail events
are `Set.univ`. They do not construct a strict infinite sequence of proper
closed stages on an infinite graph, an all-regions `SourceConvention`, or
almost-sure cofinality of the paper's dominant-selected adaptive regions. The
second selection is a new pointwise-cofinal example, not evidence that arbitrary
original noncofinal stages have limiting full mass. A subsequent
[proper nonexchangeable infinite-tail example](NONEXCHANGEABLE-INFINITE-RESIDUAL.md)
supplies distinct sources with exact exterior-tail residual equality and a
rigorous all-cylinder obstruction, but still no general DLR or all-cylinder
uniqueness theorem.
