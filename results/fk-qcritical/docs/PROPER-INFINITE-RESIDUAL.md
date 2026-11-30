# A proper infinite equal-source residual-stage construction

Public module: `FK.ProperInfiniteResidual`, namespace
`FKLimit.JointStoppedKernel.ProperInfiniteResidual`.

This is a genuinely infinite instantiation of weighted residual recovery, with
proper, strictly increasing stages rather than the earlier finite stages that
are universal from stage one.

## Actual source and proper stages

The source is the actual constant-rate Bernoulli product on `ℕ → Bool`.
`source_mem_dlr` proves it is a `q=1` FK-DLR law for every exhaustion and every
measurable boundary convention. Two independent sources are coupled with their
pointwise Boolean join. Joint order and exact marginals are proved, and source
exchange is measure-preserving on the infinite joint space without any finite
type assumption.

The finite selection is `{0}` for an all-closed dominant, `range n` once an open
coordinate appears below `n`, and empty otherwise. `closedStage n` is
nonemptiness of that selection. Every stage is proper: `delayedOpen n` lies in
the successor but not the current stage. At interior parameters each positive
stage has probability at least `p`. The stages are measurable for the joint
selective tail and invariant under source exchange.

Their union is the whole joint space, hence selected mass tends to one. Raw
intersections and normalizers transform exactly under source exchange, giving
zero selected-posterior deviation on every source cylinder and an instance of
full-mass residual recovery.

## Regional cofinality is not assumed

On the all-closed branch the selection remains `{0}` forever, so this family is
explicitly not pointwise region-cofinal. That residual branch is retained in
stage exhaustion, not dropped. This demonstrates that full selected mass and
regional cofinality are distinct requirements; it does not evade the source
geometry issue in general adaptive applications.

## Scope

This is an **equal-source** residual construction. It proves no equality of
distinct nonexchangeable sources, no new global DLR uniqueness theorem, no
general `q<1` nonpercolation or phase theorem, and no agreement of arbitrary
stopped history conditionals. Its original-source/DLR nature is genuine, but
exact posterior equality comes from exchangeability of identical independent
sources.
