# Normalized positive-defect frontier residuals

Public module: `FK.NormalizedFrontierResidual`.

Let `ρ` dominate a finite-region canonical DLR law `μ`, and let
`d = totalDefect ρ T > 0`. Since `μ` has unit full frontier total, the lower-
minus-upper full gaps, divided by `d`, are nonnegative and sum to one. They form
an actual `residualRegionPMF : PMF (Finset V)`, with pointwise mass identified
by `residualRegionPMF_apply`. Domination, not an upper DLR or unit-total
assumption, supplies nonnegativity.

For each event, `normalizedEventGap` uses that same denominator. It lies
between zero and the normalized full gap; therefore `residualPosterior` lies
between zero and one. Per-region `residualConditional` divides by the positive
normalized full gap and has an explicit zero convention on null regions. The
identity `fullGap * conditional = eventGap` is proved in both cases, so the
posterior is exactly the weighted sum under the constructed region PMF.

For an enclosed finite-cylinder event `A`, the checked recovery formula is

    μ.real A = upperReferenceEventSeries + d * residualPosterior(μ,ρ,T,A).

The reference series is the sum of `eventTerm ρ`; it is **not** asserted to be
`ρ.real A` or an actual conditional law of the possibly non-DLR upper law.

For two lower laws `μ,ν` below the same `ρ`, the reference cancels, giving

    μ.real A - ν.real A
      = d * (residualPosterior μ - residualPosterior ν).

Exact or vanishing residual-posterior deviation therefore identifies the lower
masses, even when the positive defects remain bounded away from zero; `0 < d <= 1`
suffices for the limiting argument. Every finite base and cylinder identifies
the whole laws. The source-DLR wrappers allow arbitrary nonpercolating common
stochastic dominants, with the converted nonpercolation facts supplied.

Residual-posterior coequality/convergence and the needed upper sequence are
still hypotheses. This is not a source-family singleton, arbitrary-dominant
Theorem 5.1, DLR construction, RSW or critical-value result. The already proved
zero-defect route is complementary, not silently reused for this positive case.
See [AdaptiveFrontierDefect](ADAPTIVE-FRONTIER-DEFECT.md).
