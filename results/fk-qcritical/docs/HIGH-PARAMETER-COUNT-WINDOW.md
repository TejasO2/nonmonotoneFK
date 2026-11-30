# High-parameter dual transfer, source membership, and the zero/one count

Public module: `FK.HighParameterCountWindow`.

Throughout, the primal conclusions concern the **selected**
`highPrimalStageLaw`, with
$$0<q<1,\qquad 0<p<1,\qquad 4(1-p)<1.$$
The new at-most-one and selected-law membership results do **not** require the
former additional assumption $\operatorname{criticalProb}<p$. They still do
not decide whether infinite clusters exist.

## Selected crossed-dual law

`stageDualCrossLaw_mem_sourceFKMeasures` places the selected crossed dual in
the actual source-FK family on the dual grid, for any supplied vertex
exhaustion. Its singleton crossed-DLR membership and tail zero–one law give
extremality, after which the existing extremal-crossed source-limit bridge is
used.

At prime-subcritical rates, actual classical source uniqueness identifies
this selected dual with the classical nonpercolating dual source law. Hence
`ae_nonPercolating_stageDualCrossLaw` has full dual force; primal
supercriticality is not an input.

`map_dualMeasurableEquiv_highPrimalStageLaw` proves exact equality of the dual
pushforward of `highPrimalStageLaw` with this selected crossed dual. This is a
measure identity, not just equality of finite-cylinder marginals. Applying
the signed square-grid planar theorem therefore proves almost-sure
`GlobalAtMostOne` for the selected primal law throughout the complementary
first-moment window.

## Compatible source-DLR membership and extremality

The old selected-law DLR closure used primal supercriticality only through its
at-most-one input. Replaying that proof with the new dual argument gives
`mem_dlr_restrict_highPrimalStageLaw_of_dual_window` on every supplied induced
vertex exhaustion, `mem_sourceDLR_highPrimalStageLaw_of_dual_window` for every
compatible geometric source convention, and consequently membership of this
selected law in the total source-FK family.

Its established tail triviality then makes it extremal in every such
restricted DLR simplex to which it belongs. This is not extremality of other
members and not a singleton theorem. In particular, this enlarges the scope
of [the original selected-law membership](HIGH-PARAMETER-SOURCE-DLR.md), not
of the all-source family equality at supercritical parameters.

## Cluster count is zero or one, with the branch still open

The preceding [translation-ergodicity theorem](HIGH-PARAMETER-ERGODICITY.md)
gives an almost-sure constant `infiniteClusterCount` for every nonzero square
translation. Intersecting that good set with almost-sure at-most-one forces
the constant to be $0$ or $1$. The equivalent disjunction of the two almost-
sure count statements is also proved.

Neither the complementary first-moment inequality nor this argument identifies
which branch holds. Under a separate ordinary supercritical hypothesis the
already established exact-one results still apply. No arbitrary-source
ergodicity or tail agreement, source-family singleton, general Theorem
1.4/1.10/1.11, Theorem 5.1, RSW, or $\operatorname{criticalProb}=1/2$ claim
follows.
