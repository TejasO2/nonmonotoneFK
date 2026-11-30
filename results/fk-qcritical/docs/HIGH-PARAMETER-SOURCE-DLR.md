# Selected high primal law in all compatible source-DLR classes

Public module: `FK.HighParameterSourceDLR`.

This proves that the already-selected `highPrimalStageLaw` is an **actual member**
of all compatible all-finite-region source-DLR classes in its high-rate window.
It is a membership/closure result, not source-class uniqueness or arbitrary-
source strong uniqueness.

## Exact parameters and classes

For

$$0<q<1,\qquad p_c<p<1,\qquad 4(1-p)<1,$$

the theorem gives, for every `SourceConvention` satisfying `IsSourceGeometry`,
`highPrimalStageLaw ∈ SourceDLRMeasures Φ`, and consequently membership in
the full source-FK family through that DLR branch.

The companion `mem_dlr_restrict_highPrimalStageLaw` proves the corresponding
membership in `DLRMeasures E.exhaustion (assignment E Φ)` for **every**
`VertexExhaustion`. This is deliberately not identification with the fixed
changing-face DLR/weak-limit class used earlier for law uniqueness.

`exist_high_primal_sourceDLR_member_q_lt_one` uses the genuinely proved nonempty
window, so it instantiates this conclusion above the actual ordinary threshold
at every $0<q<1$, rather than leaving parameters purely schematic.

## How membership is constructed

At closed exterior, the exterior-component free assignment becomes exactly the
singleton free boundary whenever the global vertex inclusion is injective.

Every embedded finite primal grid box then weakly nests into sufficiently large
square stages: the global vertex/edge carriers are cofinal, and their choice of
edge label orientation is preserved by the one-square embedding procedure.
The larger constant-free stage conditional law is DLR, so weak nesting gives
eventual small-box DLR, not a conditional assumption about some other class.

Finite-energy preserves at-most-one on closed exterior closures of the stage
limit. The selected stage law supplies this almost-sure at-most-one from ordinary
supercriticality plus complementary dual nonpercolation. Noncoherent weak-limit
stabilization and finite-energy exterior uniqueness then place the selected law
in the desired free DLR class on every induced vertex exhaustion.

At-most-one convention transport replaces the free convention by any supplied,
genuinely geometric source convention. Finally
`mem_sourceDLR_iff_mem_dlr_restrict`, applied after choosing an actual root-grid
vertex exhaustion, recovers membership in the all-region source-DLR family.

## Remaining uniqueness obstruction

A common member of all compatible classes does not show that the classes are
singletons. The source module still does not identify arbitrary source weak
limits or establish all-branch strong uniqueness. Nor does constant-free
rectangle duality directly cover canonical exterior-component boundaries:
distinct boundary vertices can be wired by an open exterior path in one convention and not
in the other.

This is an exact statement boundary. No `hAG`, enhanced equation (9),
nonvacuous-source-singleton, classical critical value or new pc bound is
asserted. For the fixed-stage convergence proof used here, see
[the high square-stage uniqueness guide](HIGH-PARAMETER-STAGE-UNIQUENESS.md).

## Enlarged selected-law window

The follow-up [HighParameterCountWindow](HIGH-PARAMETER-COUNT-WINDOW.md) proves
primal at-most-one from actual dual nonpercolation rather than ordinary
supercriticality. Replaying the closure above removes $p_c<p$ for the
**selected law's** compatible source-DLR/FK membership and restricted-DLR
extremality, leaving only $0<q<1$, $0<p<1$ and $4(1-p)<1$. This does not remove
that premise from all-source results or make any class a singleton.
