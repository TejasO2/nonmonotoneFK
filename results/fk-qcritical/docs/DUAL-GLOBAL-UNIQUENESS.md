# Reversed square-grid global planar uniqueness

Public module: `FK.DualGlobalUniqueness`.

The signed-grid development already proved that dual nonpercolation gives
primal at-most-one. This module proves the opposite configurationwise
implication: primal `NoInfiniteOpenCluster` gives `GlobalAtMostOne` for the
complementary face-dual. No probability measure or stationarity is needed.

## Double dualization is a translation, not the identity

The four adjacency-orientation calculations give
$$\operatorname{gridCrossEquiv}^2=\operatorname{edgeTranslation}(-1,-1),$$
while the inverse square is translation by $(1,1)$. Consequently, double face
complementation returns the original configuration only after permutation by
`gridTranslationIso (-1,-1)`. The translation is retained explicitly in
`dualConfig_dualConfig_gridCross`.

Generic graph-automorphism lemmas prove invariance of both nonpercolation and
`GlobalAtMostOne` under `permConfig`. Applying the existing square-grid
configurationwise theorem to the complementary configuration therefore proves
`globalAtMostOne_of_noInfiniteOpenCluster`: primal nonpercolation implies dual
at-most-one. `dualNonpercolationForcesPrimalAtMostOne_crossSymm` discharges the
corresponding existing predicate for `gridCrossEquiv.symm`.

The all-closed primal is nonpercolating and its dual is all-open. The latter is
proved to have an actual infinite open cluster, so the main implication is not
vacuous through lack of a dual cluster.

## Scope

This supplies reverse planar geometry, not primal existence, exact-one or
coexistence. It does not identify double dualization with an unshifted graph,
prove strong FK/source uniqueness, construct general continuous embeddings,
determine the selected high-law zero/one branch, or prove Harris–Kesten,
$p_c=1/2$, or any numbered main theorem. See the forward
[all-rectangle signed-grid theorem](SIGNED-GRID-GLOBAL-UNIQUENESS.md).

## Source-dual existence assembled with the reverse direction

The follow-up [SourceDualExactWindow](SOURCE-DUAL-EXACT-WINDOW.md) uses this
configuration theorem after upper-Bernoulli domination makes every source primal
nonpercolating. Complementing the source upper bound gives a supercritical lower
ordinary dual product in the stated Peierls window, so the dual pushforwards have
both existence and at-most-one: actual dual GlobalExactlyOne, with no dual FK law
identification. The fully explicit nonvacuity point is $q=1/2,p=1/1000$.
