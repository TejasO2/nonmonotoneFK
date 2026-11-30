# Selected dual/source-DLR identification

Public module: `FK.SourceDualDLRIdentification`.

This is a genuine dual/source identification, not just the preceding stochastic
dual mass or cluster-count bounds. At a high rate $r$, every source law at the
literal low primal parameter $p=\operatorname{dualParameter}(q,r)$ has its
actual face-dual pushforward exactly equal to the selected `highPrimalStageLaw`
at $r$ and hence belongs to every compatible high-rate source-DLR class and the
high source-FK family.

## Parameter window and low-primal singleton

Assume $0<q<1$, $0<r<1$, and $4(1-r)<1$. The identity
$\operatorname{prime}(q,\operatorname{dualParameter}(q,r))=1-r$ makes the
selected crossed law prime-subcritical at every root. It is itself an actual
low-primal source-FK member. Classical subcritical source uniqueness therefore
identifies every low-primal source-FK member with that exact selected crossed
law, not with some arbitrary hypothetical law.

The low primal rate is literally the FK planar `dualParameter q r`; no arbitrary
exterior rectangle equation is assumed.

## Two crossings and translation cancel exactly

The already proved inverse-dual formula maps `highPrimalStageLaw` back to that
crossed law. Applying the actual `gridCrossEquiv` dual once more gives two
crossings. `map_dual_map_dual_gridCross` proves this equals configuration
translation by $(-1,-1)$, not the identity. The separately established
`map_highPrimalStageLaw_translation` cancels exactly that diagonal translation.
Consequently
$$\operatorname{dual}(\mu)=\operatorname{highPrimalStageLaw}(q,r)$$
at both the `Measure.map` and `ProbabilityMeasure.map` levels.

The selected high law was already proved to be a member of all compatible
source-DLR classes and of the whole high-rate source-FK family in the same
first-moment window. Thus the pushforward has true membership, not merely
stochastic domination. Compactness supplies a low-primal source weak limit and
makes the class-identification nonvacuous.

## Exact-one phase and explicit point

With the additional inequality $\sqrt{169/170}<r$, the identified law has
almost-sure `GlobalExactlyOne` by the controlled source-dual phase theorem.
The fully explicit point $q=1/2,r=999/1001$ has
$\operatorname{dualParameter}(q,r)=1/1000$. The package therefore supplies a
low-primal source law at $q=1/2,p=1/1000$ whose actual dual pushforward is in
every supplied compatible high-rate source-DLR class and has exactly one infinite
cluster almost surely.

## Scope

This identifies the dual of a **low-primal singleton source family** at the
particular dual parameter. It does not say every unrelated high-rate source law
has this image or prove high-rate uniqueness, tail agreement, arbitrary-rectangle
duality, arbitrary-boundary DLR transport, Theorem 1.11/Theorem 5.1, or
$p_c=1/2$. The exact-one phase retains both the first-moment and stated Peierls
inequalities.
See the preceding [dual-phase window](SOURCE-DUAL-EXACT-WINDOW.md) and
[reverse planar geometry](DUAL-GLOBAL-UNIQUENESS.md).

## Exact reverse image and high singleton condition

The follow-up [HighSourceDualPreimage](HIGH-SOURCE-DUAL-PREIMAGE.md) shows that
the full inverse image of the low-primal source family under the actual dual
map is precisely `{highPrimalStageLaw}`, even over arbitrary probability
measures. The diagonal translation's injectivity is decisive. Dual-compatible
high sources are therefore a singleton, while unrestricted high uniqueness is
equivalent to the still-missing assertion that every high-source dual lies in
the low-primal source family.

## Scaled-axis exact-one and the 1/677 endpoint

The follow-up [SourceDualScaledDLRIdentification](SOURCE-DUAL-SCALED-DLR-IDENTIFICATION.md)
uses $\sqrt{168/169}<r$ to add exact-one to the selected DLR/FK membership. The
low-primal source family is singleton and nonpercolating in the same first-moment
window. At $q=1/2,r=338/339$, its low primal rate is $1/677$, and this stronger
phase carries actual compatible high DLR/FK membership; the previous
$\sqrt{169/170}$ hypothesis is false there, so this is a new endpoint.
