# High-source dual preimage determined by low-primal uniqueness

Public module: `FK.HighSourceDualPreimage`.

Let $D$ be the actual face-dual pushforward, $H$ the selected
`highPrimalStageLaw` at $r$, and $L$ the low-primal `SourceFKMeasures` family at
$p=\operatorname{dualParameter}(q,r)$. Under $0<q<1$, $0<r<1$, and $4(1-r)<1$,
this module proves the **full inverse-image identity**
$$D^{-1}L=\{H\},$$
over all high-side probability measures, not merely source laws.

## Forward determination and reverse witness

If $D\nu\in L$, the low-primal dual identification gives $D(D\nu)=H$.
Double crossing is exactly translation by $(-1,-1)$, and the selected high law
is invariant under that same translation. Injectivity of the translation map
on probability measures therefore yields $\nu=H$. No high-source or high-DLR
membership of $\nu$ is needed at this step.

Conversely, the proved inverse-dual identity maps $H$ to
`stageDualCrossLaw` at the same low parameter. That law is a genuine low-primal
source-FK member by `stageDualCrossLaw_mem_sourceFKMeasures`, using the
first-moment critical-probability bound and an actual supplied vertex exhaustion.
Thus $DH\in L$ without assuming any new arbitrary-dual weak-limit transport.

## Dual-compatible singleton and exact remaining condition

After intersecting the inverse image with the actual high source family,
`sourceFK_dualCompatible_eq_singleton` gives a genuine nonempty singleton:
the only dual-compatible high source law is $H$. Compatible `Φ` discharges the
selected law's genuine high-source membership; it is not used for the
inverse-image identity.

Moreover, `sourceFKMeasures_eq_singleton_high_iff_every_dual_mem_low_source`
proves an exact equivalence:
$$\text{high SourceFKMeasures}=\{H\}
 \iff \text{the actual dual of EVERY high-source law belongs to }L.$$
The right side remains unproved. It is not implied by high-source membership,
shared DLR classes, translation invariance or cluster at-most-one.

## Scope

This advances the reverse dual assembly, not arbitrary-high-source uniqueness
or exterior-tail agreement. It provides no arbitrary dual DLR transport,
general enhanced phase, general planar uniqueness, Theorem 1.4/1.10/1.11/5.1,
RSW or $p_c=1/2$. See
[the forward selected identification](SOURCE-DUAL-DLR-IDENTIFICATION.md).
