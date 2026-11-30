# Recurring pairs of finitely separated anchored blocks

Public module: `FK.AnchoredBlockSeparatedPairs`.

The anchored-block upper-density theorem now applies to the simultaneous event
of a fixed complete anchored certificate and a remote translate. Their finite
incidence supports are disjoint and their positive upper visit frequency is
lower-bounded by the square of the original seed mass. The two infinite arms
are not separated.

## Finite support separation and exact near-field independence

Automorphism transport of a finite core identifies its whole incidence
coordinate set exactly with the mapped edge set. A nonzero square-grid
translation is wandering on every finite set, so an inverse power exists whose
incidence coordinates are disjoint from the original fixed core.

`measure_nearAnchoredPairAt_eq_mul` uses that disjointness together with the
fixed near-field coordinate descriptions of connected contacts and the open
attachment. Actual Bernoulli independence then gives the exact product
$$\mu(N_1\cap N_2)=\mu(N_1)\mu(N_2).$$
This formula is only for the two finite near fields, not the external infinite
arms or the full complete anchored pair.

## FKG and positive upper frequency of the pair

Every complete anchored certificate is increasing: connected open-core paths,
attachment edges and all external arms survive adding open bonds. Their pair is
measurable and increasing. Translation invariance gives the translated seed the
same mass. Ordinary-product FKG therefore proves
$$\mu(A)^2\le\mu(A\cap\psi A),$$
with positive pair mass whenever $\mu(A)>0$. This is positive association, not
an independence identity or an exact mass formula for the full pair.

Applying the anchored upper-density theorem to this more stringent intersection
yields, almost surely,
$$\mu(A)^2\le\operatorname{OrbitUpperFrequency}(A\cap\psi A).$$
Forward orbit interpretation produces both certificates at the same
inverse-power translate by the already proved exact covariance.
An above-threshold wrapper uses the deterministic positive anchored finite-scale
seed and supplies a specific exponent with disjoint incidence supports.

## Scope

Only finite cores and attachments are separated. Infinite arms may overlap,
need not be distinct and are not joined. There is no limiting frequency,
cluster-distinctness, coarse-grained percolation, RSW, FK/DLR or criticality
claim. See the underlying [upper-density theorem](ANCHORED-BLOCK-DENSITY.md).
