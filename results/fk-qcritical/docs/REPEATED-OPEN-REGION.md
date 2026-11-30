# Repeated open/empty FK regions with geometric residual

Public module: `FK.RepeatedOpenRegion`.

This package supplies a genuine finite-family vanishing-residual construction,
not merely a positive enclosure probability or a proposed repeated trial.
At stage $n$, the left graph consists of $n$ independent free one-edge FK
components. Exact normalized component interchange and candidate independence
yield exact residual $(1/9)^n$, zero interchange defect, and geometrically
vanishing candidate-cylinder discrepancies along the growing models.

## Any-open/empty selection

`anyOpenSelection G H` chooses the whole left summand when at least one dominant
left edge is open and the empty region otherwise. It is sealed by disjoint-sum
endpoint bookkeeping, and free whenever the left boundary setoid is discrete.
Each left label is enclosed exactly when some left trigger is open; the trigger
does not have to be that label itself. Hence enclosure of any nonempty finite
left support equals enclosure of any singleton in it.

Under the independent product–join coupling, failed enclosure means that both
candidate configurations are all-closed on the entire left graph. Independent
rectangle computations give product mass exactly; no bound is substituted for
the computation.

## Actual normalized repeated FK family

At stage $n$, the left graph is `sigmaDisjointSum (fun _ : Fin n => interiorG)`.
The ambient graph retains the two right components, shared latent bit and
distinct exterior conventions of the dependent three-component model at
$q=p=1/2$. Both candidates are actual normalized FK PMFs with free left boundary.

The any-open sealed/free normalized FK factorization proves exact component
interchange, after which shared-latent mixing preserves it with zero defect.
Actual `fkPMF_sigmaDisjointSum_joinPiConfig` identifies each all-left-closed mass
as $(1/3)^n$, independently of the exterior. Both independent candidates must
also be all-left-closed to defeat enclosure, so
$$\Pr(\text{nonenclosure})=(1/3)^n(1/3)^n=(1/9)^n,$$
before and after latent averaging.

Consequently the coefficient-one estimate holds for every cylinder supported on
a nonempty finite left family, and first/second cylinder masses agree exactly
on the full-support enclosure event. Singleton specializations are included.

## Limits and their precise types

For any sequence of nonempty finite left supports, real residuals tend to zero.
For any sequence of cylinders supported on the corresponding left labels, their
absolute first/second mass discrepancies are bounded by $(1/9)^n$ and tend to
zero. The same statements hold for any diagrammatic choice of trigger/component.

These are limits along **growing graph types with growing edge labels**, not an
infinite product or a fixed configuration space. No fixed-space candidate
measure equality is invoked, exterior-supported cylinders are not covered,
and the two exterior conventions are not made equal. There is no infinite-volume
FK/DLR law, Theorem 5.1, RSW or phase-window result. The next gap is a fixed-space
realization or random regions that also enclose the distinguishing supports.
See [the exact singleton residual](OPEN-REGION.md).

## Fixed common-space realization supplied

The follow-up [RepeatedOpenProjective](REPEATED-OPEN-PROJECTIVE.md) realizes
every normalized repeated stage as an exact marginal of one infinite-coordinate
measure via explicit FK factorization. It therefore discharges the central
“growing graph types rather than fixed common space” limitation above for this
coupling. Prefix residuals have the same $(1/9)^n$ mass on that measure and a gated
global interchange yields equality of candidate LEFT laws. Exterior conventions,
infinite-volume DLR, general stopped/uniqueness assembly and Theorem 5.1 remain
outside scope.
