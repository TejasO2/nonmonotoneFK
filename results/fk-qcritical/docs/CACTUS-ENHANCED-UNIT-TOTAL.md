# Cactus enhanced uniqueness: the remaining unit-stratum identity

Public module: `FK.CactusEnhancedUnitTotal`.

A later [midpoint-defect theorem](CACTUS-MIDPOINT-DEFECT.md) proves that the
literal upper dominant in the explicit $q=1/2$ enhanced interval has strictly
sub-unit stratum totals. The generic sufficient reduction still holds, but its
positive-window *hypothesis* is false at that concrete interval; source
uniqueness is not thereby refuted either. See the new guide before treating
the remaining positive-rate identity as still available at that interval.

This is a checked **sufficient reduction**, not the still-missing positive-rate
$q<1$ enhanced singleton. It isolates the exact likelihood identity needed for
the literal enhanced dominant and proves two genuinely nonvacuous endpoint
instances.

## Reusable unit-total uniqueness mechanism

Fix a connected locally finite countable graph. The theorem
`EnhancedUnitTotal.sourceFKMeasures_singleton_and_all_dlr_of_unitStratumTotals`
takes a geometric convention `Φ`, a nonpercolating probability law `ρ` with the
actual `HasUnitStratumTotals` property, a dominance bound `μ ≼ ρ` for **every**
source-FK law `μ`, and a proof that those source laws belong to every compatible
geometric source-DLR class.

Under these inputs it produces a single source-FK law `μ`, proves nonpercolation
of that law, and proves every compatible `SourceDLRMeasures Ψ` equals `{μ}`.
Two source members are first compared inside the fixed `Φ` using the arbitrary-
frontier unit-total equality theorem; source weak-limit existence supplies a
representative. The separate membership input, not compactness alone, then
transfers the conclusion to all the other conventions. This is a sufficient
implication, not an assertion of equivalence between uniqueness and unit totals.

The adapter `hasUnitStratumTotals_of_canonicalRegionDLR` records the existing
normalization theorem: canonical finite-region DLR plus finite regions on finite
bases yields unit frontier-stratum totals.

## Actual cactus enhanced-window reduction

The existing cactus source devices have two separate positive radii: one for
nonpercolation of their literal enhanced upper product, and one for that
product's common-dominant/all-convention properties. Their minimum is still
positive. Thus the cactus wrapper proves that for each $0<q<1$ and $0<p<1$
there exists a real $\delta'>0$ such that, in

$$\max(p,p') < pc0+\delta',$$

**if the literal enhanced upper law has unit stratum totals at the same
$(q,p)$**, then the entire source-FK family and every compatible source-DLR
family is a singleton.

Nonpercolation, dominance, representative existence and cross-convention
membership are discharged by the existing cactus modules, not repackaged as
extra premises. This differs from the ordinary critical singleton: the one
remaining identity really is

$$
\forall T,\ T\text{ finite},\quad
\sum_s \operatorname{stratumTerm}(\operatorname{upperLaw},T,s)=1
$$

for the explicit inhomogeneous **enhanced** upper product. It is not proved at
positive $q<1$ here; ordinary subcriticality, absence of percolation, and
compactness are not substituted for that proof.

## Nonvacuity without over-promotion

`upperLaw_zero` calculates every enhanced upper rate at $p=0$ and reduces the
law to the all-closed point mass. That law is canonical finite-region DLR and
nonpercolating, hence has exact unit stratum totals, for any $q>0$.

At $q=1$, `upperLaw_q_one` identifies the literal upper weights with ordinary
constant-rate Bernoulli for arbitrary $p\le1$.
`canonicalRegionDLR_bernoulliConst_q_one` proves all-finite-region DLR directly
using finite-box product factorization and the existing FK-at-$q=1$ weight
identity. Finally, `hasUnitStratumTotals_upperLaw_q_one_pc0` applies these to
the actual cactus at its positive ordinary critical rate $p=pc0$, using the
proved ordinary critical nonpercolation.

The second example is at $q=1$, not $q<1$. Neither example supplies the positive
$q<1$ identity. The module therefore does not claim enhanced equation (9),
adaptive source replacement, arbitrary-dominant Theorem 5.1, or a general FK
singleton above cactus $pc0$.

For the ordinary cactus endpoint theorem, see
[the critical cactus guide](CACTUS-CRITICAL-SOURCE-UNIQUENESS.md).
