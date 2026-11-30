# Stopped finite-FK assembly

Public module: `FK.StoppedFKAssembly`.

For two independently sampled finite FK configurations and their Boolean-join
dominant, this module proves a **global random-region interchange**, not just a
fixed-exterior symmetry. Stopped history conditionals agree up to cofinality,
but only under the displayed sealed/free region assumptions. It is not a general
arbitrary-dominant theorem.

## Global FK weight interchange

Let $U(\eta)$ be a selected vertex set. Assume:

1. `SealedSelection`: each dominant-open external label has both endpoints
   outside $U(\eta)$; and
2. `FreeSelection` for each boundary setoid: no two vertices inside
   $U(\eta)$ are nontrivially identified.

The source boundary setoids and exterior values can otherwise differ. Seal at
the dominating configuration passes to both lower configurations by order.

On a region, the proved FK factorization expresses each source's weight as
$$

 \text{own exterior mass}\times\text{common free-region weight}.
$$

Interchanging the two interiors keeps own exteriors and own external masses
fixed, and merely swaps the common interior weights. `fkPMF_pair_adaptiveSwap`
therefore proves exact normalized-PMF interchange algebra, not only weighted-
ratio monotonicity. It lifts pointwise to global measure preservation of the
independent FK product with Boolean-join dominant.

The canonical outer open cluster provides `SealedSelection` by the actual edge
frontier-two-endpoint separation, including loops and parallel labels. Its
nonclosed external bypasses cannot confuse the resulting FK normalization.

## Stopped history and conditionals

`adaptiveSwap` preserves the Boolean join, so it leaves the dominant-selected
region unchanged. Masks used in the genuine stopped history likewise erase
exactly the interchanged coordinates, fixing the complete history pointwise.

Invariance passes to each restriction on a history fibre and then to the full
normalized `historyCond` measure, attained or null. This does not require
interior simplicity proofs or claim that the retained-interior law is itself
the unconditioned free FK law.

For an event $A$ whose coordinates lie inside the selected region, second-event
transport becomes first-event transport. Thus event masses in the normalized
history fibre agree, then the actual joint conditional expectations under
`stoppedSigma` agree almost everywhere on the enclosure. This constructs the
public `CofinalJointStoppedAgreement` premise for the explicit FK product–join
coupling.

With increasing region frames and almost-sure edge coverage,
`probabilityMeasure_eq_of_cofinalJointStoppedAgreement` yields equality of the
two finite FK PMFs. The finite scope, independent product local law, and
edge-cofinal selection input remain explicit; no general frontier exhaustion,
nonpercolating dominant or defect bound is manufactured from them.

## Nonexchangeable realization

A two-component FK example uses free common interior and free versus wired
exterior laws. Its **full** source exchange is already proved not
law-preserving. Nevertheless the common left sealed/free summand interchange
preserves the full product–join law on every exterior bit. Hence the new
result is genuinely about regional symmetry rather than source exchangeability.

## Scope

The inputs remain finite labelled multigraphs, independent FK sources, their
particular Boolean join, and the regionwise seal and free boundary setoid
conditions. They are not an arbitrary common nonpercolating dominant or an
arbitrary ordered coupling. With no edge-cofinal selection, global and fibre
identities still hold; without them, the response PMF equality criterion does
not follow.

There is no infinite-volume/source-DLR singleton, arbitrary DLR pair, stopped
random filtrations with zero hypotheses, Theorem 5.1/1.4/1.10/1.11,
enhanced AG or Harris/Kesten statement.

See [the fixed-fibre interchange and bypass failure](DISAGREEMENT-FK-FIBRES.md)
for the earlier conditional exterior result that this module globalizes.

## Dependent mixtures beyond the product–join model

The follow-up [DependentStoppedMixture](DEPENDENT-STOPPED-MIXTURE.md) shows
componentwise regional interchange survives arbitrary shared-latent PMF
mixtures. A finite three-component example really has dependent candidates and
fails full source exchange, while retaining its sealed/free regional
interchange and normalized stopped-history identities. Componentwise
invariance and all selection/cofinality inputs remain explicit.

## Fixed-stage residual rather than only the cofinal wrapper

The later [QuantitativeStoppedMixture](QUANTITATIVE-STOPPED-MIXTURE.md) proves
directly that the good enclosed event has equal candidate masses and bounds
their total disagreement by nonenclosure, coefficient one. It adds an
approximate-interchange defect and proves full candidate equality from vanishing
residuals for every finite support, with no monotone selection. That is a new
analytic reduction, not a replacement for the missing FK region construction.
