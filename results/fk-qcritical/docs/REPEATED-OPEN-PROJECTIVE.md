# A fixed common-space realization of repeated FK regions

Public module: `FK.RepeatedOpenProjective`.

The growing finite repeated-region models are now exact finite marginals of one
probability measure on a fixed countable-coordinate space. The same measure
carries exact normalized FK stage laws, a proved gated global interchange,
geometric vanishing prefix residuals, and equality of the two infinite
candidate-**left** pushforward laws. This is a projective coupling, not an
infinite-volume FK/DLR or source-uniqueness theorem.

## One measure with exact finite FK marginals

`baseLaw` carries the original fair latent bit and the two normalized exterior
FK configurations, with their distinct boundary conventions. Independently,
`commonMeasure` uses `Measure.infinitePi` of `leftPairLaw`, a symmetric product
of two normalized free one-edge FK laws at $q=p=1/2$. The result is a genuine
probability measure on `Base × LeftInfinite`.

`leftPrefix` selects the first $n$ components. Exact independent-pair splitting,
four-factor cross-reassociation, and the public normalized FK factorization
`map_joinPiConfig_independentPi` and
`map_join_independentProd_eq_fkPMF_disjointSum` assemble the usual public ordered
candidates and dominant triple. Thus for **every** $n$,
$$\operatorname{stageTransport}(n)_*\,\text{commonMeasure}
 =(\operatorname{repeatedMixedLaw}(n)).toMeasure.$$
These are actual normalized shared-latent FK stages, not comparison-only models.
Prefix projection is literally restriction of the common coordinate sequence.

## Global gated interchange

Swapping the two left candidates in every coordinate preserves the countable
product. It also preserves `AnyOpen`, since dominant-pair openness is unchanged by
reordering. `anyOpenSwap` applies that whole left interchange exactly when some
dominant left bit is open, and is proved `MeasurePreserving` including the
shared-latent right block. This is joint-law invariance, not merely a coordinate
transformation asserted without checking its measure.

For each $n$, `finiteNonenclosed n` says that the first $n$ left components are
closed in both candidate samples. Actual independent-pair mass gives exactly
$$(1/9)^n.$$
These events are antitone, their common intersection is null, and residuals
tend to zero on this fixed measure. The global any-open event has full mass.

On the other branch, `leftSwap` keeps its invariance gating exact; in the
all-closed complement, the two candidates are pointwise identical anyway. Hence
every candidate-left preimage event has the same mass, and
$$\operatorname{firstCandidate}_*\,\text{commonMeasure}
 =\operatorname{secondCandidate}_*\,\text{commonMeasure}.$$
This is the actual equality of two infinite LEFT pushforward laws. The right
exterior boundary conventions remain different, and tail or full-source equality
is not inferred.

## Scope and remaining gap

This is a coupling/projective realization of the specified repeated components,
not a new infinite-volume FK measure, general projective law for arbitrary graphs,
source singleton, exterior-cylinder identification, tail agreement, general
stopped-mixture uniqueness, or Theorem 5.1. No adaptive simulation of every
finite selection is asserted even though their marginals and global joint
invariance hold exactly: a later trigger can affect the global swap while a given
finite prefix has no trigger.

The null all-closed part is handled by continuity from above and geometric
masses, not by an erroneous empty-intersection argument. See the fixed-index
[repeated-region family](REPEATED-OPEN-REGION.md) and the
[nonmonotone stopped estimate](QUANTITATIVE-STOPPED-MIXTURE.md).
