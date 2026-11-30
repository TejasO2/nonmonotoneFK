# Projective left-law nonidentification

Public module: `FK.ProjectiveExteriorObstruction`.

In the fixed normalized one-edge projective FK construction, the new theorems
`map_commonMeasure_firstCandidate_product` and
`map_commonMeasure_secondCandidate_product` identify both infinite candidate-left
laws explicitly with the independent infinite product of `oneEdgeLaw`, rather
than merely proving that they agree.

`exchangedMeasure` exchanges only the two exterior samples of `commonMeasure`.
The latent bit and all left coordinates are unchanged, so it is again a
probability measure with exactly those same two product left laws. Its first
exterior all-open cylinder nevertheless has mass `7/24`, compared with `7/18`
under `commonMeasure`. The exact discrepancy is `7/72`, proved from the actual
normalized free/wired one-edge FK atoms and the two latent branches. Thus the
left product law does not determine the joint or exterior law.

This is not a source-uniqueness counterexample: `exchangedMeasure` is not
asserted to preserve `repeatedMixedLaw`, to satisfy an infinite-volume FK/DLR
specification, or to belong to a source class. The separating cylinder is
finite, not a tail event. The open right/tail work of
[RepeatedOpenProjective](REPEATED-OPEN-PROJECTIVE.md) remains exactly that:
work not completed by this identification.
