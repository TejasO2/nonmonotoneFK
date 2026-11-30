# The complete stopped first-open mixture

Public module: `FK.RepeatedOpenGlobalMixture`.

The positive first-open events are disjoint and exactly exhaust the full-mass
`anyOpenEvent`. Their raw restrictions therefore reconstruct `commonMeasure`.
The output records a natural-number first-open tag, the stopped pair history
padded by the deterministic closed pair, and the actual restarted base/future.
No probability law is assigned to the null infinite-all-closed fibre.

Each normalized tagged observation has exact law

    dirac(n) × paddedFirstOpenLaw(n) × commonMeasure.

The global law is its raw-mass weighted sum, with actual weights
`(1/9)^n * (8/9)`. Since these weights sum to one, the complete law is a
probability measure. The formal results include its geometric stopping-index
law, exact raw restriction to each index, literal normalized global conditionals,
and global restarted law exactly `commonMeasure`. Product renewal is therefore
proved on the complete mixture, not only at separate stopping times.

The normalized padded pair-history law inherits candidate swap invariance from
the genuine open-pair law. Both stopped candidate LEFT laws consequently agree,
globally and on each literal normalized stopping fibre. The restarted FIRST and
SECOND exterior laws are likewise computed: their all-open masses remain
`7/18` and `7/24`, respectively, so the actual exterior laws differ.

Padding is a common-codomain representation, not new random coordinates. This
is not an arbitrary adaptive-time kernel, a total selector on the original
space, an exterior swap or stage-transport proof, or a tail/DLR/source
uniqueness or Theorem 5.1 result. See
[finite stopped histories](REPEATED-OPEN-STOPPED-HISTORY.md) and
[the separate left-exterior nonidentification example](PROJECTIVE-EXTERIOR-OBSTRUCTION.md).
