# Translation invariance of the high-primal law

Public module: `FK.TranslatedHighParameter`.

For every translation $a\in\mathbb Z^2$, the selected free-lattice high law
is genuinely invariant:
$$

 \operatorname{highPrimalStageLaw}\circ
   \operatorname{config}(\operatorname{edgeTranslation}(a))
 =\operatorname{highPrimalStageLaw},
$$

for $0<q<1$, $0<p<1$ and $4(1-p)<1$. This is much stronger than saying the
translated limit is a pushforward. It is not a claim that all primal source
weak limits agree.

## Free finite-box and graph-automorphism transport

`finiteVolumeLaw_free_eq_of_endpointEquiv` compares two finite boxes with the
same global bond set. An explicit vertex equivalence must preserve every
unordered endpoint pair. Both orientations of an edge are handled by the actual
`Joins` relation; no unjustified source/target symmetry is used. Closed
exterior gluing and the normalized free FK measures are computed exactly.

`map_finiteVolumeLaw_boxOf` then transports an induced finite vertex box under
a graph isomorphism. The edge carrier and analogous induced region on mapped
vertices agree pointwise, with a compatible local vertex equivalence.
`exists_free_sourceWeakLimit` finds a genuine free-boundary finite-volume
limit by compactness, and `map_isFKLimit_free` transports it to a valid mapped
vertex exhaustion.

Consequently, if literal `SourceFKMeasures` is any singleton at interior
rates, its unique law is invariant under **every graph automorphism**. The
proof needs only free-boundary limits on the two induced exhaustions, not
invariance of arbitrary source boundary assignments.

## The face crossing commutes with real translations

The selected primal high law is obtained from its crossed dual by
complementation and global edge relabelling. For a **real** `gridAdj` edge,
both `dualLo` and `dualHi` are affine coordinate expressions; therefore
`gridCrossEquiv` commutes with every `edgeTranslation`. The theorem is scoped
to admissible adjacent endpoints rather than the unused junk branches of
those functions.

Complementation and configuration maps are explicitly shown to commute with
translation by `edgeTranslation`, and conjugation of translations by the
crossing equivalence therefore produces the same translation.

## Identification of the crossed dual and the high primal law

The public crossed free-DLR class is already a singleton, making its chosen
stage law extremal. The established `isSourceFKLimit_of_extremal_crossed`
result yields an actual source weak limit from it. The proved q<1
prime-subcritical source-uniqueness theorem identifies that law with the
(unique) source-family member. The preceding graph-general transport theorem
then gives translation invariance of the crossed dual.

For primal parameters, the exact `dualParameter` parameter conversion and the
strict first-moment condition $4(1-p)<1$ supply the needed crossing-class
hypothesis at every root. Mapping back through the inverse face equivalence
and complementation gives translation invariance of the high primal limit.
No separate ordinary `criticalProb < p` assumption is needed for this step.

Every previously constructed fixed translated wide arbitrary-exterior
free-limit class is consequently the singleton of the **original** high law,
not its translated pushforward. The full sequence convergence and closed
nonemptiness witnesses of that earlier module carry over unchanged.

## Remaining source and critical gaps

This does not prove equality of the exterior-tail trims of arbitrary source
laws, nor strong `SourceFKMeasures` uniqueness. It does not identify arbitrary
vertex exhaustions or arbitrary boundary schedules by this one selected law.
The detour mismatch, enhanced AG, Theorem 1.4/1.10/1.11, general Theorem 5.1,
Harris' theorem, RSW and $p_c=1/2$ remain outside this module.

See [the original translated/aspect-reversed limits](TRANSLATED-WIDE-GEOMETRY.md)
and [the common high-parameter source specification](HIGH-PARAMETER-SOURCE-FAMILY.md).
