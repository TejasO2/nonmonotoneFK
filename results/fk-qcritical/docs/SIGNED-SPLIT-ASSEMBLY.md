# Signed split/sealed rectangular assembly

Public module: `FK.SignedSplitAssembly`.

This is the generic repair of the unsigned rectangular split-window assembly,
whose source/target orientation was proved inconsistent. Its final theorem
proves genuine configurationwise `GlobalAtMostOne` from actual dual
nonpercolation and an all-rectangle family of signed `RotationSphere` data.
That family is still not constructed.

## Correct oriented split conversion

`SignedSplitDualRegionWindow` stores the geometric source and target darts
explicitly. `toSplit` converts this to the established sound split interface by
swapping source and target exactly when the orientation bit is true. The
unordered crossed-grid equation is preserved by `Sym2.eq_swap`; there is no
assertion that the geometric source is always the structural source.

Region restriction, induced preconnectedness and
`OpenComponentSaturated_of_closedBoundary` transport through that conversion.
`Rectangle.fullWindow` then represents every bounded rectangle face by its
actual global cell centre, with exact crossed labels, coherence, split outside
endpoints and structural rotation joins adapted to the signed faces.

## Exterior cuts and four-cell strict interiors

The restricted right-exit region has an actual exterior cut. On its vertical
edge, the structural source is the signed upper/right exterior, while the signed
lower/left source remains in the represented region. This is handled using the
correct `vertexCut` branch rather than the old contradictory unsigned assertion.

`signedStrictCells` adds the southwest cell to the old three-cell set. It is
necessary for the signed lower/left face of a vertical target dart. Four-cell
containment then places a primal vertex strictly inside the represented region.
All other ambient endpoint computations and coverage use exact signed source
and target formulas.

## Cofinal theorem and remaining input

The actual dual nonpercolation metric closed-boundary exhaustion selects one
region containing both vertices' four-cell certificates. Strict-pair cofinality,
signed coverage and the established exterior-forced sealed-region theorem then
yield `GlobalAtMostOne gridGraph ω`. Coverage is proved internally, not added as
a separate unproved hypothesis.

The remaining major input is an actual family of rectangular
`RotationSphere`s, face equivalences and signed source/target formulas for every
size. The constructed two-by-two-cell example supplies only one such input, not
the all-rectangle family or an unconditional phase, projective/FK law, or global
Theorem 1.11. This generic signed theorem supersedes the earlier vacuous
unsigned wrapper; it did not itself solve the all-rectangle construction.
The subsequent [direct all-rectangle family](SIGNED-GRID-GLOBAL-UNIQUENESS.md)
now supplies that family and closes the final configurationwise
dual-to-primal uniqueness theorem; the discrete FK phase remains separate.
