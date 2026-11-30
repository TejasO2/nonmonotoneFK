# Dual weak limits on the actual rectangular exhaustion

Public module: `FK.StageDualLimits`, namespace
`FK.PlaneTopology.GridRectangleDualLimit`.

## Actual global boxes and finite duality

Translated rectangular labels are proved injective using horizontal/vertical
unordered-pair coordinates. `stageEdges`, `stageLocalEdgeEquiv` and `stageBox`
thus realize each rectangle on a genuine finite box in the fixed global grid bond
space. The established carrier nesting/cofinality gives an actual
`BoxExhaustion gridGraph.edgeSet`; no law-level projectivity is inferred.

`stageDualSource`, `stageDualTarget` and `stageDualBox` form the genuine repaired
exterior-wired dual box on the same labels. Normalized FK PMFs reindex exactly,
and `stageBox_fkPMF_exterior_duality` discharges the identity required by
`DualLimit` with a **free primal partition**, the actual **exteriorBoundary**
dual partition, and the proved `dualParameter`.

## External-boundary weak convergence

Let `η k` be arbitrary real configurations on the infinite exteriors of these
boxes. If the free-partition primal conditional laws at `η k` converge to `μ`,
`tendsto_stageDual_conditionalLaw` proves that the exterior-wired dual
conditional laws at the complemented exteriors converge to
`map μ cfgDual` at the exact dual parameter. This is genuine external-boundary
weak convergence, not a projective-family assertion. The corresponding
`IsFKLimit` transport is proved as well.

`eq_map_of_unique_dual_stage_generalExterior` and its `FKFamily` version identify
that primal limit as `map ν₀ cfgDual` **if** every relevant dual FK limit is
`ν₀`. This explicitly assumes strong uniqueness on the constructed dual
exhaustion and parameter; it is not manufactured from finite duality.

## Remaining full-planar inputs

Primal free and dual exterior-wired boundaries are not silently promoted to
arbitrary exterior-component conventions. To reach all-boundary Theorem 1.11 one
still needs finite duality for those desired conventions (or genuine
projectivity), strong dual uniqueness for this same exhaustion/parameter, and
the separate enhanced phase/global geometry. Endpoint parameters are outside
this normalized interior proof. The refuted adjacent-side embedding and the
inconsistent rectangular orientation interface are not used here. The subsequent
[strong uniqueness and crossed transport package](STAGE-DUAL-STRONG-UNIQUENESS.md)
discharges those inputs at `q=1`, while retaining the canonical free-DLR
singleton for the general `q<1` source bridge.
