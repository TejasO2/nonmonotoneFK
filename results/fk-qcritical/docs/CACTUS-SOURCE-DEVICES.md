# Matched source devices on the explicit triangle cactus

Public module: `FK.CactusSourceDevices`, namespace `Ultra.TriangleCactus`.

`sourceDevices e₀` is a genuine `SourceEnhancementDevices graph` on the explicit
Husimi triangle cactus. It removes the previous mismatch between the cactus
deactivation set and the source-window device interface.

## Exact cycle data

The construction has, definitionally:

- `Scycle = Set.range baseEdge`;
- `Dcycle = triangleDevice`;
- `L = 3`.

Every direct bond lies on the appropriate lifted double ray, has its explicit
three-edge triangle device, and meets the cardinality bound. Existing
`direct_separatedDevices` and `direct_boundedDistance` prove separation and the
line-graph range requirements. The cycle witness is the actual triangle at the
direct bond.

The star side is also fully supplied: the proved quasi-transitive separated-star
packing theorem provides separation, bounded distance, double-ray membership,
cardinality and star witnesses. `Classical.choose` turns that proved existential
into data; it does not introduce an axiom or a false explicit list of star
pivots. `rootTreeEdge` selects a concrete root-child edge for the canonical
`cactusSourceDevices` package.

## Exact deactivation compatibility

`cactusSourceDevices_deactivationShift` rewrites `cactusSourceDevices.Sycle` to
the direct-bond family and applies the already-proved global cactus
`DeactivationShift`. The source-device set and deactivation set are therefore
exactly compatible, not merely morally related.

This module does not itself prove weak convergence of `upperLaw`, nonpercolation
of source weak limits, a source uniqueness theorem, general AG or an enhanced FK
phase within this device module alone. The subsequent
[actual source weak-limit window](CACTUS-SOURCE-WINDOW.md) now performs that
composition for the constructed cactus; all-source-DLR and general enhanced
conclusions remain separate.
