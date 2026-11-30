# Rectangular rotation-orientation obstruction

Public module: `FK.RectangleRotationObstruction`.

This package proves that the exact rectangular source/target interface used by
`GridDualExteriorAssembly` cannot be instantiated. It is not a counterexample to
`RotationSphere`, planar duality, or the paper's Theorem 1.11.

## The lower-left computation

At the lower-left corner of any `rectanglePrimal m n`, only the false darts on
the outgoing horizontal and vertical bonds are based at that vertex. Vertex
preservation reduces each rotation image to those two alternatives. The
single-local-cycle axiom forces the horizontal dart to map to the vertical one;
the fixed-point alternative contradicts `SameCycle.eq_of_left`.

It follows for every `RotationSystem` that

```text
faceOf (bottom, true) = faceOf (left, false).
```

But `rectanglePair` assigns the bottom edge's upper face to an interior cell and
the left edge's corresponding face to the exterior. No face equivalence can
respect both formulas, since equality would identify an interior cell with the
exterior.

## Consequences and repair boundary

`no_rotationSystem_faceEquiv_rectanglePair` proves the obstruction for every
rectangle and every rotation system, without Euler or genus hypotheses.
`no_rectangularRotation_family_with_exact_incidence` rules out the full family
of `RotationSphere`s and source/target face equivalences required by
`GridDualExteriorAssembly`, already at `m=n=0`.

Thus the rectangular assembly theorem is formally valid but vacuous under its
present exact incidence premises; it must not be advertised as a usable planar
uniqueness route. A positive alternative needs to decouple primal edge
orientation from dual side orientation. One proposed representation is an
edge-dependent `side : Edge → Bool` choosing the dual-side dart, followed by a
compatible `rotation/face` construction and coverage proof. This module does
not implement that repair. Any new oriented interface still requires actual
all-rectangle rotation data, nonempty strict interiors and cofinality; it is
not enough to rename a `CellularSphere` or reuse the unrelated square/domino
examples. The subsequent [signed coverage adapter](SIGNED-RECTANGLE-COVERAGE.md)
now proves the whole-grid coverage condition from that side convention. The
compatible all-rectangle rotation/family and signed split/sealed assembly are
still missing. A subsequent [actual signed two-by-two RotationSphere](SIGNED-RECTANGLE-TWO-BY-TWO.md)
provides a nonvacuous finite example with exact incidence and coverage. The
[generic signed split/sealed assembly](SIGNED-SPLIT-ASSEMBLY.md) now repairs the
orientation interface, while retaining its all-rectangle rotation-family input.
