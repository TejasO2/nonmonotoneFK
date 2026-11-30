# Finite domino assembly with genuine planar faces

`FK.DominoAssembly`, in namespace
`FK.PlaneTopology.Continuous.Polygonal.Domino`, constructs two unit-square
windows with their common vertical arc. Its labelled graph has six vertices
and seven Jordan arcs. This is an explicit new finite embedding, not an
axiomatic gluing statement.

## Continuous embedding and its three complement regions

The seven ranges are the four long perimeter pieces of the bounding rectangle,
the two bottom subdivisions, and the shared arc. Side-coordinate formulas rule
out every accidental crossing; each intersecting pair is shown to meet at one
of its graph endpoints. `embedding` is therefore a real `FiniteArcEmbedding`.

The complement of its carrier is exactly `(left ∪ right) ∪ outside`, where the
two interiors are open rectangles and the exterior is the complement of the
closed outer rectangle. Both rectangles are convex, hence path connected.
The already-proved exterior path-connectedness of a bounded convex body gives
exterior path connectedness. These three inverse-image sets in the carrier
complement are open, disjoint, connected and cover it, giving

```lean
faceEquivFin : embedding.Face ≃ Fin 3
```

The exterior's path connectedness uses the bounded-body input for the actual
closed domino solid; no arbitrary Jordan separation theorem has been assumed.

## Spherical rotation and common-arc incidence

`rotationSystem` is a fourteen-dart permutation, including genuine three-cycle
rotations at the two degree-three endpoints of the shared arc. All cyclic base
incidences are evaluated explicitly. Face-traversal orbits produce
`combFaceEquivFin : rotationSystem.Face ≃ Fin 3`; connectedness and the Euler
identity $3+6=7+2$ produce `sphere : RotationSphere graph`.

Composing the two face equivalences yields the exact geometric/combinatorial
incidence. The two orientations of the shared arc represent different faces,
both combinatorially and in the actual plane complement:

- `sharedArc_separates_faces`;
- `sharedArc_separates_geometric_faces`.

## Exact scope

This is one finite 2-by-1 rectangle assembled in coordinates. It does not give
an infinite atlas, a general gluing theorem, arbitrary continuous curved
embeddings, a cofinal primal/dual window family, or Theorem 1.11. The eight
principal declarations are audited in the public project.
