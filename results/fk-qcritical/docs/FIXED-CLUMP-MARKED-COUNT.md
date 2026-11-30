# Fixed-clump marked-count bounds

Public module: `FK.FixedClumpMarkedCount`, namespace
`FK.BurtonKeane.FixedClumpMarkedCount`.

For a nonempty fixed `D ⊆ squareWindow N`, the constructed
`nonempty_fixedClumpTileData` supplies disjoint open-connected clumps and
separated boundary arms on every sparse translate. Instantiating the generic
simultaneous-contraction count proves, configuration by configuration,

```text
markedCount (clumpTileEvent D) (tileIndexWindow N n) ω
  ≤ (squareBoundary (tileBound N n + 1)).card
```

and

```text
markedCount (clumpTileEvent D) (tileIndexWindow N n) ω
  ≤ 8 * tileBound N n + 12.
```

The centered form counts `a ↦ clumpTileEvent D (tileCenter N a)` directly on
`squareWindow n`. Since `tileIndexWindow N n` is the image of that square under
the injective `tileCenter N`, `markedCount_image_of_injective` transports the
bound without identifying the two windows definitionally. The two namespaces'
`ThreeClumpBoundaryTerminals` predicates are unfolded explicitly in the actual
generic count application.

## Scope

These theorems leave no geometric assumption for the fixed-clump count itself.
However, `clumpTileEvent D` is not identified with the different
`squareTileTrifurcationEvent N`, and this file constructs no certificate for the
latter. It also proves no measure-nullity or uniqueness result. The downstream
first-moment argument must still supply the exact positive fixed-clump
normalization, translation invariance, probability/measure hypotheses and
finite-energy where needed. The subsequent [Følner composition](FIXED-CLUMP-BURTON-KEANE.md)
uses this exact centered bound to obtain three-cluster exclusion for its stated
measure classes. This count file itself still proves no measure result.
