# Exterior-wired five-cell unit-square dual

`FK.GridSquareCellRepair` repairs the specific global embedding obstruction
proved by `FK.GridCellularRectangleObstruction` for the unit square. It splits
the single spherical exterior face into four genuine global cells rather than
pretending that they are equal, then wires exactly those exterior cells.

## The embedded local model

The cell type is `Cell = Option (Fin 4)`: `none` is the interior cell and
`some e` is the exterior cell across side `e`. Their actual centres are the
interior `(0,0)` and exterior `(0,-1)`, `(1,0)`, `(0,1)`, `(-1,0)`. All five
are proved distinct. `globalEmbedding` is an actual

```lean
LabelledDualPairEmbedding cellPair gridGraph gridDual gridCrossEquiv
```

with the original four primal edges and endpoint-preserving global dual
side incidences. The dual local graph is an inward star: no incident exterior
cells have been merged.

`exteriorBoundary` has two classes when all dual edges are closed: the
singleton interior and all four exterior cells. Its dual component count is

$$\begin{cases}
1,&\text{at least one dual edge is open},\\
2,&\text{every dual edge is closed}.
\end{cases}$$

The open case uses one interior-to-exterior edge together with exterior
wiring; the closed case has exactly interior and exterior reachability
classes. This equals the two-face spherical dual component count.

## Exact normalized FK boundary equality

The shared index `Fin 4 → Bool` therefore preserves unnormalized FK weights,
partition functions and individual normalized PMF masses:

- `fkWeight_exteriorBoundary_eq_spherical`;
- `partitionFunction_exteriorBoundary_eq_spherical`;
- `fkPMF_exteriorBoundary_eq_spherical_apply`.

`global_dualRestriction_componentCount_eq_cell` also identifies the component
count after restricting and complementing an actual global square-grid
configuration. These formulas require only the stated $q>0$ and $p\le1$.

The local pair has **no free-boundary** `GraphicDualCertificate`. With all
primal edges open, the required Euler identity would be $5+4=1+1+4$.
Consequently the exterior boundary setoid, or a separately justified transport
of it, is part of the result. Replacing it silently by free boundary would be
incorrect.

## Delimitations

This module proves one bounded square with actual global embeddings and exact
finite FK laws. The arbitrary finite-size extension is now in
`FK.GridRectangleCellRepair`; see [its guide](GRID-RECTANGLE-CELL-REPAIR.md).
Translated, nested and cofinal **carriers** are now proved separately by
`FK.GridRectangleCofinal`; see [its guide](GRID-RECTANGLE-COFINAL.md).
Projective FK consistency, prescribed exterior equation (12), dual uniqueness
and enhanced phase transport remain open. No Theorem 1.11 is claimed here or
by the rectangle exhaustion alone.

See also the [cofinal translated family](GRID-RECTANGLE-COFINAL.md); it does not
supply projective FK measures.

The full project gate audits 19 principal declarations and checks the complete
source for placeholders, custom axioms and unsafe declarations.
