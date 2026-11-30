# An explicit bridged comb for multi-centre counting

`FK.CombEncounter` supplies a concrete non-isolated bridged forest for every
actual finite square window, and instantiates the existing marked-count and
Følner interfaces for marked events supported on the horizontal axis.

## Bridge-separated encounter geometry

The comb on `squareWindow n` contains every consecutive vertical pair plus the
horizontal-axis path. Every edge is proved to be an ambient bridge using real
cuts: a vertical portion of a column, or all points on one side of a vertical
coordinate cut. A unique cut edge must lie in every walk across the cut.
Consequently the comb is acyclic and equals its canonical bridge subgraph.

For $n\ge1$, no vertex is isolated. Every horizontal-axis centre has three
distinct neighbours (up, down and a horizontal neighbour), so has degree at
least three and explicit `ThreeBridgeArms`. Every comb leaf has second
coordinate in `sideCoordinates n`; hence every leaf belongs to the actual
`squareBoundary n`.

This gives a direct instance of `markedCount_le_of_encounterForest`. For any
family $A_v$ supported on centres whose second coordinate is zero,

$$\operatorname{markedCount}(A,\operatorname{squareWindow}(n),\omega)
\le \#\operatorname{squareBoundary}(n)\le 8n+4,$$

including the singleton window at $n=0$ and with no measure assumption.
Under the whole existing `HomogeneousEvents` structure the axis restriction
therefore gives `homogeneous_axis_event_root_mass_zero`.

## What this does not establish

The comb is a deterministic supplied graph, not a configurationwise open FK
forest. The marked events are restricted to one-dimensional centres; there is
no translation-invariant positive-density encounter, positive-mass
three-infinite-cluster instance or FK construction here. The remaining cyclic
multi-centre obstruction, the old all-open quadratic patched marker, general
cluster-count constancy and Burton–Keane remain open. Twelve principal
declarations are publicly audited.
