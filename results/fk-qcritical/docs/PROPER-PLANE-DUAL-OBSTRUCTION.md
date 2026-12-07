# Countermodel to the old `ProperPlaneDualGraph` interface

`FK/ProperPlaneDualCounterexample.lean` constructs
`malformedProperPlaneDualGraph`, satisfying every field of the current
`FK.Literature.ProperPlaneDualGraph` structure, and proves

```text
¬ FK.Literature.PlanarDualTopology malformedProperPlaneDualGraph
```

The primal and dual graphs are two disjoint copies of the one-way path graph,
with the identity edge equivalence. The all-open primal has two distinct
infinite open components, while its complementary dual is all closed and thus
nonpercolating. Both vertex maps are proper into the plane, and all edge paths
are continuous, exactly as required by the record.

The defect is structural: `OpenPathRealization` supplies paths but no relative
embeddings, matched-edge crossings, face incidence, or Jordan noncrossing
compatibility. The current record therefore cannot imply the named
`PlanarDualTopology` separation property. A genuine planar assembly must
supply that named property directly or strengthen the construction with real
compatible plane-dual geometry.

This is **not** a counterexample to Beffara–Faipeur–Oke Theorem 1.11, which
assumes actual planar duality. It is also not a refutation of ordinary finite
planar Euler duality, square-grid geometric theorems, or the separately stated
`PlanarDualNonpercolationAtMostOne` input. Those results and named inputs
remain distinct from a false implication out of the old record.

The coordinator independently rebuilt the countermodel with Lean 4.35.0 at
default heartbeats. Its printed axiom lists contain only `propext`,
`Classical.choice`, and `Quot.sound`. The main remaining planar task is not to
patch this false implication with a proof trick, but to construct a genuinely
compatible finite/infinite dual geometry and its source-FK transport.
