# Actual cactus source weak-limit nonpercolation

Public module: `FK.CactusSourceWindow`, namespace `FK.CactusSource`.

For shared interior parameters `0 < p,q < 1`,
`cactus_sourceWeakLimits_global_eq_zero` supplies a real positive `δ'` such that
every source weak limit on the explicit Husimi triangle cactus has zero global
percolation whenever

```text
max p (fkPrime p q) < pc0 + δ'.
```

`cactus_sourceWeakLimits_root_uniform_eq_zero` gives the corresponding zero mass
for every root's infinite-cluster event. These use the actual public theorem
`criticalProb graph o = pc0` and the matched canonical device package; no orbit
representative, unmatched `D.Scycle`, or extra FK phase hypothesis remains.

## Why the comparison is exact

The global cactus `DeactivationShift` first gives
`upperLaw_percolating_eq_zero`: a positive analytic window for an upper law whose
cycle set is literally `Set.range baseEdge`. The root-uniform analytic form uses
the inclusion of each root event in global percolation.

For source limits, `cactusSourceDevices` supplies a real
`SourceEnhancementDevices` with that same `Scycle` definitionally. Proposition
4.2's `upperLaw_dominates_q_lt_one` therefore dominates every source weak limit
by precisely the law controlled above, at exactly the same `p,q`. Zero mass then
transfers through the measurable increasing percolation event. Root uniformity
follows from inclusion in the global event, not from nonpercolation arguments
that silently allow the parameters or devices to vary.

## Delimited conclusion

These are actual source **weak-limit** zero-window theorems on one constructed
cactus. They are not statements about every source DLR law, uniqueness, nested
equation (9), an arbitrary graph, endpoint parameters, `q ≥ 1`, or the general
enhanced FK main phase. Existence of weak limits is not required for the
universal zero-mass implication. The newly completed device matching and
deactivation recursion are public components, not re-assumed hypotheses.
