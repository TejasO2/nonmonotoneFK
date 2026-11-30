# Full cactus source uniqueness through the ordinary critical endpoint

Public module: `FK.CactusCriticalSourceUniqueness`, namespace `FK.CactusSource`.

This proves the total source-FK and every compatible geometric source-DLR class
singleton whenever `upperRateNN q p ≤ pc0`, including equality. It is an
ordinary critical-endpoint theorem, not the still-open enhanced `upperRate >
pc0` window.

## Ordinary critical nonpercolation

The homogeneous cactus trichotomy already proves zero percolation below and at
`pc0`. `percolationProb_eq_zero_of_le_pc0` converts that to the ordinary root
percolation convention at every root, and `ae_nonPercolating_of_le_pc0` gives the
corresponding almost-sure global noncluster-existence statement.

The all-parameter classical source theorem consumes exactly that ordinary root
upper-product nonpercolation. `sourceFKMeasures_singleton_and_all_dlr_of_upperRate_le_pc0`
produces one measure with

- `SourceFKMeasures hq hp = {μ}`;
- almost-sure `NonPercolating`;
- `SourceDLRMeasures Φ = {μ}` for every compatible `IsSourceGeometry Φ`.

The `q<1` prime-rate specialization requires only `primeNN q p ≤ pc0`. The
completely explicit `q=1,p=pc0NN` instance is a genuine critical-endpoint source
singleton, not merely a statement at one root or a weak-limit corollary.

## Enhanced-window boundary

The module separately proves `percolationProb_ne_zero_of_pc0_lt` and that the
ordinary `NonPercolating` event is null above `pc0`. Thus the ordinary
nonpercolation premise of this proof cannot be extended into the enhanced range.
The newly proved common enhanced `upperLaw` dominant is a different, decremented
product and is not identified with the ordinary nested comparison law.

Remaining work for full enhanced source uniqueness includes a genuine fibre,
closed-frontier or likelihood identity—e.g. unit stratum totals for the same
dominant, or a common dominant in the source-DLR class. The theorem's
singleton-iff-singleton reduction alone does not construct such an input.
