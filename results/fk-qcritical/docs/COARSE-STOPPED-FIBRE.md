# Coarse normalized stopped-fibre interchange

Public module: `FK.CoarseStoppedFibre`.

Let a candidate swap act inside a revealed stopped region `T_n`. Exact mask
computations show that the whole stopped history—dominant coordinate and both
masked residuals—is fixed by that swap. Its inverse image preserves the history
fibre itself. Thus a **measure-preserving** adaptive swap restricts to that
fibre, and the original normalizing mass yields

    adaptiveSwap_* (historyCond ν (history T_n) h)
      = historyCond ν (history T_n) h.

This is invariance of the whole normalized coarse conditional measure, not
only its own finer fibre. The normalizers are original fibre masses. On positive
fibres the conditionals are probability measures; null fibres remain zero.
Recombining each weighted conditional exactly recovers `ν`.

Disjoint exchange regions commute and their composition is the exchange on
the union. If both lie in revealed `T_n`, both orders preserve the normalized
coarse fibre and weighted residual decomposition. For an enclosed cylinder,
first/second candidate masses agree exactly on that fibre. For a monotone tower,
every earlier `T_m` swap preserves every later `T_n` fibre, residual formula
and enclosed candidate-cylinder identity.

The finite FK corollaries use the true normalized `fkPMF` product–join law,
sealed vertex selections and regionwise-free boundary partitions. Their generic
measure-preserving inputs are discharged by the existing
`measurePreserving_stoppedSwap_law`; disjoint selections additionally specify
edge-label disjointness and containment in the same coarse history. These
include `q < 1` and interior `p` at the actual finite FK scope.

The result uses no stopped conditional independence. It constructs no Bernoulli-
upper coupling, infinite-volume DLR/source singleton, common-tail limit or
Theorem 5.1. Compare [StoppedFKAssembly](STOPPED-FK-ASSEMBLY.md) and
[NormalizedFrontierResidual](NORMALIZED-FRONTIER-RESIDUAL.md).
