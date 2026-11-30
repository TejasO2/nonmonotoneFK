# Cactus source-DLR domination and singleton reduction

Public module: `FK.CactusEnhancedUniqueness`.

This upgrades the proved cactus source weak-limit window to a common dominant on
the whole source-FK/DLR family. It does **not** construct a source-DLR singleton
or assert a full uniqueness theorem.

## Domination through extremal tail fibres

The general theorem `stochasticallyDominates_sourceDLR_of_sourceWeakLimits`
assumes a probability law `ρ` dominating every source FK weak limit and proves
that it dominates every compatible geometric source-DLR law. Almost every
extremal DLR tail fibre is turned into a source weak limit using the actual
`IsSourceGeometry` and the established source/Choquet bridges. The resulting
inequalities for increasing cylinders are measured with tail measurability and
integrated against the genuine tail Choquet barycenter identity. No claim that
the weak limits themselves are unique is required.

## Whole cactus source family

`cactus_sourceFKMeasures_common_dominant` combines that general result with the
canonical cactus upper law and the already-proved analytic/source weak-limit
window. At shared interior `p,q`, in the established window
`max p (fkPrime p q) < pc0 + δ'`, the common `upperLaw`:

- stochastically dominates every member of `SourceFKMeasures`;
- is nonpercolating, so every source-FK law is almost surely nonpercolating;
- consequently, by source Proposition 1.8(2), every source-FK law belongs to
  every coherent geometric source-DLR class.

Both branches of `SourceFKMeasures` are handled: direct source DLR classes via
Choquet, and weak limits directly.

`sourceFKMeasures_eq_singleton_iff_sourceDLRMeasures_eq_singleton` and
`cactus_sourceFKMeasures_singleton_iff_dlr_singleton` then record the remaining
uniqueness obligation exactly. Once every source law is nonpercolating, full
source-FK singletonness is equivalent to singletonness of one chosen compatible
source-DLR class.

## What remains open

Neither equivalence produces the required singleton DLR class. The random-closed-
frontier/source Theorem 5.1 mechanism or another proof of uniqueness within that
class is still needed. Ordinary nested equation (9) uses a different constant-
rate product and is not identified with this decremented-cycle upper law.
The result does not turn every source-DLR law individually into a weak limit;
Choquet supplies the transfer instead. No endpoint, arbitrary graph, larger
window or general FK phase is claimed.
