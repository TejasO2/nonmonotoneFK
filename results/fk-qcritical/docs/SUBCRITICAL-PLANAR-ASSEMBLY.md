# Ordinary subcritical primal and source assembly on the square grid

Public module: `FK.FSubcriticalPlanar`, namespace
`FK.PlaneTopology.OrdinaryPrimalSubcritical`.

This module adds explicit nonvacuous first-moment subcritical windows to the
square-grid/source and ordinary dual-line theory. It does not prove an enhanced
critical point, supercritical exact-one statement, or all-rectangle rotation
family.

## Literal upper-product nonpercolation

The square-lattice first-moment theorem gives ordinary nonpercolation whenever
the actual Bernoulli rate satisfies `4s < 1`. Root independence follows from
connectedness, not from an asserted exact value of `p_c`.

For arbitrary positive `q`, `squareGrid_sourceFKMeasures_first_moment` applies
that fact to the literal `upperRateNN`. If `4 * upperRateNN q p < 1`, the total
`SourceFKMeasures` family is a singleton, almost surely nonpercolating and almost
surely `GlobalAtMostOne`. Compatible `IsSourceGeometry` source-DLR classes are
also singleton by the actual source theorem, not by a boundary relabelling or
new convention premise.

For interior `q<1`, upperRateNN is exactly primeNN, hence `4p' < 1` suffices.
At `q=1/2,p=1/16`, `p'=2/17` and `4p'=8/17<1`, so the concrete example proves
full source-FK singleton/nonpercolation/on-at-most-one, not merely domination.

## Ordinary `q=1` primal and external limits

For `4p<1` (including `p=0`), the entire primal stage `FKFamily` on
`stageExhaustion` is the Bernoulli singleton, again with both almost-sure
conclusions. `stagePrimal_fkFamily_q_one_of_lt_quarter` exposes the explicit
interval `0≤p<1/4`; the global total source family is likewise identified with
Bernoulli(p).

For interior `0<p<1` and `4p<1`, the literal free-primal conditionals at an
arbitrary exterior configuration per stage, when convergent, are identified as
Bernoulli(p), nonpercolating and at-most-one. This uses the established actual
q=1 dual singleton and `stage_free_primal_limit_q_one`, not a finite-duality-only
argument or the closed-exterior weak-limit class. Strict interior parameters
and convergence remain explicit.

## Boundaries of the result

No threshold identity, exact critical value, supercritical phase or global
`GlobalExactlyOne` is asserted. Arbitrary positive-q results are ordinary
source uniqueness under the first-moment upper-product bound, not an enhanced
window. `4p=1` is outside this result. General `q<1` canonical crossed free-DLR
uniqueness and general enhanced phases remain open. The all-rectangle
rotation/cofinal assembly is now supplied separately and proves
`GlobalAtMostOne` from dual nonpercolation; see [that construction](SIGNED-GRID-GLOBAL-UNIQUENESS.md).
Almost-everywhere uniqueness is not a statement about each individual
configuration.
