# Root-uniform source windows from representative deactivation

Public module: `FK.RootUniformSource`.

This package transports the existing conditional fixed-root upper window from
finitely many root-orbit representatives to every root, and then to global
nonpercolation. Its deactivation hypotheses remain genuine inputs; it is not an
unconditional enhanced phase theorem.

## Device and measure transport

`translateSourceDevices` transports the complete
`SourceEnhancementDevices` package along a graph automorphism: separated star
and cycle supports, bounded-distance witnesses, double-ray membership,
cardinality bounds, and star/cycle constructions. Invariance of the original
packed enhancement sets is not assumed.

The companion results `map_permConfig_bernoulliProduct` and
`map_permConfig_upperLaw` prove exact pushforward identities for inhomogeneous
Bernoulli products and Proposition 4.2's actual upper law. Rooted percolation is
exactly equivariant, with `map_measure_rootPercolating` supplying its measure
transport formula.

## Finite-orbit minimum and global nullity

For each finite automorphism-orbit representative `r`, the theorem
`sourceWeakLimits_root_uniform_eq_zero_of_orbit_deactivationShift` assumes a
real `DeactivationShift` for `RootPercolating G r.out`, based on `(D₀ r).Scycle`.
It takes a finite minimum of the resulting positive widths. At an arbitrary
root, both the representative upper law and the full device package are
transported by an automorphism, after which the existing upper-law domination
applies at exactly the same `p,q`.

Consequently there is one positive `δ'` such that every root event has zero mass
under every source weak limit whenever
`max p (fkPrime p q) < criticalProb G o₀ + δ'`.
The theorem `sourceWeakLimits_global_eq_zero_of_orbit_deactivationShift` uses the
countable union of root events to prove zero mass for the actual global
`Percolating` event.

## Remaining inputs and non-claims

The graph is connected, countable, locally finite and quasi-transitive, with
`criticalProb G o₀ < 1` and `0 < p,q < 1`. A genuine device package and
fixed-root deactivation shift are still required at every orbit representative.
No local maps `R`, `candidate`, `T`, essential-enhancement construction or
positive lower window is supplied. The result covers source weak limits, not the
source-DLR branch or every `SourceFKMeasures` member; it proves no uniqueness,
`q ≥ 1` statement, projective-law result or full Theorem 1.4/1.10/1.11.
