# Countable-carrier dominant uniqueness

Public module: `FK.CountablySupportedDominator`.

This module extends the fixed-configuration closed-boundary uniqueness
argument to dominants carried by a countable set of configurations. Its core
result is about countably many fixed exhaustions. It is not the general
arbitrary-dominant Theorem 5.1.

## Countably selected exhaustions

The central theorem takes a countable family of box exhaustions, boundary
assignments that are free at their closed boundaries, and two ordered-DLR laws
beneath a common dominant. Assume almost every dominant sample admits **some**
exhaustion in that family whose boundaries are closed frequently.

The proof intersects the two marginal reverse-martingale good sets over the
countable family before selecting an exhaustion at a coupled point. It thus
avoids conditionally averaging at one random stage and never needs a tower
with respect to a random filtration.

Fix a finite-coordinate cylinder. DLR reverse-martingale convergence expresses
each law's cylinder mass through its tail conditional expectation. Along a
strict closed-boundary subsequence at the common upper sample, stochastic order
makes both lower boundary configurations closed. The associated free finite
conditional masses on the cylinder are therefore identical. Uniqueness of
limits identifies the two tail conditional values almost everywhere with
respect to the ordered coupling. Integrating the two genuine marginal
projections gives equality of every cylinder mass and hence equality of the
laws.

This argument uses ordered coupling only to transport almost-everywhere sets
and integrals. It does not use product coupling, tail triviality, Choquet,
fixed-stage independence, or a unit-stratum-total premise.

## Nonpercolating countable carriers

Let $C$ be countable, carry full mass of a common dominant $\rho$, and consist
entirely of nonpercolating configurations. Each $\eta\in C$ supplies an actual
adaptive closed-frontier exhaustion. Pointwise at its own configuration, every
stage has closed source boundary.

Under ordered domination of every member of a geometric all-region
`SourceDLRMeasures` class, its elements are pairwise equal. The package also
provides `Subsingleton` and nonempty-set-equality forms. A genuine nonempty
witness remains an explicit hypothesis in the latter; uniqueness alone does
not manufacture one.

For the strong `SourceFKMeasures` theorem, actual source weak-limit
nonemptiness comes from the existing compactness theorem. If one compatible
geometric source convention has a common dominant with such a countable
carrier, the conclusion supplies a law $\mu_0$ such that:

- literal `SourceFKMeasures` equals $\{\mu_0\}$;
- $\mu_0$ is almost surely nonpercolating; and
- every compatible geometric all-region `SourceDLRMeasures` class equals
  $\{\mu_0\}$.

The proof uses the already established source Proposition 1.8(2) to place
nonpercolating source candidates into the chosen DLR class. A singleton
carrier recovers the earlier Dirac theorem as a consistency check; the
countable non-Dirac case is the substantive extension.

## Boundary of the result

The countability hypothesis is mathematical, not an elaboration artifact: it
permits the good-set intersection before exhaustion selection. The module
leaves arbitrary non-atomic or uncountably supported dominants unresolved. It
also does not solve adaptive selection when no fixed countable family covers
almost every dominant sample, establish stratum-unit totals, or derive any
phase window from this uniqueness interface alone.

See [the deterministic-dominant theorem](DETERMINISTIC-DOMINATOR.md) and
[the proof-status guide](PROOF-STATUS.md).
