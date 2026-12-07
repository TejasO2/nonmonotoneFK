# Exact source Theorem 1.9 and phase-two source assembly

These modules were independently rebuilt on Lean 4.35.0 at the public
`01d4897` base before integration. They use no proof placeholders, new axioms,
native decision or heartbeat overrides. Their explicit audits report only
`propext`, `Classical.choice`, and `Quot.sound`.

## 1. Literal source interface for Theorem 1.9

`FK.SourceUniqueness.theorem_1_9` in `FK/SourceTheorem19Exact.lean` completes
the source theorem at the paper's strict parameter hypothesis
`upperRateNN q p < criticalProb G o`. Since
`p ≤ upperRateNN q p` and `criticalProb G o ≤ 1`, this hypothesis implies
`p < 1`; the separate endpoint premise of the older wrapper is removed.

The theorem gives a singleton `SourceFKMeasures`, almost-sure nonpercolation
of its member, and the same singleton for every geometrically compatible
`SourceDLRMeasures Φ`. This is Theorem 1.9 at the repository's full arbitrary-
exhaustion, source-boundary-class, all-finite-region source scope. It is not a
proof of the extended radius in Theorem 1.10.

## 2. Full-source Theorem 1.4 in the `q > 1` regime

`FK/SourceTheorem14Gt.lean` first derives the enhanced upper comparison for
every source FK measure by restricting it to a nonempty vertex-exhaustion tail
and applying Proposition 4.2 there. Together with the already-public full-
source lower comparison, this gives the exact two-sided inhomogeneous-product
sandwich for all `0 ≤ p ≤ 1`; the deterministic endpoints are explicit.

`FK.SourceTheorem14Gt.theorem_1_4_source_one_lt_q` uses only the named AG
activation shift on the cycle set and strict thinning shift on the star set to
give both positive-radius phase conclusions of Theorem 1.4 for `1 < q`. The
products have zero/full mass on the actual percolation event, dominate/are
dominated by every source law, and transfer their phase to every source law.
The shifted-device variant exposes exactly the same assumptions as an
existential package.

This is not a construction, or an unconditional proof, of AG, nor is it a proof
of strong uniqueness or Theorem 5.1.

`FK/SourceTheorem14Lt.lean` supplies the matching `q < 1` sandwich and both
phase conclusions, including explicit endpoints. At `p = 1` its upper profile
is evaluated directly using `fkPrime 1 q = 1`, so the cycle enhancement is
zero. Its named shifts are activation on the star set and thinning on the
cycle set.

Finally, `FK/SourceTheorem14.lean` combines the two regimes in
`FK.SourceTheorem14.theorem_1_4_source_ne_one`. Its `RegimeAGShifts` premise
asks only for the regime-appropriate named shifts. The resulting one theorem
covers the paper's `q ≠ 1` parameter scope at the repository's full source
family; it does not assert an unconditional or quasi-transitive general AG
theorem.

## 3. Arbitrary-source Lemma 2.1 stop/resume fibres

`FK/Lemma21Stopped.lean` identifies the canonical finite closed frontier of an
upper stopped history and proves invariance under resuming its hidden upper
bits. On every supported maximal-frontier fibre, both resumed small-interior
marginals are the same free-region FK PMF. The full outside-copied triple
factors exactly through the stop and resumed fibres.

`arbitrarySource_lemma21` discharges the core and wiring obligations from
arbitrary `NestedBox` data and actual `HasSourceBoundaryClass` inputs; it adds
no `hgood` or comparison premise. Its three marginals and both order relations
are explicit. `arbitrarySource_lemma21_original_marginals` transports the
three laws to the original finite-box coordinates. Scope is `0 < p < 1`, with
the initial exploration edge supplied. Existing all-endpoint global equation
(9) is imported and audited, not replaced by a duplicate name.

## 4. AG complement and zero–one bridges

`FK/AGSourceShift.lean` proves that open/closed complementation sends a
thinned independent product at `b` to an activated product at `1-b`, with the
converse identity as well. The explicitly defined complemented failure event
converts these product identities into the exact activation/thinning shift
equivalence at complementary critical parameters.

A product zero–one law upgrades the permitted positive-probability AG input
to full mass. Specializations use the real percolation event and critical
point; a fixed-root form bridges to the existing `RootShift` interface. No
planar equivalence between events, general quasi-transitive AG statement, or
BBR site/bond model equality is assumed.

## 5. Full-source upper windows and square-grid ordinary endpoints

`FK/SourceUpperAssembly.lean` provides the enhanced upper comparison over
all source FK measures in both regimes. A nonpercolating upper product gives
a.e. nonpercolation of every source law and, via Proposition 1.8(2), equality
of the total source family with every compatible source-DLR class. The named
AG shift yields the same conclusions throughout the exact upper phase window.
This reduces Theorem 1.10 to the remaining Theorem 5.1 uniqueness argument;
it does not assert the missing singleton.

`FK/CriticalSource.lean` consumes Harris and Kesten as explicit hypotheses on
the actual square grid. It handles the strict `upperRateNN < 1/2` and critical
zero-`θ` `upperRateNN = 1/2` cases, with the closed `≤ 1/2` corollary. It also
computes the exact FK parameters `q < 1,p = q/(1+q)` and `1 ≤ q,p = 1/2`.
These are ordinary Theorem 1.9 cases, not enhanced Theorem 1.10.

## Remaining main obligations

Unrestricted general-dominated Theorem 5.1, the strong-uniqueness conclusion
of Theorem 1.10, and the full planar dual proof of Theorem 1.11 remain open.
The named literature inputs are
ordinary `Prop` hypotheses, not axioms. See [the literature ledger](LITERATURE-INPUTS.md)
for their sources and scope.

`FK/CertifiedPlanarTransport.lean` separately handles the finite/conditioned
half of the dual step. It proves the exterior summation from a real graphic-
dual certificate, transports it to nested global boxes, and uses finite
support to obtain cofinal free-boundary identification. See [the certified
transport guide](CERTIFIED-PLANAR-TRANSPORT.md). Its remaining requirements
are compatible nested/global dual realizations and strong uniqueness, not a
primitive `heuler`, `hfreeDual`, or `hdualizable` assumption.

Verification is by `lake build FK`, `lake env lean Audit.lean`, and the
repository's `./check.sh`, not reliance on the worker logs. The accepted proofs
have exact scopes and should not be cited as a completed whole paper.
