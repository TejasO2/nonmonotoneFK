# Canonical crossed free-DLR uniqueness

Public module: `FK.CrossedFreeDLRUniqueness`.

This proves an actual singleton of the canonical
`DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free` in the
prime-subcritical window, with both existence and uniqueness, and then discharges
the arbitrary-exterior free-primal limit without any further crossed-DLR
premise. It is not a general enhanced-phase theorem.

## Orientation-insensitive DLR restriction

`FiniteBox.reorient` changes only endpoint names and proves identical unordered
connection graphs, component counts, normalized FK weights, kernels and DLR
equations. `WeakNestedBox` permits either orientation per embedded edge and
constructs an orientation-aligned version with a literal `NestedBox`.

Every finite ordinary vertex-exhaustion box embeds eventually into a crossed
cell-centre stage. Hence `mem_dlr_vertexExhaustion_free_of_crossed` restricts a
crossed free-DLR law to the canonical free equations on every ordinary vertex
exhaustion. Crossed extremality gives a zero-one tail, which restricts to
ordinary extremality and eventually to a genuine ordinary source weak-limit
representation. Ordinary `SourceTheorem19` identifies every such extremal
member and equality extends to the whole crossed class by tail Choquet.

## Nonempty class and actual singleton

Compactness supplies a subsequence of canonical exterior free laws. Prime
domination and the established ordinary subcritical majorant give almost-sure
at-most-one for its limit. Nested free-compatibility gives DLR along the
subsequence, and the original literal nesting restores every omitted stage.
The compactness/exhaustion input is therefore used only where real directions
and endpoint formulas are available; no arbitrary all-open boundary exhaustion
or impossible unsigned rotation premise enters.

Once the ordinary source family is a singleton at the prime-subcritical rate,
`stageDualCross_dlr_eq_singleton_of_subcritical_prime` proves the whole crossed
free-DLR class is a singleton. `stageDualCrossLaw` selects that law and
`stageDualCrossLaw_spec` certifies it.

## Arbitrary-exterior primal limit and first-moment window

`stage_free_primal_limit_of_subcritical_prime` applies the established real
`StageDualLimits` bridge directly using that internally constructed singleton.
Every convergent free-primal limit at matching interior dual-subcritical
parameters is identified as the appropriate pushforward of the unique crossed
law.

`lt_criticalProb_of_first_moment` constructs a strictly larger parameter still
inside the certified first-moment interval, so zero at the initial parameter is
not confused with possible equality at criticality. Applying the singleton
theorem yields `stageDualCross_dlr_eq_singleton_of_first_moment` for
`4 * primeUnitInterval < 1`, and `stage_free_primal_limit_of_first_moment`
provides the corresponding explicit arbitrary-exterior conclusion. No numerical
`criticalProb = 1/2` assertion is used.

## Scope and what remains

This closes the canonical crossed free-DLR uniqueness obligation in the proved
prime-subcritical window only. The source class is not an all-arbitrary-boundary
class and the enhanced supercritical phase/full FK Theorem 1.11 is not thereby
completed. General all-rectangle geometry and dual-to-primal GlobalAtMostOne
already exist separately; this new result adds the discrete uniqueness and
primal-limit assembly at the displayed parameters.
