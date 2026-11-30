# Classical source uniqueness and all compatible conventions

`FK.SourceTheorem19` closes a source-fidelity gap beneath Proposition 1.8(2)
and the classical strong-uniqueness theorem. It handles arbitrary source
outer-boundary schedules, not merely external-configuration schedules.

## The exterior-support bridge

The existing nested outer-stage DLR closure asks that every nonreflexively
identified boundary pair has appropriate exterior-incident witnesses. The
source condition `HasSourceBoundaryClass` already forces a singleton class
for any vertex whose whole star is internal. If either endpoint of a
nonreflexive pair had its whole star inside the box, that condition would
force the pair to be reflexive, a contradiction. Thus
`sourceBoundaryClasses` implies `ExternallySupportedOn`.

The theorem `mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_globalAtMostOne`
uses this bridge for arbitrary source weak limits at interior parameters,
with the deterministic zero and unit limit theorems at the endpoints. Existing
geometric DLR measures transfer directly. Hence every member of the actual
`SourceFKMeasures` with almost-sure at-most-one infinite cluster satisfies the
measurable all-finite-region DLR equations for **every** geometrically coherent
`SourceConvention`.

This is the source-form Proposition 1.8(2): the conclusion is a genuine DLR
equation, not an assumption of convention compatibility.

## Every compatible convention gets the unique law

`SourceDLRMeasures Φ = {μ}` follows whenever the source family is already a
singleton and its unique member is nonpercolating. The new three classical
exports provide that input under all existing ordinary-upper regimes:

- actual ordinary-upper nonpercolation for any bounded $p$;
- zero one-root ordinary-upper percolation probability, including the allowed
  critical `theta = 0` case;
- literal $\max(p,p')=\texttt{upperRateNN}(q,p)<p_c$, for $p<1$.

Each returns one $\mu$ with almost-sure nonpercolation,
`SourceFKMeasures = {μ}`, and the same singleton in every compatible
`SourceConvention`.

`SourceConvention` includes genuine finite-FK compatibility. Its
`IsSourceGeometry` conditions are exactly the source's boundary requirements:
merge exterior open components, and separate distinct components whenever at
least one is finite. No raw unrelated noncoherent setoid class is silently
included. A positive-$\theta$ critical phase is not asserted, and the strict
ordinary-upper probability condition remains substantive.

This is classical scope only. It does not prove Theorem 1.10 or 1.11, general
arbitrary-dominant Theorem 5.1, an essential-enhancement shift, an enhanced
phase window, or a Burton–Keane result. It does not rely on FKG, including when
$q<1$.
