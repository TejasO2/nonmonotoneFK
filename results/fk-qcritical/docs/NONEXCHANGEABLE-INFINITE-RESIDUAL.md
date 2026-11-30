# Proper nonexchangeable residual stages on the exterior tail

Public module: `FK.NonexchangeableInfiniteResidual`.

This module gives a genuinely nonexchangeable, proper infinite residual
example on exterior-tail events. It is not a source-DLR uniqueness theorem or an
all-cylinder result.

## Independent doubled sources and strict stages

Two independent inhomogeneous product sources are read off coordinates
`ℕ × Bool`, with exact first/second marginals on a `Triple ℕ` retained with
their pointwise join. The prefix `range n` is selected once the join has opened
somewhere below `n`. Its nonempty event is proper and strictly grows: the same
delayed-open construction enters at successor `n+1`, never at stage `n`.

The residual event is the existence of an open join coordinate. It has full
probability given a uniform positive lower rate on the first independent source;
the globally all-closed probability is bounded by `(1-p)^n`. Selected normalizers
therefore tend to one by monotone continuity, with positive mass at each positive
stage for interior parameters. The all-closed configuration is explicitly outside
the residual event, but is proved null rather than discarded.

## Exact factorization and finite-tail likelihoods

Each prefix stage depends only on doubled coordinates before `n`, whereas each
first/second exterior-tail event depends only on its corresponding coordinates
from `n` onward. Doubled-product independence gives exact factorization of raw
selected first/second intersections against the prefix, on every exterior-tail
event. This is not an exchange argument.

If two independent source profiles differ only on a finite `F`, their exterior
product marginal is the same, so `sourceLaw_tail_eq_of_agree_off` proves equality
of **every** tail-event mass. Consequently selected first and second posteriors
agree identically, including the zero-stage convention. Full-mass weighted
residual recovery then returns the equal original tail masses.

## Concrete nonexchangeable instance and limitation

At zero the candidates have rates `1/2` and `3/4`; off zero they share rate
`1/4`. Hence:

- the original probability measures are genuinely different;
- their joint product/join is not source-exchange invariant;
- coordinate-zero selected deviation is positive and does not tend to zero;
- nevertheless full-mass tail residual equality holds for every exterior-tail
  event.

The additional theorems `not_tendsto_deviation_of_separating_event` and
`tendsto_deviation_iff_source_real_eq` identify the exact obstruction. Vanishing
selected-posterior deviation on a separating measurable event would contradict
the already proved full-mass theorem. On all measurable events, zero deviation
would force the original candidates to coincide.

Finite-modified independent products should not be mistaken for members of one
constant-parameter FK-DLR class. The result supplies no all-cylinder distinct-
source uniqueness, no general DLR replacement, no `q<1` phase and no regional
cofinality: the all-closed residual branch need not have cofinal finite stages.
The remaining DLR problem needs equal original fibres or a new finite-local
likelihood correction, exactly as the obstruction theorem states.
