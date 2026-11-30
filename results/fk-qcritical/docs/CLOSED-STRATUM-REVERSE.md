# Exact reconstruction on the closed stratum

`FK.ClosedStratumReverse` completes the finite nonexchangeable closed-history
analysis from `FK.NonexchangeableClosedFrontier`. It proves selection correction
by integrating over **all** attained histories with their true selected mass,
not by choosing the most convenient fibre.

## The four selected pairs and their two histories

The actual two-component FK join has a closed stratum of mass $1/6$, composed
of four independent source-pair types. It decomposes into:

- the previous open-history fibre of mass $4/27$, whose conditional is $3/4$;
- the new positive closed-history fibre of mass $1/54$, whose conditional is $0$.

Their posterior weights inside the whole stratum are $8/9$ and $1/9$. The
open-history's normalized conditional is not the full stratum posterior:
`openHistory_conditional_ne_closedStratum_first` is proved explicitly.

Each candidate has whole-stratum posterior $2/3$. The exact disintegration is

$$\frac89\cdot\frac34+\frac19\cdot0=\frac23,$$

with both history conditionals formally restored pairwise. Positive-mass
conditioning of the two source closed-exterior strata gives candidate
normalizers $1/3$ and $1/2$ respectively, and both source-level post-transfer
values are $2/3$.

`selectedHistory_mixture_recovers_firstSource` and
`selectedHistory_mixture_recovers_secondSource` prove that the resulting
weighted residual recovers the true original candidate masses for interior
open, not just a chosen history representative.

## Boundary to a general reverse argument

This is a finite two-component example at $q=p=1/2$, with actual different
free/wired exterior FK source laws and a proven non-swap joint law. The
selected event has proper mass; no global cofinality is asserted. The finite
disjoint-sum model is not disguised as an infinite-volume `FiniteBox` for the
pattern-normalizer interface.

An infinite extension needs a positive closed-region or compatible positive
exhaustion, the corresponding selected-history normalizers, and the combined
conditional cofinality/residual-tail statement. No universality of the displayed
weighted average beyond this model, arbitrary-dominant tail collapse, or a
uniqueness theorem is claimed. This gives the correct rather than invalid fixed-
stage selection correction for the next analysis.
