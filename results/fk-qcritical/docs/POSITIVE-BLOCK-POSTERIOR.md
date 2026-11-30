# Positive FK event posteriors and two-law likelihood balance

`FK.PositiveBlockPosterior` upgrades finite-block resampling from a positive
insertion bound to the exact likelihood ratio behind selected-event
conditioning. It uses actual DLR conditioning and actual FK block weights.

## Exact local and averaged weights

For a fixed `FiniteBox B`, finite patch $F$, and positive-mass measurable
exterior event $A$, `localLikelihood ξ` sums the actual FK fibre mass times
`blockPMF ξ` over event-compatible outside assignments. `localNormalizer` is
the same total mass with the block unrestricted. `patternLikelihood` and
`patternNormalizer` integrate them against the candidate's **own**
`B.exteriorMeasure`, with no interchange of two candidates' weights.

The exact DLR identities give joint mass and normalizer directly at the
candidate level. Summing all block patterns gives normalization; with finite
nonzero denominator the normalized weights have unit total over all block
patterns. Positive-event conditioning is packaged by Mathlib's proper
`ProbabilityMeasure.cond` interface.

Then the conditional mass of the forced pattern is exactly

$$\frac{\operatorname{patternLikelihood}(\xi)}
       {\operatorname{patternNormalizer}}.$$

For two independently weighted DLR laws $\mu,\nu$ at the same specification,
equality of their posteriors is equivalent to
$$N_\nu L_\mu(\xi)=N_\mu L_\nu(\xi).$$
The two event masses may differ. If $A$ has full candidate mass, conditional
law reduces to the original law, so the normalized ratio is the original
unconditional block-pattern mass.

## The remaining selected-history obligations

Both box and patch are deterministic, and $A$ must itself be measurable and
independent of the interior block coordinates. The parameters are interior and
the exterior-dependent boundary assignment is measurable and genuinely DLR.
Full-mass tail triviality is a further required premise, not derived here.

Nothing here identifies a dominant-dependent stopped stratum with this fixed
exterior equation, constructs a joint coupling, proves cofinality or supplies
the residual reverse-martingale limit. Before applying this to Theorem 5.1,
one must establish those selections' identities, their actual likelihood
balance, and the limiting tail comparison; equality of arbitrary raw fibre
laws without weights would not be enough.
