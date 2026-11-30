# Dependent stopped FK mixtures

Public module: `FK.DependentStoppedMixture`.

This extension of [stopped FK assembly](STOPPED-FK-ASSEMBLY.md) permits
dependence between the two candidate configurations through a **shared latent
mixing index**. It does not remove the regional seal/free hypotheses or assume
an arbitrary ordered coupling is interchangeable.

## Componentwise interchange passes to mixtures

Let `τ` be an arbitrary PMF mixing the joint laws `L i`. If each component is
invariant under the same `adaptiveSwap (T n)`, then `τ.bind L` is invariant.
The proof commutes `PMF.map` with `bind`; no independence of the candidate
marginals is used.

The general finite-coordinate consequences are:

- measure preservation of the regional swap;
- equality of candidate masses on cylinders enclosed by the selected region
  in every normalized `historyCond` fibre, attained or null;
- invariance of the complete normalized stopped-history measure; and
- `CofinalJointStoppedAgreement` for the mixed law and supplied selection.

Null fibres use the established zero conditional-law convention. The
componentwise interchange remains an explicit hypothesis, and the agreement
premise does not itself construct a monotone, almost-sure edge-cofinal
selection.

## A genuine finite FK-boundary mixture

The concrete model has three disconnected one-edge components and
$q=p=1/2$. The selected left component is free. A fair shared latent bit
chooses free or wired boundary on the middle component identically for both
candidates; the remaining exterior is free for the first candidate and wired
for the second. Conditional on that bit, both sources are actual normalized
FK PMFs, and the sealed/free left component supplies regional interchange.

At the all-open configuration the exact values are

| Quantity | Value |
|---|---:|
| first mixed marginal | $7/27$ |
| second mixed marginal | $7/36$ |
| actual joint mass at the all-open ordered triple | $25/486$ |
| independent product–join mass with those marginals | $49/972$ |

The joint mass exceeds the independent comparison by exactly $1/972$. Thus
this joint law is not the independent product–join of its own candidates.
The marginals differ, and exchanging the two complete candidates is not
measure preserving, although the regional swap is preserved.

## Scope

The example is a finite three-component **mixture of FK laws**, not asserted
to be one FK law under one boundary convention. It gives neither a general
independence criterion nor full source exchangeability. There is no arbitrary
nonpercolating dominant, arbitrary dependent coupling, infinite-volume DLR,
source-family singleton, Theorem 5.1, enhanced phase or critical-threshold
conclusion. See also the finite sealed-fibre and unsealed-bypass analysis in
[Disagreement FK fibres](DISAGREEMENT-FK-FIBRES.md).

## Quantitative nonmonotone extension

The follow-up [QuantitativeStoppedMixture](QUANTITATIVE-STOPPED-MIXTURE.md)
turns the enclosed interchange into the sharp estimate: candidate-cylinder
disagreement is at most nonenclosure plus interchange defect; exact invariance
leaves only nonenclosure with coefficient one. If every finite support is
enclosed asymptotically and any approximate defect vanishes, the mixed marginals
are equal without monotonicity. Constructing regions and proving these residuals
vanish remain model-specific open inputs.
