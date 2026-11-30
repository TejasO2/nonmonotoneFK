# Simultaneous sharpness of stopped-mixture errors

Public module: `FK.ApproximateStoppedJointSharpness`.

For arbitrary normalized `τ : PMF (Fin 3)`, the construction forms the actual
PMF mixture `τ.bind threeFibreLaw` of three explicit Dirac fibres. For the
computed dominant-open region they are respectively:

* enclosed and interchange-invariant;
* enclosed, with unit interchange defect; and
* nonenclosed, but interchange-invariant.

The exact mixture formulas are: first open-cylinder mass `1`, second mass
`(τ 0).toReal`, nonenclosure `(τ 2).toReal`, and latent-weighted defect
`(τ 1).toReal`. Normalization therefore gives the first/second discrepancy
exactly as the sum of the two error terms. This strengthens
[ApproximateStoppedMixture](APPROXIMATE-STOPPED-MIXTURE.md), whose earlier
examples exercised the two mechanisms separately.

The general residual-plus-weighted-defect estimate is obtained by discharging
its actual component hypotheses. Additionally, the actual mixed pushforward
assigns the original enclosed-bad singleton zero mass, attaining the complete
weighted defect. This is not an inferred bound through an independent coupling.

The normalized numerical witness has weights `1/2, 1/3, 1/6`, giving residual
`1/6`, defect `1/3` and discrepancy `1/2`, with both sources strictly positive.
No sealed normalized FK approximation, vanishing residual, limit theorem,
exterior/tail/source uniqueness, or Theorem 5.1 conclusion is made.
