# Genuine joint stopped kernel and cofinal cylinder limits

`FK.JointStoppedKernel` builds a real reverse filtration and a normalized
regular conditional kernel on dominant-departing finite regions. It supplies
analytic reverse convergence and a conditional cylinder-equality theorem.
The model-specific conditional agreement is an explicit premise, not a proof
of arbitrary-dominant DLR uniqueness.

## Why this filtration is antitone

For a triple of configurations `(first, second, dominant)`, `history T n`
retains **all of the dominant** and masks the candidates to the exterior of
the dominant-dependent finite region `T n`. Retaining the dominant is
essential: every later region label is computable from it. By contrast, a
larger retained region hides more candidate coordinates.

Mask composition is proved, and region-dependent masking is measurable.
Consequently the later stopped history is measurable from the earlier one,
establishing `stoppedSigma_antitone`. This is a genuine joint filtration, not
two unrelated marginal filters, and explains why this construction does not
violate the earlier fixed-stage obstruction.

## Actual normalized fibres and reverse convergence

`stoppedKernel` is Mathlib's conditional-expectation kernel, not a manually
chosen normalized fibre. The stopped-index measure is the original joint law
trimmed to the stopped sigma algebra, while `stoppedKernel_isMarkov` proves
that the conditional kernel is Markov. `stoppedKernel_comp_trim` gives exact
integration against this weighted history law back to the original joint law.
`stoppedKernel_real_ae_eq_condExp` identifies fibre masses with genuine joint
conditional probabilities.

`tendsto_ae_condExp_indicator_stoppedSigma` applies reverse-martingale
convergence to a measurable event, giving almost-everywhere convergence to the
infimum stopped history. Cofinality is used separately: once a cylinder's
finite support is in the region, an equality of the two actual joint stopped
conditional probabilities identifies the corresponding joint mass.
`measureReal_jointCylinder_eq_of_stoppedCondExp_eq_on_support` proves that
real-mass equality.

Applying this to every finite-support cylinder gives
`probabilityMeasure_eq_of_cofinalJointStoppedAgreement`, equality of the two
exact marginal probability measures. The result uses only measurable increasing
cofinal regions, exact maps of the first two candidates, and the actual joint
stopped agreement. It does not need a product coupling, stochastic order,
conditional independence, or tail zero–one law.

The follow-up `FK.FiniteClosedRegion` proves an exact finite normalized-fibre
conditional disintegration theorem and a positive uniform exchangeable model
for this criterion; see [its guide](FINITE-CLOSED-REGION.md). It does not remove
the separate nonexchangeable FK coupling obligation.

## Remaining model-specific premise

`CofinalJointStoppedAgreement` remains explicit. If $A$ depends on the finite
support $S$, then whenever $S\subseteq T_n(\mathrm{dominant})$ the first and
second candidate conditional probabilities of $A$ at the actual stopped joint
history must agree.

The module does not derive this from DLR equations, closed frontiers,
stochastic domination or the free-interior FK law. Retaining the dominant fixes
the filtration but does not identify those conditional laws. The earlier
Boolean obstruction survives: original fixed-region value $1/2$ is not the
genuine joint stopped value $2/3$, and conditional independence does not alter
that condition.

All 32 declarations introduced by this file were freshly rebuilt with pinned
Lean 4.35/default heartbeats, with only `propext`, `Classical.choice`, and
`Quot.sound` in their axiom reports (some declarations use fewer). No
arbitrary-dominant Theorem 5.1 or general DLR conclusion is asserted.
