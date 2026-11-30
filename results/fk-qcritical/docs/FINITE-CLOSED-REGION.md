# Exact finite exchangeable stopped-region fibres

`FK.FiniteClosedRegion` gives an actual finite instance of the joint stopped
conditional agreement used by `FK.JointStoppedKernel`, plus a reusable exact
finite-fibre conditional-expectation identity.

## What source exchange really proves

For any finite coordinate type and probability law on the ordered triple
preserved by exchange of the two candidates,
`condExp_first_comp_swap_ae_eq_second` transports the first-source stopped
conditional expectation to the second. Partial histories are not asserted to
be fixed by the exchange. At a full-region history, both candidates are erased
by masking, so the history is fixed and the two actual conditional expectations
agree there almost everywhere.

`historyCond_first_eq_second_of_full` proves the corresponding equality of
normalized history-fibre conditionals at every full-region fibre, including
the zero convention on null fibres.

`FKLimit.JointStoppedRegion.FiniteHistory.fibreAverage_ae_eq_condExp` proves a
general finite-history disintegration theorem: the normalized conditional law
on a history fibre computes the actual conditional expectation for the comap
history. The proof is exact finite-sum decomposition, separately handling zero
fibres, not an assumed probability normalization.

## The concrete stochastic closed region

The example has two Boolean coordinates and a joint uniform law on its 64
triples. At stage zero, only the all-open dominant selects the two-coordinate
region; every other dominant selects the empty region. All positive stages are
full. Hence the full stage-zero regime has probability `1/4`, and masking is
literally closed on each selected coordinate.

The source-swap symmetry is genuine, not assumed. Positive/full stage fibres
produce the common `commonStage`, equal to both actual stopped conditional
expectations. At the positive-mass sample, both one-coordinate probabilities
are `1/2`. Nonempty supported cylinders force a full stage; empty-support
events are universal or empty. All assumptions of
`CofinalJointStoppedAgreement` are thereby constructed, and the public theorem
implies equality of the first and second candidate marginal probability
measures defined in this module.

## Boundaries of the example

In particular, this last equality also follows directly from exchangeability;
the example tests the stopped machinery rather than proving uniqueness of two
arbitrarily unequal laws. It does not construct an infinite-volume FK law, a
nonexchangeable closed-frontier coupling, a product-coupling likelihood-ratio
repair, or Theorem 5.1. The phase/enhancement and global planar obligations are
unaffected. Thirteen principal declarations are added to the project audit.
