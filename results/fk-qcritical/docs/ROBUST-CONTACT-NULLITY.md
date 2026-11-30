# Critical nullity of the full robust-contact event

Public module: `FK.RobustContactNullity`.

This gives one exact probability-zero result at ordinary square-grid
Bernoulli $1/2$. It rules out a naïve application of full robust arms; it is
not a proof of critical root nonpercolation or $\operatorname{criticalProb}=1/2$.

## The event being measured

`RobustAlternatingContacts ω` asks for arbitrary integer vertices $u,v,f,g$
such that:

- the two primal contacts belong to infinite open clusters;
- the two contacts of the honest complementary dual configuration belong to
  infinite open clusters; and
- the respective full robust left/right/bottom/top predicates hold.

The robust predicates are the real all-box ones from `HarrisContactCollision`.
The dual is not independently resampled: it is the exact complementary dual
configuration of the same primal configuration.

## Why the event is null, without assuming the Harris input

At the self-dual rate, ordinary Burton–Keane gives almost-sure primal
`GlobalAtMostOne`. The already-proved self-dual Bernoulli transport gives the
same conclusion for the exact complementary dual on the same sample.

On that joint full-probability setting, if the robust package occurred, each
single infinite contact would supply existence of an infinite cluster, and
at-most-one would give exact-one coexistence. That contradicts the already-proved
actual alternating-arm collision after obtaining the primal and dual
connectors and choosing a common supporting box.

Therefore the event has measure exactly zero and is almost-surely absent.
No percolation root positivity, nonpercolation, translation invariance,
stationarity, finite-patch specialization, RSW, or conditional no-coexistence
assumption is used. The null set is null-measurable, so no separate Borel
measurability argument is implicitly asserted for its nested arms.

## What is deliberately not concluded

This proves that requiring **all infinite contacts, all four full robust arms,
and no weaker finite/regularity replacement** cannot have positive Bernoulli
$1/2$ mass. Empty or null robust events can happen regardless of whether root
percolation is positive. It therefore supplies no lower or upper critical bound.

The result does not refute bounded contacts, finite arms, improved crossings,
weak robust replacements, or a separately proved actual critical arm event.
`RayCoexistenceObstruction` remains relevant because this event is not asserted
to be finite-patch invariant. A true stationary/probabilistic replacement
input is still required.

See [the finite collision](HARRIS-CONTACT-COLLISION.md) for the local geometry
it applies and [the coexistence robustness argument](RAY-COEXISTENCE-OBSTRUCTION.md)
for why generic finite patching is not enough.
