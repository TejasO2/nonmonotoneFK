# Recurrent bounded alternating contacts

Public module: `FK.RecurrentScaleContact`.

The positive one-box certificate of `FK.ScaleContactCertificate` is upgraded
to almost-sure recurrence of spatially separated blocks. The theorem concerns
finite contacts in separate boxes, not an infinite arm at one fixed root.

## Finite-support independence

`iIndepSet_of_disjoint_finiteSupport` is a reusable product-measure theorem:
events with pairwise-disjoint finite coordinate supports form a mutually
independent family under an arbitrary infinite product of probability
measures. Each event is written as a preimage through the corresponding
coordinate-restriction map. Independence of those restrictions then gives
the finite-intersection product formula needed for mutual `iIndepSet`.

This matters because pairwise independence of events is not enough for second
Borel–Cantelli; the proof obtains the genuine mutual independence theorem.

## Separated actual grid blocks

Fix $N$. The horizontal origin of block $j$ is
$$

 (j\,2\,\operatorname{contactSupportBound}(N),0).
$$

The bound exceeds the absolute least endpoint column of every bond in
`scaleContactSupport N`, so exact translated-bond arithmetic proves the
supports of distinct $j$-blocks pairwise disjoint. Their controlling
cylinders are measurable, supported on exactly the translated supports, and
independent by the generic theorem.

Translation invariance gives every copied cylinder the same positive critical
mass. The imported scale-contact result identifies this mass exactly with a
finite Bernoulli pattern, so the series diverges; no extra arm-probability
hypothesis is used.

Second Borel–Cantelli therefore proves that the controlling cylinders occur
infinitely often almost surely. Inclusion in the true
`ScaleAlternatingArms N` gives the same conclusion for two-primal and
two-complementary-dual arms inside genuine translated boxes.
Measurability of the cylinder limsup supplies the probabilistic step; event
inclusions then require no separate measurability assertion for the arm
predicate.

For every fixed $N$, the recurrent bounded-arm event has mass one. Taking a
countable intersection of full-mass cylinder events simultaneously handles
all scales. Explicitly, almost surely:
$$

 \forall N,\ \forall j,\ \exists k\ge j,
 \quad \operatorname{ScaleAlternatingArms}(N)
   (\operatorname{backPrimal}(\operatorname{contactOrigin}(N,k))\;\omega).
$$

## Exact scope

This is recurrence of finite, widely separated bounded contacts at ordinary
Bernoulli parameter `half`. It does not connect the blocks, create a fixed-root
infinite arm, or prove an infinite primal/dual cluster coexistence event.
No positive mass for `CriticalCoexistence`, uniform-in-$N$ bound, RSW,
Harris nonpercolation, Kesten supercriticality or $p_c=1/2$ conclusion follows.

See [the scale-contact construction](SCALE-CONTACT-CERTIFICATE.md), which
contains the distinct existential infinite-contact witness but does not supply
this recurrence theorem.
