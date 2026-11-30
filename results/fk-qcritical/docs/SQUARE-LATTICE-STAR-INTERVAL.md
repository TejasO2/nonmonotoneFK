# Ordered square-lattice star enhancement on an interval

`FK.SquareLatticeStarInterval` extends the explicit square-grid star example
to a genuine ordinary-parameter interval and packages it as one ordered
infinite-product coupling.

## Bounded devices and whole product law

Every star finitely supported on at most four edges is proved essential for the
actual infinite open-double-ray event, using an explicit translated horizontal
double ray. `map_baseBondConfig_starLaw` extracts exactly the ordinary
homogeneous Bernoulli product from the independent joint bond/device law;
`measurable_deviceConfig_starSupport` proves enhanced configurations are
measurable without pretending they remain independent.

`starCoupling p s` is a pushforward of that actual infinite product under
pairing ordinary extracted bonds with the activated-star-enhancement output.
Both marginals are exact and the coupling is pointwise ordered. The ordinary
root-percolation measure under the first marginal really is
`percolationProb`; the enhanced second marginal really is the enhanced bond
law under `deviceConfig starSupport`.

At some interior $0<s<1$, `enhancedRootEvent_pos` supplies positivity for every
positive ordinary bond parameter. The first-moment argument gives ordinary
root nonpercolation whenever $4p<1$. Hence for every $0<p<1/4$ the two
marginals assign respectively zero and strictly positive mass to the **exactly
identical** `RootPercolating gridGraph origin` event. An additional explicit
version on $1/16\le p\le1/8$ makes the interval concrete.

This is a verified bounded-range enhancement with an open interval of ordinary
parameters, not an equality of the enhanced output to a Bernoulli product.

## Scope

The ordinary parameter here is a bond parameter, not an FK parameter $(p,q)$.
This does not match the FK upper-path/lower-cutset profile nor its stationary
mean rates, prove FK DLR or translation invariance, justify arbitrary AG
strict critical shifts, or establish a general enhanced Lower/UpperWindow.
No generic quasi-transitive profile theorem, BBRV bond-$\mathbb Z^d$ export or
paper-numbered uniqueness result follows. It is a concrete useful coupled
bounded-device example with clearly checked limits.
