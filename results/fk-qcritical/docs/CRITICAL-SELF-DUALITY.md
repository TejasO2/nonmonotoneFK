# Critical self-duality and primal/dual coexistence

Public module: `FK.CriticalSelfDuality`.

This proves exact self-dual Bernoulli transport and a conditional Harris–Zhang
adequacy reduction for ordinary square-lattice bond percolation. It does **not**
prove Harris' critical nonpercolation, Kesten's supercritical direction, RSW,
or the threshold equality $p_c=1/2$.

## Actual dual Bernoulli law

`map_dual_percolation` pushes Bernoulli bond percolation at rate $p$ through
the genuine face-edge equivalence `gridCrossEquiv`, using complementary open
states. The result is exactly the face-dual Bernoulli product at $\sigma p$.
At $p=1/2$, `map_dual_percolation_half` therefore identifies the two Bernoulli
laws literally. No argument based only on site-pair probabilities is used.

The public `gridDual` is the square lattice on face-centre coordinates, with
face-edge incidence transported by this edge equivalence. Burton–Keane is thus
transported to the complementary dual configuration on the same primal sample,
yielding `ae_dual_globalAtMostOne_half`. If primal root percolation at $1/2$
is nonzero, actual ordinary exact-one existence applies to the mapped dual law
as well.

## Coexistence and its exact dichotomy

The event `CriticalCoexistence ω` means both:

- the primal configuration has exactly one infinite open cluster; and
- its complementary face-dual configuration has exactly one infinite open
  cluster.

The code proves measurability of this event. Critical root percolation,
hypothetically, would imply almost-sure coexistence by ordinary exact-one
existence and the two Burton–Keane arguments. Conversely, when the root
probability is zero, connectedness and product zero–one laws give zero mass
to the entire infinite-cluster event even at the threshold, ruling out
coexistence.

The resulting equivalence is not a criticality proof:

$$\theta_0(1/2)=0
\quad\Longleftrightarrow\quad
\neg\bigl(P_{1/2}(\text{exact-one primal/dual coexistence})=1
\ \text{for almost-every realization}\bigr).$$

Explicit theorems identify exactly when the coexistence event has mass zero
or mass one, and prove that these are the only two possibilities. This is a
genuine event-probability dichotomy, not just an assertion about its generic
structure by definition.

## Remaining planar input

`half_le_criticalProb_of_not_ae_criticalCoexistence` retains the fundamental
assumption: almost-sure exact-one primal/dual coexistence is ruled out. Only
then does the actual root-threshold definition yield
$1/2\le\operatorname{criticalProb}$.

That input is not discharged here. The remaining Zhang route must construct
positive-probability one-contact left/right primal arms and top/bottom dual
arms in a common large box, control their planar contact/separation, and use
primal/dual uniqueness to contradict coexistence. No such alternating arms or
geometric contradiction appears in this module. The independent
supercritical direction, usually needing RSW or an equivalent argument, is
also untouched.

See [the already-proved ordinary exact-one window](ORDINARY-EXACT-ONE.md) for
what is known strictly above the actual threshold.
