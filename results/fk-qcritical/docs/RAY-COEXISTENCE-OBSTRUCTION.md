# Robust finite-patch exact-one coexistence

Public module: `FK.RayCoexistenceObstruction`.

This proves a genuine limitation of a naïve finite-patch Harris argument. It
is not a counterexample to the probabilistic Harris–Zhang argument, nor a proof
of critical nonpercolation or $p_c=1/2$.

## Actual primal/dual coexistence of a ray

`rayConfig` complements the public staircase configuration. Its open primal
edges are exactly the positive horizontal ray: there is one infinite primal
cluster, and every open-connected vertex belongs to that ray. The explicit
`globalExactlyOne_rayConfig` theorem proves both existence and uniqueness.

For its canonical face dual under `gridCrossEquiv`, every horizontal edge is
open, and vertical edges are open except where the primal ray makes a slit.
Every dual vertex reaches the safe left column $x=-1$ by a horizontal path,
then the safe origin by a vertical path. Hence there is exactly one infinite
primal-dual pair of clusters. The configuration therefore satisfies the public
`CriticalCoexistence` predicate on the actual square grid.

## Stability under every arbitrary Boolean patch

For any finite coordinate patch with arbitrary prescribed `Bool` bits, the
module proves exact-one existence and uniqueness **on both primal and dual**.
No stationarity or positive-probability statement is needed or claimed.

- `patchBound` is a strict finite bound on the absolute coordinates of all
  patch-edge endpoints. Any incident edge above that bound is unchanged.
- Any infinite primal component has an incidence-avoiding infinite descendant
  which reaches an untouched positive-ray tail. Two such components then meet
  through untouched vertical indices, proving at most one even if arbitrary
  finite branches edges are opened.
- Existence on either side follows from protection by finite coordinate
  modification, not from independence.
- For arbitrary dual patches, every infinite dual component supplies a
  sufficiently distant vertex by incidence avoidance. One forms a vertical
  path to a far row (or uses its already-large row), crosses that untouched
  row to a sufficiently negative column, and takes a safe vertical route to a
  common anchor. This explicit path proves that all infinite components meet.

`dualPatch` exactly transports a primal patch through `gridCrossEquiv` and
negates each selected bit. `dual_updateFinset` proves dualization commutes with
that patch, giving the key upgraded statement: **every** finite modification of
`rayConfig` still satisfies `CriticalCoexistence`.

## Why this is not a Harris result

This rules out a purely configurationwise argument of the form "any coexisting
configuration admits a finite modification destroying coexistence". It does
not produce a special alternating-arm event with positive probability in a
stationary Bernoulli model. The demonstrated point is not claimed as a
translation-invariant measure and indeed should not be treated as one.

Consequently the theorem provides no criticality bound, no root nonpercolation,
no RSW, no Harris/Kesten proof, and no FK phase inference. It explains why
finite-patch robustness must be part of any contact/collision argument and why
probability must enter the remaining work. It complements
[the actual contact collision](HARRIS-CONTACT-COLLISION.md).
