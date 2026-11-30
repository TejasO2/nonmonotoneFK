# A finite mixed-contact certificate at the self-dual parameter

Public module: `FK.FiniteContactCertificate`.

This constructs an explicit ordinary Bernoulli-$1/2$ cylinder of positive mass
whose every configuration has real bounded primal and complementary-dual
alternating-contact packages. It is a bounded finite certificate, not a robust
all-box arm or a threshold result.

## Exact finite-pattern probabilities

For any finite coordinate set $F$ and any Boolean pattern $b$, `patternEvent`
is the cylinder requiring $\omega(e)=b(e)$ for all $e\in F$. The independent
finite-product computation proves

$$P_{1/2}(\text{patternEvent}(F,b))=(1/2)^{|F|}.$$

This covers arbitrary open/closed patterns, not merely all-open cylinders.
At `gridGraph`, `patchEvent` is any finite cylinder obtained by imposing an
arbitrary patch on `rayConfig`. Its mass is $(1/2)^{|F|}$ and it is positive.
The patched ray itself belongs to it, and the public robust finite-patch theorem
shows exact primal/dual coexistence at this one point. Such existential
coexistence is not confused with every configuration in the cylinder having
coexistence, or with a positive coexistence probability.

## A six-coordinate mixed contact pattern

The main `mixedContactEvent` imposes:

- three open horizontal bonds, `staircaseEdge 0`, `staircaseEdge 1`, and
  `staircaseEdge 2`, on the positive row; and
- three closed crossed bonds from $(-1,y)$ to $(0,y)$ for $y=-1,0,1$.

The east and west coordinate sets are disjoint, each has three edges, and
therefore the union has exactly six distinct prescribed coordinates.
`measure_mixedContactEvent_half` proves its critical mass is exactly

$$2^{-6}=\frac1{64}.$$

## Actual primal and dual bounded contacts

On every configuration of the cylinder, the three open positive bonds give
three explicit one-edge walks. Their supports lie in the common zero-height
grid box and witness a real `PrimalAlternatingContact` with nonempty left arm,
connector and right arm. The chosen endpoints are `rayVertex 0` through
`rayVertex 3`.

The other three closed horizontal primal bonds make three open north steps in
the actual `OpenGraph gridDual (dualConfig gridCrossEquiv ω)`, using the genuine
crossed-bond identity. Their entire support lies in the separate translated cell
box at $(-2,-1)$, width parameter one, height two. They realize the public
`ShiftedDualAlternatingContact` for bottom-to-top dual arms and connectors.

The frames are **not** identified and the free positive-height collision theorem
is not applied here here. `rayConfig` itself is in this common cylinder and
is a genuine coexistence witness from the already-proved primal/dual cluster
geometry, but there is no assertion that every cylinder configuration has
coexistence.

## What remains unproved

No literal robust all-rectangle arms are supplied; indeed their straight-ray
nullity is independently established. Neither robust positive root percolation,
coexistence mass positivity, Harris or Kesten, RSW, a threshold equality, nor an
FK phase statement follows. This validates a precise bounded/probabilistic
configuration that could be used by a later critical-arm design; it is not
positive probability for the full null robust event.

See [the robust finite-patch coexistence proof](RAY-COEXISTENCE-OBSTRUCTION.md)
and [why robust straight arms are null](ROBUST-ARM-NULL.md).
