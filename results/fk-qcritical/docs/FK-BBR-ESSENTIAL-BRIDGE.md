# Ordered FK-upper / essential-BBR cell reference coupling

Public module: `FK.FKBBREssentialBridge`.

This provides a one-sided coupling beginning at the literal `SourceWindow.upperLaw`
and adding essential BBR cell enhancement. It does **not** make the overlaid bond
law an FK, source or DLR law, and is not an enhanced-FK phase theorem.

## Exact BBR-enhanced sites, not independent sites

`bbrJointLaw r b s` is the product of an inhomogeneous ordinary bond law and the
actual `BBRBridge.enhancedLaw bridgeAtOrigin b s`, packaged in the public
bond/dart joint configuration. The underlying range-one bridge is supplied by
`FK.StationaryBridgeShift`; the full upstream BBR proof supplies finite-range
essentiality and a strict site-enhancement window.

The ordinary bond marginal is exactly `bernoulliProduct r`. The active-cell
marginal is exactly the BBR-enhanced bridge law. Both relevant components are
probability measures, and the product preserves total mass one.

`bbrCellCoupling` applies ordinary-bond and four-bond-cell-overlay projections
to the same sample. Its two bond marginals are exact and ordered on every
source configuration; independence of the enhanced bonds is not inferred.
BBR infinite active-cell clusters become open infinite bond clusters by the
proved cell-adjacency path construction.

## Literal FK profile input and strict numerical decrement

The ordinary marginal is specialized to the literal FK upper weights, with its
actual `Delta - 1` and `L - 1` enhancement exponents. At interior $q<1$,
the upper-weight inequality and square-grid first-moment theorem give root
nonpercolation when $p'<1/4$. This uses no enhanced AG window and does not say
the square-grid critical probability is $1/4$.

For every selected edge in `Scycle`, the explicit enhancement formula gives
strictly smaller open-coordinate probability than the unmodified $p'$ product,
provided $0<p<1$. Again this is a computation for the actual upper product, not
an inference from generic stochastic order.

The BBR parameter constructor chooses a strictly positive-enhancement phase
with ordinary BBR site nonpercolation. The resulting ordered coupling therefore
has two explicit statements at once: the literal FK upper product has zero root
mass, while the overlaid bond law has positive root mass. Those two marginal
models are not conflated.

## Fully computed example

The explicit example takes $q=1/2$, $p=1/16$, no star device, empty cutset
exponent, and a three-edge auxiliary path. For all bonds appearing in some
four-bond cell, it proves:

$$p'=\frac{2}{17},\qquad
\operatorname{pathEnhancement}(p,q,3)=\frac{15}{1114112},$$

and exact selected open rate/probability $131057/1114112$. The BBR constructor
supplies $b,s$ with ordinary BBR theta zero, the literal FK upper bond marginal
has root mass zero, and its ordered BBR-cell enhanced marginal has positive root
mass. Thus the window and decrement are genuinely nonvacuous.

The remaining step is not a restatement of this coupling: one still needs a
proof that the overlay has an actual FK/DLR interpretation, or another
source-side approximation that produces the desired phase/uniqueness.
No article main theorem, class singleton, critical-value equality, or Harris/
Kesten conclusion is claimed.

See [the essential BBR bridge](STATIONARY-BRIDGE-SHIFT.md) and the earlier
[four-bond cell reference model](SQUARE-CYCLE-ENHANCEMENT.md).
