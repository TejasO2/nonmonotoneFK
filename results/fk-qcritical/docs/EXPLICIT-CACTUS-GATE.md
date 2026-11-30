# Explicit enhanced cactus interval

Public module: `FK.CactusExplicitGate`.

This module turns an existential enhanced comparison on the infinite Husimi
triangle cactus into an explicit interval of original FK parameters. It proves
nonpercolation and a common Bernoulli dominant for every actual source-FK law
in that interval. It does not prove that the source family is a singleton or
establish a general AG theorem.

## Exact finite-device calculation

Set $q=1/2$ and define
$$

 p' = \frac{p}{p+q(1-p)}, \qquad \delta'=(p'-p)p^2.
$$

At $p=43/357$, the module calculates
$$

 p'=\frac{43}{200},\qquad
 \delta'=\frac{12482599}{9099858600}.
$$

For the length-three cactus devices, the literal upper weights give direct
bonds rate $p'-\delta'$ and auxiliary spokes rate $p'$ on the three
coordinates of each triangle. At the lower endpoint this product coincides
exactly with the cactus penalty profile, rather than merely being bounded by
it. The effective rate on the reduced-word tree is exactly
$$

 \frac{8425063573}{33703180000}<\frac14.
$$

The threshold convention matters: `tri pc0 = 1/4` concerns the effective
triangle rate, not the ordinary direct-bond parameter. Strict monotonicity of
`tri` proves $\operatorname{pc0}<43/200$. Thus the enhanced prime rate is
strictly above ordinary cactus criticality while its effective penalty product
is strictly subcritical.

## The interval

The main theorem assumes the explicit predicate `IntervalParameter p`:
$$

 \frac{43}{357}\le p\le \frac{21501}{178499}.
$$

Its endpoints are distinct, and `intervalParameter_self` witnesses
nonemptiness. In this range, prime-rate monotonicity and monotonicity of
$p'-p$ retain at least the lower-endpoint decrement. The prime rate is at most
$21501/100000$; consequently the fixed penalty product at that upper prime
rate dominates every corresponding literal cactus upper law. Its effective
triangle rate remains strictly below $1/4$.

`interval_cactus_sourceFKMeasures_common_dominant` concludes, for every
actual `SourceFKMeasures` member $\mu$:

- the literal `cactusSourceDevices.upperLaw` stochastically dominates $\mu$;
- $\mu$ is almost surely `FK.NonPercolating`; and
- $\mu$ belongs to every compatible geometric all-region
  `SourceDLRMeasures` class.

The first step uses the actual $q<1$ source upper comparison, extended to DLR
members through the existing compactness argument. The subcritical penalty
product controls percolation. Existing source Proposition 1.8(2) supplies
membership in geometric source-DLR classes.

## What remains open

The subsequent [midpoint-defect theorem](CACTUS-MIDPOINT-DEFECT.md) proves that
this literal upper dominant cannot have unit stratum totals anywhere in the
above interval. This does not supply source nonuniqueness. Source uniqueness
still requires a different argument or dominant.

This is a finite-device comparison applied to a particular infinite cactus. No
literal unit-stratum-total identity is supplied, so the package does not infer
source uniqueness. It also does not assert an arbitrary-dominant uniqueness
theorem, general quasi-transitive AG, or Theorem 1.4. The effective $1/4$
calculation is not a proof that the FK parameter or ordinary bond threshold
equals $1/4$.

See [the cactus source window](CACTUS-SOURCE-WINDOW.md),
[the effective cactus calculation](CACTUS-EFFECTIVE.md), and
[the broader proof-status guide](PROOF-STATUS.md).
