# Positive upper density of anchored blocks

Public module: `FK.AnchoredBlockDensity`.

The positive-mass anchored-block seed now has an almost-sure lower bound on its
upper frequency along every ergodic nonzero grid translation. This strengthens
spatial recurrence without asserting that finite-time frequencies converge or
that the complete arms are disjoint.

## Orbit frequency as a measurable invariant

For a map $f$ and event $A$, `OrbitVisitCount f A n x` counts the first $n$
orbit visits. Divide by $n$ and take limsup to obtain `OrbitUpperFrequency`.
The reciprocal-scaled indicator Birkhoff sum equals exactly this explicit visit
frequency.

Two Birkhoff-sum identities compare adjacent sums with loss of at most one
indicator. Adjacent averages differ by at most $n^{-1}$ in either direction.
Since reciprocal time tends to zero, the upper frequency is exactly invariant:
$$L(fx)=L(x).$$
It is measurable whenever $f$ and $A$ are measurable, and every average is at
most one.

## Reverse Fatou and first moment

Measure preservation makes each nonzero-time orbit average have integral
$\mu(A)$. These averages are bounded by one on a probability space, so reverse
Fatou gives
$$\mu(A)\le\int L\,d\mu.$$
The first-moment lemma supplies a positive-measure set on which
$\int L\,d\mu\le L(x)$. On that set $\mu(A)\le L(x)$. Its enlargement
$S=\{\mu(A)\le L\}$ is exactly invariant by the limit computation above, and is
measurable; ergodicity makes it full measure because it has positive mass. Thus
$$\mu(A)\le L(x)\qquad\text{almost surely.}$$
Positive $\mu(A)$ in particular implies $L(x)>0$ almost surely.

This proof does not use a pointwise Birkhoff ergodic theorem or claim that the
finite-time averages converge. Lower frequency is not bounded by this argument.

## Anchored certificate instantiation

Under any measure-preserving ergodic graph automorphism, the generic theorem
applies to each fixed `FixedAnchoredBlockAt`. Its own mass is an explicit lower
bound on upper translation frequency, and positive mass makes it positive.

Above the actual square-grid root `criticalProb`, along arbitrary monotone
cofinal contact and outer exhaustions and every contact order and nonzero grid
vector, the package produces a deterministic finite-scale/core/attachment of
positive Bernoulli mass $\delta>0$ such that, almost surely,
$\delta\le L$ and $0<L$. An orbit visit already identifies an inverse-power
translated complete anchored certificate by exact covariance.

## Scope

This is an upper-density result, not density convergence. No thinning or sparse
block process is built; translated infinite arms may overlap. No attachment
joining, coarse-grained percolation, FK/source/DLR uniqueness, RSW, Harris–Kesten
or critical threshold identity follows. See
[anchored recurrence](ANCHORED-BLOCK-RECURRENCE.md) and the underlying
[anchored seed](ANCHORED-BLOCK-LIMIT.md).

## Simultaneous separated-core pairs

The follow-up [AnchoredBlockSeparatedPairs](ANCHORED-BLOCK-SEPARATED-PAIRS.md)
chooses a remote translate with disjoint finite incidence coordinates. FKG
makes the complete pair positive at least $\mu(A)^2$, and the same generic upper-
frequency theorem applies to this stricter pair event. A separate near-field
product identity uses actual disjoint supports. Full infinite arms still may
overlap, so no joined block process follows.
