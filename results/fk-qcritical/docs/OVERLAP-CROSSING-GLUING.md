# Overlap crossing gluing and attached off-support conditioning

Public module: `FK.OverlapCrossingGluing`.

This module formalizes a genuine support-preserving overlap junction and uses
it to derive an additive sequence of critical crossing bounds. It is explicit
that the missing uniform hard-aspect/width-two input remains open, so that the
new recursion is not misrepresented as fixed-aspect RSW.

## Actual junction construction

Two congruent boxes with horizontal crossings overlap vertically. Widen and
translate all edge-containing maps into the actual target graph. The existing
planar box junction gives two vertices on the same vertical walk, one on each
horizontal walk. Taking appropriate prefixes/reversals/suffixes produces a
left-to-right path in the target box. Supports and dimensions are explicit
inputs, not guessed.

For two width-two horizontal boxes with vertical overlap of one column class,
the modulus of statement specialization is
$P(C_1 \cap C_2 \cap V)\ge P(C_1)P(C_2)P(V)$ for ordinary FKG. Translation-
invariance removes boundary schedule names and the horizontal target has width
three. If a width-two estimate $c$ is actually supplied, the resulting bound
is $c^2/2$ at width three. That hard input remains exactly the missing RSW
component.

The underlying geometric argument can also extend a crossing by two columns.
Its overlapping vertical rectangle has a public $\ge1/2$ ordinary critical
bound once height is at most width and at least two. The result is effective:
for $2\le n\le k$ and a lower bound $c$ on $P_{1/2}(Cross_{k,n})$,
$$

 P_{1/2}(Cross_{k+2,n})\ge \frac{c^2}{2}.
$$

Starting from the already-verified square estimate $\ge1/2$, one obtains
$P_{1/2}(Cross_{n+2,n})\ge1/8$ for $n\ge2$. Iteration yields the unconditional
family
$$

 P_{1/2}(Cross_{n+2m,n})\ge
 \left(\frac12\right)^{2^{m+1}-1},\qquad n\ge2.
$$

For fixed additive $m$, this is a scale-uniform statement, and the aspect ratio
$(n+2m)/n\to1$. The exponent however worsens with $m$. This is not a uniform
multiplicative-aspect RSW theorem or block criticality proof.

## Off-support conditioning on attachment strata

Every nonempty event depending on finitely many coordinates has positive
probability at $0<p<1$: choose any witness and force those finite coordinates
to its Boolean pattern. That applies both open and closed coordinates.
Consequently nonempty `AttachedStratum`s likewise have positive mass.

If one stratum $H_i$ has nonzero mass and $B$ is supported disjointly from the
whole attachment box, independent coordinate resampling gives the exact identity
$$

 P(B\mid H_i)=P(B).
$$

For two increasing such off-support events $B,C$, the same factorization gives
$P(B)P(C)\le P(B\cap C)$, hence ordinary-product FKG after conditioning on that
named attached stratum.

These are exact probability identities for deterministic disjoint coordinate
sets. No conditional free-region law, independence given the random attachment
or fixed-aspect RSW is supplied. The lowest/rightmost path and compatible dual
start controls remain absent.

See [the attached first-height contour](FIRST-CROSSING-CONTOUR.md) for the
underlying stratification and [the naive junction obstruction](WIDE-CROSSING-JUNCTION-OBSTRUCTION.md)
for what the overlap construction has to guard against.

## Strengthened unequal-width extension

The follow-up [SquareExtensionGluing](SQUARE-EXTENSION-GLUING.md) lets the left
and right horizontal widths differ. Its single wide crossing, one added square
and one easy vertical overlap give a $c/4$ recursion per two columns. This
improves the family above to $P_{1/2}(Cross(n+2m,n))\ge(1/2)^{2m+1}$ and gives
$1/32$ at additive width four. The same fixed-multiplicative-aspect warning
still applies: this better exponent still tends to zero at fixed aspect $3$.
