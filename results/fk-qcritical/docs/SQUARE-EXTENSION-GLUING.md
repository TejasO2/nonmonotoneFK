# Unequal-width square extension for critical grid crossings

Public module: `FK.SquareExtensionGluing`.

This module improves the additive critical crossing estimate by generalizing
actual open-walk overlap gluing to unequal left and right widths. It remains an
ordinary Bernoulli result and does not claim fixed-aspect RSW.

## General unequal-width junction

`primalOpenCrossing_of_overlap_left_right` takes horizontal crossings in boxes
of widths `w₀` and `w₁`, a vertical crossing in a shared translated strip, and
explicit embeddings into a target box. The existing planar box junction is used
twice: once to meet the left horizontal and vertical walks, and once to meet
the right horizontal and the same vertical walk. Prefixes, a suffix and the
vertical segment then give one left-to-right target crossing.

The square-extension origin is
$$
a(k,n)=(k+2-n,0).
$$
The event `SquareExtensionPremise k n` consists of
`Cross(k,n)`, the translated square `Cross(n,n)`, and a translated vertical
crossing in a width-`n-2` strip. For $2\le n$ and $n\le k+2$, that strip reaches
the current box's right wall and the added square's left wall, while both boxes
embed in the target of width `k+2`. The general junction therefore produces
`Cross(k+2,n)`. All integer bounds are checked in Lean.

## Recursion and strengthened estimates

Ordinary Bernoulli-product FKG applies to the intersection of these three
increasing events. At $p=1/2$, the added square horizontal and the easy
vertical overlap each have probability at least $1/2$. Consequently, from
$c\le P_{1/2}(\mathrm{Cross}(k,n))$ one obtains
$$
P_{1/2}(\mathrm{Cross}(k+2,n))\ge c/4.
$$
Only one copy of the wide crossing is required. Iterating from the self-dual
square bound gives
$$
P_{1/2}(\mathrm{Cross}(n+2m,n))
 \ge (1/2)^{2m+1},\qquad n\ge2.
$$
This replaces the previous exponent $2^{m+1}-1$ by a linear exponent. In
particular, `one_div_32_le_squarePlusFourCrossing_mass` proves
$P_{1/2}(\mathrm{Cross}(n+4,n))\ge1/32$, improving $1/128$ from the older bound.

The parameter-aspect corollary gives
$P_{1/2}(\mathrm{Cross}(3n,n))\ge(1/2)^{2n+1}$. This lower bound decays with
$n$, so even the strengthened recursion is **not scale-uniform fixed-aspect
RSW**. The constant $1/32$ at additive width four tends to aspect one as the
height grows, not to an aspect greater than one.

No probability factoring at a random contour is assumed. No Harris/Kesten,
$\\operatorname{criticalProb}=1/2$, block supercriticality, infinite-cluster,
or FK/source/DLR result follows. See the preceding
[overlap-gluing calculation](OVERLAP-CROSSING-GLUING.md).
