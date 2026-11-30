# Self-dual square-grid crossing inequalities

Public module: `FK.SelfDualCrossing`.

This proves finite-volume crossing inequalities for ordinary square-lattice
Bernoulli bond percolation. It is an input toward Kesten, not a proof of
$\operatorname{criticalProb}=1/2$ or RSW.

## Exact rotated complement law

The explicit quarter-turn `rotationIso n` maps vertices $(x,y)$ to $(y,n-x)$
and is a genuine square-grid graph isomorphism. `cellOfBox` and `boxOfCell`
identify primal box vertices with quarter-turned dual cells and prove inverse
formulas. Their induced closed/open edge correspondence maps an honest dual
cell step to an open primal step. Consequently bottom-to-top honest
closed-cell crossings map to left-to-right primal crossings.

`selfDualMeasurableEquiv` complements along the exact face-edge equivalence
and applies the quarter-turn. `map_selfDual_bernoulliProduct` computes its
pushforward exactly: Bernoulli-$p$ becomes Bernoulli $1-p$. At $1/2$, this
is precisely the same product law. No unspecified symmetry argument is used.

The public primal crossing is determined by the explicit finite `boxEdges`,
and is measurable. Honest dual crossing is measurable by the already-proved
public XOR with primal crossing. Thus both the event transport and probability
calculations have actual measure-theoretic justification.

## Quantitative bounds

The deterministic transport gives only the one-sided event inclusion
$\operatorname{DualCross}_n\subseteq S^{-1}\operatorname{Cross}_n$,
not the reverse equality. Combining its mass inequality with the exact public
XOR gives, for all $n>0$ and every Bernoulli parameter $p$,

$$1\le P_p(\operatorname{Cross}_n)
 + P_{1-p}(\operatorname{Cross}_n).$$

At the self-dual rate $1/2$, this implies

$$\frac12\le P_{1/2}(\operatorname{Cross}_n),
 \qquad
 P_{1/2}(\operatorname{DualCross}_n)\le\frac12.$$

These are genuine unconditional finite-box inequalities with explicit box
geometry and conventional open/closed meanings. All-open and all-closed
configurations are already proved by the public XOR module to witness the two
sides, so the parameter restriction is nonvacuous.

## What remains

The module deliberately does not assert
$P_{1/2}(\operatorname{Cross}_n)=1/2$: that would require the missing reverse
event equality. Nor does it supply a fixed-aspect-ratio RSW estimate, rectangle
gluing, coarse-block renormalization at $1/2$, positive critical root
percolation, subcritical exclusion in the complementary regime, or a threshold
equality. No infinite FK source law, enhanced model or phase uniqueness follows
from this statement.

See [the exact self-dual Bernoulli and coexistence package](CRITICAL-SELF-DUALITY.md).
