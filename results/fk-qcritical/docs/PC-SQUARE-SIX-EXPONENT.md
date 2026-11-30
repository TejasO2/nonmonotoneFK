# Six-block exponential decay and finite susceptibility

Public module: `FK.PcSquareSixExponent`.

The six-block nonpercolation/source window now has ordinary exponential
connectivity decay, not just a subsequence at lengths $6k+1$. It also yields
finite susceptibility—real sums of point-to-point probabilities—with an explicit
geometric majorant for every actual source-FK law in the same window.

## Residue classes and the sixth-root estimate

Set
$$r=\operatorname{sixBlockRate}(p)=543p^6,\qquad
\rho=\operatorname{sixBlockDecay}(p)=r^{1/6},\qquad
K=\operatorname{sixBlockPrefactor}(p)=\max\left(1,\frac{4p}{r}\right).$$
For positive $n$, antitonicity gives
$$\mathbb P(\operatorname{Arm}_n)\le4p\,r^{\lfloor(n-1)/6\rfloor}.$$
Write $n=6k+(j+1)$ with $j<6$. Maximizing $4p/\rho^{j+1}$ by $4p/\rho$ gives
$$\mathbb P(\operatorname{Arm}_n)\le K\rho^n.$$
The constant can increase as $p\to0$; no uniformity there is asserted. Distance
zero is covered by $\max(1,\cdot)$, and no critical-length formula or sharpness is
claimed. Interior $p>0$ excludes zero for this prefactor.

## Point-to-point geometry and geometric susceptibility

Unit paths change the diamond level by at most one, so every shortest walk
satisfies $\operatorname{lvl}(x)\le\operatorname{dist}(0,x)$. An open origin-to-$x$
path therefore belongs to `armEvent lvl x` by transitive path membership. Hence
$$\mathbb P(0\leftrightarrow x)\le K\rho^{\operatorname{lvl}(x)}.$$
Two integer geometric series and their product cover all diamond levels, giving
finite ordinary susceptibility and the explicit majorant
$$\mathbb S_p\le K\left(\sum_{z\in\mathbb Z}\rho^{|z|}\right)^2,$$
with squared parentheses written inline in Lean as the product of two sums.
The summation here is specifically finite real point-to-point connection mass;
no higher cluster moment, expectation identity, or new Fubini interface is
introduced.

## Transport to every source-FK law

For arbitrary $q>0$, interior $p$ with
$543\,\operatorname{upperRateNN}(q,p)^6<1$, and **every** actual source-FK law
$\mu$, upper Bernoulli domination at $q<1$ or $q>1$ and exact Bernoulli
identification at $q=1$ give
$$\mathbb P_\mu(0\leftrightarrow x)
 \le K_{\operatorname{upperRateNN}}\,
 \rho_{\operatorname{upperRateNN}}^{\operatorname{lvl}(x)}.$$
Thus $\mu$ has summable connection probabilities and its total susceptibility
satisfies the same geometric bound evaluated at the literal upper rate. This is a
stochastic comparison, not another DLR singleton theorem; arbitrary source members
carry exactly the stated upper-rate hypothesis.

## Scope

No new critical value, exponential proof throughout subcriticality, sharp
correlation length, enhanced AG phase, RSW, eight-/twelve-block claim, new source
uniqueness, or numbered main theorem follows. See the
[six-block first-moment calculation](PC-SQUARE-SIX.md).
