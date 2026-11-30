# Scaled forced-axis Peierls tails

Public module: `FK.PeierlsScaledAxis`.

The preceding forced-axis argument kept the open-axis factor on the left side
of the Peierls comparison but discarded it inside each shell cylinder. Retaining
and cancelling that factor removes the old $r<p$ hypothesis. Convergence of the
shell series alone is now enough for positive site percolation, slightly widening
the explicit ordinary supercritical window.

## Retaining the axis mass inside shell cylinders

Let $A_N$ force the sites $0,e_1,\ldots,Ne_1$ open. For a finite shell $S$:

- if $S$ intersects the axis, $A_N\cap\{\text{all }S\text{ closed}\}$ is empty;
- otherwise the two coordinate sets are independent and that joint event has
  exact mass $p^{N+1}(1-p)^{|S|}$.

Using this for every shell in the existing enumeration gives
$$P(A_N\cap\{\text{origin cluster is finite}\})\le p^{N+1}T_N,$$
with
$$r=169(1-p),\qquad T_N=\sum_{n=N+1}^{\infty}nr^n
 =r^{N+1}\left(\frac{N+1}{1-r}+\frac r{(1-r)^2}\right).$$
Since $A_N$ forces the origin open, $A_N$ is contained in origin-infinite-cluster
union this bad event. Real-measure subtraction and cancellation of the positive
factor $p^{N+1}$ yield the rigorous lower bound
$$p^{N+1}(1-T_N)\le\theta_0(p).$$
If $0\le r$ and $\|r\|<1$, some tail has $T_N<1$, so $\theta_0(p)>0$. No
comparison $r<p$ is required.

## Explicit site and bond consequences

The condition $169(1-p)<1$ is simply $168/169<p$. The existing exact bond–site
transport then gives nonzero ordinary bond-root percolation at `sqrtRate s`
throughout that open interval, and the ordinary Burton–Keane assembly supplies
almost-sure `GlobalExactlyOne` for $168/169<s<1$.

Taking the open interval down to its boundary proves
$$\operatorname{criticalProb}(\mathbb Z^2)\le\sqrt{168/169}
 <\sqrt{169/170},$$
while exports compare the new bound against the previous one explicitly.
There is **no positivity claim at the endpoint** $\sqrt{168/169}$.

This retains the coarse shell coefficient 169; it is not a better enumeration,
RSW, Harris–Kesten, $p_c=1/2$, FK/DLR or enhancement theorem and proves no
numbered paper result. See the preceding [forced-axis tail](PEIERLS-TAIL.md).
