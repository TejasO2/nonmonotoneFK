# Forced-axis Peierls tails and an improved explicit threshold

Public module: `FK.PeierlsTail`.

The full-shell Peierls estimate subtracts an entire geometric series from the
probability that the origin is open. Forcing a longer finite axis to be open
leaves only the series tail, which is easier to beat by the cylinder's own
positive mass. This gives a strictly better explicit ordinary square-lattice
threshold estimate without any Harris–Kesten hypothesis.

## Axis truncation and the exact series tail

`AxisOpen N` forces $0,e_1,\ldots,Ne_1$ open and has exact probability
$p^{N+1}$. `BBR.finite_cluster_shell` supplies a closed shell around a finite
open origin cluster, with a distinguished point $(k+1)e_1$ on its positive
axis. On `AxisOpen N`, that point cannot satisfy $k+1\le N$, so the shell has
size greater than $N$. The existing finite connected-set count then bounds the
bad event by only the tail
$$T_N=\sum_{n=N+1}^{\infty}n r^n
 =r^{N+1}\left(\frac{N+1}{1-r}+\frac r{(1-r)^2}\right),$$
where $r=D^2(1-p)$, $D^2$ is the shell coefficient and $\|r\|<1$.

For $0\le r<p\le1$, $T_N/p^{N+1}$ tends to zero because its constant and linear
terms carry powers of $r/p$. Some finite axis thus has larger measure than the
bad finite-cluster event. `theta0_pos_of_shell_tail` upgrades this to positive
site-root percolation.

## Site window, bond transport and the threshold estimate

In dimension two the shell coefficient is $169$, so $r=169(1-p)<p$ is exactly
$169/170<p$. This proves positive BBR site-root percolation throughout that
open window. The existing exact two-bond block transport then gives nonzero
ordinary bond root probability at `sqrtRate s` for every $s>169/170$, and the
ordinary Burton–Keane assembly gives almost-sure `GlobalExactlyOne` when
$s<1$.

Taking $s$ down to the endpoint proves only
$$\operatorname{criticalProb}(\mathbb Z^2)\le\sqrt{169/170}
 <\sqrt{2703/2704}=\text{old explicitBondRate}.$$
There is no assertion of positive percolation exactly at $\sqrt{169/170}$.

The new upper bound remains close to one, not $1/2$ or $3/4$. It supplies no
critical nonpercolation, RSW, enhanced/FK statement, full Theorem
1.4/1.10/1.11/5.1, or Harris–Kesten result. See the original
[whole-shell Peierls computation](EXPLICIT-PEIERLS.md).

## Axis-mass cancellation strengthens the window further

The follow-up [PeierlsScaledAxis](PEIERLS-SCALED-AXIS.md) retains the axis event
inside each closed-shell cylinder instead of discarding it. The bad mass is at
most $p^{N+1}T_N$, which cancels against the axis mass and leaves
$\theta_0\ge p^{N+1}(1-T_N)$. Hence $\lVert r\rVert<1$ alone gives positivity,
widening the site interval to $168/169<s$ and improving the ordinary bound to
$\operatorname{criticalProb}\le\sqrt{168/169}$. No endpoint positivity follows.
