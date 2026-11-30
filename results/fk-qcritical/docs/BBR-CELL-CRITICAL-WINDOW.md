# Synchronized BBR-cell critical windows

Public module: `FK.BBRCellCriticalWindow`.

A shared bond-parameter/site-seed diagonal avoids independently choosing a
successful BBR seed while setting the ordinary bond rate to zero. It gives
strict reference-window statements, not FK percolation-law identifications.

## Synchronized seed and pullback interval

For $b\in[0,1]$ and $c>0$ define
$$

 D_{b,c}(p)=b\min(p/c,1).
$$

The definition is safe without assuming any relation between $b$ and $c$.
It gives $D_{b,c}(0)=0$, $D_{b,c}(c)=b$, and the uncapped linear expression
below $c$.

Start from the already proved BBR essential-enhancement interval
$(\tau,pc_\mathrm{site})$ and define $M=\max(\tau,0)$ and
$b=(M+pc_\mathrm{site})/2$. For the actual square-grid bond threshold
$c=pc_\mathrm{bond}$, set
$$

 \pi=\frac{cM}{b}.
$$

Then $0\le\pi<c$ and, whenever $\pi<p<c$, the diagonal seed lies in
$(\tau,pc_\mathrm{site})$. The public theorem consequently gives base seed
root mass zero and activated root mass positive along the entire diagonal
interior. This uses its complete BBR essential-enhancement input, not a new
proof of that result or an invented stationarity assertion.

## Strict reference marginals

The homogeneous first bond marginal has root mass zero whenever
$p<c=pc_\mathrm{bond}$, by the definition of the actual `criticalProb`.
Meanwhile the cell-enhanced second marginal has positive root mass because
the activated BBR seed is supercritical. This gives an explicit simultaneous
strict separation of ordinary and enhanced reference laws.

The actual Proposition 4.2 upper weights satisfy
$$

 \operatorname{upperWeights}(p,q)\le p'
$$

pointwise, since the direct-bond decrement is nonnegative. The same comparison
now uses the **actual** grid criticality, not merely $1/4$:
$$

 p'<pc_\mathrm{bond}\implies
  \operatorname{upperLaw}(\text{root percolating})=0.
$$

Running the BBR activation on the diagonal seed at $p'$, but on those exact
upper weights in the enhanced bond profile, proves positive enhanced root
mass. No positivity is transferred from one profile to another.

## Scope

The enhanced overlay/marginal is not shown to be FK, source, DLR, or a
finite-volume limiting law. These results do not construct general AG/hAG,
identify any critical threshold, prove a strict FK source phase, or prove
Theorem 1.4/1.10/1.11, Harris/Kesten or $p_c=1/2$.

See [the original BBR-cell essential bridge](FK-BBR-ESSENTIAL-BRIDGE.md) for
its independently proved reference coupling and its own nonclaims.
