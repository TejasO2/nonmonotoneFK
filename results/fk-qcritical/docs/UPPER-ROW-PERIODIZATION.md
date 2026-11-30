# Infinite-volume periodization of the actual FK upper profile

`FK.UpperRowPeriodization` applies genuine phase averaging to the exact
Proposition 4.2 `upperWeights` on square-grid bonds. The enhancement set at a
residue-class phase is one class of horizontal rows, and the finite uniform
average ranges over all phases modulo $k$ in two coordinates.

## Exact covariance and stationarity

An arbitrary edge equivalence transports `upperWeights` by reindexing both the
ordinary and enhancement edge sets. This gives exact map formulas for the
corresponding inhomogeneous Bernoulli products. In particular, translating the
selected row increments its residue index, and the resulting uniform phase
mixture `upperRowMixture` is invariant under every actual $\mathbb Z^2$
translation. This is an infinite construction, not only a finite torus model.

At parameters with $p\le p'=\operatorname{fkPrime}(p,q)$, a phase on the
selected horizontal class has rate $p'-\varepsilon$ at the test bond and all
other phases have rate $p'$, where
$\varepsilon=\operatorname{pathEnhancement}(p,q,m)$. The exact stationary
open-bond mass is therefore

$$\operatorname{ENNReal.ofReal}
  \bigl(p'-k^{-1}\varepsilon\bigr).$$

The decrement is strict for $\varepsilon>0$. At $p=q=1/2$, $m=1$, the two
phase rates are $7/12$ and $2/3$, and the average is
$2/3-1/(12k)$. These are the actual configured functions and finite uniform
measures, not schematic constants.

## The valid phase comparisons

Classical stochastic order through every component proves nonpercolation of
the actual mixture when $p'<p_c$, and percolation with probability one when
$p_c<p'-\varepsilon$. These are rigorous upper/lower homogeneous-majorant
comparisons through the already-proved square-grid Bernoulli phase theorems.

They do **not** resolve $p'-\varepsilon\le p_c\le p'$, the middle range
essential to the paper's Theorem 1.4. An average single-edge decrement is not
an essential-enhancement critical shift, and bounded-distance device and BBR
hypotheses have not been constructed for this particular profile. The
uniform-periodized lower-rate percolation statement is implemented by the
componentwise common lower law, not by claiming each component is independent
over the random phase.

The majorant supplied here is not asserted to be an FK Gibbs/source law.
Phase averaging is not DLR transport nor stationarity of an FK law. The
module therefore contributes exact profile transport and a stationary
reference mixture with a precise unresolved critical middle range, but no
Theorem 1.4, 1.10, 1.11 or 5.1 conclusion.
