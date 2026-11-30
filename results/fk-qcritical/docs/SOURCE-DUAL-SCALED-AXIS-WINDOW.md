# Scaled-axis Peierls bound and the all-source dual window

Public module: `FK.SourceDualScaledAxisWindow`.

The stronger ordinary estimate $p_c\le\sqrt{168/169}$ genuinely enlarges the
all-source complementary-dual exact-one phase window. The actual conclusion is
for `Measure.map dualMeasurableEquiv` of each source law; it is not an FK/DLR
identification of that dual.

## Enlarged phase hypotheses

For $0<q<1$, $0<p<1$, the former prime-rate hypotheses become
$$3p'<1,\qquad \sqrt{168/169}<1-p',$$
where $p'=\operatorname{primeNN}(q,p)$. Nonbacktracking supplies upper primal
nonpercolation, and reverse planar geometry supplies dual at-most-one to every
actual source member $\mu$. Scaled-axis Peierls supplies nonzero complementary
lower ordinary root percolation, hence dual cluster existence under
$\operatorname{dual}(\mu)$. Together these give a.s. `GlobalExactlyOne`.

The separator
$$\sqrt{168/169}<\frac{338}{339}$$
yields the single convenient sufficient condition $p'\le1/339$, which also makes
$3p'<1$ automatic. It is only a sufficient rational range, not an exact FK
critical curve.

## Explicit interval on $q=1/2$

The exact prime formula is $p'=2p/(1+p)$. Therefore $p'\le1/339$ throughout
$0<p\le1/677$, including the endpoint. For every such $p$, the existing genuine
nonbacktracking source theorem makes the total primal source family a singleton
with a.s. nonpercolation, while the new scaled-axis window gives a.s.
`GlobalExactlyOne` for its actual complementary face-dual pushforward.

At $p=1/677$,
$$p'=\frac1{339},\qquad1-p'=\frac{338}{339},$$
and the previous $\sqrt{169/170}<1-p'$ hypothesis is proved **false**. Hence the
new endpoint and whole interval are not obtained by repackaging the preceding
window. A separate theorem records nonzero dual-grid root percolation at
$338/339$.

## Scope

The source singleton in the explicit package comes from the previously proved
upper-rate theorem, not from the dual phase alone. There is no primal/dual
coexistence at these points because the primal is nonpercolating. No dual
FK/source/DLR class, tail agreement, strong uniqueness outside that class,
critical threshold identity, endpoint positivity, Harris–Kesten, RSW or
Theorem 1.11 is asserted. See the preceding
[source dual exact-one window](SOURCE-DUAL-EXACT-WINDOW.md).

## From a phase inequality to actual dual class membership

In a related selected low-primal window, the further
[SourceDualDLRIdentification](SOURCE-DUAL-DLR-IDENTIFICATION.md) identifies the
actual forward dual with `highPrimalStageLaw` using low-primal singleton
uniqueness and the explicit $(-1,-1)$ double-cross translation. It therefore has
true high source-DLR/FK membership, not merely the exact-one phase above. The
new explicit point is $q=1/2,r=999/1001$, with low $p=1/1000$.
