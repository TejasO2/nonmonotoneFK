# All-source dual exact-one in the controlled primal window

Public module: `FK.SourceDualExactWindow`.

For $0<q<1$ and $0<p<1$, this module proves a phase for the **actual dual
pushforward of every square-grid source-FK law**, not merely for a selected law.
It separates primal nonpercolation from dual cluster existence and does not
identify that pushforward with a dual FK or DLR law.

## Two stochastic inputs

The empty-device upper comparison gives
$$\mu\preceq\operatorname{Ber}(p^+),\qquad p^+=\operatorname{upperRateNN}(q,p).$$
Complementation reverses order and rates, so
$$\operatorname{Ber}(1-p^+)\preceq\operatorname{dual}(\mu).$$
This needs no phase or supercriticality hypothesis. If the upper primal product
has zero root percolation, stochastic domination makes $\mu$ almost surely
nonpercolating and reverse square-grid planar geometry makes
$\operatorname{dual}(\mu)$ almost surely at-most-one.

Separately, nonzero root probability for the complementary lower product gives
full global existence there, hence existence under $\operatorname{dual}(\mu)$.
Together,
`ae_globalExactlyOne_dual_sourceFKMeasure_of_upper_phases` gives dual
`GlobalExactlyOne` almost surely. `ae_globalAtMostOne_dual_sourceFKMeasure_of_nonpercolating`
also records the probabilistic form for any nonpercolating primal probability
law, with no existence assertion.

## Explicit prime-rate window and nonvacuity

At $q<1$ the upper rate equals the prime rate $p'$. The two inputs can be
discharged with
$$3p'<1,\qquad \sqrt{169/170}<1-p'.$$
The first uses the nonbacktracking subcritical bound; the second uses forced-axis
Peierls supercriticality. These are explicit scalar hypotheses, not an assertion
that $p_c$ has been evaluated.

At $q=1/2,p=1/1000$, exact arithmetic gives $p'=2/1001$ and dual lower rate
$999/1001$, so both inequalities hold. The previously proved source nonbacktracking
window already gives total primal source uniqueness and nonpercolation there.
The new theorem additionally gives almost-sure `GlobalExactlyOne` for its actual
dual pushforward.

## Scope

No general source-family singleton follows solely from dual exact-one, and no
dual FK/source/DLR identification is made. There is no primal/dual coexistence
at the explicit point because the primal is nonpercolating. At-most-one alone
does not choose the dual branch without the separate supercritical lower input.
No endpoint claim, $q\ge1$ statement, Harris–Kesten, $p_c=1/2$, RSW, general
Theorem 1.11, or other numbered main theorem is supplied. See
[reverse planar uniqueness](DUAL-GLOBAL-UNIQUENESS.md),
[general source dual domination](GENERAL-SOURCE-HIGH-WINDOW.md), and
[nonbacktracking first moments](PC-PRED.md).

## Scaled-axis strengthening and a new explicit interval

The follow-up [SourceDualScaledAxisWindow](SOURCE-DUAL-SCALED-AXIS-WINDOW.md)
replaces the Peierls threshold by $\sqrt{168/169}$ and supplies the single
$p'\le1/339$ sufficient condition. At $q=1/2$, the exact prime formula gives
$0<p\le1/677$ throughout the primal singleton/nonpercolation and dual exact-one
phase. The endpoint has $p'=1/339$, and the older $\sqrt{169/170}$ hypothesis is
proved false there, so the improvement is substantive.

## A selected case of true dual source-DLR identification

The follow-up [SourceDualDLRIdentification](SOURCE-DUAL-DLR-IDENTIFICATION.md)
goes beyond mass and domination in the low-primal singleton window
$p=\operatorname{dualParameter}(q,r)$. Every such source law has actual dual
pushforward exactly the selected high law and is therefore in compatible high
source-DLR/source-FK classes. The double-cross translation and its cancellation
are proved. The broader non-identification scope above still applies to the
other source laws and regimes; no general dual identification is inferred.
