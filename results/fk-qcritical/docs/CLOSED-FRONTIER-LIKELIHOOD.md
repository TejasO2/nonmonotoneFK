# Closed-frontier likelihood ledger and residual average

`FK.ClosedFrontierLikelihoodLedger` records separate normalizers and exact
weighted residuals for the concrete nonexchangeable finite FK join. It does not
borrow a common exterior mass from either candidate or rename the original
laws as equal.

## Candidate likelihoods and selected event normalizers

For closed exterior $C$, first and second source normalizers are $1/3$ and
$1/2$. Open likelihoods are $2/9$ and $1/3$, closed likelihoods $1/9$ and
$1/6$. Each source posterior on interior open is $2/3$, with cross balance
$N_\nu L_\mu=N_\mu L_\nu=1/9$ in the corresponding units.

The joint selected closed-dominant event has mass $1/6=N_\mu N_\nu$. Each of
its two interior-open numerators has mass $1/9$. Both selected joint
posteriors equal $2/3$. This calculation uses `jointLaw`, `pairLaw`, history
fibres and actual conditional probability, not illustrative unnormalized weights.

## Why the full history average is necessary

The selected stratum splits into the open-history fibre of mass $4/27$ and
the closed-history fibre of mass $1/54$. Their first/second interior-open
conditionals are $3/4$ and $0$ respectively. The open-history normalizer also
has the exact identity
$L_{\mu,o}N_\nu+L_{\mu,c}L_{\nu,o}=4/27$.

At every positive stage, those two full-mask histories are stable. Their
first/second interior-open conditionals are $3/4$ and $0$ respectively. The
exact weighted residual is

$$rac{(4/27)(3/4)}{1/6}+rac{(1/54)(0)}{1/6}=rac23.$$

Equivalently, the open history carries posterior weight $8/9$ and the closed
history weight $1/9$, so their mixture is $2/3$. The theorem names
`history_weighted_residual_first` and `history_weighted_residual_second` are
the definitive Lean forms. The convenient $3/4$ masked value is explicitly not
the original marginal.

The noncofinal complement is exactly the open exterior event, with actual mass
$5/6$. Hence selected agreement does not imply source equality and does not
invoke a full-mass tail-triviality step.

For a general reverse-limit assembly one still needs the positive closed-
region, compatible exhaustion, posterior normalizer compatibility and residual
tail law. The finite disjoint-sum example is not sold as a box DLR or Theorem
5.1 instantiation.
