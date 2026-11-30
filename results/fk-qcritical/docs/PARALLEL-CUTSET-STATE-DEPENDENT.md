# Exact state-dependent closed-cutset enhancement on two parallel edges

Public module: `FK.ParallelCutsetStateDependent`.

This is a finite, explicit positive counterpart to the constant-maximum refresh
obstruction. It has state-dependent enhancement and invariance, not a maximum-rate
substitute. All conclusions are for the actual free FK law on two parallel
labelled edges.

## Exact certificate and general selected rate

Only the first edge is enhanced, so the other edge is its sole permitted
auxiliary. The singleton auxiliary witnesses a certificate exactly when it is
closed. If the auxiliary is open it creates the remaining parallel connection
without using the enhanced edge, so no permitted cutset is closed.

For any Bernoulli product reference law, that certificate event is precisely the
auxiliary-closed cylinder. Its probability is $1-r_{\mathrm{aux}}$. Therefore
the enhanced-selected lower rate is

$$p+(p'-p)(1-p').$$

For $0<p<p'<1$ this lies strictly between $p$ and $p'$.
At $q=p=1/2$, the auxiliary-closed mass is $1/3$, the increment is $1/18$,
and the exact selected lower rate is $5/9$. This is a real local enhancement,
not merely an existential sign bound.

## Invariant ordered density

`explicitStationaryPairLaw` is the finite IID product of ordered Boolean pairs,
with enhanced/reference probabilities $(5/9,2/3)$ on the enhanced edge and
$(1/2,2/3)$ on the auxiliary. The theorem `stationaryPair_eq_explicit` identifies
it with `lowerCutsetPairLaw`, whose actual certificate-dependent modified-jump
dynamics leaves it invariant. The two projected open marginals are proved to be
$5/9$ and $2/3$ exactly.

The enhanced edge uses closed-cutset-sensitive lower updates, while the ordinary
FK refresh retains its own off-edge FK conditional. `actualFKRefresh_invariant`
establishes that this genuine FK off-edge refresh also leaves the normalized FK
law invariant. It is the appropriate partner to the proved modified-jump
invariance, not another unconditional prime-rate refresh.

## Correct comparison with the actual FK measure

The actual normalized FK PMF has selected open marginal $4/7$, independently
computed from its four configuration weights. The enhanced lower rate is
strictly smaller: $5/9<4/7$. The source finally applies the genuine q<1 lower
closed-cutset comparison on this same connected model and concludes

$$\text{lowerEnhancedLaw}\preceq\text{FKLaw}.$$

Consequently the lower product does **not** equal the FK measure; its role is a
one-sided enhanced stationary coupling with an explicit exact invariant density.
Constant maximum-rate `$p'$` replacement is not revived, and no enhancement-free
proof of FK invariance is treated as its own comparison.

## Remaining scope

This is the finite two-parallel-edge result. It does not derive an
infinite-volume DLR sandwich, a genuine BBR/AG critical shift, a phase interval,
an enhanced-source singleton, or any of the paper's main theorems.
Extending this to the infinite source geometry requires additionally constructing
each device's exact conditional, external-component weights and limiting
existence arguments. The point of this package is to identify what the state-
dependent enhanced stationary law really is, without pretending it is FK.

For the non-invariance due to blind maximum-rate replacement, see
[the corresponding obstruction](MAX-RATE-REFRESH-OBSTRUCTION.md).
