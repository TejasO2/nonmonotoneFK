# Constant maximum-rate refresh is not FK-invariant

Public module: `FK.MaxRateRefreshObstruction`.

This gives a finite, explicit counterexample to replacing FK heat-bath
conditionals by their unconditional maximum. It targets the naive enhanced
Glauber proposal; it does not contradict the repository's proved state-
dependent `fk_modifiedJump_invariant`.

## Literal finite FK model

The graph is two vertices joined by two parallel labelled edges, with free
boundary, at $q=p=1/2$. All-closed has unnormalized weight $1/16$, and the
other three configurations (one open, two open, and the other one open) each
have weight $1/8$. Thus the actual normalization is

$$Z=\frac1{16}+\frac18+\frac18+\frac18=\frac7{16}.$$

For the first labelled edge, two of those configurations are open, so its
normalized FK open marginal is exactly $4/7$.

An unconditional refresh at $p'=p/(p+q(1-p))=2/3$, through the actual public
`Glauber.edgeUpdate`, instead has marginal $2/3$. The explicit difference is

$$\frac23-\frac47=\frac2{21},$$

and therefore the refresh is not invariant for this finite FK law. This is
not a numerical approximation: every configuration weight, the partition,
finProb probability, bind/marginal representation, and refresh update is
computed in Lean.

## Exact state-dependence missed by the constant rule

With the parallel auxiliary edge open, the endpoints of the distinguished edge
are connected without that edge and the FK conditional open rate is
$1/2=p$. With it closed, connection fails and the conditional is
$2/3=p'$. The module constructs the auxiliary-open path and the
off-configuration/all-closed obstruction directly, then applies the FK rate
formula.

Constant maximum-rate refreshing discards exactly this distinction. That is
why a generic stationary BBR outer update or a maximum-rate rewrite cannot
blindly serve as an FK Glauber update even with a one-sided coupling. Instead
one needs actual off-edge FK conditional and the corresponding unbiased
stationary proof.

## Scope

This is a finite negative calculation only. It does not produce an infinite-
volume phase, a source-DLR replacement, a source singleton, a BBR overlay FK
identification, or a general AG theorem. The valid FK Glauber invariance uses
precisely the state-dependent conditionals that the constant version omits.
For the correctly modified dynamics, read
[the finite K heat-bath/interface](ENHANCED-TRANSPORT.md).
