# Cluster completion cannot alter the stratum defect

Public module: `FK.ClusterCompletionObstruction`.

For an open-bond configuration $\omega$, `complete ω e` asks whether the two
endpoints of `e` are **already** openly connected in $\omega$. Completing each
such nonpivotal edge gives a mathematically genuine richer configuration,
while leaving all open connectivity and every derived stratum statistic
unchanged.

## Connectivity, idempotence and preservation

Existing open edges remain open via their one-edge path. Conversely, an open
walk in the completed configuration can be concatenated from the pre-existing
open paths selected for each completed step. Hence
$$

 \operatorname{OpenConnected}(\operatorname{complete}\;\omega)
 \iff\operatorname{OpenConnected}(\omega).
$$

Consequently `complete` is idempotent and preserves every explored `region`,
the `AmbientFrontier` closed-boundary predicates, and `NonPercolating`. All
statements are configurationwise on countable graphs, with measurability
provided by the corresponding open-connection theorem.

The construction is a finite triangle nonvacuity example: a two-edge path
$1-0-2$ becomes the complete triangle, genuinely changing the missing edge
even though no new vertex cluster is formed.

## Preservation at the level of laws and strata

Pushforward under completion gives a genuine probability measure, idempotent
under iteration. Existing open connectivity forces $Complete(\omega)\ge\omega$,
so stochastic domination of any original lower law is retained, without needing
to complete the lower law or assert its source membership.

The pushforward preserves measure of every actual region stratum, closed
frontier, `stratumTerm` and total stratum series. It therefore preserves
`HasUnitStratumTotals` exactly, including its failure. Nonpercolation is also
preserved in the finite-modification-tail almost-sure statement because open
connectivity itself is unchanged—not merely by a one-sided comparison.

For every parameter in the explicit enhanced cactus interval, completing the
literal upper law remains a common dominant of every actual source-FK member
and stays almost-surely nonpercolating. Yet it still fails unit totals, with
exactly the original deficiency exposed by the midpoint theorem.

Thus this alternate dominant is real but cannot rescue normalization. A
successful replacement must change the relevant FK boundary/connection masses,
rather than saturate only nonpivotal open bonds. The theorem does not rule out
all incomparable common dominants, nor does it give source-DLR membership,
source uniqueness, general AG, Harris/Kesten or Theorem 5.1.

See [the midpoint normalization obstruction](CACTUS-MIDPOINT-DEFECT.md) and
[the inner upper strengthening obstruction](CACTUS-PRODUCT-DOMINANT-OBSTRUCTION.md).
