# Full-gap empty cutsets and the acyclic prime-rate FK window

Public module: `FK.EmptyCutsetWindow`.

This proves a genuine FK nonpercolation phase on the reduced-word tree `Ultra.G`
for $q>1$ and the **constant-free assignment on shifted metric boxes**. It is
an important restricted scope, not a square-grid, canonical source-family or
general-enhancement theorem.

## Empty certificates have full probability

`AllEmptyCertificates K` says every edge has the empty permitted closed cutset:
after deleting that edge, its endpoints cannot connect in that graph/boundary
connection model. Such a certificate has whole-space probability one, so the
configured cutset weight is exactly one. The enhancement is the **whole gap**
between actual and prime rates, rather than only a positive-lower-bound bonus.

The exact finite/DLR lower and upper comparisons at `actualPrimeParameter`
follow, with the geometric certificate hypotheses kept explicit. No stationarity
comparison, mean-rate shortcut or independent two-rate product claim is used.

`allEmptyCertificates_of_isAcyclic_free` supplies this geometry on embedded
finite boxes of every acyclic simple graph. The proof maps the finite connection
graph to the graph after deleting the chosen edge, then contradicts global
bridge separation. Boundary wiring is not supported in general because it can
reconnect an ordinary bridge.

## Reduced-word tree and actual DLR witness

`Ultra.ReducedWordTree.G_isAcyclic` proves every child edge is a bridge using
the descendant-prefix cut with a unique crossing. The shifted metric exhaustion
`succMetricBoxExhaustion` uses radius $n+1$ rather than $n$ and remains a true
finite-box exhaustion with each ordinary root edge present from the first stage.
This is used only to make the nonempty-edge premise explicit; it is not a
change of graph.

On general labelled forest boxes the exact FK PMF is the prime-rate Bernoulli
PMF. Its interior product and exterior product factorize under the split, so
`mem_dlrMeasures_bernoulli_prime_of_labelledForest` gives genuine constant-free
DLR membership. The acyclic shifted-metric specialization therefore has an
actual member, not just an implication over a possibly empty set.

## Positive-width subcritical interval

The ordinary tree critical probability is already proved to be exactly $1/4$.
For $q>1$, the prime parameter is below $1/4$ exactly when $p<q/(q+3)$, and
$\frac14<q/(q+3)<1$. Therefore, for

$$q>1, \qquad \frac14<p<\frac q{q+3},$$

every member of the specified constant-free shifted-metric DLR class is almost
surely nonpercolating. The upper comparison at the exact prime product and
nonpercolation under its subcritical dominant are the actual mechanism.

`ultra_strict_window_exists_dlr_nonpercolating` supplies its prime-product
member in the same window. `ultra_strict_parameter_window` packages the positive
interval and derives $p<1$ internally. This proves an FK phase result above the
ordinary threshold for this restricted class. No general Aizenman–Grimmett
essential-enhancement theorem, stationary BBR/FK identification, `hAG`,
`agWindow`, source singleton, or strong uniqueness is asserted.

The theorem does **not** place every source/canonical exterior-component FK
weak limit in this constant-free class. Extending to `SourceFKMeasures`,
$q<1$, the square grid or general quasi-transitive graphs are distinct open
problems.

For the independent-product tree deactivation theorem, by contrast, see
[the tree deactivation guide](TREE-DEACTIVATION.md).
