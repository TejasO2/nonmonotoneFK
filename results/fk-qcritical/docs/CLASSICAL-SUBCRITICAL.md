# Classical subcritical source uniqueness

This guide records the immediate subcritical consequences of the ordinary
comparison and nested equation (9). The full source family is handled for every
positive `q` in the strict and zero-$\theta$ critical cases of Theorem 1.9,
including the bounded-rate endpoints, without an enhancement or an AG shift.

## Interior-parameter theorem for every positive `q`

The main declaration is

```lean
FK.ClassicalSubcritical.sourceFKMeasures_singleton_and_nonpercolating
```

For a countable nonempty locally finite connected simple graph, a root `o`,
$0<p<1$, $0<q$, and

$$\max(p,p')<p_c(G,o),$$

it proves that there is a unique member of `SourceFKMeasures` and that its law
is almost surely nonpercolating. Here the literal upper rate is
`upperRateNN q p = max(p,p')`; for $q<1$ the subcriticality hypothesis is
therefore on $p'$, not incorrectly weakened to $p$. No seed edge or explicit
countable-edge-set premise appears in the final theorem. `SourceFKMeasures`
means the source's arbitrary vertex-exhaustion weak limits with actual
boundary conditions together with every geometric all-finite-region source
DLR law; arbitrary non-source conventions are not asserted.

The proof splits at $q=1$. For $q<1$, empty enhanced star/cycle families
specialize Proposition 4.2(1) to the ordinary upper product at $p'$, and
`canonicalSource_existsUnique_sourceFKMeasures` supplies the singleton from
the completed arbitrary nested equation (9). The $q=1$ branch transports the
proved `QOneLine` weak-limit and DLR classifications to the source family. For
$q>1$, $\max(p,p')=p$ and Proposition 4.2(2) supplies the ordinary
Bernoulli$(p)$ dominant. In both strict branches, an edge-free graph makes the
unique law directly nonpercolating, so an artificial seed-edge premise is not
needed. In each case the comparison direction is
$\operatorname{Bernoulli}(\max(p,p'))\succeq\mu$, and ordinary one-root
Bernoulli subcriticality makes the same controlling product nonpercolating.

This is the interior source-scope form of Theorem 1.9. It does not assert a
strict critical enhancement or any window above $p_c$.

## All bounded rates and the endpoint completions

`FK.ClassicalSubcriticalAllParameters` completes the classical source-scope
statement at the endpoints. In particular:

* `sourceFKMeasures_singleton_and_nonpercolating_zero` proves the zero-rate
  singleton with almost-sure nonpercolation of the closed law, using the exact
  source weak-limit/DLR endpoint identities.
* `sourceFKMeasures_existsUnique_of_nonpercolating_upper_all` gives existence
  and uniqueness for **every** $q>0$ and $0\le p\le1$ as soon as the literal
  ordinary upper Bernoulli product is nonpercolating. It uses the
  endpoint-inclusive arbitrary nested equation (9) and source weak-limit
  existence.
* `sourceFKMeasures_singleton_and_nonpercolating_of_lt_criticalProb` removes
  the positive-rate premise from the strict theorem: $q>0$, $0\le p<1$, a
  root, connectedness and $\max(p,p')<p_c(G,o)$ suffice.
* `sourceFKMeasures_singleton_of_zero_percolationProb_upper_all` gives the
  zero-one-root percolation form for every $0\le p\le1$, including exact
  criticality with $\theta_o(p_c)=0$.
* `sourceFKMeasures_singleton_of_nonpercolating_upper_all` combines these into
  the singleton/nonpercolation conclusion at every bounded rate under actual
  nonpercolation of the ordinary upper law.

The unit-rate endpoint is deliberately separated. `sourceFKMeasures_one`
identifies the entire source family with the all-open singleton,
`globalBernoulli_one_eq_openLaw` identifies the literal upper product with the
same law, and `eq_openLaw_of_mem_sourceFKMeasures_one` derives every arbitrary
source member from actual endpoint DLR restriction or FK-limit coordinate
identities. In the all-rate almost-sure wrapper, $p=1$ invokes the supplied
nonpercolation hypothesis for this open law; on an infinite graph that
hypothesis is not automatic and is not asserted. At $p=0$, nonpercolation is
the deterministic closed-law calculation.

Thus the classical source-scope proof now covers every $q>0$, $p=0$, the
interior strict case for $0<p<1$, and the critical zero-$\theta$ exception. It
still does not establish a strict enhanced shift or any phase beyond $p_c$.

## The `q > 1` branch helper

`FK.ClassicalSubcriticalGt.sourceFKMeasures_singleton_of_one_lt_q_subcritical`
proves, for a countable locally finite connected simple graph and a supplied
root `o` and ordinary graph edge `e₀`, that if $1<q$, $0<p<1$, and
$p<p_c(G,o)$, then there is a unique member of the project's full
`SourceFKMeasures` family and that law is almost surely nonpercolating.

The countable-edge-set instance is explicit. `SourceFKMeasures` means the
source's arbitrary vertex-exhaustion weak limits with boundary conditions on
the actual boundary, together with every geometric all-finite-region source
DLR law. The seed edge `e₀` is used by
`exists_nonempty_sourceFKMeasure_tail` to choose a tail whose boxes have
nonempty edge types. These graph inputs must not be silently removed when
using the theorem, and no claim is made for arbitrary non-source conventions.

For $1<q$ and interior $p$ one has $p'<p$, hence
$\max(p,p')=p$. Proposition 4.2(2) is applied with both enhanced families
empty. Every separation, device and cardinality condition is then vacuous, and
`gtUpperParameters_empty` identifies its upper product literally with the
global Bernoulli product at $p$. The direction is explicitly
$\operatorname{Bernoulli}(p)\succeq\mu$ for every source family member $\mu$.

Separately, `ae_nonPercolating_globalUpper_of_one_lt_q` uses ordinary Bernoulli
subcriticality at the supplied root. The accepted arbitrary nested
`FK.Adaptive.NestedSumGeometry.sourceNestedEquationNine` gives the finite-volume
boundary error at the same ordinary rate, and
`theorem_1_10_modulo_AG_window_and_lemma_2_1` combines this estimate with
compactness and the source Choquet argument. Despite that helper's historical
name, this application supplies neither an AG window nor any enhanced device.

The additional declarations prove the rate identity, the empty-device profile
identity, product nonpercolation, full-source domination, and nonpercolation of
every individual source family member separately from the final singleton.

## Nonpercolation of the upper product, including the critical exception

The additional
`FK.ClassicalSubcritical.sourceFKMeasures_singleton_of_nonpercolating_upper`
has the same all-$q$ source-family singleton and nonpercolation conclusion,
but its only probabilistic input is almost-sure nonpercolation of the literal
ordinary `globalBernoulli` law at $\max(p,p')$. It keeps $0<p<1$ and drops
connectedness and the root: those were used only to establish product
nonpercolation. In the $q=1$ case the proved exact `QOneLine` collapse identifies
the unique law with the same product; in the strict branches the earlier
empty-device comparisons transfer nonpercolation to that law. No seed edge is
needed because the edge-free case is handled explicitly.

The companion
`FK.ClassicalSubcritical.sourceFKMeasures_singleton_of_zero_percolationProb_upper`
restores a connected graph and one root, and instead assumes that the ordinary
one-root percolation probability is zero at the literal upper rate. It uses
root-independence to obtain product nonpercolation. This includes the paper's
**critical exception**: at $\max(p,p')=p_c(G,o)$ one may directly supply
$\theta_o(p_c)=0$, without any strict inequality below $p_c$ or any AG input.
The strict theorem above is a direct consequence of this general statement.

## DLR membership for every compatible source convention

The follow-up `FK.SourceTheorem19` completes the arbitrary-source-boundary
support bridge. If a nonreflexively merged pair had an endpoint whose star was
entirely internal, `HasSourceBoundaryClass` would force that pair to be
reflexive. Hence the source boundary class itself supplies the required
exterior witnesses and the nested outer-stage close applies directly.

Consequently `mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_globalAtMostOne`
gives actual all-finite-region DLR membership for every source-FK member under
almost-sure global at-most-one. The three
`sourceFKMeasures_singleton_and_freeCoherent_*` variants then upgrade the
classical singleton results to both `SourceFKMeasures = {μ}` and
`SourceDLRMeasures Φ = {μ}` for **every** compatible `SourceConvention`.

These are the source statement of Proposition 1.8(2) and the classical
Theorem 1.9, including the allowed zero-$\theta$ critical case. The source
structure's finite-FK compatibility and the merge/separate geometric boundary
conditions are precisely retained, rather than allowing arbitrary raw setoids.
[The completed guide](SOURCE-THEOREM-19.md) records the bridge and parameter
scope. It does not discharge the enhanced window or the arbitrary-dominant
conditional assumptions of Theorems 1.10 and 5.1.

## Exact limits of the result

The all-$q$ classical source-family result does not extend beyond ordinary
percolation to arbitrary non-source or noncoherent boundary assignments. The strict and critical inputs are exactly
as displayed; nonpercolation at unit rate is not automatic on an infinite
graph. No conclusion goes beyond $p_c$ or derives $\theta(p_c)=0$ from other
assumptions. Nor does it prove general AG, Theorem 1.4 or 1.10, an arbitrary
common-dominant Theorem 5.1, a planar/supercritical theorem, or strong
uniqueness for arbitrary non-source boundary conventions.

The follow-up `FK.SourceTheorem19` contributes eight further fully checked
principal declarations for the same classical source program.

The 24 principal declarations across the two branch modules, the all-$q$
assembly, the nonpercolating-upper wrapper and the all-parameter endpoint
module are audited in `Audit.lean`. Their sources
were rebuilt independently with pinned Lean 4.35, default heartbeats, and
only `propext`, `Classical.choice`, and `Quot.sound` in every axiom report. The
public gate remains `./check.sh` from `results/fk-qcritical`.
