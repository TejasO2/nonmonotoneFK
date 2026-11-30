# Common source specification at high parameters

Public module: `FK.HighParameterSourceFamily`.

In the high-parameter square-lattice regime, every actual source-FK measure
belongs to every compatible geometric all-region source-DLR class. The whole
source family is therefore identified with each such class. This **does not**
say its members are equal.

## Hypotheses and exact common class

Suppose $0<q<1$, $0<p<1$,
$$

 \operatorname{criticalProb}<p,\qquad 4(1-p)<1.
$$

The existing q<1 source exact-one theorem applies to every source-FK measure,
not just the selected free-stage law. Hence every one of those laws has
almost-sure `GlobalAtMostOne`. The already proved source Proposition 1.8(2)
then places each such law in every compatible `SourceDLRMeasures Φ`.

The reverse inclusion is the standard union membership already available for
geometric source conventions. Consequently the new exact set equality is
$$

 \operatorname{SourceFKMeasures}
 =\operatorname{SourceDLRMeasures}\;Φ.
$$

Two compatible conventions therefore have equal total DLR classes. An
arbitrary source weak-limit member, with its arbitrary induced vertex
exhaustion and source outer-boundary schedule, belongs to this common class.
The already proved wide free-limit singleton is a member too.

These statements apply to actual square-grid bonds and actual `GridV`
exhaustions; no constant-free/source pointwise identification is used.
In particular, the known exterior detour obstruction remains consistent with
this global class equality.

## Tail-trim reductions and nonvacuity

For any square-grid `VertexExhaustion` and compatible $\Phi$, the DLR law
$\mu$ equals `highPrimalStageLaw` **iff** their exterior-tail trims agree.
Consequently the source family equals the singleton containing that selected
law if and only if every source law has that same tail trim.

The equivalence intentionally exposes the remaining missing step rather than
proving it: tail equality is not a finite-cylinder calculation. The selected
law's membership and the wide-limit singleton do not establish tail agreement
for another source member.

For every $0<q<1$, existing explicit parameter construction supplies a $p$
satisfying both hypotheses, so the common specification conclusion is
nonvacuous.

## Scope

No ordinary critical threshold is computed, and no enhanced parameter range
is inferred. There is no arbitrary-exhaustion limit identification, actual
source singleton, arbitrary-dominant Theorem 5.1, Theorem 1.10/1.11,
Harris/Kesten or RSW claim. See
[the wide free-limit result](WIDE-RECTANGLE-GEOMETRY.md),
[the original selected-law membership](HIGH-PARAMETER-SOURCE-DLR.md), and
[the tail-residual reduction](RESIDUAL-TAIL-DLR.md).

## Enlarged window through general dual domination

The follow-up [GeneralSourceHighWindow](GENERAL-SOURCE-HIGH-WINDOW.md) removes
`criticalProb < p` from the whole-source at-most-one and class-identification
conclusions by directly proving `dual(μ) ≼ Ber(1-p)` for every source law.
The common-class and exterior-tail-reduction statements now hold whenever
`0<q<1`, `0<p<1` and `4(1-p)<1`. This does not identify the actual dual as the
selected dual FK law, produce primal cluster existence, or prove source-tail
agreement or a singleton.
