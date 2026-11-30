# Detour-sensitive source/free bridges

Public module: `FK.SourceDetourBridge`.

This module identifies the precise geometric detours that make the canonical
exterior-component boundary differ from the free boundary. It gives exact
conditional-law consequences under an explicit detour-free condition, rather
than identifying the two conventions at every exterior.

## Exact detour characterization

Say that `DetourFree data η` holds when no open global path in
`closeInside B η` joins two distinct vertices of the embedded finite box.
All box bonds are closed in this configuration, but open exterior paths and
infinitely many exterior open bonds are allowed.

The key equivalence is
$$

 \operatorname{DetourFree}(data,\eta)
 \iff data.free.partition(0,\eta)=B.graph.freeBoundary.
$$

The right-hand partition identifies exactly those pairs joined by global
exterior paths. Hence both implications are direct from its actual definition;
no vertex-injectivity premise is needed for the equivalence. A noninjective
detour-free embedding cannot carry two distinct labels to the same vertex.

On a detour-free exterior, the normalized source/global `conditionalLaw` is
therefore exactly the constant-free law at the **same exterior**. Closing
external edges preserves detour-freeness. In particular, an injective genuine
closed source boundary supplies one detour-free example, but the hypothesis
is strictly weaker.

## Cofinal and eventual consequences

Eventual detour-freeness makes the whole source and constant-free conditional
sequences eventually equal. For each positive $q$ and admissible $p$:

- convergence of the source sequence to a specified law is equivalent to
  convergence of the free sequence to that law;
- existence of a source limit is equivalent to existence of a free limit.

Frequent detour-freeness gives a strictly increasing cofinal subsequence on
which the two normalized laws agree exactly. It does not by itself claim that
this subsequence converges or that omitted stages may be discarded.

These are reductions with explicit geometric hypotheses. They do not derive
detour-freeness from nonpercolation, exact-one, tail triviality or common DLR
membership.

## A detour-retaining one-sided alternative at q≥1

If $1\le q$ and $0<p<1$, any conditional partition has the actual global
stochastic sandwich
$$

 \operatorname{free}\preceq\operatorname{source}\preceq\operatorname{wired}.
$$

Here `StochasticallyDominates μsource μfree` implements the first inequality,
and `StochasticallyDominates μwired μsource` implements the second. All three laws
the same exterior, so even arbitrarily connected exterior components are not
erased. This is full increasing-event domination, not just a cylinder estimate.

The comparison passes to three supplied weak-limit convergences using
preservation of stochastic order. A specialization uses the genuine square
stage source schedule and source integer embedding. The theorem assumes its
limits; it does not establish them from compactness. No corresponding $q<1$
sandwich is asserted.

## Actual grids and a weaker-than-closed example

The exact detour-free bridge is instantiated on the public square stages and
on the non-square $2k\times4k$ boxes. A new `widePrimalSourceData` implements
the actual global primal vertex embedding and endpoint relation, distinct
from the previously constructed exterior-wired **dual** data.

On the existing one-bond square-grid box, opening exactly the western and
eastern spokes leaves the base bond closed. The two source-boundary edges are
open, so `SourceBoundary` is not closed. Every allowed open walk starting at
`sw` must nevertheless remain on the western spoke, so there is no `sw–se`
detour. The canonical partition is therefore free, and the open-bond mass is
$\operatorname{prime}(q,p)$. This complements the existing three-sided detour
whose canonical partition is wired and whose open mass is $p$.

## Scope

The module does not establish arbitrary-source uniqueness, arbitrary-free-
source equality, arbitrary-detour exclusion, general Theorem 5.1, or Theorem
1.10/1.11. It also does not claim DLR nonuniqueness from the explicit grid
examples. Its conclusions remain conditional on the stated detour or
$q\ge1$ hypotheses.

See [the actual-grid obstruction](HIGH-PARAMETER-BOUNDARY-OBSTRUCTION.md),
[the non-square free-limit exhaustion](WIDE-RECTANGLE-GEOMETRY.md), and
[the common high-parameter source class](HIGH-PARAMETER-SOURCE-FAMILY.md).
