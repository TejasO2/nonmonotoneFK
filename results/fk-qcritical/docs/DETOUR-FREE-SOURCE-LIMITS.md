# Detour-free canonical source limits

Public module: `FK.DetourFreeSourceLimits`.

This module upgrades the detour-free bridge and picket-fence schedule into
cofinal and set-level canonical source limit statements for the actual wide
rectangles. It leaves arbitrary source tail agreement unresolved.

## Cofinal source subsequences

Let $\varphi$ be strictly increasing and $\eta$ be any wide exterior schedule.
Suppose every selected $\eta_{\varphi(k)}$ is detour-free for the actual
`widePrimalSourceData` at stage $\varphi(k)$. The selected canonical source
conditional laws are then identical to the constant-free conditional laws on
those same selections. Composing the established full wide free-convergence
theorem with $\varphi$ therefore gives
$$

 (wideBox_{\varphi k}).conditionalLaw(source,\eta_{\varphi k})
 \longrightarrow highPrimalStageLaw.
$$

No assumption is made at omitted indices. At $0<q<1$, $0<p<1$ and
$4(1-p)<1$, this is full convergence of the selected subsequence, not mere
finite-region equality.

For a full canonical sequence that already converges and whose exterior
schedule is detour-free infinitely often, a strict cofinal subsequence forces
its limit to be the same high-primal law. Frequency alone does not generate
convergence; the convergence is an explicit hypothesis. Eventual
detour-freeness instead makes the whole source and free sequences eventually
equal, and therefore proves full-sequence convergence directly.

## An explicit nonempty limit class

`WideFrequentDetourFreeLimitMeasures` consists precisely of limits of full
canonical wide sequences with frequent detour-freeness. The module proves
this class is exactly the singleton of `highPrimalStageLaw`:

- uniqueness follows from the cofinal identification;
- nonemptiness uses every stage of the explicit infinitely-open,
  non-closed picket-fence schedule, which is always detour-free and whose
  full source sequence already converges.

This is a rectangular class, not a redefinition of `SourceWeakLimits` on an
induced vertex exhaustion. Actual source-DLR/FK membership is obtained by
rewriting its unique member to the existing high-primal law and using that
law's previously proved membership, under the additional
$\operatorname{criticalProb}<p$ assumption and a compatible
`IsSourceGeometry` convention. No wide-edge-box to induced-vertex-exhaustion
transport is asserted.

## Scope

No cofinal detour-free sequence is manufactured from nonpercolation,
tail triviality or common DLR membership. There is no statement for schedules
without detour-free stages, no arbitrary-source singleton, tail-trim
agreement, multi-infinite-branch persistence in the limit, enhanced phase,
general Theorem 5.1, Harris/Kesten, RSW or $p_c=1/2$.

See [the general detour bridge](SOURCE-DETOUR-BRIDGE.md), the
[picket-fence construction](PICKET-FENCE-SOURCE.md), and
[the actual high-law translation invariance](TRANSLATED-HIGH-PARAMETER.md).
