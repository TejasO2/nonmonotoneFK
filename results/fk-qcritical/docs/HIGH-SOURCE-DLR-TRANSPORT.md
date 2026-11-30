# Free source-DLR and crossed-DLR transport

Public module: `FK.HighSourceDLRTransport`.

For every `q > 0` and `0 < p < 1`, the theorem `sourceDLR_free_eq_crossed`
identifies two classes on the square dual grid:

* the canonical exterior-component free `SourceDLRMeasures` class on every
  finite induced vertex region; and
* the changing-face rectangular `stageDualCrossData.free` DLR class.

The forward implication covers an arbitrary induced box by a later crossed
stage and restricts the DLR equation through the existing weak nested-box
interface. The reverse implication embeds each crossed stage into the induced
box on its represented vertices. Neither direction uses low-source singleton
uniqueness, tail triviality, or extremality. Consequently every crossed free-
DLR law belongs to the actual source-FK family.

For high source parameters with `4(1-r) < 1`,
`ae_noInfiniteOpenCluster_dual_sourceFKMeasure` proves nonpercolation of the
actual face dual of **every** high source-FK law directly from arbitrary-law
Bernoulli domination and the ordinary first-moment transition. This proof does
not use low-source uniqueness.

The remaining high-source uniqueness gap is now expressed concretely:
`sourceFKMeasures_eq_singleton_high_iff_every_dual_mem_crossed` proves equality
with `{highPrimalStageLaw}` if and only if the actual dual of **every** high
source law satisfies these crossed free-DLR equations. That membership and the
resulting tail agreement are not proved. Shared source membership is not
uniqueness. See [the dual preimage](HIGH-SOURCE-DUAL-PREIMAGE.md) and
[crossed-DLR uniqueness](CROSSED-FREE-DLR-UNIQUENESS.md) for the other precise
inputs.
