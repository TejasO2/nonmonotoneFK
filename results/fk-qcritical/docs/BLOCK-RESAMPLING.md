# Exact arbitrary finite-block resampling and DLR finite energy

`FK.BlockResampling` computes the conditional FK law on any finite edge block,
without treating it as a product of single-edge heat-bath updates.

## The finite normalized conditional

A block and its complement form an `Inside F ⊕ Outside F ≃ E` decomposition.
For every finite labelled multigraph, arbitrary boundary partition and interior
$q>0$, $0<p<1$, `map_glue_blockPMF` identifies filtration of the actual FK PMF
to an exterior fibre with the actual normalized FK-weight `blockPMF`. It holds
simultaneously for interior, parallel and loop edges by the underlying model,
not as a free-boundary specialization.

`weight_mul_blockPMF` gives the exact two-pattern likelihood balance, while
`fkPMF_mass_jointEvent` factors mass into an exterior event and the exact
conditional block law. `blockFloor` is a finite minimum over all boundary
partitions, exterior assignments and block patterns at fixed $G,F,q,p$. It is
proved positive and bounds every conditional point mass below. This gives the
quantitative inequality
$\mu(\text{exterior event})\cdot\operatorname{blockFloor}
\leq\mu(\text{pattern intersection})$
in both `fkPMF`/`fkMeasure` formulations.

## Actual DLR transfer

For a finite `FiniteBox`, consider any exterior-dependent measurable boundary
assignment $\alpha$ satisfying the actual `IsDLR` equation. Let $A$ be any
measurable event depending only on the complementary coordinates of an
embedded finite patch. Then the main theorem

```lean
FK.Finite.BlockResampling.DLR.blockFloor_mul_measure_le_measure_inter_of_isDLR
```

proves
$\operatorname{blockFloor}\,\mu(A)
\leq \mu(A\cap\operatorname{forcedBlock})$.
The proof identifies local outside and joint events on each exterior fibre and
integrates the pointwise normalized estimate. If $\mu(A)>0$, the forced pattern
has positive mass. No FKG, stationarity, exchangeability, coherent source
convention or nonpercolation assumption is introduced.

## Boundaries

The floor is noncomputable, not claimed optimal, and no closed-form formula is
given. It is a bound at the fixed finite block only. Nothing proves that its
value stays bounded away from zero throughout an exhaustion, and no weak-limit
transport of the same numerical constant is established. No endpoint $p=0$
or $p=1$, $q=0$ claim is made. The generic `PatchIndex` and this embedded finite
block presentation are also not silently identified.

This supplies a quantitative finite-energy ingredient for trifurcations and
other local patches, not a Burton–Keane, stopped-tail, deterministic AG phase,
strong-uniqueness or planar main theorem.
