# Weighted residual recovery on positive selected stages

Public module: `FK.WeightedResidualReverse`, namespace
`FKLimit.JointStoppedKernel.WeightedResidual`.

This is the measure-theoretic selected-stage/recovery layer. It neither
constructs full-mass closed FK stages nor proves asymptotic agreement of the two
candidates' selected posteriors.

## Exact selected-plus-residual identity

For a probability measure `μ`, measurable selected stage `C`, and any event `B`,

$$
\mu(C)\,\mu[B\mid C]+\mu(B\setminus C)=\mu(B),
$$

with real-valued masses in `measureReal_cond_add_residual`. The theorem
`abs_cond_real_sub_le_two_residual` proves

$$
\left|\mu[B\mid C]-\mu(B)\right|\le 2\mu(C^c).
$$

Both hold at a null selected stage under Mathlib's zero-conditional convention;
no positivity exception is hidden. The ordinary unselected mass remains
explicit throughout.

## Full-mass recovery and two candidate laws

When selected normalizers tend to one, `tendsto_residual_real` proves ordinary
residual mass vanishes, without requiring monotone stages, and
`tendsto_cond_real_of_selected_mass_tendsto_one` gives convergence of selected
posteriors to the original mass.

`measureReal_eq_of_two_selectedStage_families` permits two different spaces,
stage families and normalizers. If both selected masses tend to one and their
posterior deviation tends to zero, the original event masses agree. Joint
first/second and original-source specializations retain the same full-mass and
posterior-deviation inputs; the source version uses exact joint marginals and a
measurable cylinder.

Increasing stages exhausting a mass-one event supply normalizer convergence via
continuity from below. The joint-tail wrapper additionally requires exhaustion
of an almost-sure `jointTailSigma` event. A selected positive stratum with a
noncofinal complement is not silently treated as such an exhaustion.

## Complete stopped-history mixtures

A positive stage is packaged as the actual conditional probability law
`positiveStageLaw`. `positiveStage_stoppedKernel_comp_trim` applies the real
stopped-kernel disintegration theorem to that law, integrating all stopped
history fibres with their selected weights. The resulting
`positiveStage_stoppedHistory_add_residual` identity multiplies this complete
mixture by its selected normalizer and adds the ordinary unselected mass to
recover the original joint mass. Null fibres are not promoted to candidate
laws, and this one-stage identity is not itself a reverse limit.

## Remaining FK/DLR inputs

Actual measurable closed stages and their almost-sure cofinality/full-mass
exhaustion must still be constructed. The selected first/second posterior
deviation must also tend to zero; it is not derived from order, product coupling,
conditional independence or fixed-stage averaging. In the finite example with
noncofinal mass `5/6`, the full-mass premise is false and cannot be removed.
No general dominated uniqueness, completed Theorem 5.1, FK phase or weak-limit
claim follows. Two subsequent [nondegenerate finite instantiations](FULL-MASS-CLOSED-STAGES.md)
verify that the interface is usable, but do not remove those general geometric
inputs.
