# The residual tail of selectively stopped joint histories

`FK.RandomStoppedTail` identifies the residual sigma-algebra of the actual
joint stopped filtration in `FK.JointStoppedKernel`.

## Fixed-region dependence

For a triple of two candidates and a common dominant, `fixedHistory S` retains
all of the dominant and masks the candidates on the finite region $S$. A set
measurable for its comap sigma-algebra must be ambient-measurable and invariant
under changing either or both candidates only inside $S$, with the dominant
unchanged. The converse also holds: membership data outside $S$ reconstruct the
whole readout through a single measurable coordinate-reordering map. No
fibre-by-fibre representative choices are made.

Intersection over all finite regions gives `jointTailSigma`. Its events are
exactly the ambient-measurable events invariant under every finite modification
of both candidates, with the dominant held fixed.

For countable coordinates and a selection $T_n$ that is measurable and
pointwise-cofinal on every finite coordinate set,

$$\bigwedge_n\operatorname{stoppedSigma}(T,n)=\operatorname{jointTailSigma}.$$

This equality of measurable spaces needs **no monotonicity**. It uses the same
observed dominant on both sides to select corresponding finite regions.
Monotonicity is added only for the proved reverse-martingale convergence to the
conditional expectation given this explicit residual sigma-algebra.

## What is retained, and what remains open

The dominant coordinate stays fully measurable in the joint tail, and every
ordinary tail event of either candidate embeds into it. Asymptotic information
is not erased by the joint construction.

This precisely identifies the analytic residual history. It does not identify
that joint conditional expectation with either FK marginal tail conditional
expectation or tail-trivial marginal constant. No ordered FK coupling, free
closed-frontier conditional law, source exchange or DLR conditional agreement
is asserted. The principal non-analytic premise of Theorem 5.1 therefore
remains open.
