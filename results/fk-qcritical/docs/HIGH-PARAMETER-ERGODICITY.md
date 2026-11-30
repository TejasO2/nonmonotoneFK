# Tail-shift ergodicity for the high-primal law

Public module: `FK.HighParameterErgodicity`.

Every nonzero square-lattice translation is ergodic for the selected
`highPrimalStageLaw` at the usual $0<q<1$, $0<p<1$, $4(1-p)<1$ window.
This is a real ergodicity statement—not translation invariance alone—and uses
no product-independence assumption or separate supercriticality hypothesis.

## General tail-shift engine

Let $e$ measure-preserve a probability law on Boolean coordinates. Assume it is
wandering in the precise condition that every finite support has, for some $n$,
a disjoint copy under the backward iterate $e^{-n}$. Finally assume the law is
zero-one on `FKLimit.tailSigma`.

Given a strictly invariant measurable event $A$, approximate $A$ by cylinders
$B_k$ with symmetric-difference error less than $2^{-k}$. Each is translated by
a suitable iterate to move its finite support out of the corresponding box of
the actual `BoxExhaustion`. Invariance and measure preservation preserve the
error bound, while their supports are outside by construction.

The total error is summable. First Borel--Cantelli gives eventual agreement of
translated cylinders with $A$ at almost every sample. Their limsup is therefore
almost-everywhere equal to $A$. To show it is tail-measurable, shift its finite
initial segment away and use the explicitly disjoint finite supports.
Tail triviality then forces its mass to be zero or one, and this transfers to
$A$. No product independence, mixing limit by independence assumptions, or
identification of specific tag rates is used. Repackaging into `Ergodic` uses
exact invariants, not subsequence invariance.

## Singleton DLR gives tail triviality

For a singleton DLR class, the source law is extremal automatically. Passing
through the real `zeroOneOn_tailSigma_of_extremal_dlr` theorem constructs the
finite-modification tail's zero-one property. Global configuration
relabelling and Boolean complementation both transport tail measurable events
and zero-one pushforwards, using coordinate restrictions.

At the selected high primal window, the crossed free-DLR class is already a
singleton. Its extremal tail thus supplies this remaining probabilistic input.
`Config(gridCrossEquiv.symm)` and complementation pass it to
`highPrimalStageLaw`; no statement that all OTHER source measures are extremal
is made.

Previously proved measure preservation under each translation combines with
explicit nonzero square translation's wandering mechanics. The result is
`Ergodic` at each nonzero vector $a$, and every strictly translation-invariant
measurable event has mass 0 or 1.

## Cluster count and exact remaining boundaries

The public countable cluster ergodicity theorem then gives an $\mathbb N_\infty$
constant $\kappa$ with
$$

 \operatorname{infiniteClusterCount}(\omega)=\kappa
$$

almost surely. This constant is not currently proved finite, nonzero, or one.
The theorem does not replace the separate exact-one statement at the stronger
condition $p>p_c$ nor solve high-param source-tail uniqueness. The follow-up
[high-parameter count-window module](HIGH-PARAMETER-COUNT-WINDOW.md) now proves
selected-law at-most-one directly from dual nonpercolation, so this constant is
either zero or one; which branch holds remains undecided.

The selected law's ergodicity does **not** say every source measure is ergodic
or tail-equivalent, and it does not imply source-family singleton, general DLR
uniqueness, enhanced AG, RSW, Harris/Kesten, $p_c=1/2$, or any of the named
paper main theorems.

See [the high-law translation theorem](TRANSLATED-HIGH-PARAMETER.md) for the
separate invariance input it does not replace.
