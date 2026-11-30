# Alternating-tree zero–one and fixed-vertex phases

Public module: `FK.AlternatingZeroOne`.

The alternating-tree phase is upgraded from positive supercritical mass to
probability one, and every fixed vertex now has a sharp positive-cluster
criterion. These are independent-product results that need neither transitivity
of the retained graph nor a simultaneous all-vertex survival theorem.

## Global zero–one law

The existing bridge identifies tree `Perc` with real `HasInfiniteCluster`.
`altConfig` applies a deterministic retained-edge mask, so percolation is
unchanged under any finite ambient coordinate modification. Agreement of
`altConfig` outside a finite set follows precisely from agreement of the ambient
configurations there, and `hasInfiniteCluster_congr` applies.

For any finite edge set, the event is therefore supported on the complement.
The inhomogeneous independent ambient bond law factors against every finite
cylinder. Kolmogorov makes the mass zero or one; the existing positive
supercritical probability rules out zero. Hence
$$6ps\le1\Rightarrow\Pr(\operatorname{AltPerc})=0,\qquad
6ps>1\Rightarrow\Pr(\operatorname{AltPerc})=1.$$
`altPercolation_eq_one_iff` characterizes equality to one, and
`oneShot_eq_one_iff` instantiates it with the genuine per-edge OR rate
$p+(1-p)\delta$.

## Every fixed vertex is positive above threshold

The existing explicit supercritical sub-fixed point gives strictly positive
lower bounds for both class representatives at every finite horizon, and the
bounds pass to their infinite forward-cluster probabilities. Every nonroot
vertex reduces to its class, while the root has the three-child recursion and
therefore the same probability as the class-one representative. This directly
proves `altCluster_pos_of_one_lt_six_mul` at every fixed vertex, without invoking
an automorphism or transitive `KeepLetter` model.

The converse follows by including an individual cluster event in global
`AltPerc`. Thus `altCluster_pos_iff` has the same exact threshold
$0<\Pr(\operatorname{AltCluster}(u))\iff6ps>1$.

## Scope

No numerical fixed-vertex survival probability, cluster uniqueness, connected
retained forest, FK/DLR identification, derivative comparison, general hAG or
main paper theorem follows. Different vertices need not be percolating on a
single common sample merely because each event has positive probability.
See the underlying [sharp alternating phase](ALTERNATING-ONE-SHOT.md).

## Complete unit-square survival fixed-point set

The follow-up [AlternatingFixedPoint](ALTERNATING-FIXED-POINT.md) builds exact
finite-level iterates and least/greatest fixed points. Crucially, the eliminated
scalar failure equation is strictly convex, so it has only one scalar solution
below one. Consequently every unit-square survival fixed point is either zero or
the actual cluster survival vector: two distinct elements above $6ps=1$, and
just $\{0\}$ below or at it. This is a classification, not a closed-form survival
or FK generalization.
