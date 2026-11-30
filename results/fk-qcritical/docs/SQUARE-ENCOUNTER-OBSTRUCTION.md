# Actual-grid quadratic-density encounter obstruction

`FK.SquarePatchedEncounterObstruction` proves that the proposed uniform
`PatchedEncounterAt` marked-count bound cannot hold on the actual square
lattice. This is a counterexample to the **interface**, not to Burton–Keane
uniqueness or to the truth of the separately conditional square-Følner
specializations.

## Real all-scale rays at every centre

At any grid vertex $y$, the east, north and west coordinate rays are built by
iterating three explicit displacements. Exact ray-point formulas prove
injectivity, adjacent steps give genuine grid walks, and support formulas show
that every ray prefix is simple. Distinct directions have disjoint supports
apart from the common centre.

A directional score increases by at most one across an edge. Consequently a
ray index at distance $n$ cannot be reached from its centre by any shorter
walk. This establishes genuine `ThreeWayArms gridGraph (fun _ => true) y n` at
every $y$ and every $n$, without a probability law or external separation
assumption.

Opening internal edges of the all-open configuration does nothing. In
particular, an empty patch satisfies the literal definition of
`PatchedEncounterAt gridGraph y` for every vertex $y$: the three arms already
exist at every scale, without any finite modification.

## Exact marked count and the obstruction

Since all vertices in the centred square qualify, the marked count is
**exactly** its area:

$$N_n = (2n+1)^2 =
  \operatorname{card}(\operatorname{squareWindow}(n)).
$$

Hence if $N_n\le b_n$ uniformly over all configurations, every displayed
ratio $b_n/|\text{window}|$ is at least one, contradicting convergence to
zero. The proved refutations cover:

* every zero-density sequence $b$ with a uniform count bound and
  $b_n/|\text{window}|\to0$;
* every affine bound $Cn+D$, using $n=C+D+1$ to make the area exceed it;
* the standard perimeter bound $8n+4$ by specialization;
* the actual square-boundary bound, whose card is already proved at most
  $8n+4$.

The counterexample configuration is all-open and therefore has just one
infinite cluster. The file does not use or supply three infinite clusters,
a measure, an ergodic law or an FK phase. It does not contradict
Burton--Keane, only an unconditional marked-event/Følner bound.

## Meaning for the existing adapters

The square-window and three-cluster adapter theorems remain valid under their
explicit convergence and count hypotheses. What has changed is that these
hypotheses cannot be supplied on `gridGraph` by the current raw patched-arm
event. A future construction must impose genuinely exterior-separated
encounter geometry, a correct bounded support family, or another analytical
argument; stronger bridge arms alone do not remove this counterexample either.
A claim that one merely has to construct a multi-centre forest for the
current patched event would be incompatible with the exact marked count.

Read the literal proofs in `FK.SquarePatchedEncounterObstruction` alongside
`FK.FolnerSquareGrid` and `FK.FolnerSquareGridThreeClusters`.
All seven principal declarations were rebuilt on Lean 4.35 with default
heartbeats, and each uses only `propext`, `Classical.choice`, and `Quot.sound`.
