# Anchored block certificates and external infinite arms

Public module: `FK.AnchoredBlockLimit`.

This module strengthens the common-contact block construction with a finite
internally connected core, an open attachment, and an infinite arm using only
edges **not incident to that core**. It remains an ordinary Bernoulli
percolation result, not RSW or an FK-source theorem.

## The certificate

For finite `D,s` and `k`, `ConnectedContacts G D s k` chooses `t ⊆ s ∩ D` with
`t.card = k+1` and requires `PairwiseOpenConnectedOn G ω D`: every pair in the
core is joined by an open path internal to `D`. `AnchoredBlockAt G D s k` then
chooses an open edge `a--b` with `a ∈ D`, `b ∉ D`, and requires an infinite
open cluster at `b` using no edge in `incidence G D`.
`AnchoredBlockWithin G s U k` additionally confines `D ⊆ U`.

Starting with one infinite open cluster, choose `k+1` of its vertices and use
the existing locally-finite finite-hull lemma to obtain `D`. After deleting all
edges incident to `D`, an external infinite root remains. A last-exit suffix
of a connecting path supplies the attachment and the infinite arm. Thus the
construction uses no cluster uniqueness, FKG, planar geometry, or disjoint
paths within the core.

`AnchoredBlockWithin` is monotone when both finite vertex sets grow. Along any
two monotone cofinal vertex exhaustions, its union is **exactly**
`HasInfiniteCluster`. Measure continuity from below then gives certificate
mass tending to one whenever the latter event has mass one, in both `ENNReal`
and real-valued forms. Complementary real mass tends to zero for a probability
measure. Ordinary supercritical Bernoulli and centered-square contact-window
specializations use the already proved strict root-threshold hypothesis.

## Fixed deterministic support factorization

For fixed `D,s,k,a,b`, the near-field event depends only on edges incident to
`D`, including the attachment. The exterior-infinite event depends only on the
complementary coordinates. Their Bernoulli probability therefore factors:
$$
\mathbb P_p(\mathrm{FixedAnchoredBlockAt})
 =\mathbb P_p(\mathrm{NearAnchoredBlockAt})\,
  \mathbb P_p(\mathrm{ExteriorInfiniteAt}).
$$
The existential block event is also decomposed as a countable union of fixed
cores and attachments. Positive mass selects one fixed positive-mass
certificate; above the ordinary threshold, the factorization gives positive
mass to both its near field and its exterior arm.

## Boundaries of the result

The product formula applies only **after** fixing a deterministic core and
attachment. The existential selection is configuration-dependent, so no
adaptive product formula follows without further disintegration. The limit has
no rate or scale-uniform positive lower bound. Contacts are not side
crossings; attachments need not be unique and paths in the core need not be
disjoint.

There is no FK source-law/DLR statement, enhanced phase, cluster-uniqueness
conclusion, RSW estimate, Harris/Kesten theorem, or computation of
$\operatorname{criticalProb}=1/2$. See the earlier
[common-contact block limit](SUPERCRITICAL-BLOCK-LIMIT.md) for the version
without an anchored external arm.

## Recurrent translates of a positive deterministic seed

The follow-up [AnchoredBlockRecurrence](ANCHORED-BLOCK-RECURRENCE.md) proves
exact automorphism covariance of each anchored component and applies Poincaré
recurrence plus ergodicity to fixed positive seeds. Above the actual threshold,
inverse translates recur infinitely often along every nonzero grid translation.
This adds recurrence, not disjointness, positive spatial density or an adaptive
near-field/exterior-arm product.
