# Spatial recurrence of fixed anchored block certificates

Public module: `FK.AnchoredBlockRecurrence`.

The anchored block-limit theorem provides a deterministic finite-scale seed of
positive probability above the ordinary threshold. This module proves that its
translates recur infinitely often under an ergodic translation. It uses no
independence of the nonlocal translates and no adaptive support product.

## Positive seeds recur under ergodicity

For a measure-preserving map $f$ of a probability space, `RecurrentOrbit f A`
is the event that $f^nx$ lies in $A$ for arbitrarily large $n$. It is measurable
when $f$ and $A$ are measurable, and exactly invariant: $f^{-1}(R)=R$.

Poincaré recurrence supplied by conservativity identifies $A\cap R$ with $A$
almost everywhere. Hence positive mass of $A$ gives positive mass of $R$. If
$f$ is ergodic, strict invariance then gives $\mu(R)=1$. The seed itself need
not be invariant.

## Exact covariance of the anchored geometry

Identity, multiplication and iteration of `permConfig` are proved. Contact
cores, open connectedness, the specified attachment and the infinite arm
avoiding every core-incident edge all transport under graph automorphisms;
`fixedAnchoredBlockAt_image_permConfig_iff` gives the reverse implication too.

A visit `(permConfig φ)^[j] ω` to the seed is therefore exactly a certificate
for `ω` at the core/contact set and attachment mapped by `(φ^j).symm`.
`ae_frequently_fixedAnchoredBlockAt_translates` proves infinitely recurrent
inverse-automorphism translates for every positive-mass measurable seed under
an ergodic automorphism.

On the square grid, for every $p$ above the actual root `criticalProb`, every
$k$ and every nonzero translation vector, the positive seeded anchored theorem
and nonzero-translation ergodicity supply an explicit deterministic finite-scale
seed with almost-sure arbitrarily late translates.

## Scope

This is recurrence, not disjointness, positive density, or coarse-grained
percolation. Different translated arms may overlap and complete certificates
are neither separated nor joined. There is no adaptive product formula,
Følner count, FK/source/DLR conclusion, RSW or critical threshold identity.
See the underlying [anchored block limit](ANCHORED-BLOCK-LIMIT.md).

## Quantitative upper-frequency strengthening

The follow-up [AnchoredBlockDensity](ANCHORED-BLOCK-DENSITY.md) proves more than
Poincaré recurrence: under measure-preserving ergodicity, the event's mass is an
almost-sure lower bound on its upper orbit frequency. Adjacent-average errors
and bounded reverse Fatou avoid assuming pointwise Birkhoff convergence. The
square-grid anchored seed therefore has positive upper frequency at least its
Bernoulli mass. No frequency limit, disjoint arms or block percolation follows.
