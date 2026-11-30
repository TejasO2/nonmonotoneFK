# Periodized Bernoulli mixtures: the valid bound and mean-rate obstruction

`FK.PeriodizedMean` treats finite uniform mixtures of actual infinite-product
inhomogeneous Bernoulli bond measures.

## A componentwise stochastic bound suffices

For arbitrary finite profiles, `uniformProductMixture_upper_bound` transports a
common stochastic upper law through the uniform clock. Pointwise
$r_{i,e}\le s_e$ gives an ordinary inhomogeneous Bernoulli upper law, whose null
increasing events remain null for the mixture.

Thus, for a connected locally finite graph, if every profile is majorized by a
single rate $s<p_c(G,o)$, the percolation event has zero mixture mass:
`uniformProductMixture_nonpercolating_of_const_subcritical`. This is a valid
componentwise comparison, not a new critical point or an FK enhanced-phase
window. The finite-uniform reindex/map identities expose what is needed to
transport translation covariance.

## A translation-invariant small-mean percolating mixture

On the square grid, component `j` of the periodic row family opens with rate
one exactly the horizontal bonds whose row is congruent to $j_2\pmod k$; every
other bond is closed. Each such component contains a wholly open bi-infinite
row almost surely, so its actual `Percolating` event has mass one.

The uniform mixture is invariant under every real $\mathbb Z^2$ translation.
Its horizontal test-edge mass is nevertheless exactly
$\operatorname{ENNReal.ofReal}(k^{-1})$. Since $p_c>0$ in the repository's
bounded-degree proof, some period makes this strictly less than $p_c$.
`exists_translationInvariant_smallMean_percolating` combines these facts.

A small averaged one-edge rate cannot replace a componentwise upper bound.
This example deliberately uses endpoint weights $0$ and $1$. It is not an
interior essential-enhancement counterexample, an FK deactivation result, or a
refutation of the upstream BBR AG theorem. Eleven principal declarations are
publicly audited.
