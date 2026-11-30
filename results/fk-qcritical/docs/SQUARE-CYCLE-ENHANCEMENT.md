# Elementary-cell enhancement: finite range and inhomogeneous strict comparison

Public module: `FK.SquareCycleEnhancement`.

This is a new independent-product reference enhancement on the ordinary square
lattice. Every elementary cell activates the four bonds on its boundary, so an
active cell opens a cycle. This is not the existing vertex-star activation, not
a cactus or tree device, and not an identification with an FK upper product.

## Geometry and essentiality

For a square with south-west vertex `v`, `cellSupport v` is the four edge labels
`southBond`, `eastBond`, `northBond`, and `westBond`. These labels carry their
square-lattice adjacency proofs; activation is the ordinary public `deviceConfig`
OR operation, not a new configuration convention. `cellSupport_ncard_le_four`
gives uniform finite support size at most four.

`cell_essential` supplies actual `DeviceEssential`: the cell's south bond lies
on an explicit horizontal double ray, and activation is pivotal for the public
open-double-ray event. This is finite-range geometric essentiality, not a claim
of bounded-volume pivot surgery or a general AG shift.

`connected_east`, `connected_northeast`, and `connected_north` give open paths
within each active cell. The four signs/directions of BBR adjacency then map
active-site paths to open enhanced bond paths. Consequently an infinite
active-cell cluster containing the origin embeds in an infinite enhanced bond
cluster at the same origin.

## Exact independent and pushforward laws

`cycleLaw r a` is the joint independent binary product on ordinary edges with
arbitrary rates `r` and cell activations with arbitrary rates `a`. The theorem
`map_baseBondConfig_cycleLaw` identifies its ordinary marginal exactly with the
inhomogeneous product `bernoulliProduct r`.

At constant activation rate `s`, `map_coarseActive_cycleLaw` identifies the
active-cell law exactly with `BBR.sitePerc 2 s`. Positivity of the already-proved
BBR site model at an interior rate gives positive enhanced root percolation for
**every** ordinary bond rate profile. Coordinatewise joint-product domination
upgrades this to every cell-activation profile `a ≥ s`.

`enhancedBondLaw r a` is the pushforward of the joint law through the four-bond
OR map. `cycleCoupling` has exactly that law and the ordinary product as its two
marginals, with pointwise order at every joint realization. No independence of
the enhanced bond coordinates is inferred.

## Strict window and its boundary

One interior `s`, supplied by BBR positivity, has the following contrast: for
every `0 < p < 1/4`, every inhomogeneous `r ≤ p`, and every `a ≥ s`, the ordinary
`r`-product has zero root percolation while the enhanced root event has strictly
positive mass. This is `strict_comparison_inhomogeneous_interval`; the companion
`exists_cycleCoupling_strict_comparison_inhomogeneous_interval` has the same
zero-versus-positive conclusion for the two genuine bond marginals of the common
source. The successful `s` is existential but its existence is proved, not left
as a mathematical assumption.

The module does **not** provide an FK/source comparison with this raw activation
model, an `UpperWindow`, `agWindow`, `hAG`, source or general DLR uniqueness, an
ordinary or enhanced critical value, cluster-count uniqueness, or FK Theorems
1.4/1.10/1.11. In particular a direct BBR law equality is neither needed nor
claimed. The remaining input for such a phase conclusion is an actual one-sided
FK-profile domination plus its approximation and AG arguments.

See also the distinct [incidence-star interval](SQUARE-LATTICE-STAR-INTERVAL.md).
