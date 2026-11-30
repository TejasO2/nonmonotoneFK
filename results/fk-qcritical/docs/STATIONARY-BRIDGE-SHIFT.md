# An explicit stationary range-one BBR bridge enhancement

`FK.StationaryBridgeShift` supplies an explicit admissible rule for the already
integrated upstream BBR essential-site-enhancement theorem on $\mathbb Z^d$.

## Geometry and rate

The site rule adds the origin when both sites $\pm e_1$ are open. Its translated
and activated version adds precisely a site whose opposite first-coordinate
neighbours are open and which is activated if not already open. The punctured
first-coordinate axis shows essentiality: without the origin there is no
injective bi-infinite nearest-neighbour axis path, while filling it yields the
full-axis bi-infinite path. The proof reduces to injective unit steps on the
integers and uses their surjectivity.

The rule has the exact BBR range one and is a genuine `IsEnhancement`. All
sites are independently activated with actual marginal rate $s$, and the full
enhanced pushforward law is invariant under every lattice translation. This is
not an abstract enhancement-name or a boundary-only activation device.

## Strict window and its source-theorem limitation

The new `theta0_mono` and `theta0_eq_zero_of_lt_pcSite` justify ordinary origin
nonpercolation throughout the strict parameter range below the supremum-defined
`pcSite`. At $d\ge2$, every $s>0$, the full already-public
`BBR.theorem_1_1_unconditional` gives an actual interval below `pcSite` with
zero ordinary origin percolation but positive enhanced origin percolation.

This is a concrete homogeneous BBR site model, not a proof in the FK upper path
profile and not a new proof of the BBR small-slope machinery. It does not
construct the paper's star/cycle inhomogeneous bond enhancement on general
quasi-transitive graphs, nor bridge the proved one-point FK/BBR equality
obstruction to a one-sided coupling. No FK Theorem 1.4, 1.10, 1.11 or
uniqueness result is therefore claimed.
