# Exact circuit blocks with two risers

Public module: `FK.CrossCapCircuitBlock`.

Adding the cap base to the three-bond exterior cap gives a deterministic
four-bond open cylinder and an actual simple graph cycle of length four. The
cycle exists on every realization of that cylinder; no first-height attachment
or attached-stratum premise is needed.

The full circuit-and-two-risers block has exactly `4 + m + n` distinct bonds.
The cap base lies in the old attachment box, while the other cap edges and all
fresh risers are proved disjoint from the relevant previous supports and from
one another. Ordinary Bernoulli factorization hence gives exact masses `p^4`
for the cap cycle and `p^(4+m+n)` for the full block. The same realization
contains the existing simple path of length `m+1+n` between the riser tips.

At self-dual rate, the cycle mass is `1/16`. For `N > 0`,
`squareCrossing ∩ crossCapCircuitBlock` has lower bound
`(1/2)^(5+m+n)`. Both events are increasing, so this uses ordinary-product
FKG, not false independence across the shared cap base. An explicit base-closed
configuration belongs to the old fork but not to the new block, preventing the
old mass formula from being substituted for the new one.

This is finite fixed-support ordinary percolation (`q = 1`). The estimate
shrinks with riser lengths and supplies no uniform RSW amplitude, infinite
arms, block-percolation transition, random-contour resampling, normalized
`q ≠ 1` FK statement, or Harris/Kesten threshold. See
[the fork construction](CROSS-CAP-RISER-FORK.md).
