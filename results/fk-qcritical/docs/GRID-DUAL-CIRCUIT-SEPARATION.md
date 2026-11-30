# Closed dual diamond cuts separate square-grid primal clusters

`FK.GridDualCircuitSeparation` proves actual separation for the face-dual
square lattice: a deterministic edge-cut theorem with exact global crossing
labels, not a generic Jordan separation premise.

## The shifted primal interior

The twice-integerized shifted $\ell^1$ level at $p\in\mathbb Z^2$ is
$|2p_1-1|+|2p_2-1|$. Its strict level set `primalInterior k` is exactly

$$\bigl\{p\mid \ell^1\bigl(\operatorname{gridVertex}(p)-(1/2,1/2)\bigr)
  < k+1/2\bigr\}.$$

The file proves the real-coordinate identity, finiteness of its integer
vertices and cofinality of the interiors.

For every horizontal or vertical primal bond with one endpoint in the diamond
and the other outside, the real face-crossing edge `crossEdge` (equivalently,
its `gridCrossEquiv` counterpart) belongs to `diamondCut k`. The proof computes
the dual endpoints explicitly and handles all four orientations, both crossing
directions and all integer sign regions.

When every edge in the dual cut is open under `dualConfig`, those bonds are all
primal closed. A primal open walk rooted in the shifted interior therefore
cannot leave it. Every such rooted component is finite, and a family of open
dual diamonds covering every primal vertex gives configuration nonpercolation.
The module also enters the existing `OpenLabelConnected` and
`SeparatorOpenCircuit` interfaces for that specific cut.

It uses no FK measure or face-convention exchange.

## Exact residual gap

This is the **closed-cut trapping** direction. It needs the whole dual diamond
cut to be open; the file does not extract a simple cycle from an arbitrary
finite dual-open component or construct these shells from dual
nonpercolation probabilities. It does not produce arbitrary rectangle/continuous
windows or the normalized FK dual PMF.

The source proof of Theorem 1.11 also needs dual nonpercolation to imply at
most one primal infinite cluster, followed by dual-phase/uniqueness transport.
That implication and the enhanced critical windows remain unproved. The
component-finiteness and cofinal-criteria in this package are useful but
complementary geometry, not a completion of Theorem 1.11.
