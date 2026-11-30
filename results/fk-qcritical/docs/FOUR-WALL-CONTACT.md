# Connected four-wall contact in ordinary critical percolation

Public module: `FK.OrdinaryFourWallContact`.

This proves one uniform near-square finite-box estimate from the actual planar
junction and ordinary-product FKG. It is not an RSW/robust-arm theorem.

## Exact geometry of the shared component

`FourWallContact ω k n` requires one box vertex $z$ and open paths to chosen
vertices on the left, right, bottom and top walls of the public box. It asks for
one common open component, not four independent arms or vertex-disjoint parts.

The hard direction of `fourWallContact_iff` builds these paths by applying
`exists_common_vertex_of_horizontal_vertical`, the already-proved enlarged-
seam `CellChain` construction. Let `z` belong to both walks. `H.takeUntil z`
and `H.dropUntil z` split the horizontal walk into left-to-z and z-to-right.
Likewise `V.takeUntil z` and `V.dropUntil z` give bottom-to-z and z-to-top.
Hence every configuration with both crossings has the shared four-wall event.

Conversely, the paths from a common vertex concatenate to the two requested
crossings. This exact equivalence uses no approximation or assumption that a
balanced two-component geometry is approximately connected.

## FKG and the $1/4$ bound

The shared-event equality makes it a genuine finite-cylinder measurable
intersection of ordinary crossing events and makes monotonicity inherited from
those events. The public q=1/independent-product association then gives

$$P_p(H)P_p(V)\le P_p(\text{FourWallContact})$$

for every $p$.

Take the self-dual rate $1/2$. The horizontal and transposed-vertical
long-orientation bounds each require and use exactly their existing parameter
hypotheses, together giving scale-uniform

$$P_{1/2}(\text{FourWallContact}_{k,n})\ge\frac14
\quad\text{for }0<k,\ 1<n,\ k\le n\le k+2.$$

All squares with $n\ge2$ are included. This is a stronger statement than
existence of two arbitrary crossing components, since both paths are connected
through the same vertex. At each integer translate, exact Bernoulli-product
covariance proves the identical bound.

## Boundary of the result

The theorem is confined to these near-square dimensions. It does not give a
wide-aspect RSW estimate or the rightmost-crossing/reflection construction needed
for one. Its paths may share vertices away from the junction, so it is not a
four-arm event, disjoint-arm argument or Harris proof.

No positive global root-percolation estimate, $p_c=1/2$ claim, FK enhanced
window, block renormalization or DLR singleton follows. The value $1/4$ is a
probability of this specific finite connected contact event, not a critical
cluster probability. It is an actual reusable gluing/result-component input.

See [the underlying primal junction](WIDE-CROSSING.md) and the
[critical rectangle transport](RECTANGLE-SELF-DUAL.md).
