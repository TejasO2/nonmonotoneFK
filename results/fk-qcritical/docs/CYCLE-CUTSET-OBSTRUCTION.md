# The empty-cutset obstruction imposed by a cycle

Public module: `FK.CycleCutsetObstruction`.

This proves the precise geometric reason that the acyclic full-gap/empty-
certificate shortcut cannot be transported wholesale to cyclic graphs. It is
a geometric complement and countermodel, not an FK phase or enhancement result.

## Every localized edge of an embedded cycle fails

Let `D` be the edges of a genuine simple global cycle, contained in one
embedded finite box. For any localized edge $e$ of that cycle, the remaining
cycle walk connects its endpoints without $e$. Under injective global/local
vertex maps, supply the walk from the public `CycleBoundaryPaths` complement
and underlying-localization lemmas. This works for **arbitrary boundary
partitions and enhanced edge sets**.

The empty set is closed, so if it were a valid closed cutset, this path would
be forbidden. Hence the empty set cannot belong to the relevant
`CutsetFamily`. No free-boundary or probability assumption is needed for the
contradiction.

Once an edge exhaustion includes the finite cycle, every sufficiently large
box consequently has a localization of the selected edge with this failure.
If *every* embedded free box has an empty certificate for every edge, then no
simple cycle can exist, and the global graph is acyclic. This complements the
proved acyclic→all-empty direction in the empty-certificate module.

## Instantiation to the actual triangle cactus

The triangle cactus provides a concrete non-tree witness. A selected direct
bond lies on an actual triangle, whose two-spoke complementary route is a valid
global cycle. As metric boxes eventually contain that triangle,
`eventually_baseEdge_not_emptyCutset` proves that for every sufficiently large
box and every local boundary/enhanced choice, a direct-edge localization has
no empty closed cutset.

`not_allEmptyCertificates_metricFree` therefore rules out the constant-free
metric all-empty premise for each selected cactus junction-tree edge. It does
not say that no nonempty enhancement device exists: the ordinary star/cycle
auxiliary geometry and its likelihood/upper-law likelihood-normalization route
are distinct and still need to be treated on their substance.

No Bernoulli rate, FK domination, DLR singleton, nonpercolation interval,
strict AG shift, or source-FK uniqueness follows from this obstruction alone.

For the opposite acyclic construction and its positive FK window, see
[the forest prime DLR theorem](EMPTY-CUTSET-WINDOW.md).
