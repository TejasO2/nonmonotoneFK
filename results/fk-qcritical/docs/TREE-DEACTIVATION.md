# A sharp class-edge deactivation interval on the two-class tree

Public module: `FK.TreeDeactivationShift`, namespace `Ultra.TreeDeactivation`.

This proves a sharp independent-bond deactivation theorem on the existing degree-
five reduced-word tree `Ultra.G`. It is not an FK/DLR/source-family statement or
a general quasi-transitive AG theorem.

## Exact ordinary threshold and event identification

The branching `OReach`, `clusterSet` and `Perc` objects are identified with the
actual open-walk relation and `FK.EssentialWindow.Percolating G`. The homogeneous
independent two-class law is exactly ordinary bond `percolation`.

For rate `p`, the exact criterion is `3p+4p²`. Both signs below/above `1`
give subcritical and supercritical conclusions; equality is nonpercolating by
the established critical case. Consequently `criticalProb G o = 1/4`, with
nonpercolation at that endpoint. The identification uses the real baseline
zero/one theorems rather than an assertion about the value of `p_c`.

## Exact deactivated product and strict interval

`classZeroEdges` is the coordinate class with `acls (letterOf e) = 0`. After
multiplicative thinning at rate `s`, the effective rates are **exactly**
`(b*(1-s),b)` on the two classes, and `law_rates` identifies the resulting
independent product, not only one-sided domination.

Write `η = b-1/4`. On `1/4 < b < 1/4+s/16`,

$$
\eta(4b+4)<21s/64,\qquad s(2b+4b²)>3s/4>21s/64.
$$

Thus `2b(1-s)+b+4b²(1-s)<1` and the exact branching theorem gives zero
percolation. Both fixed-root and global `DeactivationShift` are proved at the
actual `criticalProb`. No mean-rate thinning or homogeneous supercritical
majorant is used.

Finally, `strict_window_contrast` supplies an explicit `π=1/4+s/16` on which the
homogeneous product has positive percolation probability while the class-zero-
deactivated product has zero percolation mass.

## Scope

All conclusions concern independent **bond products** on this named tree. No
FK random-cluster, DLR/source measure, finite-volume source comparison, general
AG conjecture, BBR stationary law or Theorem 1.4/1.10 assertion follows.
