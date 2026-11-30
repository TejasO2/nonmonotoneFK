# Exterior-forced split cellular windows

`FK.ExteriorForcedCellularSealed` sharpens cellular sealed-circuit use to
outermost face regions. It avoids requiring one global dual vertex for a
spherical exterior by using per-edge outside endpoints.

## Exterior-forced sealed circuits

If a boundary edge cuts a dual region, its nominated exterior endpoint in a
strictly containing region is impossible: the edge itself separates that region
from the exterior, while the other endpoint lies inside. The exterior is
therefore complementary to the chosen compact face-potential class.

Coverage is required only at vertices having no dart on that exterior. Under
that weaker `ExteriorAvoidingCoverage`, the selected class satisfies actual
`InteriorEdgeCoverage`. From an open-component-saturated local dual region,
the module constructs a genuine global `SealedRegion`, with a primal primal
labelled graph embedding, open-connected primal circuit, circuit cut $C$,
finite connected inside and nonempty connected outside, with all specified
strict vertices of the local box contained inside.

The proof uses the established spherical cellular sphere/circuit tools and
does not try to construct the excluded full spherical cell-dual pair embedding
into the square-grid cell dual.

`globalAtMostOne_of_cofinal_exteriorForcedWindows` packages a cofinal family
of such explicit finite windows. Two global primal vertices eventually lie
strictly inside one induced sealed region. Consequently any pair of infinite
open clusters must connect by the existing sealed-region argument. This is a
real global uniqueness criterion rather than finite trapping or only an
exactly-two exclusion.

## Split dual region interface

`SplitDualRegionWindow` has a coherent injOnly-on-region face map. Every local
label has prescribed global dual endpoints and the same actual crossed global
label; outside endpoints can depend on the edge and lie outside the selected
region. Boundary closures restrict to the local `OpenComponentSaturated`
condition. Global dual adjacencies and induced walks lift to local labelled
edges, showing local preconnectedness. Complement configuration at a global
edge agrees definitionally with its local version.

`globalAtMostOne_of_dualNonpercolation_of_cofinalSplitDualWindows` consumes
actual metric dual-closed exhaustions supporting the split window data and
uses the exterior-forced sealed enclosures. The source construction of dual
nonpercolation contributes its regions; the final uniqueness assembly still
explicitly depends on them.

## Unfinished square-grid tasks

No final square-grid instance is constructed. Its required inputs include
cofinal square-grid **RotationSphere** windows (not merely `CellularSphere`),
exact split-window representations from the metric dual exhaustion with the
incidence lift and edge-dependent outside endpoints, cut edges incident to a
chosen exterior face, exterior-avoiding edge coverage, and the cofinal
strict-vertex inclusion. The repository's unit-square dual-pair obstruction is
why the weaker split window is used rather than an invalid renamed global
embedding. Those problems and enhanced phase transport remain open, so no
Theorem 1.11 or planar final-class conclusion is claimed here.
