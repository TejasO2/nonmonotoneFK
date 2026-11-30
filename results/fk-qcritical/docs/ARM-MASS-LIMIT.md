# Decreasing arm limits and conditional fixed-root deactivation

Public module: `FK.ArmMassLimit`.

## Continuity from above and arm supports

`bernoulliProduct_tendsto_toReal_of_iInter` proves convergence of real masses
along every measurable decreasing family converging to its intersection for an
arbitrary inhomogeneous Bernoulli product on a countable coordinate type. This
is the required direction for nested arm events, unlike continuity from below.
The corollaries `mass_tendsto_of_iInter` and `incMass_tendsto_of_iInter` cover
the decrement and increment profiles.

The finite set `armSupport hG o n` consists of the metric arm's inner edges.
`armEvent_dependsOnCoordinates` proves that the actual arm event is a cylinder
on this support. The nested decrement and increment masses therefore converge
to their values on `FK.AGShift.RootPercolating G o`. The theorem
`mass_rootPercolating_eq_zero` also gives the fixed-root zero-decrement baseline
below the ordinary root critical probability, and
`isUpperSet_rootPercolating` proves monotonicity of the infinite root-cluster
event.

## What the strict-window theorems still require

`root_deactivationShift_of_arm_local_modifications` discharges the convergence
and baseline inputs of the cylinder local-modification theorem using the results
above. Its remaining parameters are genuine local maps `R`, `candidate`, `T`, a
uniform modification-cardinality bound, bounded candidate nomination, positive
coordinate-mass bounds, and the configurationwise pivotal-map property. Those
geometric objects and estimates are not constructed here. The conclusion is a
fixed-root `DeactivationShift`, not general essential enhancement or a
root-uniform phase theorem.

`sourceWeakLimit_root_eq_zero_of_deactivationShift` separately assumes an actual
`DeactivationShift` at the supplied device's `D.Scycle`. It combines that input
with the existing AG window and Proposition 4.2's real `upperLaw` domination to
obtain a positive radius at which every source weak limit at the fixed `p,q`
has zero mass for the fixed root's infinite-cluster event. It does not assume
uniqueness or nested equation (9), but it also does not prove them.

No local essentiality/rerouting construction, stationarity, general
quasi-transitive AG theorem, full enhanced FK critical window, or Theorem
1.4/1.10/1.11 is asserted. The source wrapper is useful only after its explicit
`hdeact` premise has been established.
