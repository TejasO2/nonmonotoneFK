# Actual deactivation shift on the explicit triangle cactus

Public module: `FK.CactusDeactivationShift`, namespace `FK.CactusDeactivation`.

This package proves a genuine `DeactivationShift` for the explicit Husimi
triangle cactus. It uses the model's exact effective two-rate branching
recursion, not bounded-radius pivot surgery and not a newly assumed local-map
interface.

## Exact ordinary critical value

`actualLaw_eq_bernoulliProduct` identifies the cactus law with the independent
bond law used by the AG interface, and `actualPerc_eq_hasInfiniteCluster`
identifies its actual percolation event. The theorem
`criticalProb_graph_eq_pc0` proves that the repository's root-based
`criticalProb graph o` is exactly the cactus value `pc0` for every root `o`.
Both inequalities are enforced by comparing the exact homogeneous criticality
theorem with the repository's ordinary subcritical/supercritical baselines.

## Deactivation via an explicit penalty majorant

Let `S = Set.range baseEdge` consist of the direct cactus bonds. For
`ε = pc0*s/2` and `pc0 ≤ b`, the profile comparison
`deactProfile_le_penaltyProfile` gives, on direct bonds,

$$
b(1-s) \le b-\epsilon,
$$

while both spoke-bond types are unchanged. The hypothesis `pc0 ≤ b` is exactly
what makes this comparison valid; it is not asserted for arbitrary rates.

The established `strict_direct_penalty_window` gives zero global percolation for
a positive-width interval of the penalty model above `pc0`. Independent-product
domination transports that zero to the deactivation profile. The shared theorem
`cactus_deactivationShift_of_subset_actualPerc` therefore applies to every
measurable upper event contained in actual percolation.

Specializations prove both:

- `cactus_root_deactivationShift`, for `RootPercolating graph o` at the actual
  `criticalProb graph o`;
- `cactus_percolating_deactivationShift`, for global `Percolating graph`.

The thinned coordinate family is exactly `Set.range baseEdge` in both cases.

## Scope and what remains

This is a complete mechanism on the explicit Husimi triangle cactus, not a
general quasi-transitive AG theorem. It does not construct `R`, `candidate`, `T`
for the general ArmMassLimit local-pivot theorem, and does not use the refuted
cactus bounded-radius pivot surgery.

No `SourceEnhancementDevices` package with
`D.Scycle = Set.range baseEdge` is constructed here. Consequently this theorem
alone does not instantiate the source weak-limit window or root-uniform source
assembly. No source-FK phase, uniqueness, lower window or Theorem 1.4/1.10/1.11
is claimed by that module alone. The subsequent
[matched cactus source devices](CACTUS-SOURCE-DEVICES.md) now construct the
actual package and prove direct-bond compatibility; source weak-limit and
general essential-enhancement work remain separate tasks.
