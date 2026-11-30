# A strict AG deactivation interval for left-spoke cactus bonds

Public modules: `FK.CactusLeftSpoke` and `FK.CactusLeftSpokeDevice`.

These prove a new independent-bond enhanced comparison on the explicit Husimi
triangle cactus, with an actually constructed strict interval above ordinary
criticality. They are not a source-FK or general quasi-transitive theorem.

## Genuine separated triangle devices

The pivot set is `Set.range leftSpoke`, proved disjoint from both direct and
right spokes. Every left spoke is really the third edge of its defining
three-edge triangle. The assigned `triangleDevice` contains that pivot, is a
separated device family in the repository's exact sense, and has at most three
edges. This geometry does not invoke the invalidated bounded-radius pivot
surgery and is not a renaming of the direct-bond family.

## Exact penalty and strict zero window

For `ε ≤ p`, the left-spoke-penalized effective rate is

$$
\operatorname{tri}(p)-\varepsilon p(1-p),
$$

where direct and right spokes retain rate `p`. For `0<ε<pc0`,
`strict_leftPenalty_window` chooses
`δ = min ((1/4-pc0)/2) (ε/80) > 0` and proves zero `ActualPerc`
on `[pc0,pc0+δ)`. On that interval `p(1-p)>3/20`, while the established exact
critical-failure drop is `<3ε/80<εp(1-p)`; hence the remaining failure
threshold is strictly exceeded. There is no ordinary max-rate substitution.

For `0<s≤1`, taking `ε=pc0*s/2`, the real multiplicative deactivation profile
is one-sided stochastically dominated by the additive-penalty product. The
module proves `DeactivationShift` at the exact root-based `criticalProb graph o`,
for both `RootPercolating` and global `Percolating`.

Finally, `leftSpoke_strict_window_contrast` supplies `π>pc0` such that throughout
`pc0<p<π` the homogeneous product has positive percolation while the actual
left-spoke-deactivated product has zero global percolation probability.

## Remaining scope

This is an independently derived strict phase window on one named cactus. It is
not general AG, an FK/DLR/source phase, a BBR-law identification or Theorem
1.4/1.10. The device package here is geometric; a full
`SourceEnhancementDevices` package matching the left-spoke cycle set and later
source-window analysis would be separate work.
