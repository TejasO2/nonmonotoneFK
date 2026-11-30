import FK.SignedRectangleGeneral
import FK.SignedSplitAssembly

namespace FK.PlaneTopology.SignedGridGlobalUniqueness

open FK.Configuration
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence

/-- The all-rectangle signed family discharges the repaired metric assembly.
No all-rectangle geometric hypothesis remains in this theorem. -/
theorem globalAtMostOne_of_dualNonpercolation
    {ω : gridGraph.edgeSet → Bool}
    (hdual : FK.Planar.NoInfiniteOpenCluster gridDual (dualConfig gridCrossEquiv ω))
    (c : ℝ × ℝ) :
    FK.InfiniteVolume.ConventionTransport.GlobalAtMostOne gridGraph ω := by
  exact FK.PlaneTopology.SignedSplitAssembly.MetricAssembly.globalAtMostOne_of_dualNonpercolation_of_signedRectangularRotations
    hdual c SignedRectangleGeneral.sphere SignedRectangleGeneral.faceEquiv
    SignedRectangleGeneral.faceEquiv_signedDualSource
    SignedRectangleGeneral.faceEquiv_signedDualTarget

end FK.PlaneTopology.SignedGridGlobalUniqueness

#check @FK.PlaneTopology.SignedGridGlobalUniqueness.globalAtMostOne_of_dualNonpercolation
#print axioms FK.PlaneTopology.SignedGridGlobalUniqueness.globalAtMostOne_of_dualNonpercolation
