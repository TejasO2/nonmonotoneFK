import FK.SignedGridGlobalUniqueness

namespace FK.Literature

open FK.PlaneTopology GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.Configuration

/-- Square-grid Jordan separation is already proved, giving the genuine tested
base for the more general named planar topology hypothesis. -/
theorem square_planar_separation_sanity {ω : gridGraph.edgeSet → Bool} :
    Planar.NoInfiniteOpenCluster gridDual (dualConfig gridCrossEquiv ω) →
      InfiniteVolume.ConventionTransport.GlobalAtMostOne gridGraph ω :=
  fun h => PlaneTopology.SignedGridGlobalUniqueness.globalAtMostOne_of_dualNonpercolation
    h (0, 0)

end FK.Literature

#print axioms FK.Literature.square_planar_separation_sanity
