import FK.InfiniteOpenCircuitUniqueness
import FK.ContinuousPlane
import FK.RotationSystemDuality
import FK.SignedGridGlobalUniqueness

/-! # Planar inputs at real hollowally-local realization and discrete scopes

Finite cellular/Euler/rotation duality is proved here and stays proved.  Only
infinite cluster confinement (dual nonpercolation ⇒ primal at-most-one) is an
explicit named input.  A proper plane-dual record supplies genuine continuous
realizations of both graphs, rather than assuming any graph is planar. The
fields of `ProperPlaneDualGraph` do not by themselves encode matched-edge
embedding/face compatibility. `FK.ProperPlaneDualCounterexample` constructs a
record for which `PlanarDualTopology` fails; one must supply that named
separation property or strengthen the geometry package. -/

open Classical MeasureTheory ProbabilityTheory
open CurvatureVariance.Infra.Percolation FK.Configuration
open FK.PlaneTopology FK.PlaneTopology.Continuous
open FK.PlaneTopology.GridDualIncidence
open FK.Finite.PlaneMatroid

namespace FK.Literature

/-- A locally finite primal and locally finite face-dual graph, with actual
continuous realizations of their edges and finitely many embedded vertices in
every bounded ball.  No claim that every similar graph pair has such a
realization is built into this data structure. -/
structure ProperPlaneDualGraph (V F : Type*) where
  G : SimpleGraph V
  GD : SimpleGraph F
  edgeEquiv : G.edgeSet ≃ GD.edgeSet
  vertex : V → Plane
  faceVertex : F → Plane
  primalLocallyFinite : G.LocallyFinite
  dualLocallyFinite : GD.LocallyFinite
  primalEmbedding : OpenPathRealization G vertex
  dualEmbedding : OpenPathRealization GD faceVertex
  proper : ∀ (c : Plane) (r : ℝ), (vertex ⁻¹' Metric.ball c r).Finite

/-- **Planar/Jordan cluster separation for a genuine compatible plane pair:**
absence of an infinite dual-open component yields at most one infinite primal
component.  In this property the actual complementary dual configuration is
computed by the supplied edge equivalence, not a Boolean complement with no
plane incidence. -/
def PlanarDualTopology (D : ProperPlaneDualGraph V F) : Prop :=
  ∀ ω : D.G.edgeSet → Bool,
    Planar.NoInfiniteOpenCluster D.GD (dualConfig D.edgeEquiv ω) →
      InfiniteVolume.ConventionTransport.GlobalAtMostOne D.G ω

/-- The exact interface used by a DLR/source assembly can be chosen as a named
hypothesis on a real vertex graph and actual edge equivalence. -/
def PlanarDualNonpercolationAtMostOne
    {V : Type*} {G : SimpleGraph V} {GD : SimpleGraph V}
    (edgeEquiv : G.edgeSet ≃ GD.edgeSet) : Prop :=
  ∀ ω : G.edgeSet → Bool,
    Planar.NoInfiniteOpenCluster GD (dualConfig edgeEquiv ω) → InfiniteVolume.ConventionTransport.GlobalAtMostOne G ω

/-- Finite cellular Euler certificates are a real theorem here, not a hypothesis:
`rotation` supplies a proper two-complex and the result is built in Lean. -/
theorem finiteGraphicDual_of_rotation (P : LabelledDualPair)
    (hS : Cellular.CellularSphere P) : P.GraphicDualCertificate :=
  Cellular.LabelledDualPair.graphicDualCertificate_of_cellularSphere P hS

/-- Non-vacuity: a primitive cell/Euler case has two faces and a genuine dual. -/
theorem finiteEuler_nonvacuous_digon :
    Cellular.Examples.digonPair.GraphicDualCertificate :=
  Cellular.Examples.graphicDualCertificate_digonPair

/-- The dual-threshold criticality relation used by Theorem 1.11. Its exact
value is retained in `criticalProb`; the square-grid self-dual case is already
compatible with Kesten’s value. At quasi-transitive planar scope this remains
an external hypothesis at this phase boundary. -/
def PlanarCriticalThresholdRelation (D : ProperPlaneDualGraph V F)
    (o : V) (od : F) : Prop :=
  1 - criticalProb D.GD od ≤ criticalProb D.G o

end FK.Literature

#print axioms FK.Literature.finiteGraphicDual_of_rotation
#print axioms FK.Literature.finiteEuler_nonvacuous_digon
