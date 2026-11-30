import FK.CactusGeometry
import FK.CactusDeactivationShift
import FK.SourceWindow

/-!
# Source enhancement devices on the explicit triangle cactus

The star family is the separated family obtained from the actual cactus
quasi-transitive device packing.  The cycle family is not obtained from that
generic existence theorem: it is exactly `Set.range baseEdge`, with the
explicit triangle device at every direct bond.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2

namespace Ultra.TriangleCactus

open Ultra V
open CurvatureVariance.Infra.Percolation FK.AGImplant
open FK.EssentialEnhancement

/-- A real source-device package on the Husimi triangle cactus, indexed by a
choice of tree edge used as the star-packing pivot.  Its cycle pivots are
exactly all direct bonds, and its cycle devices are the explicit triangles. -/
noncomputable def sourceDevices (e₀ : G.edgeSet) :
    FK.SourceWindow.SourceEnhancementDevices graph := by
  classical
  let h := FK.QuasiTransitive.exists_separated_star_devices graph graph_connected
    graph_quasiTransitive (Sum.inl (e₀ : Sym2 V).out.1)
    (out1_mem_base e₀) (onDoubleRay_baseEdge e₀)
  let Delta := Classical.choose h
  let Sstar := Classical.choose (Classical.choose_spec h)
  let Dstar := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  exact
    { Delta := Delta
      L := 3
      Sstar := Sstar
      Scycle := Set.range baseEdge
      Dstar := Dstar
      Dcycle := triangleDevice
      separatedStar := hspec.2.1
      separatedCycle := direct_separatedDevices
      boundedStar := hspec.2.2.1
      boundedCycle := direct_boundedDistance
      rayStar := hspec.2.2.2.1
      rayCycle := by
        intro f hf
        obtain ⟨e, rfl⟩ := hf
        exact onDoubleRay_baseEdge e
      cardStar := hspec.2.2.2.2.1
      cardCycle := by
        intro f hf
        obtain ⟨e, rfl⟩ := hf
        exact card_triangleDevice_baseEdge e
      starDevice := hspec.2.2.2.2.2
      cycleDevice := by
        intro f hf
        obtain ⟨e, rfl⟩ := hf
        refine ⟨Sum.inl (e : Sym2 V).out.1, triangle e,
          triangle_isCycle e, triangle_length e, triangleDevice_baseEdge e,
          baseEdge_mem_triangle_edges e⟩ }

@[simp] theorem sourceDevices_Scycle (e₀ : G.edgeSet) :
    (sourceDevices e₀).Scycle = Set.range baseEdge := rfl

@[simp] theorem sourceDevices_Dcycle (e₀ : G.edgeSet) :
    (sourceDevices e₀).Dcycle = triangleDevice := rfl

/-- The particular root-child tree edge used for a canonical package. -/
noncomputable def rootTreeEdge : G.edgeSet :=
  childE ⟨(V.root, spineA), Or.inl rfl⟩

/-- Canonical actual source enhancement devices on the explicit cactus. -/
noncomputable def cactusSourceDevices : FK.SourceWindow.SourceEnhancementDevices graph :=
  sourceDevices rootTreeEdge

@[simp] theorem cactusSourceDevices_Scycle :
    cactusSourceDevices.Scycle = Set.range baseEdge := rfl

@[simp] theorem cactusSourceDevices_Dcycle :
    cactusSourceDevices.Dcycle = triangleDevice := rfl

/-- In particular the matching package is nonempty without appealing to the
old generic source-device theorem whose cycle family is left unspecified. -/
theorem nonempty_cactusSourceDevices :
    Nonempty (FK.SourceWindow.SourceEnhancementDevices graph) :=
  ⟨cactusSourceDevices⟩

/-- The canonical package's cycle family is also exactly the family consumed
by the proved global cactus deactivation shift.  This is only a compatibility
statement; it does not assert a source FK weak limit or its nonpercolation. -/
theorem cactusSourceDevices_deactivationShift (o : Vertex) :
    FK.AGShift.DeactivationShift (FK.EssentialWindow.Percolating graph)
      (criticalProb graph o) cactusSourceDevices.Scycle := by
  rw [cactusSourceDevices_Scycle]
  exact FK.CactusDeactivation.cactus_percolating_deactivationShift o

#check Ultra.TriangleCactus.sourceDevices
#check Ultra.TriangleCactus.sourceDevices_Scycle
#check Ultra.TriangleCactus.sourceDevices_Dcycle
#check Ultra.TriangleCactus.rootTreeEdge
#check Ultra.TriangleCactus.cactusSourceDevices
#check Ultra.TriangleCactus.cactusSourceDevices_Scycle
#check Ultra.TriangleCactus.cactusSourceDevices_Dcycle
#check Ultra.TriangleCactus.nonempty_cactusSourceDevices
#check Ultra.TriangleCactus.cactusSourceDevices_deactivationShift
#print axioms Ultra.TriangleCactus.sourceDevices
#print axioms Ultra.TriangleCactus.sourceDevices_Scycle
#print axioms Ultra.TriangleCactus.sourceDevices_Dcycle
#print axioms Ultra.TriangleCactus.rootTreeEdge
#print axioms Ultra.TriangleCactus.cactusSourceDevices
#print axioms Ultra.TriangleCactus.cactusSourceDevices_Scycle
#print axioms Ultra.TriangleCactus.cactusSourceDevices_Dcycle
#print axioms Ultra.TriangleCactus.nonempty_cactusSourceDevices
#print axioms Ultra.TriangleCactus.cactusSourceDevices_deactivationShift

end Ultra.TriangleCactus
