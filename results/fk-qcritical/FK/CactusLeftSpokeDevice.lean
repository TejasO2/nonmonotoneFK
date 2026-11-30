import FK.CactusGeometry

/-!
# Explicit left-spoke cycle devices on the triangle cactus

Each left spoke is assigned its defining three-edge triangle.  Its device is
separated in the exact sense of `FKLimit.IsSeparatedDeviceFamily`: the pivot is
in its own device, and the direct and right-spoke edges of that device are not
left spokes.  This is geometric input for the independent left-spoke
deactivation calculation; it is not a bounded-radius pivot-surgery argument.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Sym2 Topology Classical

namespace FK.CactusLeftSpokeDevice

open CurvatureVariance.Infra.Percolation
open Ultra V
open Ultra.TriangleCactus
open FK.EssentialEnhancement

noncomputable section

/-- The left spoke is the third, reversed, edge of its defining triangle. -/
lemma leftSpoke_mem_triangle_edges (e : G.edgeSet) :
    (leftSpoke e : Sym2 Vertex) ∈ (triangle e).edges := by
  have hval : (leftSpoke e : Sym2 Vertex) =
      s(Sum.inr e, Sum.inl (e : Sym2 V).out.1) :=
    Sym2.eq_swap
  rw [hval]
  simp [triangle, SimpleGraph.Walk.edges_cons]

lemma triangleDevice_leftSpoke (e : G.edgeSet) :
    triangleDevice (leftSpoke e) = FK.QuasiTransitive.walkDevice (triangle e) := by
  rw [triangleDevice, bondEquiv_symm_leftSpoke]

lemma leftSpoke_mem_triangleDevice (e : G.edgeSet) :
    leftSpoke e ∈ triangleDevice (leftSpoke e) := by
  rw [triangleDevice_leftSpoke, FK.QuasiTransitive.mem_walkDevice]
  exact leftSpoke_mem_triangle_edges e

/-- A genuine separated family of three-edge cycle devices pivoting on the
left spokes, rather than on the direct bonds used previously. -/
theorem leftSpoke_separatedDevices :
    FKLimit.IsSeparatedDeviceFamily (Set.range leftSpoke) triangleDevice := by
  intro f hf
  obtain ⟨e, rfl⟩ := hf
  constructor
  · exact leftSpoke_mem_triangleDevice e
  · intro g hg hgne hgrange
    obtain ⟨e', rfl⟩ := hgrange
    rw [triangleDevice_leftSpoke, FK.QuasiTransitive.mem_walkDevice] at hg
    simp only [triangle, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_cons, List.not_mem_nil] at hg
    rcases hg with hbase | hright | hleft | hfalse
    · apply baseEdge_ne_leftSpoke e e'
      apply Subtype.ext
      exact hbase.symm
    · apply leftSpoke_ne_rightSpoke e' e
      apply Subtype.ext
      exact hright.trans (Sym2.eq_swap :
        s(Sum.inl (e : Sym2 V).out.2, Sum.inr e) =
          s(Sum.inr e, Sum.inl (e : Sym2 V).out.2))
    · apply hgne
      apply Subtype.ext
      exact hleft.trans (Sym2.eq_swap :
        s(Sum.inr e, Sum.inl (e : Sym2 V).out.1) =
          s(Sum.inl (e : Sym2 V).out.1, Sum.inr e))
    · exact hfalse.elim

/-- The new pivot family is distinct from both previously named cactus edge
families; it is not a renaming of the direct-bond device. -/
theorem leftSpoke_range_disjoint_baseEdge_rightSpoke :
    Disjoint (Set.range leftSpoke) (Set.range baseEdge) ∧
      Disjoint (Set.range leftSpoke) (Set.range rightSpoke) := by
  constructor
  · rw [Set.disjoint_left]
    rintro f ⟨e, rfl⟩ ⟨e', he'f⟩
    exact baseEdge_ne_leftSpoke e' e he'f
  · rw [Set.disjoint_left]
    rintro f ⟨e, rfl⟩ ⟨e', he'f⟩
    exact leftSpoke_ne_rightSpoke e e' he'f.symm

lemma card_triangleDevice_leftSpoke (e : G.edgeSet) :
    (triangleDevice (leftSpoke e)).card ≤ 3 := by
  rw [triangleDevice_leftSpoke]
  exact (FK.QuasiTransitive.card_walkDevice_le_length (triangle e)).trans_eq
    (triangle_length e)

/-- Concise geometric package: every left-spoke pivot has a three-edge cycle
containing it, the devices are separated, and their size is at most three. -/
theorem leftSpoke_cycle_device_package :
    FKLimit.IsSeparatedDeviceFamily (Set.range leftSpoke) triangleDevice ∧
      (∀ e : G.edgeSet, (triangle e).IsCycle ∧ (triangle e).length = 3 ∧
        (leftSpoke e : Sym2 Vertex) ∈ (triangle e).edges) ∧
      (∀ e : G.edgeSet, (triangleDevice (leftSpoke e)).card ≤ 3) := by
  exact ⟨leftSpoke_separatedDevices,
    fun e => ⟨triangle_isCycle e, triangle_length e, leftSpoke_mem_triangle_edges e⟩,
    card_triangleDevice_leftSpoke⟩

end

end FK.CactusLeftSpokeDevice

#check @FK.CactusLeftSpokeDevice.leftSpoke_mem_triangle_edges
#check @FK.CactusLeftSpokeDevice.triangleDevice_leftSpoke
#check @FK.CactusLeftSpokeDevice.leftSpoke_separatedDevices
#check @FK.CactusLeftSpokeDevice.leftSpoke_range_disjoint_baseEdge_rightSpoke
#check @FK.CactusLeftSpokeDevice.card_triangleDevice_leftSpoke
#check @FK.CactusLeftSpokeDevice.leftSpoke_cycle_device_package

#print axioms FK.CactusLeftSpokeDevice.leftSpoke_mem_triangle_edges
#print axioms FK.CactusLeftSpokeDevice.triangleDevice_leftSpoke
#print axioms FK.CactusLeftSpokeDevice.leftSpoke_mem_triangleDevice
#print axioms FK.CactusLeftSpokeDevice.leftSpoke_separatedDevices
#print axioms FK.CactusLeftSpokeDevice.leftSpoke_range_disjoint_baseEdge_rightSpoke
#print axioms FK.CactusLeftSpokeDevice.card_triangleDevice_leftSpoke
#print axioms FK.CactusLeftSpokeDevice.leftSpoke_cycle_device_package
