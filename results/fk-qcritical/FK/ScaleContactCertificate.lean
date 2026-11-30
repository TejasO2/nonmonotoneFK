import FK.FiniteContactCertificate

/-!
# Arbitrary-scale bounded alternating arms with positive cylinders

The all-box `Robust...Arm` predicates are deliberately not used here.  We fix
one translated rectangle and ask for an arm only to its walls.  At every scale,
an explicit four-path cylinder has positive critical Bernoulli mass.  A finite
patch of the exact-one primal/dual ray belongs to the cylinder, so positivity
is compatible with a `CriticalCoexistence` witness.  This is not a positive
mass assertion for the coexistence event and not an infinite-volume arm
estimate.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.CriticalSelfDuality.ScaleContactCertificate

open FK.Configuration
open FK.BurtonKeane
open FK.BurtonKeane.SquareEncounterObstruction
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.PlanarTarget
open FK.PlaneTopology.PrimalClosedDuality
open FK.PlaneTopology.GridBoxCrossing
open FK.PlaneTopology.GridCofinalCrossing
open FK.PlaneTopology.GridDualConfigBridge
open FK.PlaneTopology.HarrisContactCollision
open FK.InfiniteClusterErgodicity
open FK.InfiniteVolume.ConventionGeometry
open FK.CriticalSelfDuality
open FK.CriticalSelfDuality.RayCoexistenceObstruction
open FK.CriticalSelfDuality.FiniteContactCertificate

noncomputable section

/-- A left arm in one specified box, rather than in every box containing its
contact. -/
def FixedLeftArm (a : GridV) (k n : ℕ) (ω : gridGraph.edgeSet → Bool)
    (u : GridV) : Prop :=
  ∃ x : GridV, x.1 = a.1 ∧ ∃ p : (OpenGraph gridGraph ω).Walk u x,
    ∀ z ∈ p.support, ShiftedBox a k n z

/-- A right arm in one specified box. -/
def FixedRightArm (a : GridV) (k n : ℕ) (ω : gridGraph.edgeSet → Bool)
    (u : GridV) : Prop :=
  ∃ x : GridV, x.1 = a.1 + (k : ℤ) + 1 ∧
    ∃ p : (OpenGraph gridGraph ω).Walk u x,
      ∀ z ∈ p.support, ShiftedBox a k n z

/-- A complementary-dual bottom arm in one specified box. -/
def FixedBottomArm (a : GridV) (k n : ℕ) (ω : gridGraph.edgeSet → Bool)
    (f : GridV) : Prop :=
  ∃ x : GridV, x.2 = a.2 - 1 ∧
    ∃ p : (OpenGraph gridDual (dualConfig gridCrossEquiv ω)).Walk f x,
      ∀ z ∈ p.support, ShiftedCellBox a k n z

/-- A complementary-dual top arm in one specified box. -/
def FixedTopArm (a : GridV) (k n : ℕ) (ω : gridGraph.edgeSet → Bool)
    (f : GridV) : Prop :=
  ∃ x : GridV, x.2 = a.2 + (n : ℤ) ∧
    ∃ p : (OpenGraph gridDual (dualConfig gridCrossEquiv ω)).Walk f x,
      ∀ z ∈ p.support, ShiftedCellBox a k n z

/-- The finite primal coordinates used by a walk. -/
def walkEdges {u v : GridV} (p : gridGraph.Walk u v) : Finset gridGraph.edgeSet :=
  p.darts.map (fun d => ⟨d.edge, d.edge_mem⟩) |>.toFinset

/-- The primal coordinates controlling a dual walk. -/
def dualWalkPrimalEdges {u v : GridV} (p : gridDual.Walk u v) :
    Finset gridGraph.edgeSet :=
  (walkEdges p).map gridCrossEquiv.symm.toEmbedding

@[simp] lemma dart_mem_walkEdges {u v : GridV} (p : gridGraph.Walk u v)
    (d : gridGraph.Dart) (hd : d ∈ p.darts) :
    (⟨d.edge, d.edge_mem⟩ : gridGraph.edgeSet) ∈ walkEdges p := by
  simp only [walkEdges, List.mem_toFinset, List.mem_map]
  exact ⟨d, hd, rfl⟩

@[simp] lemma dart_mem_dualWalkPrimalEdges {u v : GridV} (p : gridDual.Walk u v)
    (d : gridDual.Dart) (hd : d ∈ p.darts) :
    gridCrossEquiv.symm (⟨d.edge, d.edge_mem⟩ : gridDual.edgeSet) ∈
      dualWalkPrimalEdges p := by
  apply Finset.mem_map.mpr
  exact ⟨⟨d.edge, d.edge_mem⟩, dart_mem_walkEdges p d hd, rfl⟩

/-- Openness of a fixed walk depends only on its own edge coordinates. -/
lemma isOpenIn_of_agree_walkEdges {ω η : gridGraph.edgeSet → Bool}
    {u v : GridV} {p : gridGraph.Walk u v}
    (h : ∀ e ∈ walkEdges p, ω e = η e) (hη : IsOpenIn η Set.univ p) :
    IsOpenIn ω Set.univ p := by
  intro d hd
  refine ⟨Set.mem_univ _, ?_⟩
  rw [h _ (dart_mem_walkEdges p d hd)]
  exact (hη d hd).2

/-- Opening more coordinates on a fixed primal walk preserves its openness. -/
lemma isOpenIn_of_mono_walkEdges {ω η : gridGraph.edgeSet → Bool}
    {u v : GridV} {p : gridGraph.Walk u v}
    (h : ∀ e ∈ walkEdges p, η e = true → ω e = true)
    (hη : IsOpenIn η Set.univ p) : IsOpenIn ω Set.univ p := by
  intro d hd
  exact ⟨Set.mem_univ _, h _ (dart_mem_walkEdges p d hd) (hη d hd).2⟩

@[simp] lemma length_rayWalk (d : ArmDir) (u : GridV) (M : ℕ) :
    (rayWalk d u M).length = M := by
  induction M with
  | zero => rfl
  | succ M ih => simp [rayWalk, ih]

lemma walkEdges_card_le_length {u v : GridV} (p : gridGraph.Walk u v) :
    (walkEdges p).card ≤ p.length := by
  unfold walkEdges
  calc
    _ ≤ (p.darts.map
        (fun d => (⟨d.edge, d.edge_mem⟩ : gridGraph.edgeSet))).length :=
      List.toFinset_card_le _
    _ = p.length := by simp

lemma dualWalkPrimalEdges_card_le_length {u v : GridV} (p : gridDual.Walk u v) :
    (dualWalkPrimalEdges p).card ≤ p.length := by
  rw [dualWalkPrimalEdges, Finset.card_map]
  exact walkEdges_card_le_length p

/-- The corresponding coordinate-locality lemma for a complementary dual
walk. -/
lemma isOpenIn_dual_of_agree_walkEdges {ω η : gridGraph.edgeSet → Bool}
    {u v : GridV} {p : gridDual.Walk u v}
    (h : ∀ e ∈ dualWalkPrimalEdges p, ω e = η e)
    (hη : IsOpenIn (dualConfig gridCrossEquiv η) Set.univ p) :
    IsOpenIn (dualConfig gridCrossEquiv ω) Set.univ p := by
  intro d hd
  refine ⟨Set.mem_univ _, ?_⟩
  change !(ω (gridCrossEquiv.symm ⟨d.edge, d.edge_mem⟩)) = true
  rw [h _ (dart_mem_dualWalkPrimalEdges p d hd)]
  exact (hη d hd).2

/-- Radius parameter of the explicit bounded four-arm construction. -/
def scaleSide (N : ℕ) : ℕ := N + 2

/-- Lower-left corner of the explicit scale box. -/
def scaleOrigin (N : ℕ) : GridV :=
  (-(scaleSide N : ℤ), -(scaleSide N : ℤ))

/-- Width of the scale box; its right wall has coordinate `scaleSide + 2`. -/
def scaleWidth (N : ℕ) : ℕ := 2 * scaleSide N + 1

/-- Height of the scale box. -/
def scaleHeight (N : ℕ) : ℕ := 2 * scaleSide N

/-- West primal path, from `(0,0)` to the left wall. -/
def scaleWestWalk (N : ℕ) :=
  rayWalk .west (0, 0) (scaleSide N)

/-- East primal path, from `(2,0)` to the right wall. -/
def scaleEastWalk (N : ℕ) :=
  rayWalk .east (2, 0) (scaleSide N)

/-- Bottom dual path, oriented from the bottom exterior row to `(1,-1)`. -/
def scaleBottomWalk (N : ℕ) :=
  rayWalk .north (1, -(scaleSide N : ℤ) - 1) (scaleSide N)

/-- Top dual path, from `(1,0)` to the top exterior row. -/
def scaleTopWalk (N : ℕ) :=
  rayWalk .north (1, 0) (scaleSide N)

/-- Exact finite support controlling all four bounded arms. -/
def scaleArmSupport (N : ℕ) : Finset gridGraph.edgeSet :=
  walkEdges (scaleWestWalk N) ∪ walkEdges (scaleEastWalk N) ∪
    dualWalkPrimalEdges (scaleBottomWalk N) ∪ dualWalkPrimalEdges (scaleTopWalk N)

/-- The scale event: two primal and two complementary-dual arms in one box. -/
def ScaleAlternatingArms (N : ℕ) : Set (gridGraph.edgeSet → Bool) :=
  {ω | FixedLeftArm (scaleOrigin N) (scaleWidth N) (scaleHeight N) ω (0, 0) ∧
    FixedRightArm (scaleOrigin N) (scaleWidth N) (scaleHeight N) ω (2, 0) ∧
    FixedBottomArm (scaleOrigin N) (scaleWidth N) (scaleHeight N) ω (1, -1) ∧
    FixedTopArm (scaleOrigin N) (scaleWidth N) (scaleHeight N) ω (1, 0)}

lemma fixedLeftArm_scale_of_open {N : ℕ} {ω : gridGraph.edgeSet → Bool}
    (h : IsOpenIn ω Set.univ (scaleWestWalk N)) :
    FixedLeftArm (scaleOrigin N) (scaleWidth N) (scaleHeight N) ω (0, 0) := by
  obtain ⟨p, hp⟩ :=
    DisjointTrifurcationClumps.exists_openGraph_walk_of_isOpenIn _ h
  refine ⟨rayPoint .west (0, 0) (scaleSide N), ?_, p, ?_⟩
  · simp [scaleOrigin, rayPoint_eq, displacement]
  · intro z hz
    rw [hp] at hz
    obtain ⟨i, hi, rfl⟩ := mem_support_rayWalk.mp hz
    simp only [ShiftedBox, inBox, Prod.sub_def, scaleOrigin, scaleWidth,
      scaleHeight, scaleSide, rayPoint_eq, displacement, Prod.fst, Prod.snd] at hi ⊢
    push_cast at hi ⊢
    omega

lemma fixedRightArm_scale_of_open {N : ℕ} {ω : gridGraph.edgeSet → Bool}
    (h : IsOpenIn ω Set.univ (scaleEastWalk N)) :
    FixedRightArm (scaleOrigin N) (scaleWidth N) (scaleHeight N) ω (2, 0) := by
  obtain ⟨p, hp⟩ :=
    DisjointTrifurcationClumps.exists_openGraph_walk_of_isOpenIn _ h
  refine ⟨rayPoint .east (2, 0) (scaleSide N), ?_, p, ?_⟩
  · simp [scaleOrigin, scaleWidth, rayPoint_eq, displacement]
    push_cast
    ring
  · intro z hz
    rw [hp] at hz
    obtain ⟨i, hi, rfl⟩ := mem_support_rayWalk.mp hz
    simp only [ShiftedBox, inBox, Prod.sub_def, scaleOrigin, scaleWidth,
      scaleHeight, scaleSide, rayPoint_eq, displacement, Prod.fst, Prod.snd] at hi ⊢
    push_cast at hi ⊢
    omega

lemma fixedBottomArm_scale_of_open {N : ℕ} {ω : gridGraph.edgeSet → Bool}
    (h : IsOpenIn (dualConfig gridCrossEquiv ω) Set.univ (scaleBottomWalk N)) :
    FixedBottomArm (scaleOrigin N) (scaleWidth N) (scaleHeight N) ω (1, -1) := by
  obtain ⟨p, hp⟩ :=
    DisjointTrifurcationClumps.exists_openGraph_walk_of_isOpenIn _ h
  have hend : rayPoint .north (1, -(scaleSide N : ℤ) - 1) (scaleSide N) =
      (1, -1) := by
    simp [rayPoint_eq, displacement]
    ring
  refine ⟨(1, -(scaleSide N : ℤ) - 1), ?_, (p.copy rfl hend).reverse, ?_⟩
  · simp [scaleOrigin]
  · intro z hz
    have hz' : z ∈ p.support := by
      simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse,
        SimpleGraph.Walk.support_copy] using hz
    rw [hp] at hz'
    obtain ⟨i, hi, rfl⟩ := mem_support_rayWalk.mp hz'
    simp only [ShiftedCellBox, inCellBox, Prod.sub_def, scaleOrigin, scaleWidth,
      scaleHeight, scaleSide, rayPoint_eq, displacement, Prod.fst, Prod.snd] at hi ⊢
    push_cast at hi ⊢
    omega

lemma fixedTopArm_scale_of_open {N : ℕ} {ω : gridGraph.edgeSet → Bool}
    (h : IsOpenIn (dualConfig gridCrossEquiv ω) Set.univ (scaleTopWalk N)) :
    FixedTopArm (scaleOrigin N) (scaleWidth N) (scaleHeight N) ω (1, 0) := by
  obtain ⟨p, hp⟩ :=
    DisjointTrifurcationClumps.exists_openGraph_walk_of_isOpenIn _ h
  refine ⟨rayPoint .north (1, 0) (scaleSide N), ?_, p, ?_⟩
  · simp [scaleOrigin, scaleHeight, rayPoint_eq, displacement]
    ring
  · intro z hz
    rw [hp] at hz
    obtain ⟨i, hi, rfl⟩ := mem_support_rayWalk.mp hz
    simp only [ShiftedCellBox, inCellBox, Prod.sub_def, scaleOrigin, scaleWidth,
      scaleHeight, scaleSide, rayPoint_eq, displacement, Prod.fst, Prod.snd] at hi ⊢
    push_cast at hi ⊢
    omega

/-- The two horizontal bonds filling the gap between the split primal rays. -/
def gapEdges : Finset gridGraph.edgeSet := {staircaseEdge 0, staircaseEdge 1}

/-- Crossing a positive-axis bond gives the vertical dual edge immediately
below it. -/
lemma gridCrossEquiv_staircaseEdge (k : ℕ) :
    gridCrossEquiv (staircaseEdge k) =
      (⟨s(((k : ℤ), -1), ((k : ℤ), 0)),
        gridAdj_snd_add (k : ℤ) (-1)⟩ : gridDual.edgeSet) := by
  apply Subtype.ext
  change (crossEdge (staircaseEdge k)).val = s(((k : ℤ), -1), ((k : ℤ), 0))
  rw [staircaseEdge, crossEdge_horiz_bond]
  norm_num

/-- If a northward path avoids one of the two rows `-1` and `0` throughout,
none of its darts crosses a horizontal axis bond. -/
lemma uncross_ne_staircase_of_rayWalk_north_avoid
    {b : GridV} {M : ℕ} {r : ℤ} (hr : r = -1 ∨ r = 0)
    (havoid : ∀ z ∈ (rayWalk .north b M).support, z.2 ≠ r)
    {d : gridDual.Dart} (hd : d ∈ (rayWalk .north b M).darts) (k : ℕ) :
    gridCrossEquiv.symm (⟨d.edge, d.edge_mem⟩ : gridDual.edgeSet) ≠
      staircaseEdge k := by
  intro he
  have hc := congrArg gridCrossEquiv he
  simp only [Equiv.apply_symm_apply, gridCrossEquiv_staircaseEdge] at hc
  have hpair : s(d.fst, d.snd) = s(((k : ℤ), -1), ((k : ℤ), 0)) :=
    congrArg Subtype.val hc
  have hf := (rayWalk .north b M).dart_fst_mem_support_of_mem_darts hd
  have hs := (rayWalk .north b M).dart_snd_mem_support_of_mem_darts hd
  rcases Sym2.eq_iff.mp hpair with h | h
  · rcases hr with rfl | rfl
    · exact havoid d.fst hf (congrArg Prod.snd h.1)
    · exact havoid d.snd hs (congrArg Prod.snd h.2)
  · rcases hr with rfl | rfl
    · exact havoid d.snd hs (congrArg Prod.snd h.2)
    · exact havoid d.fst hf (congrArg Prod.snd h.1)

lemma uncross_ne_staircase_of_mem_top {N : ℕ} {e : gridGraph.edgeSet}
    (he : e ∈ dualWalkPrimalEdges (scaleTopWalk N)) (k : ℕ) :
    e ≠ staircaseEdge k := by
  rw [dualWalkPrimalEdges, Finset.mem_map] at he
  obtain ⟨f, hf, rfl⟩ := he
  rw [walkEdges, List.mem_toFinset, List.mem_map] at hf
  obtain ⟨d, hd, rfl⟩ := hf
  apply uncross_ne_staircase_of_rayWalk_north_avoid (r := -1) (Or.inl rfl) _ hd k
  intro z hz
  obtain ⟨i, hi, rfl⟩ := mem_support_rayWalk.mp hz
  simp [rayPoint_eq, displacement]

lemma uncross_ne_staircase_of_mem_bottom {N : ℕ} {e : gridGraph.edgeSet}
    (he : e ∈ dualWalkPrimalEdges (scaleBottomWalk N)) (k : ℕ) :
    e ≠ staircaseEdge k := by
  rw [dualWalkPrimalEdges, Finset.mem_map] at he
  obtain ⟨f, hf, rfl⟩ := he
  rw [walkEdges, List.mem_toFinset, List.mem_map] at hf
  obtain ⟨d, hd, rfl⟩ := hf
  apply uncross_ne_staircase_of_rayWalk_north_avoid (r := 0) (Or.inr rfl) _ hd k
  intro z hz
  obtain ⟨i, hi, rfl⟩ := mem_support_rayWalk.mp hz
  simp only [scaleBottomWalk, rayPoint_eq, displacement, Prod.snd] at hi ⊢
  push_cast at hi ⊢
  unfold scaleSide at hi ⊢
  omega

lemma not_mem_gapEdges_of_mem_top {N : ℕ} {e : gridGraph.edgeSet}
    (he : e ∈ dualWalkPrimalEdges (scaleTopWalk N)) : e ∉ gapEdges := by
  simp only [gapEdges, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨uncross_ne_staircase_of_mem_top he 0,
    uncross_ne_staircase_of_mem_top he 1⟩

lemma not_mem_gapEdges_of_mem_bottom {N : ℕ} {e : gridGraph.edgeSet}
    (he : e ∈ dualWalkPrimalEdges (scaleBottomWalk N)) : e ∉ gapEdges := by
  simp only [gapEdges, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨uncross_ne_staircase_of_mem_bottom he 0,
    uncross_ne_staircase_of_mem_bottom he 1⟩

/-- The split-ray patch on exactly the coordinates of the four finite paths. -/
def scaleSplitPatch (N : ℕ) : PatchIndex gridGraph.edgeSet :=
  ⟨scaleArmSupport N, fun e => splitRayConfig e.1⟩

/-- A finite cylinder contained in the scale event. -/
def scaleSplitCylinder (N : ℕ) : Set (gridGraph.edgeSet → Bool) :=
  patchEvent (scaleSplitPatch N)

lemma eq_splitRay_of_mem_scaleSplitCylinder {N : ℕ}
    {ω : gridGraph.edgeSet → Bool} (hω : ω ∈ scaleSplitCylinder N)
    {e : gridGraph.edgeSet} (he : e ∈ scaleArmSupport N) :
    ω e = splitRayConfig e := by
  unfold scaleSplitCylinder patchEvent at hω
  rw [mem_patternEvent] at hω
  have h := hω e he
  simpa [patchedRay, Function.updateFinset, scaleSplitPatch, he] using h

/-- Every configuration in the explicit finite cylinder has all four arms in
its scale box. -/
theorem scaleSplitCylinder_subset_scaleAlternatingArms (N : ℕ) :
    scaleSplitCylinder N ⊆ ScaleAlternatingArms N := by
  intro ω hω
  have hagree : ∀ {e : gridGraph.edgeSet}, e ∈ scaleArmSupport N →
      ω e = splitRayConfig e := fun he => eq_splitRay_of_mem_scaleSplitCylinder hω he
  have west : IsOpenIn ω Set.univ (scaleWestWalk N) := by
    apply isOpenIn_of_agree_walkEdges (η := splitRayConfig) ?_
      (by simpa [scaleWestWalk] using
        (isOpenIn_splitRayConfig_west (scaleSide N)))
    intro e he
    apply hagree
    simp [scaleArmSupport, he]
  have east : IsOpenIn ω Set.univ (scaleEastWalk N) := by
    apply isOpenIn_of_agree_walkEdges (η := splitRayConfig) ?_
      (by simpa [scaleEastWalk] using
        (isOpenIn_splitRayConfig_east (scaleSide N)))
    intro e he
    apply hagree
    simp [scaleArmSupport, he]
  have bottom : IsOpenIn (dualConfig gridCrossEquiv ω) Set.univ
      (scaleBottomWalk N) := by
    apply isOpenIn_dual_of_agree_walkEdges (η := splitRayConfig) ?_
      (by simpa [scaleBottomWalk] using
        (isOpenIn_splitRayConfig_dualNorth
          (1, -(scaleSide N : ℤ) - 1) rfl (scaleSide N)))
    intro e he
    apply hagree
    simp [scaleArmSupport, he]
  have top : IsOpenIn (dualConfig gridCrossEquiv ω) Set.univ
      (scaleTopWalk N) := by
    apply isOpenIn_dual_of_agree_walkEdges (η := splitRayConfig) ?_
      (by simpa [scaleTopWalk] using
        (isOpenIn_splitRayConfig_dualNorth (1, 0) rfl (scaleSide N)))
    intro e he
    apply hagree
    simp [scaleArmSupport, he]
  exact ⟨fixedLeftArm_scale_of_open west, fixedRightArm_scale_of_open east,
    fixedBottomArm_scale_of_open bottom, fixedTopArm_scale_of_open top⟩

/-- Exact critical mass of the controlling finite cylinder. -/
theorem measure_scaleSplitCylinder_half (N : ℕ) :
    percolation gridGraph half (scaleSplitCylinder N) =
      (ENNReal.ofReal (1 / 2 : ℝ)) ^ (scaleArmSupport N).card := by
  exact measure_patchEvent_half (scaleSplitPatch N)

/-- A uniform-in-geometry (though exponentially scale-decreasing) explicit
lower bound for the one-box four-arm event. -/
theorem measure_scaleAlternatingArms_half_ge (N : ℕ) :
    (ENNReal.ofReal (1 / 2 : ℝ)) ^ (scaleArmSupport N).card ≤
      percolation gridGraph half (ScaleAlternatingArms N) := by
  rw [← measure_scaleSplitCylinder_half]
  exact measure_mono (scaleSplitCylinder_subset_scaleAlternatingArms N)

/-- In particular the one-box four-arm event has positive mass at every scale. -/
theorem measure_scaleAlternatingArms_half_pos (N : ℕ) :
    0 < percolation gridGraph half (ScaleAlternatingArms N) := by
  exact (measure_patchEvent_half_pos (scaleSplitPatch N)).trans_le
    (measure_mono (scaleSplitCylinder_subset_scaleAlternatingArms N))

/-- The scale event simultaneously has positive critical mass and contains an
exact-one primal/dual configuration.  The second clause is existential; it
does not assign positive mass to `CriticalCoexistence`. -/
theorem positive_scaleAlternatingArms_with_criticalCoexistence_witness (N : ℕ) :
    0 < percolation gridGraph half (ScaleAlternatingArms N) ∧
      ∃ ω ∈ ScaleAlternatingArms N, CriticalCoexistence ω := by
  refine ⟨measure_scaleAlternatingArms_half_pos N,
    patchedRay (scaleSplitPatch N), ?_, criticalCoexistence_update_rayConfig _⟩
  exact scaleSplitCylinder_subset_scaleAlternatingArms N
    (patchedRay_mem_patchEvent (scaleSplitPatch N))

/-- Finite support of the patch that also joins the two primal contacts to the
positive horizontal ray. -/
def scaleContactSupport (N : ℕ) : Finset gridGraph.edgeSet :=
  gapEdges ∪ scaleArmSupport N

/-- The strengthened pattern: force both gap bonds open and otherwise use the
split-ray values on the arm support. -/
def scaleContactPatch (N : ℕ) : PatchIndex gridGraph.edgeSet :=
  ⟨scaleContactSupport N, fun e =>
    if e.1 ∈ gapEdges then true else splitRayConfig e.1⟩

def scaleContactCylinder (N : ℕ) : Set (gridGraph.edgeSet → Bool) :=
  patchEvent (scaleContactPatch N)

/-- The particular finite modification of the exact-one ray used below. -/
def scaleContactWitness (N : ℕ) : gridGraph.edgeSet → Bool :=
  patchedRay (scaleContactPatch N)

lemma eq_contactPattern_of_mem_contactSupport {N : ℕ}
    {ω : gridGraph.edgeSet → Bool} (hω : ω ∈ scaleContactCylinder N)
    {e : gridGraph.edgeSet} (he : e ∈ scaleContactSupport N) :
    ω e = if e ∈ gapEdges then true else splitRayConfig e := by
  unfold scaleContactCylinder patchEvent at hω
  rw [mem_patternEvent] at hω
  have h := hω e he
  simpa [patchedRay, Function.updateFinset, scaleContactPatch, he] using h

lemma eq_contactPattern_of_mem_scaleContactCylinder {N : ℕ}
    {ω : gridGraph.edgeSet → Bool} (hω : ω ∈ scaleContactCylinder N)
    {e : gridGraph.edgeSet} (he : e ∈ scaleArmSupport N) :
    ω e = if e ∈ gapEdges then true else splitRayConfig e := by
  exact eq_contactPattern_of_mem_contactSupport hω
    (Finset.mem_union_right _ he)

/-- The strengthened finite cylinder is contained in the same one-box arm
event. -/
theorem scaleContactCylinder_subset_scaleAlternatingArms (N : ℕ) :
    scaleContactCylinder N ⊆ ScaleAlternatingArms N := by
  intro ω hω
  have hagree : ∀ {e : gridGraph.edgeSet}, e ∈ scaleArmSupport N →
      ω e = if e ∈ gapEdges then true else splitRayConfig e :=
    fun he => eq_contactPattern_of_mem_scaleContactCylinder hω he
  have west : IsOpenIn ω Set.univ (scaleWestWalk N) := by
    apply isOpenIn_of_mono_walkEdges (η := splitRayConfig) ?_
      (by simpa [scaleWestWalk] using
        (isOpenIn_splitRayConfig_west (scaleSide N)))
    intro e he hopen
    rw [hagree (by simp [scaleArmSupport, he])]
    by_cases hg : e ∈ gapEdges <;> simp [hg, hopen]
  have east : IsOpenIn ω Set.univ (scaleEastWalk N) := by
    apply isOpenIn_of_mono_walkEdges (η := splitRayConfig) ?_
      (by simpa [scaleEastWalk] using
        (isOpenIn_splitRayConfig_east (scaleSide N)))
    intro e he hopen
    rw [hagree (by simp [scaleArmSupport, he])]
    by_cases hg : e ∈ gapEdges <;> simp [hg, hopen]
  have bottom : IsOpenIn (dualConfig gridCrossEquiv ω) Set.univ
      (scaleBottomWalk N) := by
    apply isOpenIn_dual_of_agree_walkEdges (η := splitRayConfig) ?_
      (by simpa [scaleBottomWalk] using
        (isOpenIn_splitRayConfig_dualNorth
          (1, -(scaleSide N : ℤ) - 1) rfl (scaleSide N)))
    intro e he
    rw [hagree (by simp [scaleArmSupport, he])]
    simp [not_mem_gapEdges_of_mem_bottom he]
  have top : IsOpenIn (dualConfig gridCrossEquiv ω) Set.univ
      (scaleTopWalk N) := by
    apply isOpenIn_dual_of_agree_walkEdges (η := splitRayConfig) ?_
      (by simpa [scaleTopWalk] using
        (isOpenIn_splitRayConfig_dualNorth (1, 0) rfl (scaleSide N)))
    intro e he
    rw [hagree (by simp [scaleArmSupport, he])]
    simp [not_mem_gapEdges_of_mem_top he]
  exact ⟨fixedLeftArm_scale_of_open west, fixedRightArm_scale_of_open east,
    fixedBottomArm_scale_of_open bottom, fixedTopArm_scale_of_open top⟩

theorem measure_scaleContactCylinder_half (N : ℕ) :
    percolation gridGraph half (scaleContactCylinder N) =
      (ENNReal.ofReal (1 / 2 : ℝ)) ^ (scaleContactSupport N).card := by
  exact measure_patchEvent_half (scaleContactPatch N)

lemma scaleContactWitness_mem_scaleContactCylinder (N : ℕ) :
    scaleContactWitness N ∈ scaleContactCylinder N := by
  exact patchedRay_mem_patchEvent (scaleContactPatch N)

theorem scaleContactWitness_mem_scaleAlternatingArms (N : ℕ) :
    scaleContactWitness N ∈ ScaleAlternatingArms N := by
  exact scaleContactCylinder_subset_scaleAlternatingArms N
    (scaleContactWitness_mem_scaleContactCylinder N)

theorem criticalCoexistence_scaleContactWitness (N : ℕ) :
    CriticalCoexistence (scaleContactWitness N) := by
  exact criticalCoexistence_update_rayConfig (scaleContactPatch N)

/-- A horizontal bond off row zero is not one of the positive-axis bonds. -/
lemma crossedHorizontal_ne_staircase_of_ne_zero {x y : ℤ} (hy : y ≠ 0) (k : ℕ) :
    crossedHorizontal x y ≠ staircaseEdge k := by
  intro h
  have hv := congrArg Subtype.val h
  change s((x, y), (x + 1, y)) = s(((k : ℤ), 0), ((k : ℤ) + 1, 0)) at hv
  rcases Sym2.eq_iff.mp hv with h | h
  · exact hy (congrArg Prod.snd h.1)
  · exact hy (congrArg Prod.snd h.2)

/-- Every positive-axis bond beyond the two gap coordinates is open in the
split-ray configuration. -/
lemma splitRayConfig_staircaseEdge_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    splitRayConfig (staircaseEdge k) = true := by
  rw [rayEdge_endpoints]
  change splitRayPair s(rayVertex k, rayVertex (k + 1)) = true
  simp only [splitRayPair, Sym2.lift_mk]
  apply decide_eq_true
  unfold splitRayCondition
  refine ⟨?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;>
    simp [rayVertex, rayVertex_succ] <;> omega

/-- The strengthened witness has the entire positive horizontal ray open. -/
lemma scaleContactWitness_staircaseEdge (N : ℕ) (k : ℕ) :
    scaleContactWitness N (staircaseEdge k) = true := by
  by_cases hk : 2 ≤ k
  · by_cases he : staircaseEdge k ∈ scaleContactSupport N
    · rw [eq_contactPattern_of_mem_contactSupport
        (scaleContactWitness_mem_scaleContactCylinder N) he]
      by_cases hg : staircaseEdge k ∈ gapEdges
      · simp [hg]
      · simp [hg, splitRayConfig_staircaseEdge_of_two_le hk]
    · have he' : staircaseEdge k ∉ (scaleContactPatch N).1 := by
        simpa only [scaleContactPatch] using he
      have hval : scaleContactWitness N (staircaseEdge k) =
          rayConfig (staircaseEdge k) := by
        simp [scaleContactWitness, patchedRay, Function.updateFinset, he']
      rw [hval]
      exact (rayConfig_eq_true_iff _).mpr ⟨k, rfl⟩
  · have hk01 : k = 0 ∨ k = 1 := by omega
    have hg : staircaseEdge k ∈ gapEdges := by
      rcases hk01 with rfl | rfl <;> simp [gapEdges]
    have he : staircaseEdge k ∈ scaleContactSupport N :=
      Finset.mem_union_left _ hg
    rw [eq_contactPattern_of_mem_contactSupport
      (scaleContactWitness_mem_scaleContactCylinder N) he]
    simp [hg]

/-- Every positive-ray vertex is connected to the origin in the strengthened
witness. -/
lemma openConnected_scaleContactWitness_zero_rayVertex (N : ℕ) (k : ℕ) :
    OpenConnected gridGraph (scaleContactWitness N) Set.univ
      ((0, 0) : GridV) (rayVertex k) := by
  induction k with
  | zero => exact OpenConnected.refl _ _ _
  | succ k ih =>
      have hopen := scaleContactWitness_staircaseEdge N k
      rw [rayEdge_endpoints] at hopen
      exact ih.trans (OpenConnected.of_adj (by
        rw [rayVertex, rayVertex_succ]
        exact gridAdj_fst_add (k : ℤ) 0) (Set.mem_univ _) hopen)

/-- Both primal contacts of the scale construction belong to its infinite
cluster, not just to finite arm segments. -/
theorem primalInfiniteContacts_scaleContactWitness (N : ℕ) :
    ExteriorInfiniteCluster gridGraph (scaleContactWitness N) Set.univ (0, 0) ∧
    ExteriorInfiniteCluster gridGraph (scaleContactWitness N) Set.univ (2, 0) := by
  have hrange : Set.range rayVertex ⊆
      {y | OpenConnected gridGraph (scaleContactWitness N) Set.univ (0, 0) y} := by
    rintro y ⟨k, rfl⟩
    exact openConnected_scaleContactWitness_zero_rayVertex N k
  have hzero : ExteriorInfiniteCluster gridGraph (scaleContactWitness N)
      Set.univ (0, 0) :=
    (Set.infinite_range_of_injective rayVertex_injective).mono hrange
  refine ⟨hzero, ?_⟩
  apply (Set.infinite_range_of_injective rayVertex_injective).mono
  rintro y ⟨k, rfl⟩
  exact (openConnected_symm (openConnected_scaleContactWitness_zero_rayVertex N 2)).trans
    (openConnected_scaleContactWitness_zero_rayVertex N k)

/-- The vertical dual bond on column one above integer row `n`. -/
def dualOneVertical (n : ℤ) : gridDual.edgeSet :=
  ⟨s((1, n), (1, n + 1)), gridAdj_snd_add 1 n⟩

lemma gridCrossEquiv_symm_dualOneVertical (n : ℤ) :
    gridCrossEquiv.symm (dualOneVertical n) = crossedHorizontal 1 (n + 1) := by
  simpa [dualOneVertical, crossedHorizontal] using uncross_dualVert 1 n

lemma dualConfig_apply_dualOneVertical (ω : gridGraph.edgeSet → Bool) (n : ℤ) :
    dualConfig gridCrossEquiv ω (dualOneVertical n) =
      !(ω (crossedHorizontal 1 (n + 1))) := by
  simp only [dualConfig, gridCrossEquiv_symm_dualOneVertical]

/-- All horizontal bonds between columns one and two are closed in the
split-ray configuration. -/
lemma splitRayConfig_crossedHorizontal_one (y : ℤ) :
    splitRayConfig (crossedHorizontal 1 y) = false := by
  let n : ℤ := y - 1
  have hc : CellClosedAdj splitRayConfig (1, n) (1, n + 1) :=
    cellClosedAdj_splitRay_north rfl rfl (Or.inl rfl)
  have hd : dualConfig gridCrossEquiv splitRayConfig (dualOneVertical n) = true :=
    (cellClosedAdj_iff_dualConfig (ω := splitRayConfig)
      (gridAdj_snd_add 1 n)).mp hc
  rw [dualConfig_apply_dualOneVertical, Bool.not_eq_true_eq_eq_false] at hd
  simpa [n] using hd

/-- At column one, precisely the slit between rows `-1` and `0` is excluded;
every other vertical dual bond is open in the strengthened witness. -/
theorem scaleContactWitness_dualOneVertical (N : ℕ) {n : ℤ} (hn : n ≠ -1) :
    dualConfig gridCrossEquiv (scaleContactWitness N) (dualOneVertical n) = true := by
  rw [dualConfig_apply_dualOneVertical]
  let e : gridGraph.edgeSet := crossedHorizontal 1 (n + 1)
  by_cases he : e ∈ scaleContactSupport N
  · have hval := eq_contactPattern_of_mem_contactSupport
      (scaleContactWitness_mem_scaleContactCylinder N) he
    have hg : e ∉ gapEdges := by
      simp only [gapEdges, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨crossedHorizontal_ne_staircase_of_ne_zero (by omega) 0,
        crossedHorizontal_ne_staircase_of_ne_zero (by omega) 1⟩
    have hs : splitRayConfig e = false :=
      splitRayConfig_crossedHorizontal_one (n + 1)
    rw [hval]
    simp [hg, hs]
  · have he' : e ∉ (scaleContactPatch N).1 := by
      simpa only [scaleContactPatch] using he
    have hval : scaleContactWitness N e = rayConfig e := by
      simp [scaleContactWitness, patchedRay, Function.updateFinset, he']
    rw [hval]
    have hd := dual_vert_open_of_ne (c := 1) (n := n) hn
    have hd' : dualConfig gridCrossEquiv rayConfig (dualOneVertical n) = true := by
      simpa only [dualOneVertical] using hd
    rw [dualConfig_apply_dualOneVertical] at hd'
    exact hd'

/-- The north dual ray from `(1,0)` is open in the strengthened witness. -/
lemma openConnected_scaleContactWitness_topTail (N : ℕ) (k : ℕ) :
    OpenConnected gridDual (dualConfig gridCrossEquiv (scaleContactWitness N))
      Set.univ (1, 0) (1, (k : ℤ)) := by
  apply col_open_of_le_on_interval (m := 1) (a := 0) (b := (k : ℤ)) (by positivity)
  intro n hn hntop
  exact scaleContactWitness_dualOneVertical N (by omega)

/-- The south dual ray from `(1,-1)` is open in the strengthened witness. -/
lemma openConnected_scaleContactWitness_bottomTail (N : ℕ) (k : ℕ) :
    OpenConnected gridDual (dualConfig gridCrossEquiv (scaleContactWitness N))
      Set.univ (1, -1) (1, -(k : ℤ) - 1) := by
  apply openConnected_symm
  apply col_open_of_le_on_interval (m := 1)
    (a := -(k : ℤ) - 1) (b := -1) (by omega)
  intro n hn hnminus
  exact scaleContactWitness_dualOneVertical N (by omega)

/-- Both complementary-dual contacts also belong to infinite clusters. -/
theorem dualInfiniteContacts_scaleContactWitness (N : ℕ) :
    ExteriorInfiniteCluster gridDual (dualConfig gridCrossEquiv (scaleContactWitness N))
        Set.univ (1, -1) ∧
    ExteriorInfiniteCluster gridDual (dualConfig gridCrossEquiv (scaleContactWitness N))
        Set.univ (1, 0) := by
  have htopinj : Function.Injective (fun k : ℕ => ((1, (k : ℤ)) : GridV)) := by
    intro a b h
    have h' := congrArg Prod.snd h
    change (a : ℤ) = (b : ℤ) at h'
    exact_mod_cast h'
  have hbotinj : Function.Injective
      (fun k : ℕ => ((1, -(k : ℤ) - 1) : GridV)) := by
    intro a b h
    have h' := congrArg Prod.snd h
    change -(a : ℤ) - 1 = -(b : ℤ) - 1 at h'
    have hab : (a : ℤ) = (b : ℤ) := by omega
    exact_mod_cast hab
  constructor
  · apply (Set.infinite_range_of_injective hbotinj).mono
    rintro y ⟨k, rfl⟩
    exact openConnected_scaleContactWitness_bottomTail N k
  · apply (Set.infinite_range_of_injective htopinj).mono
    rintro y ⟨k, rfl⟩
    exact openConnected_scaleContactWitness_topTail N k

/-- At every scale, the positive one-box arm event contains a configuration
satisfying exact-one primal/dual coexistence and having all four infinite
contacts used by the global collision theorem.  Only the bounded arms, not
robust all-box arms, are asserted. -/
theorem positive_scaleAlternatingArms_with_infiniteContact_coexistence_witness
    (N : ℕ) :
    0 < percolation gridGraph half (ScaleAlternatingArms N) ∧
      ∃ ω, ω ∈ ScaleAlternatingArms N ∧ CriticalCoexistence ω ∧
        ExteriorInfiniteCluster gridGraph ω Set.univ (0, 0) ∧
        ExteriorInfiniteCluster gridGraph ω Set.univ (2, 0) ∧
        ExteriorInfiniteCluster gridDual (dualConfig gridCrossEquiv ω) Set.univ (1, -1) ∧
        ExteriorInfiniteCluster gridDual (dualConfig gridCrossEquiv ω) Set.univ (1, 0) := by
  refine ⟨measure_scaleAlternatingArms_half_pos N, scaleContactWitness N,
    scaleContactWitness_mem_scaleAlternatingArms N,
    criticalCoexistence_scaleContactWitness N,
    (primalInfiniteContacts_scaleContactWitness N).1,
    (primalInfiniteContacts_scaleContactWitness N).2,
    (dualInfiniteContacts_scaleContactWitness N).1,
    (dualInfiniteContacts_scaleContactWitness N).2⟩

/-- At most four length-`scaleSide` paths control the four arms. -/
lemma scaleArmSupport_card_le (N : ℕ) :
    (scaleArmSupport N).card ≤ 4 * scaleSide N := by
  have hw := walkEdges_card_le_length (scaleWestWalk N)
  have he := walkEdges_card_le_length (scaleEastWalk N)
  have hb := dualWalkPrimalEdges_card_le_length (scaleBottomWalk N)
  have ht := dualWalkPrimalEdges_card_le_length (scaleTopWalk N)
  have hu := Finset.card_union_le
    (walkEdges (scaleWestWalk N) ∪ walkEdges (scaleEastWalk N) ∪
      dualWalkPrimalEdges (scaleBottomWalk N))
    (dualWalkPrimalEdges (scaleTopWalk N))
  have hu' := Finset.card_union_le
    (walkEdges (scaleWestWalk N) ∪ walkEdges (scaleEastWalk N))
    (dualWalkPrimalEdges (scaleBottomWalk N))
  have hu'' := Finset.card_union_le (walkEdges (scaleWestWalk N))
    (walkEdges (scaleEastWalk N))
  simp only [scaleArmSupport, scaleWestWalk, scaleEastWalk, scaleBottomWalk, scaleTopWalk]
  simp only [scaleWestWalk, scaleEastWalk, scaleBottomWalk, scaleTopWalk,
    length_rayWalk] at hw he hb ht hu hu' hu''
  omega

lemma gapEdges_card_le : gapEdges.card ≤ 2 := by
  unfold gapEdges
  exact (Finset.card_insert_le _ _).trans (by simp)

/-- Including the two gap bonds adds at most two coordinates. -/
lemma scaleContactSupport_card_le (N : ℕ) :
    (scaleContactSupport N).card ≤ 4 * scaleSide N + 2 := by
  have hu := Finset.card_union_le gapEdges (scaleArmSupport N)
  have ha := scaleArmSupport_card_le N
  have hg := gapEdges_card_le
  simp only [scaleContactSupport]
  omega

/-- The strengthened cylinder gives the displayed explicit, exponentially
scale-decreasing positive lower bound for the one-box four-arm event. -/
theorem measure_scaleAlternatingArms_half_ge_explicit (N : ℕ) :
    (ENNReal.ofReal (1 / 2 : ℝ)) ^ (4 * scaleSide N + 2) ≤
      percolation gridGraph half (ScaleAlternatingArms N) := by
  calc
    (ENNReal.ofReal (1 / 2 : ℝ)) ^ (4 * scaleSide N + 2) ≤
        (ENNReal.ofReal (1 / 2 : ℝ)) ^ (scaleContactSupport N).card :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (scaleContactSupport_card_le N)
    _ = percolation gridGraph half (scaleContactCylinder N) :=
      (measure_scaleContactCylinder_half N).symm
    _ ≤ percolation gridGraph half (ScaleAlternatingArms N) :=
      measure_mono (scaleContactCylinder_subset_scaleAlternatingArms N)

end

end FK.CriticalSelfDuality.ScaleContactCertificate

#print axioms FK.CriticalSelfDuality.ScaleContactCertificate.scaleContactCylinder_subset_scaleAlternatingArms
#print axioms FK.CriticalSelfDuality.ScaleContactCertificate.measure_scaleContactCylinder_half
#print axioms FK.CriticalSelfDuality.ScaleContactCertificate.scaleContactWitness_dualOneVertical
#print axioms FK.CriticalSelfDuality.ScaleContactCertificate.primalInfiniteContacts_scaleContactWitness
#print axioms FK.CriticalSelfDuality.ScaleContactCertificate.dualInfiniteContacts_scaleContactWitness
#print axioms FK.CriticalSelfDuality.ScaleContactCertificate.positive_scaleAlternatingArms_with_infiniteContact_coexistence_witness
#print axioms FK.CriticalSelfDuality.ScaleContactCertificate.measure_scaleAlternatingArms_half_ge_explicit
