import FK.HarrisContactCollision
import FK.RayCoexistenceObstruction

/-!
# Positive finite-patch cylinders with a coexistence witness

At the self-dual parameter, an arbitrary Boolean pattern on a finite set of
square-lattice bonds has exact Bernoulli mass `2 ^ (-card)`.  The positive-ray
configuration, patched on precisely those coordinates, belongs to that
cylinder and still has exactly one infinite primal cluster and exactly one
infinite complementary-dual cluster.

The two assertions are deliberately not combined into positive mass for the
coexistence event.  Exterior coordinates are unconstrained in the cylinder,
and no robust-arm or nonpercolation claim is made.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.CriticalSelfDuality.FiniteContactCertificate

open FK.Configuration
open FK.BurtonKeane
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.PlanarTarget
open FK.PlaneTopology.StaircaseConnected
open FK.PlaneTopology.PrimalClosedDuality
open FK.PlaneTopology.HarrisContactCollision
open FK.InfiniteClusterErgodicity
open FK.CriticalSelfDuality
open FK.CriticalSelfDuality.RayCoexistenceObstruction

noncomputable section

/-- The cylinder of configurations agreeing with `b` on every coordinate of
the finite set `F`. -/
def patternEvent {E : Type*} (F : Finset E) (b : E → Bool) : Set (E → Bool) :=
  Set.pi (F : Set E) (fun e => {b e})

@[simp] lemma mem_patternEvent {E : Type*} {F : Finset E} {b ω : E → Bool} :
    ω ∈ patternEvent F b ↔ ∀ e ∈ F, ω e = b e := by
  simp [patternEvent]

/-- Exact product formula for an arbitrary open/closed finite pattern at the
self-dual parameter. -/
theorem measure_patternEvent_half {E : Type*} (F : Finset E) (b : E → Bool) :
    CurvatureVariance.Infra.Percolation.bernoulliProduct E half (patternEvent F b) =
      (ENNReal.ofReal (1 / 2 : ℝ)) ^ F.card := by
  classical
  unfold patternEvent CurvatureVariance.Infra.Percolation.bernoulliProduct
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  calc
    (∏ e ∈ F, bernoulliMeasure true false half {b e}) =
        ∏ _e ∈ F, ENNReal.ofReal (1 / 2 : ℝ) := by
      apply Finset.prod_congr rfl
      intro e _he
      cases h : b e with
      | false =>
          rw [bernoulliMeasure_false]
          norm_num [half, unitInterval.coe_symm_eq]
      | true =>
          rw [bernoulliMeasure_true]
          norm_num [half]
    _ = (ENNReal.ofReal (1 / 2 : ℝ)) ^ F.card := by simp

/-- The configuration obtained by imposing an arbitrary finite Boolean patch
on the positive-ray configuration. -/
def patchedRay (j : PatchIndex gridGraph.edgeSet) : gridGraph.edgeSet → Bool :=
  Function.updateFinset rayConfig j.1 j.2

/-- The finite cylinder determined by a patch of the positive-ray
configuration. -/
def patchEvent (j : PatchIndex gridGraph.edgeSet) : Set (gridGraph.edgeSet → Bool) :=
  patternEvent j.1 (patchedRay j)

@[simp] lemma patchedRay_mem_patchEvent (j : PatchIndex gridGraph.edgeSet) :
    patchedRay j ∈ patchEvent j := by
  unfold patchEvent
  rw [mem_patternEvent]
  intro e he
  simp [patchedRay, Function.updateFinset, he]

/-- Every finite patched-ray cylinder has its expected positive critical
Bernoulli mass, including patches containing closed coordinates. -/
theorem measure_patchEvent_half (j : PatchIndex gridGraph.edgeSet) :
    percolation gridGraph half (patchEvent j) =
      (ENNReal.ofReal (1 / 2 : ℝ)) ^ j.1.card := by
  exact measure_patternEvent_half j.1 (patchedRay j)

theorem measure_patchEvent_half_pos (j : PatchIndex gridGraph.edgeSet) :
    0 < percolation gridGraph half (patchEvent j) := by
  rw [measure_patchEvent_half]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))

/-- The cylinder has positive mass and contains an exact-one primal/dual
coexistence configuration.  This is a nonvacuity statement, not a claim that
the whole cylinder, or a positive-measure subset identified here, coexists. -/
theorem positive_patchEvent_with_criticalCoexistence_witness
    (j : PatchIndex gridGraph.edgeSet) :
    0 < percolation gridGraph half (patchEvent j) ∧
      ∃ ω ∈ patchEvent j, CriticalCoexistence ω := by
  refine ⟨measure_patchEvent_half_pos j, patchedRay j,
    patchedRay_mem_patchEvent j, ?_⟩
  exact criticalCoexistence_update_rayConfig j

/-- A single open step of the positive horizontal ray, in the actual induced
open graph of an arbitrary configuration satisfying that edge condition. -/
def openRayStep (ω : gridGraph.edgeSet → Bool) (k : ℕ)
    (hk : ω (staircaseEdge k) = true) :
    (OpenGraph gridGraph ω).Walk (rayVertex k) (rayVertex (k + 1)) := by
  have hadj : gridGraph.Adj (rayVertex k) (rayVertex (k + 1)) := by
    rw [rayVertex, rayVertex_succ]
    exact gridAdj_fst_add (k : ℤ) 0
  have he : (⟨s(rayVertex k, rayVertex (k + 1)), hadj⟩ : gridGraph.edgeSet) =
      staircaseEdge k := (rayEdge_endpoints k).symm
  apply SimpleGraph.Walk.cons
    ((openGraph_adj_iff gridGraph ω _ _).mpr ⟨hadj, ?_⟩)
    SimpleGraph.Walk.nil
  change ω (⟨s(rayVertex k, rayVertex (k + 1)), hadj⟩ : gridGraph.edgeSet) = true
  rwa [he]

@[simp] lemma support_openRayStep (ω : gridGraph.edgeSet → Bool) (k : ℕ)
    (hk : ω (staircaseEdge k) = true) :
    (openRayStep ω k hk).support = [rayVertex k, rayVertex (k + 1)] := by
  simp [openRayStep]

/-- The three-open-bond cylinder used for a finite primal
left-arm/connector/right-arm certificate. -/
def threeEdgeOpenEvent : Set (gridGraph.edgeSet → Bool) :=
  patternEvent {staircaseEdge 0, staircaseEdge 1, staircaseEdge 2} (fun _ => true)

lemma staircaseEdge_zero_ne_one : staircaseEdge 0 ≠ staircaseEdge 1 := by
  intro h
  have := staircaseEdge_injective h
  omega

lemma staircaseEdge_zero_ne_two : staircaseEdge 0 ≠ staircaseEdge 2 := by
  intro h
  have := staircaseEdge_injective h
  omega

lemma staircaseEdge_one_ne_two : staircaseEdge 1 ≠ staircaseEdge 2 := by
  intro h
  have := staircaseEdge_injective h
  omega

/-- The finite geometric cylinder has mass exactly `1/8` at criticality. -/
theorem measure_threeEdgeOpenEvent_half :
    percolation gridGraph half threeEdgeOpenEvent = 1 / 8 := by
  rw [threeEdgeOpenEvent, measure_patternEvent_half]
  have hcard : ({staircaseEdge 0, staircaseEdge 1, staircaseEdge 2} :
      Finset gridGraph.edgeSet).card = 3 := by
    simp [staircaseEdge_zero_ne_one, staircaseEdge_zero_ne_two,
      staircaseEdge_one_ne_two]
  rw [hcard]
  calc
    (ENNReal.ofReal (1 / 2 : ℝ)) ^ 3 = ENNReal.ofReal ((1 / 2 : ℝ) ^ 3) :=
      (ENNReal.ofReal_pow (by norm_num) 3).symm
    _ = ENNReal.ofReal (1 / 8 : ℝ) := by norm_num
    _ = 1 / 8 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]
      norm_num

lemma open_threeEdgeOpenEvent {ω : gridGraph.edgeSet → Bool}
    (hω : ω ∈ threeEdgeOpenEvent) (k : ℕ) (hk : k ∈ ({0, 1, 2} : Finset ℕ)) :
    ω (staircaseEdge k) = true := by
  apply (mem_patternEvent.mp hω) (staircaseEdge k)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl <;> simp

/-- Every configuration in the mass-`1/8` cylinder has a genuine primal
alternating-contact package in `[0,3] × [0,0]`, with nonempty left arm,
connector, and right arm. -/
theorem primalAlternatingContact_of_threeEdgeOpenEvent
    {ω : gridGraph.edgeSet → Bool} (hω : ω ∈ threeEdgeOpenEvent) :
    PrimalAlternatingContact ω 2 0
      (rayVertex 0) (rayVertex 1) (rayVertex 2) (rayVertex 3) := by
  have h0 : ω (staircaseEdge 0) = true :=
    open_threeEdgeOpenEvent hω 0 (by simp)
  have h1 : ω (staircaseEdge 1) = true :=
    open_threeEdgeOpenEvent hω 1 (by simp)
  have h2 : ω (staircaseEdge 2) = true :=
    open_threeEdgeOpenEvent hω 2 (by simp)
  refine ⟨openRayStep ω 0 h0, openRayStep ω 1 h1, openRayStep ω 2 h2,
    by simp [rayVertex], by simp [rayVertex], ?_, ?_, ?_⟩ <;>
    · intro z hz
      simp only [support_openRayStep, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl <;>
        norm_num [inBox, rayVertex, rayVertex_succ]

/-- The original positive-ray configuration belongs to the geometric cylinder. -/
lemma rayConfig_mem_threeEdgeOpenEvent : rayConfig ∈ threeEdgeOpenEvent := by
  apply mem_patternEvent.mpr
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact (rayConfig_eq_true_iff _).mpr ⟨0, rfl⟩
  · exact (rayConfig_eq_true_iff _).mpr ⟨1, rfl⟩
  · exact (rayConfig_eq_true_iff _).mpr ⟨2, rfl⟩

/-- Positive critical probability of a bounded primal contact configuration,
together with an exact-one primal/dual coexistence witness in the same finite
cylinder.  The coexistence assertion is existential only. -/
theorem positive_bounded_primalContact_with_criticalCoexistence_witness :
    0 < percolation gridGraph half threeEdgeOpenEvent ∧
      (∀ ω ∈ threeEdgeOpenEvent,
        PrimalAlternatingContact ω 2 0
          (rayVertex 0) (rayVertex 1) (rayVertex 2) (rayVertex 3)) ∧
      ∃ ω ∈ threeEdgeOpenEvent, CriticalCoexistence ω := by
  refine ⟨?_, fun ω hω => primalAlternatingContact_of_threeEdgeOpenEvent hω,
    rayConfig, rayConfig_mem_threeEdgeOpenEvent, criticalCoexistence_rayConfig⟩
  rw [measure_threeEdgeOpenEvent_half]
  norm_num

open FK.PlaneTopology.GridBoxCrossing
open FK.PlaneTopology.GridCofinalCrossing
open FK.PlaneTopology.GridDualConfigBridge

/-- The horizontal primal bond from `(x,y)` to `(x+1,y)`. -/
def crossedHorizontal (x y : ℤ) : gridGraph.edgeSet :=
  ⟨s((x, y), (x + 1, y)), gridAdj_fst_add x y⟩

/-- A northward dual step whose crossed horizontal primal bond is closed. -/
def openDualNorthStep (ω : gridGraph.edgeSet → Bool) (x y : ℤ)
    (hclosed : ω (crossedHorizontal x (y + 1)) = false) :
    (OpenGraph gridDual (dualConfig gridCrossEquiv ω)).Walk
      ((x, y) : GridV) ((x, y + 1) : GridV) := by
  have hadj : gridGraph.Adj ((x, y) : GridV) ((x, y + 1) : GridV) :=
    gridAdj_snd_add x y
  have hbond : gridGraph.Adj ((x, y + 1) : GridV) ((x + 1, y + 1) : GridV) :=
    gridAdj_fst_add x (y + 1)
  have hc : CellClosedAdj ω ((x, y) : GridV) ((x, y + 1) : GridV) := by
    refine Or.inr ⟨rfl, Or.inl rfl, ?_⟩
    have hb := (bondClosed_iff hbond).mpr hclosed
    simpa using hb
  exact SimpleGraph.Walk.cons
    ((openGraph_adj_iff gridDual (dualConfig gridCrossEquiv ω) _ _).mpr
      ⟨hadj, (cellClosedAdj_iff_dualConfig hadj).mp hc⟩)
    SimpleGraph.Walk.nil

@[simp] lemma support_openDualNorthStep (ω : gridGraph.edgeSet → Bool) (x y : ℤ)
    (hclosed : ω (crossedHorizontal x (y + 1)) = false) :
    (openDualNorthStep ω x y hclosed).support = [(x, y), (x, y + 1)] := by
  simp [openDualNorthStep]

lemma crossedHorizontal_left_injective : Function.Injective (crossedHorizontal (-1)) := by
  intro a b h
  have hs := congrArg Subtype.val h
  change s(((-1 : ℤ), a), ((-1 : ℤ) + 1, a)) =
    s(((-1 : ℤ), b), ((-1 : ℤ) + 1, b)) at hs
  rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [Prod.mk.injEq] at h1 h2 <;> omega

lemma crossedHorizontal_left_ne_staircase (y : ℤ) (k : ℕ) :
    crossedHorizontal (-1) y ≠ staircaseEdge k := by
  intro h
  have hs := congrArg Subtype.val h
  change s(((-1 : ℤ), y), ((-1 : ℤ) + 1, y)) =
    s(((k : ℤ), 0), ((k : ℤ) + 1, 0)) at hs
  rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [Prod.mk.injEq] at h1 h2 <;> omega

/-- The three positive coordinates for the primal package. -/
def eastContactEdges : Finset gridGraph.edgeSet :=
  {staircaseEdge 0, staircaseEdge 1, staircaseEdge 2}

/-- The three closed crossed bonds for the dual package. -/
def westContactEdges : Finset gridGraph.edgeSet :=
  ({-1, 0, 1} : Finset ℤ).image (crossedHorizontal (-1))

lemma eastContactEdges_card : eastContactEdges.card = 3 := by
  simp [eastContactEdges, staircaseEdge_zero_ne_one, staircaseEdge_zero_ne_two,
    staircaseEdge_one_ne_two]

lemma westContactEdges_card : westContactEdges.card = 3 := by
  rw [westContactEdges, Finset.card_image_of_injective _ crossedHorizontal_left_injective]
  norm_num

lemma disjoint_eastContactEdges_westContactEdges :
    Disjoint eastContactEdges westContactEdges := by
  rw [Finset.disjoint_left]
  intro e he hw
  rw [westContactEdges] at hw
  obtain ⟨y, _hy, rfl⟩ := Finset.mem_image.mp hw
  simp only [eastContactEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with h | h | h
  · exact crossedHorizontal_left_ne_staircase y 0 h
  · exact crossedHorizontal_left_ne_staircase y 1 h
  · exact crossedHorizontal_left_ne_staircase y 2 h

/-- Six Boolean coordinates: three open positive-ray bonds and three closed
left-hand crossed bonds. -/
def mixedContactEdges : Finset gridGraph.edgeSet :=
  eastContactEdges ∪ westContactEdges

lemma mixedContactEdges_card : mixedContactEdges.card = 6 := by
  rw [mixedContactEdges,
    Finset.card_union_of_disjoint disjoint_eastContactEdges_westContactEdges,
    eastContactEdges_card, westContactEdges_card]

/-- The pattern is open precisely on the three primal-ray coordinates. -/
def mixedContactPattern (e : gridGraph.edgeSet) : Bool :=
  if e ∈ eastContactEdges then true else false

/-- The common finite cylinder forcing both bounded primal and dual contact
packages. -/
def mixedContactEvent : Set (gridGraph.edgeSet → Bool) :=
  patternEvent mixedContactEdges mixedContactPattern

lemma mem_mixedContactEdges_of_east {e : gridGraph.edgeSet}
    (he : e ∈ eastContactEdges) : e ∈ mixedContactEdges := by
  exact Finset.mem_union.mpr (Or.inl he)

lemma mem_mixedContactEdges_of_west {e : gridGraph.edgeSet}
    (he : e ∈ westContactEdges) : e ∈ mixedContactEdges := by
  exact Finset.mem_union.mpr (Or.inr he)

lemma open_of_mem_mixedContactEvent {ω : gridGraph.edgeSet → Bool}
    (hω : ω ∈ mixedContactEvent) {k : ℕ} (hk : k ∈ ({0, 1, 2} : Finset ℕ)) :
    ω (staircaseEdge k) = true := by
  have he : staircaseEdge k ∈ eastContactEdges := by
    simp only [eastContactEdges, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> simp
  have hval := (mem_patternEvent.mp hω) (staircaseEdge k)
    (mem_mixedContactEdges_of_east he)
  simpa [mixedContactPattern, he] using hval

lemma closed_of_mem_mixedContactEvent {ω : gridGraph.edgeSet → Bool}
    (hω : ω ∈ mixedContactEvent) {y : ℤ} (hy : y ∈ ({-1, 0, 1} : Finset ℤ)) :
    ω (crossedHorizontal (-1) y) = false := by
  have hw : crossedHorizontal (-1) y ∈ westContactEdges := by
    rw [westContactEdges]
    exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
  have hval := (mem_patternEvent.mp hω) (crossedHorizontal (-1) y)
    (mem_mixedContactEdges_of_west hw)
  have hne : crossedHorizontal (-1) y ∉ eastContactEdges := by
    intro he
    exact Finset.disjoint_left.mp disjoint_eastContactEdges_westContactEdges he hw
  simpa [mixedContactPattern, hne] using hval

/-- The exact mass of the common six-coordinate primal/dual cylinder. -/
theorem measure_mixedContactEvent_half :
    percolation gridGraph half mixedContactEvent = 1 / 64 := by
  rw [mixedContactEvent, measure_patternEvent_half, mixedContactEdges_card]
  calc
    (ENNReal.ofReal (1 / 2 : ℝ)) ^ 6 = ENNReal.ofReal ((1 / 2 : ℝ) ^ 6) :=
      (ENNReal.ofReal_pow (by norm_num) 6).symm
    _ = ENNReal.ofReal (1 / 64 : ℝ) := by norm_num
    _ = 1 / 64 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 64)]
      norm_num

/-- The positive-ray configuration realizes both prescribed finite primal and
complementary-dual data and remains in the common cylinder. -/
lemma rayConfig_mem_mixedContactEvent : rayConfig ∈ mixedContactEvent := by
  apply mem_patternEvent.mpr
  intro e he
  by_cases heE : e ∈ eastContactEdges
  · simp [mixedContactPattern, heE]
    simp only [eastContactEdges, Finset.mem_insert, Finset.mem_singleton] at heE
    rcases heE with rfl | rfl | rfl
    · exact (rayConfig_eq_true_iff _).mpr ⟨0, rfl⟩
    · exact (rayConfig_eq_true_iff _).mpr ⟨1, rfl⟩
    · exact (rayConfig_eq_true_iff _).mpr ⟨2, rfl⟩
  · simp [mixedContactPattern, heE]
    have heU := he
    rw [mixedContactEdges] at heU
    have heW := (Finset.mem_union.mp heU).resolve_left heE
    rw [westContactEdges] at heW
    obtain ⟨y, _hy, rfl⟩ := Finset.mem_image.mp heW
    apply (rayConfig_eq_false_iff _).mpr
    intro k hk
    exact crossedHorizontal_left_ne_staircase y k hk

lemma mem_threeEdgeOpenEvent_of_mixedContactEvent
    {ω : gridGraph.edgeSet → Bool} (hω : ω ∈ mixedContactEvent) :
    ω ∈ threeEdgeOpenEvent := by
  apply mem_patternEvent.mpr
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact open_of_mem_mixedContactEvent hω (by simp)
  · exact open_of_mem_mixedContactEvent hω (by simp)
  · exact open_of_mem_mixedContactEvent hω (by simp)

/-- The primal package forced by the common mixed cylinder. -/
theorem primalAlternatingContact_of_mixedContactEvent
    {ω : gridGraph.edgeSet → Bool} (hω : ω ∈ mixedContactEvent) :
    PrimalAlternatingContact ω 2 0
      (rayVertex 0) (rayVertex 1) (rayVertex 2) (rayVertex 3) := by
  exact primalAlternatingContact_of_threeEdgeOpenEvent
    (mem_threeEdgeOpenEvent_of_mixedContactEvent hω)

/-- The three closed coordinates force a bottom-arm/connector/top-arm package
for the honest complementary dual in the translated box with lower-left
corner `(-2,-1)`, width parameter one, and height two. -/
theorem shiftedDualAlternatingContact_of_mixedContactEvent
    {ω : gridGraph.edgeSet → Bool} (hω : ω ∈ mixedContactEvent) :
    ShiftedDualAlternatingContact ((-2, -1) : GridV) ω 1 2
      ((-1, -2) : GridV) ((-1, -1) : GridV)
      ((-1, 0) : GridV) ((-1, 1) : GridV) := by
  have hm1 : ω (crossedHorizontal (-1) (-1)) = false :=
    closed_of_mem_mixedContactEvent hω (by norm_num)
  have h0 : ω (crossedHorizontal (-1) 0) = false :=
    closed_of_mem_mixedContactEvent hω (by norm_num)
  have h1 : ω (crossedHorizontal (-1) 1) = false :=
    closed_of_mem_mixedContactEvent hω (by norm_num)
  have hm2 : ω (crossedHorizontal (-1) ((-2 : ℤ) + 1)) = false := by
    simpa using hm1
  have hm1' : ω (crossedHorizontal (-1) ((-1 : ℤ) + 1)) = false := by
    simpa using h0
  have h0' : ω (crossedHorizontal (-1) ((0 : ℤ) + 1)) = false := by
    simpa using h1
  refine ⟨openDualNorthStep ω (-1) (-2) hm2,
    openDualNorthStep ω (-1) (-1) hm1', openDualNorthStep ω (-1) 0 h0',
    by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
    · intro z hz
      simp only [support_openDualNorthStep, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl <;>
        norm_num [ShiftedCellBox, inCellBox]

/-- **Positive-probability bounded primal/dual contact certificate.**  One
cylinder of critical mass `1/64` forces a primal alternating-contact package
in the origin box and a complementary-dual alternating-contact package in a
separate translated box on the left.  The positive-ray configuration is a
coexistence witness in this same cylinder.  The boxes are deliberately not
identified, and neither a robust all-box arm nor positive coexistence mass is
asserted. -/
theorem positive_mixed_boundedContacts_with_criticalCoexistence_witness :
    0 < percolation gridGraph half mixedContactEvent ∧
      (∀ ω ∈ mixedContactEvent,
        PrimalAlternatingContact ω 2 0
          (rayVertex 0) (rayVertex 1) (rayVertex 2) (rayVertex 3)) ∧
      (∀ ω ∈ mixedContactEvent,
        ShiftedDualAlternatingContact ((-2, -1) : GridV) ω 1 2
          ((-1, -2) : GridV) ((-1, -1) : GridV)
          ((-1, 0) : GridV) ((-1, 1) : GridV)) ∧
      ∃ ω ∈ mixedContactEvent, CriticalCoexistence ω := by
  refine ⟨?_, fun ω hω => primalAlternatingContact_of_mixedContactEvent hω,
    fun ω hω => shiftedDualAlternatingContact_of_mixedContactEvent hω,
    rayConfig, rayConfig_mem_mixedContactEvent, criticalCoexistence_rayConfig⟩
  rw [measure_mixedContactEvent_half]
  norm_num

end

end FK.CriticalSelfDuality.FiniteContactCertificate

#print axioms FK.CriticalSelfDuality.FiniteContactCertificate.measure_patternEvent_half
#print axioms FK.CriticalSelfDuality.FiniteContactCertificate.measure_patchEvent_half
#print axioms FK.CriticalSelfDuality.FiniteContactCertificate.measure_patchEvent_half_pos
#print axioms FK.CriticalSelfDuality.FiniteContactCertificate.positive_patchEvent_with_criticalCoexistence_witness
#print axioms FK.CriticalSelfDuality.FiniteContactCertificate.measure_threeEdgeOpenEvent_half
#print axioms FK.CriticalSelfDuality.FiniteContactCertificate.primalAlternatingContact_of_threeEdgeOpenEvent
#print axioms FK.CriticalSelfDuality.FiniteContactCertificate.positive_bounded_primalContact_with_criticalCoexistence_witness
#print axioms FK.CriticalSelfDuality.FiniteContactCertificate.measure_mixedContactEvent_half
#print axioms FK.CriticalSelfDuality.FiniteContactCertificate.shiftedDualAlternatingContact_of_mixedContactEvent
#print axioms FK.CriticalSelfDuality.FiniteContactCertificate.positive_mixed_boundedContacts_with_criticalCoexistence_witness
