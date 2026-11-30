import FK.SquareExtensionGluing

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.OrdinaryFirstCrossingExteriorCap

open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.PrimalClosedDuality
open FK.PlaneTopology.BoxSeamBridge
open FK.PlaneTopology.GridBoxCrossing
open FK.OrdinarySelfDualCrossing
open FK.OrdinaryWideCrossingSymmetry
open FK.InfiniteClusterErgodicity
open FK.OrdinaryFirstCrossingContour
open FK.OrdinaryFirstCrossingHeight
open FK.OrdinaryOverlapCrossingGluing

noncomputable section

variable {k : ℕ}

/-- The two endpoints of the top dart below an exterior cap. -/
def capLowerLeft (i : Fin (k + 1)) (r : ℕ) : GridV :=
  (((i : ℕ) : ℤ), (r : ℤ) + 1)

def capLowerRight (i : Fin (k + 1)) (r : ℕ) : GridV :=
  (((i : ℕ) : ℤ) + 1, (r : ℤ) + 1)

/-- The two new contacts one row above the original box. -/
def capUpperLeft (i : Fin (k + 1)) (r : ℕ) : GridV :=
  (((i : ℕ) : ℤ), ((r : ℤ) + 1) + 1)

def capUpperRight (i : Fin (k + 1)) (r : ℕ) : GridV :=
  (((i : ℕ) : ℤ) + 1, ((r : ℤ) + 1) + 1)

lemma capLeftGridAdj (i : Fin (k + 1)) (r : ℕ) :
    gridAdj (capLowerLeft i r) (capUpperLeft i r) := by
  left
  exact ⟨rfl, Or.inr rfl⟩

lemma capTopGridAdj (i : Fin (k + 1)) (r : ℕ) :
    gridAdj (capUpperLeft i r) (capUpperRight i r) := by
  right
  exact ⟨rfl, Or.inr rfl⟩

lemma capRightGridAdj (i : Fin (k + 1)) (r : ℕ) :
    gridAdj (capLowerRight i r) (capUpperRight i r) := by
  left
  exact ⟨rfl, Or.inr rfl⟩

/-- The three edges above the selected top dart: left riser, roof, right riser. -/
def capLeftEdge (i : Fin (k + 1)) (r : ℕ) : gridGraph.edgeSet :=
  ⟨s(capLowerLeft i r, capUpperLeft i r), capLeftGridAdj i r⟩

def capTopEdge (i : Fin (k + 1)) (r : ℕ) : gridGraph.edgeSet :=
  ⟨s(capUpperLeft i r, capUpperRight i r), capTopGridAdj i r⟩

def capRightEdge (i : Fin (k + 1)) (r : ℕ) : gridGraph.edgeSet :=
  ⟨s(capLowerRight i r, capUpperRight i r), capRightGridAdj i r⟩

/-- Both endpoints of an explicitly oriented edge in `boxEdges` lie in the box. -/
lemma inBox_of_mk_mem_boxEdges {k n : ℕ} {p q : GridV} (hadj : gridAdj p q)
    (he : (⟨s(p, q), hadj⟩ : gridGraph.edgeSet) ∈ boxEdges k n) :
    inBox k n p ∧ inBox k n q := by
  simp only [boxEdges, Finset.mem_filterMap] at he
  obtain ⟨z, hz, hze⟩ := he
  have hzg : z ∈ gridGraph.edgeSet := by
    by_contra hznot
    simp [hznot] at hze
  rw [dif_pos hzg] at hze
  have hze' : (⟨z, hzg⟩ : gridGraph.edgeSet) = ⟨s(p, q), hadj⟩ :=
    Option.some.inj hze
  have hz_eq : z = s(p, q) := congrArg Subtype.val hze'
  rw [hz_eq] at hz
  exact ⟨mem_boxVertices.mp (Finset.mk_mem_sym2_iff.mp hz).1,
    mem_boxVertices.mp (Finset.mk_mem_sym2_iff.mp hz).2⟩

lemma not_inBox_capUpperLeft (i : Fin (k + 1)) (r : ℕ) :
    ¬ inBox k (r + 1) (capUpperLeft i r) := by
  simp only [inBox, capUpperLeft]
  omega

lemma not_inBox_capUpperRight (i : Fin (k + 1)) (r : ℕ) :
    ¬ inBox k (r + 1) (capUpperRight i r) := by
  simp only [inBox, capUpperRight]
  omega

lemma capLeftEdge_not_mem_boxEdges (i : Fin (k + 1)) (r : ℕ) :
    capLeftEdge i r ∉ boxEdges k (r + 1) := by
  intro he
  exact not_inBox_capUpperLeft i r
    (inBox_of_mk_mem_boxEdges (capLeftGridAdj i r) he).2

lemma capTopEdge_not_mem_boxEdges (i : Fin (k + 1)) (r : ℕ) :
    capTopEdge i r ∉ boxEdges k (r + 1) := by
  intro he
  exact not_inBox_capUpperLeft i r
    (inBox_of_mk_mem_boxEdges (capTopGridAdj i r) he).1

lemma capRightEdge_not_mem_boxEdges (i : Fin (k + 1)) (r : ℕ) :
    capRightEdge i r ∉ boxEdges k (r + 1) := by
  intro he
  exact not_inBox_capUpperRight i r
    (inBox_of_mk_mem_boxEdges (capRightGridAdj i r) he).2

/-- The finite support of the exterior cap. -/
def capEdges (i : Fin (k + 1)) (r : ℕ) : Finset gridGraph.edgeSet :=
  {capLeftEdge i r, capTopEdge i r, capRightEdge i r}

lemma capLeftEdge_ne_capTopEdge (i : Fin (k + 1)) (r : ℕ) :
    capLeftEdge i r ≠ capTopEdge i r := by
  intro he
  have h := congrArg Subtype.val he
  simp only [capLeftEdge, capTopEdge, Sym2.eq_iff] at h
  rcases h with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;>
    have hy := congrArg Prod.snd h₁ <;>
    simp only [capLowerLeft, capUpperLeft, capUpperRight, Prod.snd] at hy <;> omega

lemma capLeftEdge_ne_capRightEdge (i : Fin (k + 1)) (r : ℕ) :
    capLeftEdge i r ≠ capRightEdge i r := by
  intro he
  have h := congrArg Subtype.val he
  simp only [capLeftEdge, capRightEdge, Sym2.eq_iff] at h
  rcases h with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;>
    have hx := congrArg Prod.fst h₁ <;>
    simp only [capLowerLeft, capUpperLeft, capLowerRight, capUpperRight, Prod.fst] at hx <;>
    omega

lemma capTopEdge_ne_capRightEdge (i : Fin (k + 1)) (r : ℕ) :
    capTopEdge i r ≠ capRightEdge i r := by
  intro he
  have h := congrArg Subtype.val he
  simp only [capTopEdge, capRightEdge, Sym2.eq_iff] at h
  rcases h with ⟨h₁, -⟩ | ⟨-, h₂⟩
  · have hy := congrArg Prod.snd h₁
    simp only [capLowerRight, capUpperLeft] at hy
    omega
  · have hy := congrArg Prod.snd h₂
    simp only [capLowerRight, capUpperRight] at hy
    omega

lemma capEdges_card (i : Fin (k + 1)) (r : ℕ) : (capEdges i r).card = 3 := by
  simp [capEdges, capLeftEdge_ne_capTopEdge, capLeftEdge_ne_capRightEdge,
    capTopEdge_ne_capRightEdge]

/-- Open precisely on the three cap coordinates, with no condition elsewhere. -/
def capCylinder (i : Fin (k + 1)) (r : ℕ) : Set (gridGraph.edgeSet → Bool) :=
  CoordinateCylinder (capEdges i r) (fun _ => true)

@[simp] lemma mem_capCylinder {i : Fin (k + 1)} {r : ℕ}
    {ω : gridGraph.edgeSet → Bool} :
    ω ∈ capCylinder i r ↔
      ω (capLeftEdge i r) = true ∧ ω (capTopEdge i r) = true ∧
        ω (capRightEdge i r) = true := by
  simp [capCylinder, capEdges]

lemma dependsOnCoordinates_capCylinder (i : Fin (k + 1)) (r : ℕ) :
    FKLimit.DependsOnCoordinates (capCylinder i r) (capEdges i r) := by
  intro ω η h
  simp only [capCylinder, mem_coordinateCylinder]
  constructor <;> intro hω e he
  · rw [← h e he]
    exact hω e he
  · rw [h e he]
    exact hω e he

lemma measurableSet_capCylinder (i : Fin (k + 1)) (r : ℕ) :
    MeasurableSet (capCylinder i r) :=
  (dependsOnCoordinates_capCylinder i r).measurableSet

/-- Every cap coordinate is outside the entire attachment-box support. -/
lemma disjoint_boxEdges_capEdges (i : Fin (k + 1)) (r : ℕ) :
    Disjoint (boxEdges k (r + 1) : Set gridGraph.edgeSet)
      (capEdges i r : Set gridGraph.edgeSet) := by
  apply Set.disjoint_left.mpr
  intro e heBox heCap
  have he : e ∈ capEdges i r := heCap
  simp only [capEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact capLeftEdge_not_mem_boxEdges i r heBox
  · exact capTopEdge_not_mem_boxEdges i r heBox
  · exact capRightEdge_not_mem_boxEdges i r heBox

/-- A finite all-open coordinate cylinder has the expected product mass. -/
theorem measure_coordinateCylinder_allTrue {E : Type*} [Countable E]
    (p : unitInterval) (S : Finset E) :
    (CurvatureVariance.Infra.Percolation.bernoulliProduct E p)
      (CoordinateCylinder S (fun _ => true)) =
        (ENNReal.ofReal (p : ℝ)) ^ S.card := by
  rw [CoordinateCylinder]
  calc
    (CurvatureVariance.Infra.Percolation.bernoulliProduct E p)
        (Set.pi (S : Set E) (fun _ => {true})) =
        ∏ _e ∈ S, bernoulliMeasure true false p {true} := by
      exact FK.Configuration.bernoulliProduct_pi _ _ _ (fun _ _ => measurableSet_singleton true)
    _ = ∏ _e ∈ S, ENNReal.ofReal (p : ℝ) := by
      apply Finset.prod_congr rfl
      intro e _he
      exact bernoulliMeasure_true _
    _ = (ENNReal.ofReal (p : ℝ)) ^ S.card := by simp

/-- The exterior cap has exact mass `p^3`, independently of the column. -/
theorem measure_capCylinder (p : unitInterval) (i : Fin (k + 1)) (r : ℕ) :
    (percolation gridGraph p) (capCylinder i r) =
      (ENNReal.ofReal (p : ℝ)) ^ 3 := by
  rw [capCylinder, measure_coordinateCylinder_allTrue, capEdges_card]

/-- A rightmost attached stratum together with its selected exterior cap. -/
def CappedAttachedStratum (i : Fin (k + 1)) (r : ℕ) :
    Set (gridGraph.edgeSet → Bool) :=
  {ω | AttachedStratum (k := k) (r := r) i ω} ∩ capCylinder i r

lemma measurableSet_cappedAttachedStratum (i : Fin (k + 1)) (r : ℕ) :
    MeasurableSet (CappedAttachedStratum i r) :=
  (measurableSet_attachedStratum i).inter (measurableSet_capCylinder i r)

/-- Actual Bernoulli product independence on every selected attachment stratum. -/
theorem measure_cappedAttachedStratum (p : unitInterval) (i : Fin (k + 1)) (r : ℕ) :
    (percolation gridGraph p) (CappedAttachedStratum i r) =
      (percolation gridGraph p) {ω | AttachedStratum (k := k) (r := r) i ω} *
        (ENNReal.ofReal (p : ℝ)) ^ 3 := by
  rw [CappedAttachedStratum,
    percolation_attachedStratum_inter_eq_mul_of_disjoint p i
      (measurableSet_capCylinder i r) (dependsOnCoordinates_capCylinder i r)
      (disjoint_boxEdges_capEdges i r),
    measure_capCylinder]

/-- Conditioning on a positive selected contour leaves cap mass exactly `p^3`. -/
theorem cond_attachedStratum_capCylinder (p : unitInterval) (i : Fin (k + 1)) (r : ℕ)
    (hA : (percolation gridGraph p) {ω | AttachedStratum (k := k) (r := r) i ω} ≠ 0) :
    (percolation gridGraph p)[capCylinder i r |
      {ω | AttachedStratum (k := k) (r := r) i ω}] =
        (ENNReal.ofReal (p : ℝ)) ^ 3 := by
  rw [cond_attachedStratum_offSupport p i hA
    (measurableSet_capCylinder i r) (dependsOnCoordinates_capCylinder i r)
    (disjoint_boxEdges_capEdges i r), measure_capCylinder]

/-- The exact capped partition of the first-height event. -/
def CappedFirstHeight (k r : ℕ) : Set (gridGraph.edgeSet → Bool) :=
  ⋃ i ∈ (Finset.univ : Finset (Fin (k + 1))), CappedAttachedStratum i r

lemma pairwiseDisjoint_cappedAttachedStratum (k r : ℕ) :
    ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint
      (fun i => CappedAttachedStratum i r) := by
  intro i _ j _ hij
  apply Set.disjoint_left.mpr
  intro ω hi hj
  apply hij
  exact attachedStratum_unique hi.1 hj.1

/-- Summing the selected columns preserves the exact factor `p^3`. -/
theorem measure_cappedFirstHeight {r : ℕ} (hr : 0 < r) (p : unitInterval) :
    (percolation gridGraph p) (CappedFirstHeight k r) =
      (percolation gridGraph p) {ω | FirstCrossingHeight ω k (r + 1)} *
        (ENNReal.ofReal (p : ℝ)) ^ 3 := by
  rw [CappedFirstHeight, measure_biUnion_finset
    (pairwiseDisjoint_cappedAttachedStratum k r)
    (fun i _ => measurableSet_cappedAttachedStratum i r)]
  simp_rw [measure_cappedAttachedStratum]
  rw [← Finset.sum_mul, ← measure_firstHeight_eq_sum_attachedStratum hr]

lemma cappedFirstHeight_subset_firstHeight {r : ℕ} :
    CappedFirstHeight k r ⊆ {ω | FirstCrossingHeight ω k (r + 1)} := by
  intro ω hω
  obtain ⟨i, hω⟩ := Set.mem_iUnion.mp hω
  obtain ⟨-, hω⟩ := Set.mem_iUnion.mp hω
  exact hω.1.1

/-- The cap is also independent of the whole first-height event: conditioning
on a positive first-height event gives exactly `p^3`. -/
theorem cond_firstHeight_cappedFirstHeight {r : ℕ} (hr : 0 < r) (p : unitInterval)
    (hF : (percolation gridGraph p) {ω | FirstCrossingHeight ω k (r + 1)} ≠ 0) :
    (percolation gridGraph p)[CappedFirstHeight k r |
      {ω | FirstCrossingHeight ω k (r + 1)}] = (ENNReal.ofReal (p : ℝ)) ^ 3 := by
  rw [ProbabilityTheory.cond_apply (measurableSet_firstCrossingHeight k (r + 1)),
    Set.inter_eq_right.mpr cappedFirstHeight_subset_firstHeight,
    measure_cappedFirstHeight hr]
  calc
    ((percolation gridGraph p) {ω | FirstCrossingHeight ω k (r + 1)})⁻¹ *
        ((percolation gridGraph p) {ω | FirstCrossingHeight ω k (r + 1)} *
          (ENNReal.ofReal (p : ℝ)) ^ 3) =
      (ENNReal.ofReal (p : ℝ)) ^ 3 *
        (((percolation gridGraph p) {ω | FirstCrossingHeight ω k (r + 1)})⁻¹ *
          (percolation gridGraph p) {ω | FirstCrossingHeight ω k (r + 1)}) := by
        ac_rfl
    _ = (ENNReal.ofReal (p : ℝ)) ^ 3 := by
      rw [ENNReal.inv_mul_cancel hF (measure_ne_top _ _), mul_one]

/-- The column condition on an attached contour identifies its top dart,
up to orientation, with the base of the corresponding cap. -/
theorem topDart_endpoints_eq_cap {ω : gridGraph.edgeSet → Bool} {r : ℕ}
    (A : FirstHeightAttachment ω k r) {i : Fin (k + 1)}
    (hi : A.dualEnd.1.1 = ((i : ℕ) : ℤ)) :
    (A.topDart.fst.1 = capLowerLeft i r ∧ A.topDart.snd.1 = capLowerRight i r) ∨
      (A.topDart.fst.1 = capLowerRight i r ∧ A.topDart.snd.1 = capLowerLeft i r) := by
  have hmin : min A.topDart.fst.1.1 A.topDart.snd.1.1 = ((i : ℕ) : ℤ) := by
    have h := congrArg (fun z : GridV => z.1) A.dualEnd_eq
    exact h.symm.trans hi
  have hfrow : A.topDart.fst.1.2 = (r : ℤ) + 1 := A.topDart_cut.1
  have hgrow : A.topDart.snd.1.2 = (r : ℤ) + 1 := A.topDart_cut.2.1
  have hadj : gridAdj A.topDart.fst.1 A.topDart.snd.1 := A.topDart.adj.1
  have hcols : A.topDart.fst.1.1 = A.topDart.snd.1.1 + 1 ∨
      A.topDart.snd.1.1 = A.topDart.fst.1.1 + 1 := by
    rcases hadj with ⟨hc, hy | hy⟩ | ⟨hc, hx | hx⟩ <;> omega
  rcases hcols with hcol | hcol
  · right
    constructor
    · apply Prod.ext
      · change A.topDart.fst.1.1 = ((i : ℕ) : ℤ) + 1
        omega
      · exact hfrow
    · apply Prod.ext
      · change A.topDart.snd.1.1 = ((i : ℕ) : ℤ)
        omega
      · exact hgrow
  · left
    constructor
    · apply Prod.ext
      · change A.topDart.fst.1.1 = ((i : ℕ) : ℤ)
        omega
      · exact hfrow
    · apply Prod.ext
      · change A.topDart.snd.1.1 = ((i : ℕ) : ℤ) + 1
        omega
      · exact hgrow

/-- The three open cap edges give a length-three path between the two base
contacts in the actual infinite open subgraph. -/
theorem exists_cap_detour {ω : gridGraph.edgeSet → Bool} {i : Fin (k + 1)} {r : ℕ}
    (hω : ω ∈ capCylinder i r) :
    ∃ w : (openGraph gridGraph (openSet ω)).Walk
      (capLowerLeft i r) (capLowerRight i r), w.length = 3 := by
  have hc : ω (capLeftEdge i r) = true ∧ ω (capTopEdge i r) = true ∧
      ω (capRightEdge i r) = true := mem_capCylinder.mp hω
  have hL : (openGraph gridGraph (openSet ω)).Adj
      (capLowerLeft i r) (capUpperLeft i r) := by
    apply (openGraph_adj_iff gridGraph ω _ _).mpr
    exact ⟨capLeftGridAdj i r, hc.1⟩
  have hT : (openGraph gridGraph (openSet ω)).Adj
      (capUpperLeft i r) (capUpperRight i r) := by
    apply (openGraph_adj_iff gridGraph ω _ _).mpr
    exact ⟨capTopGridAdj i r, hc.2.1⟩
  have hR : (openGraph gridGraph (openSet ω)).Adj
      (capLowerRight i r) (capUpperRight i r) := by
    apply (openGraph_adj_iff gridGraph ω _ _).mpr
    exact ⟨capRightGridAdj i r, hc.2.2⟩
  let w : (openGraph gridGraph (openSet ω)).Walk
      (capLowerLeft i r) (capLowerRight i r) :=
    SimpleGraph.Walk.cons hL
      (SimpleGraph.Walk.cons hT (SimpleGraph.Walk.cons hR.symm SimpleGraph.Walk.nil))
  exact ⟨w, rfl⟩

/-- The attachment's top dart is an open edge in the infinite open subgraph. -/
theorem topDart_openGraph_adj {ω : gridGraph.edgeSet → Bool} {r : ℕ}
    (A : FirstHeightAttachment ω k r) :
    (openGraph gridGraph (openSet ω)).Adj A.topDart.fst.1 A.topDart.snd.1 := by
  apply (openGraph_adj_iff gridGraph ω _ _).mpr
  exact A.topDart.adj

/-- Deterministic join: an attached top dart and its exterior cap form a closed
length-four walk. No probabilistic selection is used in this configurationwise
statement. -/
theorem exists_closed_cap_walk {ω : gridGraph.edgeSet → Bool} {r : ℕ}
    (A : FirstHeightAttachment ω k r) {i : Fin (k + 1)}
    (hi : A.dualEnd.1.1 = ((i : ℕ) : ℤ)) (hω : ω ∈ capCylinder i r) :
    ∃ w : (openGraph gridGraph (openSet ω)).Walk
      A.topDart.fst.1 A.topDart.fst.1, w.length = 4 := by
  obtain ⟨w, hw⟩ := exists_cap_detour hω
  have hD := topDart_openGraph_adj A
  rcases topDart_endpoints_eq_cap A hi with ⟨hf, hg⟩ | ⟨hf, hg⟩
  · rw [hf, hg] at hD
    rw [hf]
    exact ⟨SimpleGraph.Walk.cons hD w.reverse, by simp [hw]⟩
  · rw [hf, hg] at hD
    rw [hf]
    exact ⟨SimpleGraph.Walk.cons hD w, by simp [hw]⟩

/-- Every member of the capped first-height event has an actual attached contour
and an explicit four-edge closed walk through its top dart. -/
theorem exists_closed_cap_walk_of_mem_cappedFirstHeight
    {ω : gridGraph.edgeSet → Bool} (hω : ω ∈ CappedFirstHeight k r) :
    ∃ A : FirstHeightAttachment ω k r,
      ∃ w : (openGraph gridGraph (openSet ω)).Walk
        A.topDart.fst.1 A.topDart.fst.1, w.length = 4 := by
  obtain ⟨i, hω⟩ := Set.mem_iUnion.mp hω
  obtain ⟨-, hω⟩ := Set.mem_iUnion.mp hω
  change AttachedStratum (k := k) (r := r) i ω ∧ ω ∈ capCylinder i r at hω
  obtain ⟨A, hA⟩ := hω.1.2.1
  obtain ⟨w, hw⟩ := exists_closed_cap_walk A hA hω.2
  exact ⟨A, w, hw⟩

/-- The public one-edge first-height configuration, opened only on its
three exterior cap coordinates. -/
def topTwoCappedConfig (e : gridGraph.edgeSet) : Bool :=
  if e ∈ capEdges (k := 0) 0 1 then true else topTwoOnly e

lemma topTwoCappedConfig_eq_of_mem_boxEdges {e : gridGraph.edgeSet}
    (he : e ∈ boxEdges 0 2) : topTwoCappedConfig e = topTwoOnly e := by
  unfold topTwoCappedConfig
  split_ifs with hcap
  · exact (Set.disjoint_left.mp (disjoint_boxEdges_capEdges (k := 0) 0 1) he hcap).elim
  · rfl

lemma attachedStratum_topTwoOnly :
    AttachedStratum (k := 0) (r := 1) 0 topTwoOnly := by
  refine ⟨firstCrossingHeight_topTwoOnly, ?_, ?_⟩
  · obtain ⟨A⟩ := topTwoAttachmentNonempty
    have hA := hasAttachmentAt_attachmentColumn A
    have hz : attachmentColumn A = (0 : Fin (0 + 1)) := Fin.eq_zero _
    rwa [hz] at hA
  · intro j _hj
    have hj : j = (0 : Fin (0 + 1)) := Fin.eq_zero j
    subst j
    exact le_rfl

lemma attachedStratum_topTwoCappedConfig :
    AttachedStratum (k := 0) (r := 1) 0 topTwoCappedConfig := by
  apply (attachedStratum_congr_of_agree (k := 0) (r := 1) (i := 0)
    (ω := topTwoOnly) (η := topTwoCappedConfig) ?_).mp attachedStratum_topTwoOnly
  intro e he
  exact (topTwoCappedConfig_eq_of_mem_boxEdges he).symm

lemma topTwoCappedConfig_eq_true_of_mem_capEdges {e : gridGraph.edgeSet}
    (he : e ∈ capEdges (k := 0) 0 1) : topTwoCappedConfig e = true := by
  simp [topTwoCappedConfig, he]

lemma topTwoCappedConfig_mem_capCylinder :
    topTwoCappedConfig ∈ capCylinder (k := 0) 0 1 := by
  apply mem_capCylinder.mpr
  exact ⟨topTwoCappedConfig_eq_true_of_mem_capEdges (by simp [capEdges]),
    topTwoCappedConfig_eq_true_of_mem_capEdges (by simp [capEdges]),
    topTwoCappedConfig_eq_true_of_mem_capEdges (by simp [capEdges])⟩

/-- Nonvacuity on the public finite example. -/
theorem cappedFirstHeight_nonempty : (CappedFirstHeight 0 1).Nonempty := by
  refine ⟨topTwoCappedConfig, ?_⟩
  apply Set.mem_iUnion.mpr
  refine ⟨0, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact ⟨attachedStratum_topTwoCappedConfig, topTwoCappedConfig_mem_capCylinder⟩

end

end FK.OrdinaryFirstCrossingExteriorCap

#print axioms FK.OrdinaryFirstCrossingExteriorCap.inBox_of_mk_mem_boxEdges
#print axioms FK.OrdinaryFirstCrossingExteriorCap.disjoint_boxEdges_capEdges
#print axioms FK.OrdinaryFirstCrossingExteriorCap.measure_coordinateCylinder_allTrue
#print axioms FK.OrdinaryFirstCrossingExteriorCap.measure_capCylinder
#print axioms FK.OrdinaryFirstCrossingExteriorCap.measure_cappedAttachedStratum
#print axioms FK.OrdinaryFirstCrossingExteriorCap.cond_attachedStratum_capCylinder
#print axioms FK.OrdinaryFirstCrossingExteriorCap.pairwiseDisjoint_cappedAttachedStratum
#print axioms FK.OrdinaryFirstCrossingExteriorCap.measure_cappedFirstHeight
#print axioms FK.OrdinaryFirstCrossingExteriorCap.cappedFirstHeight_subset_firstHeight
#print axioms FK.OrdinaryFirstCrossingExteriorCap.cond_firstHeight_cappedFirstHeight
#print axioms FK.OrdinaryFirstCrossingExteriorCap.topDart_endpoints_eq_cap
#print axioms FK.OrdinaryFirstCrossingExteriorCap.exists_cap_detour
#print axioms FK.OrdinaryFirstCrossingExteriorCap.exists_closed_cap_walk
#print axioms FK.OrdinaryFirstCrossingExteriorCap.exists_closed_cap_walk_of_mem_cappedFirstHeight
#print axioms FK.OrdinaryFirstCrossingExteriorCap.cappedFirstHeight_nonempty
