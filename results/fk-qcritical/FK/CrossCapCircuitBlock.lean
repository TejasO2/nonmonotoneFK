import FK.CrossCapRiserFork

/-!
# An exact open circuit block with two finite risers

The base bond of an exterior cap is added to the two-sided riser fork.  The
result is a deterministic finite cylinder which contains both a genuine simple
four-cycle and a simple path between the two riser tips.  No first-height or
attached-stratum hypothesis is needed.  The support has exactly `4 + m + n`
edges, so its ordinary Bernoulli mass is explicit.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.OrdinaryCrossCapCircuitBlock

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
open FK.OrdinaryFirstCrossingExteriorCap
open FK.OrdinaryFirstCrossingRiserTower
open FK.OrdinaryFirstCrossingRiserFork

noncomputable section

variable {k : ℕ}

/-- The horizontal bond closing an exterior cap to a four-cycle. -/
def capBaseEdge (i : Fin (k + 1)) (r : ℕ) : gridGraph.edgeSet :=
  ⟨s(capLowerRight i r, capLowerLeft i r), capBaseGridAdj i r⟩

/-- The base lies in the original box, unlike all cap and fresh-riser bonds. -/
lemma capBaseEdge_mem_boxEdges (i : Fin (k + 1)) (r : ℕ) :
    capBaseEdge i r ∈ boxEdges k (r + 1) := by
  apply mk_mem_boxEdges (p := capLowerRight i r) (q := capLowerLeft i r)
  · have hi := i.isLt
    simp only [inBox, capLowerRight]
    omega
  · have hi := i.isLt
    simp only [inBox, capLowerLeft]
    omega

/-- The four bonds of the elementary open circuit. -/
def capCycleEdges (i : Fin (k + 1)) (r : ℕ) : Finset gridGraph.edgeSet :=
  insert (capBaseEdge i r) (capEdges i r)

lemma capBaseEdge_not_mem_capEdges (i : Fin (k + 1)) (r : ℕ) :
    capBaseEdge i r ∉ capEdges i r := by
  intro h
  exact Set.disjoint_left.mp (disjoint_boxEdges_capEdges i r)
    (capBaseEdge_mem_boxEdges i r) h

lemma capCycleEdges_card (i : Fin (k + 1)) (r : ℕ) :
    (capCycleEdges i r).card = 4 := by
  simp [capCycleEdges, capBaseEdge_not_mem_capEdges, capEdges_card]

/-- Open precisely on the base and three cap bonds. -/
def capCycleCylinder (i : Fin (k + 1)) (r : ℕ) :
    Set (gridGraph.edgeSet → Bool) :=
  CoordinateCylinder (capCycleEdges i r) (fun _ => true)

lemma mem_capCycleCylinder_iff {ω : gridGraph.edgeSet → Bool}
    {i : Fin (k + 1)} {r : ℕ} :
    ω ∈ capCycleCylinder i r ↔ ω (capBaseEdge i r) = true ∧ ω ∈ capCylinder i r := by
  simp only [capCycleCylinder, capCycleEdges, mem_coordinateCylinder,
    Finset.mem_insert, capCylinder]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), fun e he => h _ (Or.inr he)⟩
  · rintro ⟨hb, hc⟩ e (rfl | he)
    · exact hb
    · exact hc e he

lemma dependsOnCoordinates_capCycleCylinder (i : Fin (k + 1)) (r : ℕ) :
    FKLimit.DependsOnCoordinates (capCycleCylinder i r) (capCycleEdges i r) := by
  intro ω η h
  simp only [capCycleCylinder, mem_coordinateCylinder]
  constructor <;> intro hω e he
  · rw [← h e he]
    exact hω e he
  · rw [h e he]
    exact hω e he

lemma measurableSet_capCycleCylinder (i : Fin (k + 1)) (r : ℕ) :
    MeasurableSet (capCycleCylinder i r) :=
  (dependsOnCoordinates_capCycleCylinder i r).measurableSet

lemma isUpperSet_capCycleCylinder (i : Fin (k + 1)) (r : ℕ) :
    IsUpperSet (capCycleCylinder i r) := by
  intro ω η hωη hω
  apply mem_coordinateCylinder.mpr
  intro e he
  exact (Bool.le_iff_imp.mp (hωη e)) (mem_coordinateCylinder.mp hω e he)

/-- An unconditional, deterministic four-bond circuit has exact mass `p^4`. -/
theorem measure_capCycleCylinder (p : unitInterval) (i : Fin (k + 1)) (r : ℕ) :
    (percolation gridGraph p) (capCycleCylinder i r) =
      (ENNReal.ofReal (p : ℝ)) ^ 4 := by
  rw [capCycleCylinder, measure_coordinateCylinder_allTrue, capCycleEdges_card]

lemma disjoint_capCycleEdges_upperRiserEdges (i : Fin (k + 1)) (r m : ℕ) :
    Disjoint (capCycleEdges i r : Set gridGraph.edgeSet)
      (upperRiserEdges i r m : Set gridGraph.edgeSet) := by
  apply Set.disjoint_left.mpr
  intro e heCycle heRiser
  change e ∈ capCycleEdges i r at heCycle
  rw [capCycleEdges, Finset.mem_insert] at heCycle
  rcases heCycle with rfl | heCap
  · exact Set.disjoint_left.mp (disjoint_original_boxEdges_upperRiserEdges i r m)
      (capBaseEdge_mem_boxEdges i r) heRiser
  · exact Set.disjoint_left.mp (disjoint_capEdges_upperRiserEdges i r m) heCap heRiser

lemma disjoint_capCycleEdges_rightRiserEdges (i : Fin (k + 1)) (r n : ℕ) :
    Disjoint (capCycleEdges i r : Set gridGraph.edgeSet)
      (rightRiserEdges i r n : Set gridGraph.edgeSet) := by
  apply Set.disjoint_left.mpr
  intro e heCycle heRiser
  change e ∈ capCycleEdges i r at heCycle
  rw [capCycleEdges, Finset.mem_insert] at heCycle
  rcases heCycle with rfl | heCap
  · exact Set.disjoint_left.mp (disjoint_original_boxEdges_rightRiserEdges i r n)
      (capBaseEdge_mem_boxEdges i r) heRiser
  · exact Set.disjoint_left.mp (disjoint_capEdges_rightRiserEdges i r n) heCap heRiser

/-- The full support of the circuit together with its two finite risers. -/
def crossCapCircuitEdges (i : Fin (k + 1)) (r m n : ℕ) : Finset gridGraph.edgeSet :=
  (capCycleEdges i r ∪ upperRiserEdges i r m) ∪ rightRiserEdges i r n

lemma crossCapCircuitEdges_card (i : Fin (k + 1)) (r m n : ℕ) :
    (crossCapCircuitEdges i r m n).card = 4 + m + n := by
  have hleft : Disjoint (capCycleEdges i r) (upperRiserEdges i r m) := by
    apply Finset.disjoint_left.mpr
    intro e heCycle heLeft
    exact Set.disjoint_left.mp (disjoint_capCycleEdges_upperRiserEdges i r m) heCycle heLeft
  have hright : Disjoint (capCycleEdges i r ∪ upperRiserEdges i r m)
      (rightRiserEdges i r n) := by
    apply Finset.disjoint_left.mpr
    intro e he heRight
    rw [Finset.mem_union] at he
    rcases he with he | he
    · exact Set.disjoint_left.mp (disjoint_capCycleEdges_rightRiserEdges i r n) he heRight
    · exact Set.disjoint_left.mp (disjoint_upperRiserEdges_rightRiserEdges i r m n) he heRight
  rw [crossCapCircuitEdges, Finset.card_union_eq_card_add_card.mpr hright,
    Finset.card_union_eq_card_add_card.mpr hleft, capCycleEdges_card,
    upperRiserEdges_card, rightRiserEdges_card]

/-- Open precisely on the circuit and all fresh left and right risers. -/
def crossCapCircuitCylinder (i : Fin (k + 1)) (r m n : ℕ) :
    Set (gridGraph.edgeSet → Bool) :=
  CoordinateCylinder (crossCapCircuitEdges i r m n) (fun _ => true)

lemma mem_crossCapCircuitCylinder_iff {ω : gridGraph.edgeSet → Bool}
    {i : Fin (k + 1)} {r m n : ℕ} :
    ω ∈ crossCapCircuitCylinder i r m n ↔
      ω (capBaseEdge i r) = true ∧ ω ∈ crossCapCylinder i r m n := by
  rw [mem_crossCapCylinder_iff]
  simp only [crossCapCircuitCylinder, crossCapCircuitEdges, capCycleEdges,
    crossCapEdges, mem_coordinateCylinder, Finset.mem_union, Finset.mem_insert]
  constructor
  · intro h
    refine ⟨h _ (by simp), fun e he => h _ ?_⟩
    tauto
  · rintro ⟨hb, hc⟩ e he
    rcases he with (((rfl | he) | he) | he)
    · exact hb
    · exact hc e (by simp [he])
    · exact hc e (by simp [he])
    · exact hc e (by simp [he])

lemma dependsOnCoordinates_crossCapCircuitCylinder (i : Fin (k + 1)) (r m n : ℕ) :
    FKLimit.DependsOnCoordinates (crossCapCircuitCylinder i r m n)
      (crossCapCircuitEdges i r m n) := by
  intro ω η h
  simp only [crossCapCircuitCylinder, mem_coordinateCylinder]
  constructor <;> intro hω e he
  · rw [← h e he]
    exact hω e he
  · rw [h e he]
    exact hω e he

lemma measurableSet_crossCapCircuitCylinder (i : Fin (k + 1)) (r m n : ℕ) :
    MeasurableSet (crossCapCircuitCylinder i r m n) :=
  (dependsOnCoordinates_crossCapCircuitCylinder i r m n).measurableSet

lemma isUpperSet_crossCapCircuitCylinder (i : Fin (k + 1)) (r m n : ℕ) :
    IsUpperSet (crossCapCircuitCylinder i r m n) := by
  intro ω η hωη hω
  apply mem_coordinateCylinder.mpr
  intro e he
  exact (Bool.le_iff_imp.mp (hωη e)) (mem_coordinateCylinder.mp hω e he)

lemma crossCapCircuitCylinder_nonempty (i : Fin (k + 1)) (r m n : ℕ) :
    (crossCapCircuitCylinder i r m n).Nonempty := by
  refine ⟨fun _ => true, ?_⟩
  exact mem_coordinateCylinder.mpr (fun _ _ => rfl)

/-- The circuit-and-risers block has exact mass, with no random history in the
statement or in the normalization. -/
theorem measure_crossCapCircuitCylinder (p : unitInterval)
    (i : Fin (k + 1)) (r m n : ℕ) :
    (percolation gridGraph p) (crossCapCircuitCylinder i r m n) =
      (ENNReal.ofReal (p : ℝ)) ^ (4 + m + n) := by
  rw [crossCapCircuitCylinder, measure_coordinateCylinder_allTrue,
    crossCapCircuitEdges_card]

theorem measure_crossCapCircuitCylinder_pos (p : unitInterval)
    (hp : 0 < (p : ℝ)) (i : Fin (k + 1)) (r m n : ℕ) :
    0 < (percolation gridGraph p) (crossCapCircuitCylinder i r m n) := by
  rw [measure_crossCapCircuitCylinder]
  exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hp) _

/-- Every circuit realization contains an actual simple four-cycle through its
base bond.  This does not use a `FirstHeightAttachment`. -/
theorem exists_simple_capCycle_of_mem_capCycleCylinder
    {ω : gridGraph.edgeSet → Bool} {i : Fin (k + 1)} {r : ℕ}
    (hω : ω ∈ capCycleCylinder i r) :
    ∃ c : (openGraph gridGraph (openSet ω)).Walk
      (capLowerRight i r) (capLowerRight i r), c.IsCycle ∧ c.length = 4 := by
  rw [mem_capCycleCylinder_iff] at hω
  have hbase : (openGraph gridGraph (openSet ω)).Adj
      (capLowerRight i r) (capLowerLeft i r) := by
    apply (openGraph_adj_iff gridGraph ω _ _).mpr
    exact ⟨capBaseGridAdj i r, hω.1⟩
  exact ⟨SimpleGraph.Walk.cons hbase (capDetour hω.2),
    capDetour_base_isCycle hω.2 hbase, rfl⟩

/-- The full block carries both a simple four-cycle and the previously
constructed simple path between its two riser tips. -/
theorem exists_simple_cycle_and_crossCapWalk_of_mem_crossCapCircuitCylinder
    {ω : gridGraph.edgeSet → Bool} {i : Fin (k + 1)} {r m n : ℕ}
    (hω : ω ∈ crossCapCircuitCylinder i r m n) :
    (∃ c : (openGraph gridGraph (openSet ω)).Walk
      (capLowerRight i r) (capLowerRight i r), c.IsCycle ∧ c.length = 4) ∧
    ∃ w : (openGraph gridGraph (openSet ω)).Walk
      (towerVertex i r m) (rightTowerVertex i r n),
      w.IsPath ∧ w.length = m + 1 + n := by
  rw [mem_crossCapCircuitCylinder_iff] at hω
  constructor
  · apply exists_simple_capCycle_of_mem_capCycleCylinder
    exact mem_capCycleCylinder_iff.mpr ⟨hω.1, hω.2.1.1⟩
  · exact exists_simple_crossCapWalk_of_mem_crossCapCylinder hω.2

/-- The base bond is fresh to the old three-piece fork support. -/
lemma capBaseEdge_not_mem_crossCapEdges (i : Fin (k + 1)) (r m n : ℕ) :
    capBaseEdge i r ∉ crossCapEdges i r m n := by
  intro h
  have hb := capBaseEdge_mem_boxEdges i r
  rw [crossCapEdges, Finset.mem_union, Finset.mem_union] at h
  rcases h with (h | h) | h
  · exact Set.disjoint_left.mp (disjoint_boxEdges_capEdges i r) hb h
  · exact Set.disjoint_left.mp (disjoint_original_boxEdges_upperRiserEdges i r m) hb h
  · exact Set.disjoint_left.mp (disjoint_original_boxEdges_rightRiserEdges i r n) hb h

/-- The configuration open everywhere except at the cap base. -/
def baseClosedConfig (i : Fin (k + 1)) (r : ℕ) (e : gridGraph.edgeSet) : Bool :=
  if e = capBaseEdge i r then false else true

/-- Source-fidelity check: the old fork can occur with its base closed, so its
`p^(3+m+n)` mass is not a mass bound for the new circuit block. -/
theorem exists_oldFork_not_circuitBlock (i : Fin (k + 1)) (r m n : ℕ) :
    ∃ ω : gridGraph.edgeSet → Bool,
      ω ∈ crossCapCylinder i r m n ∧ ω ∉ crossCapCircuitCylinder i r m n := by
  refine ⟨baseClosedConfig i r, ?_, ?_⟩
  · apply mem_crossCapCylinder_iff.mpr
    intro e he
    have hne : e ≠ capBaseEdge i r := by
      intro heq
      subst e
      exact capBaseEdge_not_mem_crossCapEdges i r m n he
    simp [baseClosedConfig, hne]
  · intro h
    have hb := (mem_crossCapCircuitCylinder_iff.mp h).1
    simp [baseClosedConfig] at hb

/-- The ordinary self-dual rate as an extended nonnegative real. -/
lemma ofReal_halfRate : ENNReal.ofReal (halfRate : ℝ) = (1 / 2 : ℝ≥0∞) := by
  rw [coe_halfRate, one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp

/-- At the self-dual rate the four-bond circuit has mass exactly `1/16`. -/
theorem measure_capCycleCylinder_half (i : Fin (k + 1)) (r : ℕ) :
    (percolation gridGraph halfRate) (capCycleCylinder i r) = (1 / 16 : ℝ≥0∞) := by
  rw [measure_capCycleCylinder, ofReal_halfRate]
  symm
  simp only [one_div]
  rw [show (16 : ℝ≥0∞) = 2 ^ 4 by norm_num]
  exact ENNReal.inv_pow

/-- A square crossing can be required simultaneously with the circuit and both
risers.  FKG, rather than a false independence claim about their shared base,
gives an explicit lower bound. -/
theorem half_pow_le_squareCrossing_inter_circuit_mass {N : ℕ} (hN : 0 < N)
    (i : Fin (N + 1)) (m n : ℕ) :
    (1 / 2 : ℝ≥0∞) ^ (5 + m + n) ≤
      (percolation gridGraph halfRate)
        ({ω | PrimalOpenCrossing ω N N} ∩
          crossCapCircuitCylinder i (N - 1) m n) := by
  have hfkg := mul_le_inter_percolation halfRate
    (measurableSet_primalOpenCrossing N N) (isUpperSet_primalOpenCrossing N N)
    (measurableSet_crossCapCircuitCylinder i (N - 1) m n)
    (isUpperSet_crossCapCircuitCylinder i (N - 1) m n)
  rw [measure_crossCapCircuitCylinder, ofReal_halfRate] at hfkg
  calc
    (1 / 2 : ℝ≥0∞) ^ (5 + m + n) =
        (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (4 + m + n) := by
      rw [show 5 + m + n = 1 + (4 + m + n) by omega, pow_add, pow_one]
    _ ≤ (percolation gridGraph halfRate) {ω | PrimalOpenCrossing ω N N} *
        (1 / 2 : ℝ≥0∞) ^ (4 + m + n) := by
      gcongr
      exact primalCrossing_mass_ge_half hN
    _ ≤ _ := hfkg

end

end FK.OrdinaryCrossCapCircuitBlock

#print axioms FK.OrdinaryCrossCapCircuitBlock.capBaseEdge_mem_boxEdges
#print axioms FK.OrdinaryCrossCapCircuitBlock.capCycleEdges_card
#print axioms FK.OrdinaryCrossCapCircuitBlock.measure_capCycleCylinder
#print axioms FK.OrdinaryCrossCapCircuitBlock.measure_capCycleCylinder_half
#print axioms FK.OrdinaryCrossCapCircuitBlock.crossCapCircuitEdges_card
#print axioms FK.OrdinaryCrossCapCircuitBlock.measure_crossCapCircuitCylinder
#print axioms FK.OrdinaryCrossCapCircuitBlock.measure_crossCapCircuitCylinder_pos
#print axioms FK.OrdinaryCrossCapCircuitBlock.exists_simple_capCycle_of_mem_capCycleCylinder
#print axioms FK.OrdinaryCrossCapCircuitBlock.exists_simple_cycle_and_crossCapWalk_of_mem_crossCapCircuitCylinder
#print axioms FK.OrdinaryCrossCapCircuitBlock.exists_oldFork_not_circuitBlock
#print axioms FK.OrdinaryCrossCapCircuitBlock.half_pow_le_squareCrossing_inter_circuit_mass
