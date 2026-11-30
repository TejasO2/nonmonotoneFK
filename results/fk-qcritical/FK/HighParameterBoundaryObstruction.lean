import FK.HighParameterSourceDLR
import FK.BoundaryRigidity
import FK.FKSequentialCoupling

/-!
# A real square-grid exterior-path boundary obstruction

The finite box is the induced two-vertex box on one horizontal grid bond. The
other three sides of its unit square are exterior bonds. Opening precisely
those three bonds makes the canonical source exterior-component partition the
wired partition. It does not change the constant-free rectangle partition.

Consequently the two actual FK kernels are different throughout `0 < p < 1`
and `0 < q ≠ 1`, hence in particular at every high-parameter window. This is
an obstruction to identifying the two specifications pointwise, not an
assertion that their infinite-volume DLR classes must be different.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology Sym2

namespace FK.HighParameterBoundaryObstruction

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.ConventionGeometry
open FK.Finite FK.Finite.LabelledMultigraph
open FK.Configuration
open FK.PlaneTopology.GridFrontier
open CurvatureVariance.Infra.Percolation

noncomputable section

/-- Southwest corner of the distinguished unit square. -/
def sw : GridV := (0, 0)
/-- Southeast corner. -/
def se : GridV := (1, 0)
/-- Northwest corner. -/
def nw : GridV := (0, 1)
/-- Northeast corner. -/
def ne : GridV := (1, 1)

/-- The unique bond inside the box. -/
def baseEdge : gridGraph.edgeSet := ⟨s(sw, se), by
  exact gridAdj_fst_add 0 0⟩
/-- Western exterior side of the square. -/
def westEdge : gridGraph.edgeSet := ⟨s(sw, nw), by
  exact gridAdj_snd_add 0 0⟩
/-- Northern exterior side of the square. -/
def northEdge : gridGraph.edgeSet := ⟨s(nw, ne), by
  exact gridAdj_fst_add 0 1⟩
/-- Eastern exterior side, oriented from northeast to southeast. -/
def eastEdge : gridGraph.edgeSet := ⟨s(ne, se), by
  change gridAdj ne se
  simpa [ne, se] using gridAdj_snd_sub 1 1⟩

/-- The induced two-vertex, one-bond primal box on the real square grid. -/
noncomputable def bondBox : FiniteBox gridGraph.edgeSet where
  Vertex := Bool
  edges := {baseEdge}
  source _ := false
  target _ := true

/-- Its global vertex embedding. -/
noncomputable def bondData : SimpleGraphBoxData gridGraph (fun _ : ℕ => bondBox) where
  vertex _ b := cond b se sw
  endpoint _ e := by
    have he : e.1 = baseEdge := by simpa [bondBox] using e.2
    change s(sw, se) = e.1.1
    rw [he]
    rfl

lemma bondData_vertex_injective : Function.Injective (bondData.vertex 0) := by
  intro a b hab
  cases a with
  | false =>
      cases b with
      | false => rfl
      | true =>
          exfalso
          have h := congrArg Prod.fst hab
          norm_num [bondData, sw, se] at h
  | true =>
      cases b with
      | false =>
          exfalso
          have h := congrArg Prod.fst hab
          norm_num [bondData, sw, se] at h
      | true => rfl

/-- The three open bonds forming an exterior detour around `baseEdge`. -/
def detourConfig : Configuration gridGraph.edgeSet := fun e =>
  decide (e = westEdge ∨ e = northEdge ∨ e = eastEdge)

/-- The same detour, as an exterior configuration of `bondBox`. -/
noncomputable def detourExterior : bondBox.Exterior :=
  FKLimit.exteriorRestriction bondBox.edges detourConfig

lemma westEdge_ne_baseEdge : westEdge ≠ baseEdge := by
  intro h
  have h' := congrArg (fun e : gridGraph.edgeSet => (e.1 : Sym2 GridV)) h
  simp [westEdge, baseEdge, sw, se, nw] at h'

lemma northEdge_ne_baseEdge : northEdge ≠ baseEdge := by
  intro h
  have h' := congrArg (fun e : gridGraph.edgeSet => (e.1 : Sym2 GridV)) h
  simp [northEdge, baseEdge, sw, se, nw, ne] at h'

lemma eastEdge_ne_baseEdge : eastEdge ≠ baseEdge := by
  intro h
  have h' := congrArg (fun e : gridGraph.edgeSet => (e.1 : Sym2 GridV)) h
  simp [eastEdge, baseEdge, sw, se, ne] at h'

lemma westEdge_not_mem : westEdge ∉ bondBox.edges := by
  simpa [bondBox] using westEdge_ne_baseEdge

lemma northEdge_not_mem : northEdge ∉ bondBox.edges := by
  simpa [bondBox] using northEdge_ne_baseEdge

lemma eastEdge_not_mem : eastEdge ∉ bondBox.edges := by
  simpa [bondBox] using eastEdge_ne_baseEdge

lemma closeInside_detour_west :
    closeInside bondBox detourExterior westEdge = true := by
  simp [closeInside, FiniteBox.glue, westEdge_not_mem, detourExterior,
    FKLimit.exteriorRestriction, detourConfig]

lemma closeInside_detour_north :
    closeInside bondBox detourExterior northEdge = true := by
  simp [closeInside, FiniteBox.glue, northEdge_not_mem, detourExterior,
    FKLimit.exteriorRestriction, detourConfig]

lemma closeInside_detour_east :
    closeInside bondBox detourExterior eastEdge = true := by
  simp [closeInside, FiniteBox.glue, eastEdge_not_mem, detourExterior,
    FKLimit.exteriorRestriction, detourConfig]

/-- The three genuinely exterior open bonds connect the two box vertices. -/
theorem openConnected_detour :
    OpenConnected gridGraph (closeInside bondBox detourExterior) Set.univ sw se := by
  exact (OpenConnected.of_adj westEdge.property (Set.mem_univ _)
      closeInside_detour_west).trans
    ((OpenConnected.of_adj northEdge.property (Set.mem_univ _)
      closeInside_detour_north).trans
    (OpenConnected.of_adj eastEdge.property (Set.mem_univ _)
      closeInside_detour_east))

/-- The actual canonical exterior-component boundary at the detour is wired. -/
theorem bondData_free_detour :
    bondData.free.partition 0 detourExterior = bondBox.graph.wiredBoundary := by
  apply Setoid.ext
  intro x y
  change OpenConnected gridGraph (closeInside bondBox detourExterior) Set.univ
    (bondData.vertex 0 x) (bondData.vertex 0 y) ↔ True
  constructor
  · intro _
    trivial
  · intro _
    cases x <;> cases y
    · exact OpenConnected.refl _ _ _
    · simpa [bondData] using openConnected_detour
    · simpa [bondData] using openConnected_symm openConnected_detour
    · exact OpenConnected.refl _ _ _

/-- The base-edge subtype is a singleton. -/
noncomputable instance bondEdgeUnique : Unique bondBox.graph.Edge where
  default := ⟨baseEdge, by simp [bondBox]⟩
  uniq e := Subtype.ext (by simpa [bondBox] using e.2)

/-- Relabel the unique bond of the abstract one-edge graph by `baseEdge`. -/
noncomputable def unitToBond : FK.InfiniteVolume.QOne.unitEdgeGraph.Edge ≃
    bondBox.graph.Edge := Equiv.ofUnique _ _

/-- The concrete grid box is exactly the one-edge graph up to that relabelling. -/
theorem bondBox_graph_eq :
    bondBox.graph = FK.InfiniteVolume.QOne.unitEdgeGraph.reindex unitToBond := by
  rfl

/-- The two presentations of the free boundary are literally equal. -/
theorem bondBox_freeBoundary_eq :
    bondBox.graph.freeBoundary =
      FK.InfiniteVolume.QOne.unitEdgeGraph.freeBoundary := rfl

/-- The two presentations of the wired boundary are literally equal. -/
theorem bondBox_wiredBoundary_eq :
    bondBox.graph.wiredBoundary =
      FK.InfiniteVolume.QOne.unitEdgeGraph.wiredBoundary := rfl

/-- Evaluation form of the exact graph transport. -/
theorem bondBox_fkPMF_eq_unit {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (ξ : bondBox.graph.BoundaryPartition) (ω : bondBox.graph.Configuration) :
    bondBox.graph.fkPMF hq hp ξ ω =
      FK.InfiniteVolume.QOne.unitEdgeGraph.fkPMF hq hp ξ
        (fun a => ω (unitToBond a)) := by
  exact FK.Finite.LabelledMultigraph.fkPMF_reindex
    FK.InfiniteVolume.QOne.unitEdgeGraph unitToBond hq hp ξ ω

/-- Summing the two configurations on the unique edge. -/
local instance unitEdgeConfigurationFintype :
    Fintype FK.InfiniteVolume.QOne.unitEdgeGraph.Configuration :=
  FK.InfiniteVolume.QOne.unitEdgeGraph.instFintypeConfiguration

lemma sum_unitEdgeConfiguration {M : Type*} [AddCommMonoid M]
    (f : FK.InfiniteVolume.QOne.unitEdgeGraph.Configuration → M) :
    (∑ ω, f ω) =
      f FK.InfiniteVolume.QOne.unitEdgeGraph.allOpen +
        f FK.InfiniteVolume.QOne.unitEdgeGraph.allClosed := by
  rw [← Equiv.sum_comp
    (Equiv.funUnique FK.InfiniteVolume.QOne.unitEdgeGraph.Edge Bool).symm f,
    Fintype.sum_bool]
  rfl

/-- Exact free partition function on one bond. -/
lemma unitEdge_free_partitionFunction (q p : NNReal) :
    FK.InfiniteVolume.QOne.unitEdgeGraph.partitionFunction q p
      FK.InfiniteVolume.QOne.unitEdgeGraph.freeBoundary =
        p * q + (1 - p) * q ^ 2 := by
  let f : FK.InfiniteVolume.QOne.unitEdgeGraph.Configuration → NNReal := fun ω =>
    FK.InfiniteVolume.QOne.unitEdgeGraph.fkWeight q p
      FK.InfiniteVolume.QOne.unitEdgeGraph.freeBoundary ω
  have hsum : (∑ ω, f ω) =
      f FK.InfiniteVolume.QOne.unitEdgeGraph.allOpen +
        f FK.InfiniteVolume.QOne.unitEdgeGraph.allClosed :=
    sum_unitEdgeConfiguration f
  unfold FK.Finite.LabelledMultigraph.partitionFunction
  exact hsum.trans (by
    dsimp [f]
    rw [FK.InfiniteVolume.QOne.fkWeight_free_allOpen_unitEdge,
      FK.InfiniteVolume.QOne.fkWeight_free_allClosed_unitEdge])

/-- Exact exterior-wired partition function on one bond. -/
lemma unitEdge_wired_partitionFunction {q p : NNReal} (hp : p ≤ 1) :
    FK.InfiniteVolume.QOne.unitEdgeGraph.partitionFunction q p
      FK.InfiniteVolume.QOne.unitEdgeGraph.wiredBoundary = q := by
  let f : FK.InfiniteVolume.QOne.unitEdgeGraph.Configuration → NNReal := fun ω =>
    FK.InfiniteVolume.QOne.unitEdgeGraph.fkWeight q p
      FK.InfiniteVolume.QOne.unitEdgeGraph.wiredBoundary ω
  have hsum : (∑ ω, f ω) =
      f FK.InfiniteVolume.QOne.unitEdgeGraph.allOpen +
        f FK.InfiniteVolume.QOne.unitEdgeGraph.allClosed :=
    sum_unitEdgeConfiguration f
  unfold FK.Finite.LabelledMultigraph.partitionFunction
  calc
    (∑ ω, FK.InfiniteVolume.QOne.unitEdgeGraph.fkWeight q p
      FK.InfiniteVolume.QOne.unitEdgeGraph.wiredBoundary ω) =
        p * q + (1 - p) * q := hsum.trans (by
      dsimp [f]
      rw [FK.InfiniteVolume.QOne.fkWeight_wired_allOpen_unitEdge,
        FK.InfiniteVolume.QOne.fkWeight_wired_allClosed_unitEdge])
    _ = q := by rw [← add_mul, add_tsub_cancel_of_le hp, one_mul]

/-- The constant-free all-open mass is exactly `prime(q,p)`. -/
theorem unitEdge_free_allOpen_mass {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) :
    FK.InfiniteVolume.QOne.unitEdgeGraph.fkPMF hq hp
      FK.InfiniteVolume.QOne.unitEdgeGraph.freeBoundary
      FK.InfiniteVolume.QOne.unitEdgeGraph.allOpen =
        FK.Exploration.FKCoupling.primeNN q p := by
  rw [FK.Finite.LabelledMultigraph.fkPMF_apply,
    FK.InfiniteVolume.QOne.fkWeight_free_allOpen_unitEdge,
    unitEdge_free_partitionFunction]
  apply congrArg (fun x : NNReal => (x : ℝ≥0∞))
  apply NNReal.coe_injective
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_pow,
    NNReal.coe_sub hp, NNReal.coe_one,
    FK.Exploration.FKCoupling.coe_primeNN q p hq hp]
  unfold FK.prime
  rw [show (p : ℝ) * q + (1 - p) * q ^ 2 =
      q * (p + q * (1 - p)) by ring]
  rw [show (p : ℝ) * q = q * p by ring]
  exact mul_div_mul_left _ _ (by exact_mod_cast hq.ne')

/-- The exterior-wired all-open mass is exactly `p`. -/
theorem unitEdge_wired_allOpen_mass {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) :
    FK.InfiniteVolume.QOne.unitEdgeGraph.fkPMF hq hp
      FK.InfiniteVolume.QOne.unitEdgeGraph.wiredBoundary
      FK.InfiniteVolume.QOne.unitEdgeGraph.allOpen = p := by
  rw [FK.Finite.LabelledMultigraph.fkPMF_apply,
    FK.InfiniteVolume.QOne.fkWeight_wired_allOpen_unitEdge,
    unitEdge_wired_partitionFunction hp]
  apply congrArg (fun x : NNReal => (x : ℝ≥0∞))
  apply NNReal.coe_injective
  simp only [NNReal.coe_div, NNReal.coe_mul]
  field_simp [show (q : ℝ) ≠ 0 by exact_mod_cast hq.ne']

/-- Exact constant-free open-bond mass on the real grid box. -/
theorem bondBox_free_allOpen_mass {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) :
    bondBox.graph.fkPMF hq hp bondBox.graph.freeBoundary
      bondBox.graph.allOpen = FK.Exploration.FKCoupling.primeNN q p := by
  rw [bondBox_fkPMF_eq_unit, bondBox_freeBoundary_eq]
  exact unitEdge_free_allOpen_mass hq hp

/-- Exact exterior-component open-bond mass at the detour. -/
theorem bondBox_detour_allOpen_mass {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) :
    bondBox.graph.fkPMF hq hp (bondData.free.partition 0 detourExterior)
      bondBox.graph.allOpen = p := by
  rw [bondData_free_detour, bondBox_fkPMF_eq_unit, bondBox_wiredBoundary_eq]
  exact unitEdge_wired_allOpen_mass hq hp

/-- For `q < 1`, the strict all-open gap on the actual grid box is `p < p'`. -/
theorem bondBox_detour_allOpen_lt_free {q p : NNReal}
    (hq : 0 < q) (hq1 : q < 1) (hp₀ : 0 < p) (hp₁ : p < 1) :
    bondBox.graph.fkPMF hq hp₁.le (bondData.free.partition 0 detourExterior)
      bondBox.graph.allOpen <
    bondBox.graph.fkPMF hq hp₁.le bondBox.graph.freeBoundary
      bondBox.graph.allOpen := by
  rw [bondBox_detour_allOpen_mass, bondBox_free_allOpen_mass]
  have hlt : (p : ℝ) < (FK.Exploration.FKCoupling.primeNN q p : ℝ) := by
    rw [FK.Exploration.FKCoupling.coe_primeNN q p hq hp₁.le]
    exact FK.Finite.WiredEnhancement.lt_prime_of_q_lt_one
      (by exact_mod_cast hq) (by exact_mod_cast hp₀) (by exact_mod_cast hp₁)
      (by exact_mod_cast hq1)
  exact_mod_cast hlt

/-- The constant-free and actual exterior-component FK laws differ on this
real grid box throughout the interior parameter range away from `q = 1`. -/
theorem bondBox_free_fkPMF_ne_detour {q p : NNReal}
    (hq : 0 < q) (hq1 : q ≠ 1) (hp₀ : 0 < p) (hp₁ : p < 1) :
    bondBox.graph.fkPMF hq hp₁.le bondBox.graph.freeBoundary ≠
      bondBox.graph.fkPMF hq hp₁.le
        (bondData.free.partition 0 detourExterior) := by
  rw [bondData_free_detour]
  intro h
  apply FK.InfiniteVolume.QOne.fkPMF_freeBoundary_ne_wiredBoundary hq hq1 hp₀ hp₁
  apply PMF.ext
  intro τ
  let ω : bondBox.graph.Configuration := fun e => τ (unitToBond.symm e)
  have hω := congrArg (fun P : PMF bondBox.graph.Configuration => P ω) h
  rw [bondBox_fkPMF_eq_unit, bondBox_fkPMF_eq_unit] at hω
  rw [bondBox_freeBoundary_eq, bondBox_wiredBoundary_eq] at hω
  simpa [ω] using hω

/-- Measure-level form of the same exact kernel separation. -/
theorem bondBox_free_fkMeasure_ne_detour {q p : NNReal}
    (hq : 0 < q) (hq1 : q ≠ 1) (hp₀ : 0 < p) (hp₁ : p < 1) :
    bondBox.graph.fkMeasure hq hp₁.le bondBox.graph.freeBoundary ≠
      bondBox.graph.fkMeasure hq hp₁.le
        (bondData.free.partition 0 detourExterior) := by
  intro h
  apply bondBox_free_fkPMF_ne_detour hq hq1 hp₀ hp₁
  unfold FK.Finite.LabelledMultigraph.fkMeasure at h
  exact PMF.toMeasure_injective h

/-- The two actual global-configuration conditional laws also differ at the
same detour exterior. -/
theorem bondBox_conditionalLaw_free_ne_detour {q p : NNReal}
    (hq : 0 < q) (hq1 : q ≠ 1) (hp₀ : 0 < p) (hp₁ : p < 1) :
    bondBox.conditionalLaw hq hp₁.le
      (fun _ => bondBox.graph.freeBoundary) detourExterior ≠
    bondBox.conditionalLaw hq hp₁.le
      (bondData.free.partition 0) detourExterior := by
  intro h
  have hm := congrArg
    (fun μ : ProbabilityMeasure (Configuration gridGraph.edgeSet) =>
      Measure.map bondBox.interiorRestriction (μ : Measure _)) h
  rw [bondBox.map_interiorRestriction_conditionalLaw,
    bondBox.map_interiorRestriction_conditionalLaw] at hm
  exact bondBox_free_fkMeasure_ne_detour hq hq1 hp₀ hp₁ hm

/-- In particular, no pointwise constant-free/source identification is valid
at the high primal parameters, even though `prime(q,p_D)=1-p`. -/
theorem exists_highParameter_boundary_obstruction (q : NNReal)
    (hq : 0 < q) (hq1 : q < 1) :
    ∃ (p : NNReal) (hp₀ : 0 < p) (hp₁ : p < 1),
      CurvatureVariance.Infra.Percolation.criticalProb gridGraph
        FK.SquareLatticeStar.origin < (p : ℝ) ∧
      (1 - (p : ℝ)) * 4 < 1 ∧
      (((FK.NestedFinDLR.primeUnitInterval hq
          (FK.FinitePlane.dualParameter_lt_one hq hp₀ hp₁.le) :
          unitInterval) : ℝ) = 1 - (p : ℝ)) ∧
      bondBox.graph.fkPMF hq hp₁.le bondBox.graph.freeBoundary ≠
        bondBox.graph.fkPMF hq hp₁.le
          (bondData.free.partition 0 detourExterior) := by
  obtain ⟨p, hp₀, hp₁, hpc, hdual⟩ :=
    FK.HighParameterExactOne.exists_supercritical_complement_first_moment_rate
  refine ⟨p, hp₀, hp₁, hpc, hdual, ?_, ?_⟩
  · exact FK.PlaneTopology.GridRectangleDualLimit.coe_primeUnitInterval_dualParameter
      hq hp₀ hp₁
  · exact bondBox_free_fkPMF_ne_detour hq (ne_of_lt hq1) hp₀ hp₁

end
end FK.HighParameterBoundaryObstruction

#check @FK.HighParameterBoundaryObstruction.openConnected_detour
#print axioms FK.HighParameterBoundaryObstruction.openConnected_detour
#check @FK.HighParameterBoundaryObstruction.bondData_free_detour
#print axioms FK.HighParameterBoundaryObstruction.bondData_free_detour
#check @FK.HighParameterBoundaryObstruction.bondBox_graph_eq
#print axioms FK.HighParameterBoundaryObstruction.bondBox_graph_eq
#check @FK.HighParameterBoundaryObstruction.unitEdge_free_allOpen_mass
#print axioms FK.HighParameterBoundaryObstruction.unitEdge_free_allOpen_mass
#check @FK.HighParameterBoundaryObstruction.unitEdge_wired_allOpen_mass
#print axioms FK.HighParameterBoundaryObstruction.unitEdge_wired_allOpen_mass
#check @FK.HighParameterBoundaryObstruction.bondBox_free_allOpen_mass
#print axioms FK.HighParameterBoundaryObstruction.bondBox_free_allOpen_mass
#check @FK.HighParameterBoundaryObstruction.bondBox_detour_allOpen_mass
#print axioms FK.HighParameterBoundaryObstruction.bondBox_detour_allOpen_mass
#check @FK.HighParameterBoundaryObstruction.bondBox_detour_allOpen_lt_free
#print axioms FK.HighParameterBoundaryObstruction.bondBox_detour_allOpen_lt_free
#check @FK.HighParameterBoundaryObstruction.bondBox_free_fkPMF_ne_detour
#print axioms FK.HighParameterBoundaryObstruction.bondBox_free_fkPMF_ne_detour
#check @FK.HighParameterBoundaryObstruction.bondBox_free_fkMeasure_ne_detour
#print axioms FK.HighParameterBoundaryObstruction.bondBox_free_fkMeasure_ne_detour
#check @FK.HighParameterBoundaryObstruction.bondBox_conditionalLaw_free_ne_detour
#print axioms FK.HighParameterBoundaryObstruction.bondBox_conditionalLaw_free_ne_detour
#check @FK.HighParameterBoundaryObstruction.exists_highParameter_boundary_obstruction
#print axioms FK.HighParameterBoundaryObstruction.exists_highParameter_boundary_obstruction
