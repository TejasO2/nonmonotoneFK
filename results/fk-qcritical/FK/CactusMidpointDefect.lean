import FK.ExplicitCactusGate
import FK.DLRInsertionToleranceRegions
import FK.AdaptiveFrontierDefect
import FK.FreeNestedGeometry
import FK.CactusTriangleBlock

/-!
# Strict midpoint-frontier defect on the actual triangle cactus

The canonical free source convention is assembled from the proved nested free
FK tower identity.  A midpoint frontier consists of only the two auxiliary
spokes.  Every source-DLR law has finite energy and strictly larger mass for
closing both spokes than the literal enhanced upper product.  One strict
strict inequality in the arbitrary-frontier stratum series makes its total
strictly less than one throughout the explicit enhanced interval.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Topology Classical Sym2 BigOperators

namespace FK.CactusMidpointDefect

open FK.InfiniteVolume FK.RandomClosedBoundary FK.ComparableNonpercolating
open FK.ArbitraryFrontierTotal FK.NestedMixture FK.SourceRegions FK.RandomRegionKernel
open CurvatureVariance.Infra.Percolation

noncomputable section

universe u

namespace FreeSourceConvention

variable {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]

/-- The canonical embedding of an induced finite vertex box into its ambient
simple graph. -/
noncomputable def data (s : Finset V) :
    ConventionTransport.SimpleGraphBoxData G (fun _ : ℕ => boxOf s) where
  vertex _ x := x.1
  endpoint _ e := by
    change s(edgeFst (e : G.edgeSet), edgeSnd (e : G.edgeSet)) = e.1.1
    exact edgeFst_edgeSnd_eq e.1

lemma data_vertex_injective (s : Finset V) :
    Function.Injective ((data (G := G) s).vertex 0) := by
  intro x y h
  exact Subtype.ext h

/-- Inclusion of induced vertex boxes, with all endpoint data retained. -/
noncomputable def nested {s t : Finset V} (hst : s ⊆ t) :
    NestedBox (boxOf (G := G) s) (boxOf (G := G) t) where
  edge_sub e he := by
    rw [mem_regionBox_edges_iff, mem_interiorEdgeSet_iff] at he ⊢
    exact fun x hx => hst (he x hx)
  vert x := ⟨x.1, hst x.2⟩
  vert_inj := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : (boxOf (G := G) t).Vertex => z.1) h
  src e := Subtype.ext rfl
  tgt e := Subtype.ext rfl

lemma data_free_partition (s : Finset V) (η : (boxOf (G := G) s).Exterior) :
    (data (G := G) s).free.partition 0 η =
      exteriorPartition (G := G) (s : Set V) s.finite_toSet η := by
  exact (FK.SourceUniqueness.sourceComponents_eq_data_components (G := G) s η).symm

/-- The actual exterior-component convention is coherent at interior rates.
Its compatibility field is exactly the nested free FK DLR theorem; no
uniqueness, nonpercolation or compactness premise is used. -/
noncomputable def convention {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) :
    SourceConvention G hq hp1.le where
  partition s η := exteriorPartition (G := G) (s : Set V) s.finite_toSet η
  measurable_partition s := measurable_exteriorPartition (G := G) (s : Set V) s.finite_toSet
  compatible := by
    intro s t hst η
    let N := nested (G := G) hst
    have h := FK.NestedFinDLR.isDLR_free_conditionalLaw_nested N (data (G := G) s)
      (data (G := G) t) (fun x => rfl) (data_vertex_injective (G := G) t) hq hp0 hp1 η
    have hs : (data (G := G) s).free.partition 0 =
        (fun ζ => exteriorPartition (G := G) (s : Set V) s.finite_toSet ζ) := funext fun ζ => data_free_partition s ζ
    have ht : (fun _ : (boxOf (G := G) t).Exterior => (data (G := G) t).free.partition 0 η) =
        (fun _ => exteriorPartition (G := G) (t : Set V) t.finite_toSet η) := by
      funext ζ
      exact data_free_partition t η
    rw [ht] at h
    apply (boxOf (G := G) s).isDLR_of_ae_partition_eq hq hp1.le
      ((data (G := G) s).free.partition 0)
      (fun ζ => exteriorPartition (G := G) (s : Set V) s.finite_toSet ζ)
      ((data (G := G) s).measurable_components 0)
      (measurable_exteriorPartition (G := G) (s : Set V) s.finite_toSet)
      ((boxOf (G := G) t).conditionalLaw hq hp1.le
        (fun _ => exteriorPartition (G := G) (t : Set V) t.finite_toSet η) η) h
    exact Filter.Eventually.of_forall (fun ζ => data_free_partition s ζ)

/-- The exterior-component partition merges its own components and makes no
additional identifications, so the source geometric conditions are immediate. -/
theorem convention_isSourceGeometry {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p)
    (hp1 : p < 1) : IsSourceGeometry (convention (G := G) hq hp0 hp1) := by
  constructor
  · intro s η x y hxy
    exact hxy
  · intro s η x y hxy hfin h
    exact hxy h

/-- In particular, the canonical convention agrees with its defining
exterior-component partition at every finite region. -/
theorem convention_partition {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p)
    (hp1 : p < 1) (s : Finset V) :
    (convention (G := G) hq hp0 hp1).partition s =
      (fun η => exteriorPartition (G := G) (s : Set V) s.finite_toSet η) := rfl

/-- A source-DLR law for this convention is already canonical region-DLR,
without a nonpercolation premise or an almost-everywhere partition change. -/
theorem canonicalRegionDLR_of_convention {q p : NNReal} (hq : 0 < q)
    (hp0 : 0 < p) (hp1 : p < 1)
    {μ : ProbabilityMeasure (Configuration G.edgeSet)}
    (hμ : μ ∈ SourceDLRMeasures (convention (G := G) hq hp0 hp1)) :
    CanonicalRegionDLR (G := G) hq hp1.le μ := by
  intro s
  exact hμ s

end FreeSourceConvention

namespace RealDLR

local instance (priority := 10000) classicalDecEqInstance' (α : Type*) : DecidableEq α :=
  Classical.decEq α

attribute [local instance] Classical.decEq

open FK.InfiniteVolume.OneEdgeNoEscape

variable {E : Type*} [Countable E]

/-- Real-valued form of any exact one-edge conditional identity.  The rate is
only required to be measurable and bounded, rather than continuous as in the
staged weak-convergence version. -/
theorem integral_openBitTest_eq_integral_rate_mul (B : FiniteBox E) (e : B.edges)
    (μ : ProbabilityMeasure (Configuration E)) (ρ : Configuration E → ℝ)
    (hfin : ∀ (g : B.Exterior × Glauber.OffConfig Bool B.edges e → ℝ≥0∞), Measurable g →
      ∫⁻ ω, (bif B.splitBit e ω then g (B.splitOff e ω) else 0) ∂(μ : Measure _) =
        ∫⁻ ω, ENNReal.ofReal (ρ ω) * g (B.splitOff e ω) ∂(μ : Measure _))
    (hρmeas : Measurable ρ) (hρ0 : ∀ ω, 0 ≤ ρ ω) (hρ1 : ∀ ω, ρ ω ≤ 1)
    (φ : BoundedContinuousFunction (B.Exterior × Glauber.OffConfig Bool B.edges e) ℝ)
    (hφ : ∀ y, 0 ≤ φ y) :
    ∫ ω, B.openBitTest e φ ω ∂(μ : Measure _) =
      ∫ ω, ρ ω * B.offTest e φ ω ∂(μ : Measure _) := by
  classical
  have hgmeas : Measurable fun z : B.Exterior × Glauber.OffConfig Bool B.edges e =>
      ENNReal.ofReal (φ z) := ENNReal.measurable_ofReal.comp φ.continuous.measurable
  have h := hfin (fun z => ENNReal.ofReal (φ z)) hgmeas
  have hif : ∫⁻ ω, (if B.splitBit e ω = true then ENNReal.ofReal (φ (B.splitOff e ω))
        else 0) ∂(μ : Measure _) =
      ∫⁻ ω, ENNReal.ofReal (ρ ω) * ENNReal.ofReal (φ (B.splitOff e ω))
        ∂(μ : Measure _) := by
    calc
      _ = ∫⁻ ω, (bif B.splitBit e ω then ENNReal.ofReal (φ (B.splitOff e ω))
          else 0) ∂(μ : Measure _) :=
        lintegral_congr fun ω => FiniteBox.ite_bool_eq_bif (B.splitBit e ω) _ 0
      _ = _ := h
  have key : ENNReal.ofReal (∫ ω, B.openBitTest e φ ω ∂(μ : Measure _)) =
      ENNReal.ofReal (∫ ω, ρ ω * B.offTest e φ ω ∂(μ : Measure _)) := by
    rw [B.ofReal_integral_openBitTest e φ hφ (μ : Measure _),
      B.ofReal_integral_rate_mul e ρ hρ0 hρ1 hρmeas φ hφ (μ : Measure _), hif]
  have h1 : 0 ≤ ∫ ω, B.openBitTest e φ ω ∂(μ : Measure _) := by
    refine integral_nonneg fun ω => ?_
    by_cases hb : B.splitBit e ω = true
    · rw [FiniteBox.openBitTest, if_pos hb]
      exact hφ _
    · rw [FiniteBox.openBitTest, if_neg hb]
      exact le_rfl
  have h2 : 0 ≤ ∫ ω, ρ ω * B.offTest e φ ω ∂(μ : Measure _) :=
    integral_nonneg fun ω => mul_nonneg (hρ0 ω) (hφ _)
  exact (ENNReal.ofReal_eq_ofReal_iff h1 h2).mp key

/-- The constant unit test identifies the open-bit mass and removes the
off-edge factor from the right side. -/
theorem measureReal_openBit_eq_integral_rate (B : FiniteBox E) (e : B.edges)
    (μ : ProbabilityMeasure (Configuration E)) (ρ : Configuration E → ℝ)
    (hfin : ∀ (g : B.Exterior × Glauber.OffConfig Bool B.edges e → ℝ≥0∞), Measurable g →
      ∫⁻ ω, (bif B.splitBit e ω then g (B.splitOff e ω) else 0) ∂(μ : Measure _) =
        ∫⁻ ω, ENNReal.ofReal (ρ ω) * g (B.splitOff e ω) ∂(μ : Measure _))
    (hρmeas : Measurable ρ) (hρ0 : ∀ ω, 0 ≤ ρ ω) (hρ1 : ∀ ω, ρ ω ≤ 1) :
    ((μ : Measure _) {ω | B.splitBit e ω = true}).toReal = ∫ ω, ρ ω ∂(μ : Measure _) := by
  let one : BoundedContinuousFunction
      (B.Exterior × Glauber.OffConfig Bool B.edges e) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun _ => 1, continuous_const⟩
  have h := integral_openBitTest_eq_integral_rate_mul B e μ ρ hfin hρmeas hρ0 hρ1
    one (fun _ => zero_le_one)
  have hleft : ∫ ω, B.openBitTest e one ω ∂(μ : Measure _) =
      ((μ : Measure _) {ω | B.splitBit e ω = true}).toReal := by
    calc
      _ = ∫ ω, (if B.splitBit e ω = true then (1 : ℝ) else 0) ∂(μ : Measure _) := by
        apply integral_congr_ae
        filter_upwards with ω
        by_cases hb : B.splitBit e ω = true <;> simp [FiniteBox.openBitTest,
          FiniteBox.offTest, one, hb]
      _ = _ := by simpa using B.integral_openBitFactor_mul e (1 : ℝ) (μ : Measure _)
  have hright : ∫ ω, ρ ω * B.offTest e one ω ∂(μ : Measure _) =
      ∫ ω, ρ ω ∂(μ : Measure _) := by
    apply integral_congr_ae
    filter_upwards with ω
    simp [FiniteBox.offTest, one]
  rw [hleft, hright] at h
  exact h

/-- A continuous nonnegative test for one exterior coordinate being closed. -/
noncomputable def exteriorClosedTest (B : FiniteBox E) (e : B.edges)
    (j : {f : E // f ∉ B.edges}) :
    BoundedContinuousFunction (B.Exterior × Glauber.OffConfig Bool B.edges e) ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun z => if z.1 j = false then 1 else 0, by
    have heval : Continuous (fun z : B.Exterior × Glauber.OffConfig Bool B.edges e => z.1 j) :=
      (continuous_apply j).comp continuous_fst
    have hbool : Continuous (fun b : Bool => if b = false then (1 : ℝ) else 0) :=
      continuous_of_discreteTopology
    exact hbool.comp heval⟩

@[simp] lemma exteriorClosedTest_nonneg (B : FiniteBox E) (e : B.edges)
    (j : {f : E // f ∉ B.edges}) (z : B.Exterior × Glauber.OffConfig Bool B.edges e) :
    0 ≤ exteriorClosedTest B e j z := by
  dsimp [exteriorClosedTest]
  split_ifs <;> norm_num

end RealDLR

namespace CactusGeometry

open Ultra V Ultra.TriangleCactus FK.CactusTriangleBlock
open FK.BurtonKeane FK.NestedFinDLR

/-- The right one-spoke vertex support, with the midpoint written explicitly. -/
def rightSupport (e : G.edgeSet) : Finset Vertex := {midpoint e, right e}

/-- The left one-spoke vertex support. -/
def leftSupport (e : G.edgeSet) : Finset Vertex := {midpoint e, left e}

abbrev rightBox (e : G.edgeSet) : FiniteBox graph.edgeSet := boxOf (rightSupport e)
abbrev leftBox (e : G.edgeSet) : FiniteBox graph.edgeSet := boxOf (leftSupport e)

lemma rightSpoke_mem_rightBox (e : G.edgeSet) : rightSpoke e ∈ (rightBox e).edges := by
  rw [mem_regionBox_edges_iff, mem_interiorEdgeSet_iff]
  intro x hx
  change x ∈ s(midpoint e, right e) at hx
  rw [Sym2.mem_iff] at hx
  rcases hx with rfl | rfl <;> simp [rightSupport]

lemma leftSpoke_mem_leftBox (e : G.edgeSet) : leftSpoke e ∈ (leftBox e).edges := by
  rw [mem_regionBox_edges_iff, mem_interiorEdgeSet_iff]
  intro x hx
  change x ∈ s(left e, midpoint e) at hx
  rw [Sym2.mem_iff] at hx
  rcases hx with rfl | rfl <;> simp [leftSupport]

def rightIndex (e : G.edgeSet) : (rightBox e).edges :=
  ⟨rightSpoke e, rightSpoke_mem_rightBox e⟩

def leftIndex (e : G.edgeSet) : (leftBox e).edges :=
  ⟨leftSpoke e, leftSpoke_mem_leftBox e⟩

/-- The right edge is exterior to the left one-spoke box. -/
lemma rightSpoke_notMem_leftBox (e : G.edgeSet) : rightSpoke e ∉ (leftBox e).edges := by
  let hout : right e ∉ (leftSupport e : Set Vertex) := by
    intro hrmem
    change right e ∈ leftSupport e at hrmem
    simp only [leftSupport, Finset.mem_insert, Finset.mem_singleton] at hrmem
    rcases hrmem with h | h
    · exact Sum.inl_ne_inr h
    · exact left_ne_right e h.symm
  exact not_mem_regionBox_edges_of_crossing (G := graph) (leftSupport e : Set Vertex)
    (leftSupport e).finite_toSet ⟨right e, by
      change right e ∈ s(midpoint e, right e)
      exact Sym2.mem_mk_right _ _, hout⟩

/-- Its instance as an exterior coordinate of the left box. -/
def rightExteriorIndex (e : G.edgeSet) : {f : graph.edgeSet // f ∉ (leftBox e).edges} :=
  ⟨rightSpoke e, rightSpoke_notMem_leftBox e⟩

lemma midpoint_ne_left (e : G.edgeSet) : midpoint e ≠ left e := by
  intro h
  exact Sum.inl_ne_inr h.symm

lemma midpoint_ne_right (e : G.edgeSet) : midpoint e ≠ right e := by
  intro h
  exact Sum.inl_ne_inr h.symm

/-- The two possible endpoint orientations of the right region box. -/
lemma rightBox_endpoints (e : G.edgeSet) :
    ((rightBox e).source (rightIndex e) = ⟨midpoint e, by simp [rightSupport]⟩ ∧
      (rightBox e).target (rightIndex e) = ⟨right e, by simp [rightSupport]⟩) ∨
    ((rightBox e).source (rightIndex e) = ⟨right e, by simp [rightSupport]⟩ ∧
      (rightBox e).target (rightIndex e) = ⟨midpoint e, by simp [rightSupport]⟩) := by
  have h := edgeFst_edgeSnd_eq (rightSpoke e)
  change s(edgeFst (rightSpoke e), edgeSnd (rightSpoke e)) = s(midpoint e, right e) at h
  rcases Sym2.eq_iff.mp h with ⟨hf, hs⟩ | ⟨hf, hs⟩
  · exact Or.inl ⟨Subtype.ext hf, Subtype.ext hs⟩
  · exact Or.inr ⟨Subtype.ext hf, Subtype.ext hs⟩

/-- The two possible endpoint orientations of the left region box. -/
lemma leftBox_endpoints (e : G.edgeSet) :
    ((leftBox e).source (leftIndex e) = ⟨midpoint e, by simp [leftSupport]⟩ ∧
      (leftBox e).target (leftIndex e) = ⟨left e, by simp [leftSupport]⟩) ∨
    ((leftBox e).source (leftIndex e) = ⟨left e, by simp [leftSupport]⟩ ∧
      (leftBox e).target (leftIndex e) = ⟨midpoint e, by simp [leftSupport]⟩) := by
  have h := edgeFst_edgeSnd_eq (leftSpoke e)
  change s(edgeFst (leftSpoke e), edgeSnd (leftSpoke e)) = s(left e, midpoint e) at h
  rcases Sym2.eq_iff.mp h with ⟨hf, hs⟩ | ⟨hf, hs⟩
  · exact Or.inr ⟨Subtype.ext hf, Subtype.ext hs⟩
  · exact Or.inl ⟨Subtype.ext hf, Subtype.ext hs⟩

/-- The right conditional connection event is a genuine off-edge path in the
ambient cactus. -/
lemma right_specificationConnectionEvent_iff (e : G.edgeSet) (ω : Configuration graph.edgeSet) :
    ω ∈ MovingClopenRate.FiniteBox.specificationConnectionEvent (rightBox e)
      (fun η => exteriorPartition (G := graph) (rightSupport e : Set Vertex)
        (rightSupport e).finite_toSet η) (rightIndex e) ↔
      OpenConnected graph (closeGlobalEdge (rightSpoke e) ω) Set.univ (midpoint e) (right e) := by
  have hα : (fun η => exteriorPartition (G := graph) (rightSupport e : Set Vertex)
      (rightSupport e).finite_toSet η) =
      (FreeSourceConvention.data (G := graph) (rightSupport e)).free.partition 0 := by
    funext η
    exact (FreeSourceConvention.data_free_partition (rightSupport e) η).symm
  rw [hα, FK.NestedFinDLR.free_specificationConnectionEvent_iff_openConnected
    (FreeSourceConvention.data (G := graph) (rightSupport e))
    (FreeSourceConvention.data_vertex_injective (G := graph) (rightSupport e))
    (rightIndex e) ω]
  rcases rightBox_endpoints e with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [hs, ht]
    change OpenConnected graph (closeGlobalEdge (rightSpoke e) ω) Set.univ
      (midpoint e) (right e) ↔ _
    rfl
  · rw [hs, ht]
    change OpenConnected graph (closeGlobalEdge (rightSpoke e) ω) Set.univ
      (right e) (midpoint e) ↔ OpenConnected graph (closeGlobalEdge (rightSpoke e) ω)
        Set.univ (midpoint e) (right e)
    constructor <;> intro h
    · exact openConnected_symm h
    · exact openConnected_symm h

/-- The left conditional connection event is likewise the ambient off-edge
path from the midpoint to its left old endpoint. -/
lemma left_specificationConnectionEvent_iff (e : G.edgeSet) (ω : Configuration graph.edgeSet) :
    ω ∈ MovingClopenRate.FiniteBox.specificationConnectionEvent (leftBox e)
      (fun η => exteriorPartition (G := graph) (leftSupport e : Set Vertex)
        (leftSupport e).finite_toSet η) (leftIndex e) ↔
      OpenConnected graph (closeGlobalEdge (leftSpoke e) ω) Set.univ (midpoint e) (left e) := by
  have hα : (fun η => exteriorPartition (G := graph) (leftSupport e : Set Vertex)
      (leftSupport e).finite_toSet η) =
      (FreeSourceConvention.data (G := graph) (leftSupport e)).free.partition 0 := by
    funext η
    exact (FreeSourceConvention.data_free_partition (leftSupport e) η).symm
  rw [hα, FK.NestedFinDLR.free_specificationConnectionEvent_iff_openConnected
    (FreeSourceConvention.data (G := graph) (leftSupport e))
    (FreeSourceConvention.data_vertex_injective (G := graph) (leftSupport e))
    (leftIndex e) ω]
  rcases leftBox_endpoints e with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [hs, ht]
    change OpenConnected graph (closeGlobalEdge (leftSpoke e) ω) Set.univ
      (midpoint e) (left e) ↔ _
    rfl
  · rw [hs, ht]
    change OpenConnected graph (closeGlobalEdge (leftSpoke e) ω) Set.univ
      (left e) (midpoint e) ↔ OpenConnected graph (closeGlobalEdge (leftSpoke e) ω)
        Set.univ (midpoint e) (left e)
    constructor <;> intro h
    · exact openConnected_symm h
    · exact openConnected_symm h

/-- Two open edges forming the alternate two-edge path around a cactus
triangle. -/
def alternatePatch (e : G.edgeSet) : PatchIndex graph.edgeSet :=
  ⟨{leftSpoke e, baseEdge e}, fun _ => true⟩

lemma mem_alternatePatch_iff (e : G.edgeSet) {ω : Configuration graph.edgeSet}
    (hω : ω ∈ forcedPattern (alternatePatch e)) : ω (leftSpoke e) = true ∧ ω (baseEdge e) = true := by
  change (alternatePatch e).1.restrict ω = (alternatePatch e).2 at hω
  have hl := congrFun hω ⟨leftSpoke e, by simp [alternatePatch]⟩
  have hd := congrFun hω ⟨baseEdge e, by simp [alternatePatch]⟩
  change ω (leftSpoke e) = true at hl
  change ω (baseEdge e) = true at hd
  exact ⟨hl, hd⟩

/-- The positive alternate patch implies the off-right connection event. -/
lemma openConnected_off_right_of_alternatePatch (e : G.edgeSet) {ω : Configuration graph.edgeSet}
    (hω : ω ∈ forcedPattern (alternatePatch e)) :
    OpenConnected graph (closeGlobalEdge (rightSpoke e) ω) Set.univ (midpoint e) (right e) := by
  obtain ⟨hl, hd⟩ := mem_alternatePatch_iff e hω
  have hl' : closeGlobalEdge (rightSpoke e) ω (leftSpoke e) = true := by
    rw [closeGlobalEdge_of_ne _ _ _ (leftSpoke_ne_rightSpoke e e), hl]
  have hd' : closeGlobalEdge (rightSpoke e) ω (baseEdge e) = true := by
    rw [closeGlobalEdge_of_ne _ _ _ (baseEdge_ne_rightSpoke e e), hd]
  have hmladj : graph.Adj (midpoint e) (left e) := by
    change (e : Sym2 V).out.1 ∈ (e : Sym2 V)
    exact Sym2.out_fst_mem _
  have hlradj : graph.Adj (left e) (right e) := by
    change G.Adj (e : Sym2 V).out.1 (e : Sym2 V).out.2
    rw [← SimpleGraph.mem_edgeSet]
    exact (baseEdge e).property
  have hml : OpenConnected graph (closeGlobalEdge (rightSpoke e) ω) Set.univ
      (midpoint e) (left e) := by
    apply OpenConnected.of_adj (u := midpoint e) (v := left e)
    · exact Set.mem_univ _
    · have he : (⟨s(midpoint e, left e), hmladj⟩ : graph.edgeSet) = leftSpoke e :=
        Subtype.ext Sym2.eq_swap
      rw [he]
      exact hl'
  have hlr : OpenConnected graph (closeGlobalEdge (rightSpoke e) ω) Set.univ
      (left e) (right e) := by
    apply OpenConnected.of_adj (u := left e) (v := right e)
    · exact Set.mem_univ _
    · exact hd'
  exact hml.trans hlr

/-- With the right spoke closed there is no off-left path: every departure
from the midpoint uses either the left spoke, which has explicitly been
closed, or the right spoke, which is closed in the given configuration. -/
lemma not_openConnected_off_left_of_right_closed (e : G.edgeSet) {ω : Configuration graph.edgeSet}
    (hr : ω (rightSpoke e) = false) :
    ¬ OpenConnected graph (closeGlobalEdge (leftSpoke e) ω) Set.univ (midpoint e) (left e) := by
  rintro ⟨p, hp⟩
  generalize hmid : midpoint e = m at p hp
  generalize hleft : left e = l at p hp
  induction p with
  | nil => exact midpoint_ne_left e (hmid.trans hleft.symm)
  | @cons u v w hadj p ih =>
    rw [isOpenIn_cons] at hp
    have hopen := hp.1.2
    subst u
    cases v with
    | inl x =>
      change x ∈ (e : Sym2 V) at hadj
      rw [← Quot.out_eq (e : Sym2 V), Sym2.mem_iff] at hadj
      rcases hadj with rfl | rfl
      · have he : (⟨s(midpoint e, Sum.inl (e : Sym2 V).out.1), by
            change (e : Sym2 V).out.1 ∈ (e : Sym2 V)
            exact Sym2.out_fst_mem _⟩ : graph.edgeSet) = leftSpoke e :=
          Subtype.ext Sym2.eq_swap
        rw [he, closeGlobalEdge_self] at hopen
        contradiction
      · have hr' : closeGlobalEdge (leftSpoke e) ω (rightSpoke e) = false := by
          rw [closeGlobalEdge_of_ne _ _ _ (leftSpoke_ne_rightSpoke e e).symm, hr]
        rw [show (⟨s(midpoint e, Sum.inl (e : Sym2 V).out.2), by
            change (e : Sym2 V).out.2 ∈ (e : Sym2 V)
            exact Sym2.out_snd_mem _⟩ : graph.edgeSet) = rightSpoke e from rfl,
          hr'] at hopen
        contradiction
    | inr f => exact hadj.elim

end CactusGeometry

namespace CactusProbability

open Ultra V Ultra.TriangleCactus FK.CactusTriangleBlock CactusGeometry
open FK.BurtonKeane FK.NestedFinDLR FK.InfiniteVolume.OneEdgeNoEscape

local instance (priority := 10000) classicalDecEqInstance' (α : Type*) : DecidableEq α :=
  Classical.decEq α

attribute [local instance] Classical.decEq

/-- The right-spoke closed mass is strictly larger than the disconnected
one-edge prime rate.  Finite energy makes the alternate two-edge connection
positive, and its connected one-edge rate is strictly smaller than the prime
rate when `q < 1`. -/
theorem one_sub_prime_lt_measureReal_right_closed
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1)
    (μ : ProbabilityMeasure (Configuration graph.edgeSet))
    (hμ : CanonicalRegionDLR (G := graph) hq hp1.le μ) (e : G.edgeSet) :
    1 - FK.prime (q : ℝ) (p : ℝ) <
      ((μ : Measure _) {ω : Configuration graph.edgeSet | ω (rightSpoke e) = false}).toReal := by
  let C : Set (Configuration graph.edgeSet) :=
    MovingClopenRate.FiniteBox.specificationConnectionEvent (rightBox e)
      (fun η => exteriorPartition (G := graph) (rightSupport e : Set Vertex)
        (rightSupport e).finite_toSet η) (rightIndex e)
  let ρ : Configuration graph.edgeSet → ℝ :=
    twoValuedRate (p : ℝ) (FK.prime (q : ℝ) (p : ℝ)) C
  have hpatch : 0 < (μ : Measure _) (forcedPattern (alternatePatch e)) := by
    have hins := FK.InsertionTolerance.finitePatternInsertionTolerance_of_canonicalRegionDLR
      hq hp0 hp1 μ hμ
    have h := hins (alternatePatch e) Set.univ MeasurableSet.univ
      (fun _ _ _ => rfl) (by simp)
    simpa only [Set.univ_inter] using h
  have hCpos : 0 < (μ : Measure _) C := by
    apply hpatch.trans_le (measure_mono ?_)
    intro ω hω
    exact (right_specificationConnectionEvent_iff e ω).2
      (openConnected_off_right_of_alternatePatch e hω)
  have hCglobal : C = {ω | OpenConnected graph (closeGlobalEdge (rightSpoke e) ω)
      Set.univ (midpoint e) (right e)} := by
    ext ω
    exact right_specificationConnectionEvent_iff e ω
  have hclose : Measurable (closeGlobalEdge (rightSpoke e) :
      Configuration graph.edgeSet → Configuration graph.edgeSet) := by
    unfold closeGlobalEdge
    fun_prop
  have hCmeas : MeasurableSet C := by
    rw [hCglobal]
    exact (measurableSet_openConnected (G := graph) Set.univ (midpoint e) (right e)).preimage hclose
  have hpp : (p : ℝ) < FK.prime (q : ℝ) (p : ℝ) :=
    (OneEdgeNoEscape.lt_prime_iff (by exact_mod_cast hq) (by exact_mod_cast hp0)
      (by exact_mod_cast hp1)).2 (by exact_mod_cast hq1)
  have hp'1 : FK.prime (q : ℝ) (p : ℝ) ≤ 1 :=
    FK.prime_le_one (by exact_mod_cast hq) (by positivity) (by exact_mod_cast hp1.le)
  have hρmeas : Measurable ρ := Measurable.ite hCmeas measurable_const measurable_const
  have hρ0 : ∀ ω, 0 ≤ ρ ω := fun ω =>
    (twoValuedRate_mem_Icc (by positivity) hpp.le hp'1 C ω).1
  have hρ1 : ∀ ω, ρ ω ≤ 1 := fun ω =>
    (twoValuedRate_mem_Icc (by positivity) hpp.le hp'1 C ω).2
  have hfin : ∀ (g : (rightBox e).Exterior × Glauber.OffConfig Bool (rightBox e).edges
      (rightIndex e) → ℝ≥0∞), Measurable g →
      ∫⁻ ω, (bif (rightBox e).splitBit (rightIndex e) ω then g ((rightBox e).splitOff (rightIndex e) ω)
        else 0) ∂(μ : Measure _) =
        ∫⁻ ω, ENNReal.ofReal (ρ ω) * g ((rightBox e).splitOff (rightIndex e) ω) ∂(μ : Measure _) := by
    exact MovingClopenRate.FiniteBox.onePoint_twoValuedRate_of_isDLR (rightBox e)
      hq hp0 hp1 _ (measurable_exteriorPartition (G := graph) (rightSupport e : Set Vertex)
        (rightSupport e).finite_toSet) μ (hμ (rightSupport e)) (rightIndex e)
  have hopen := RealDLR.measureReal_openBit_eq_integral_rate (rightBox e) (rightIndex e)
    μ ρ hfin hρmeas hρ0 hρ1
  rw [integral_twoValuedRate μ hCmeas (p : ℝ) (FK.prime (q : ℝ) (p : ℝ))] at hopen
  have hbit : {ω : Configuration graph.edgeSet | (rightBox e).splitBit (rightIndex e) ω = true} =
      {ω | ω (rightSpoke e) = true} := by
    ext ω
    rfl
  rw [hbit] at hopen
  have hCreal : 0 < ((μ : Measure _) C).toReal :=
    ENNReal.toReal_pos (ne_of_gt hCpos) (measure_ne_top _ _)
  have hopenlt : ((μ : Measure _) {ω : Configuration graph.edgeSet |
      ω (rightSpoke e) = true}).toReal <
      FK.prime (q : ℝ) (p : ℝ) := by
    rw [hopen]
    nlinarith [mul_pos (sub_pos.mpr hpp) hCreal]
  have hopenmeas : MeasurableSet {ω : Configuration graph.edgeSet | ω (rightSpoke e) = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply (rightSpoke e))
  have hsum := measureReal_add_measureReal_compl (μ := (μ : Measure _)) hopenmeas
  have hcomp : {ω : Configuration graph.edgeSet | ω (rightSpoke e) = true}ᶜ =
      {ω | ω (rightSpoke e) = false} := by
    ext ω
    cases h : ω (rightSpoke e) <;> simp [h]
  rw [hcomp] at hsum
  simp only [Measure.real, measure_univ, ENNReal.toReal_one] at hsum
  linarith

/-- The exact joint closed-spoke formula for a canonical all-region DLR
law on the cactus. -/
theorem measureReal_both_spokes_closed
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1)
    (μ : ProbabilityMeasure (Configuration graph.edgeSet))
    (hμ : CanonicalRegionDLR (G := graph) hq hp1.le μ) (e : G.edgeSet) :
    ((μ : Measure _) {ω : Configuration graph.edgeSet |
      ω (leftSpoke e) = false ∧ ω (rightSpoke e) = false}).toReal =
      (1 - FK.prime (q : ℝ) (p : ℝ)) *
        ((μ : Measure _) {ω : Configuration graph.edgeSet |
          ω (rightSpoke e) = false}).toReal := by
  let R : Set (Configuration graph.edgeSet) := {ω | ω (rightSpoke e) = false}
  let J : Set (Configuration graph.edgeSet) :=
    {ω | ω (leftSpoke e) = true ∧ ω (rightSpoke e) = false}
  let K : Set (Configuration graph.edgeSet) :=
    {ω | ω (leftSpoke e) = false ∧ ω (rightSpoke e) = false}
  let C : Set (Configuration graph.edgeSet) :=
    MovingClopenRate.FiniteBox.specificationConnectionEvent (leftBox e)
      (fun η => exteriorPartition (G := graph) (leftSupport e : Set Vertex)
        (leftSupport e).finite_toSet η) (leftIndex e)
  let ρ : Configuration graph.edgeSet → ℝ :=
    twoValuedRate (p : ℝ) (FK.prime (q : ℝ) (p : ℝ)) C
  let φ : BoundedContinuousFunction ((leftBox e).Exterior ×
      Glauber.OffConfig Bool (leftBox e).edges (leftIndex e)) ℝ :=
    RealDLR.exteriorClosedTest (leftBox e) (leftIndex e) (rightExteriorIndex e)
  have hpp : (p : ℝ) < FK.prime (q : ℝ) (p : ℝ) :=
    (OneEdgeNoEscape.lt_prime_iff (by exact_mod_cast hq) (by exact_mod_cast hp0)
      (by exact_mod_cast hp1)).2 (by exact_mod_cast hq1)
  have hp'1 : FK.prime (q : ℝ) (p : ℝ) ≤ 1 :=
    FK.prime_le_one (by exact_mod_cast hq) (by positivity) (by exact_mod_cast hp1.le)
  have hCglobal : C = {ω | OpenConnected graph (closeGlobalEdge (leftSpoke e) ω)
      Set.univ (midpoint e) (left e)} := by
    ext ω
    exact left_specificationConnectionEvent_iff e ω
  have hclose : Measurable (closeGlobalEdge (leftSpoke e) :
      Configuration graph.edgeSet → Configuration graph.edgeSet) := by
    unfold closeGlobalEdge
    fun_prop
  have hCmeas : MeasurableSet C := by
    rw [hCglobal]
    exact (measurableSet_openConnected (G := graph) Set.univ (midpoint e) (left e)).preimage hclose
  have hρmeas : Measurable ρ := Measurable.ite hCmeas measurable_const measurable_const
  have hρ0 : ∀ ω, 0 ≤ ρ ω := fun ω =>
    (twoValuedRate_mem_Icc (by positivity) hpp.le hp'1 C ω).1
  have hρ1 : ∀ ω, ρ ω ≤ 1 := fun ω =>
    (twoValuedRate_mem_Icc (by positivity) hpp.le hp'1 C ω).2
  have hfin : ∀ (g : (leftBox e).Exterior × Glauber.OffConfig Bool (leftBox e).edges
      (leftIndex e) → ℝ≥0∞), Measurable g →
      ∫⁻ ω, (bif (leftBox e).splitBit (leftIndex e) ω then g ((leftBox e).splitOff (leftIndex e) ω)
        else 0) ∂(μ : Measure _) =
        ∫⁻ ω, ENNReal.ofReal (ρ ω) * g ((leftBox e).splitOff (leftIndex e) ω) ∂(μ : Measure _) := by
    exact MovingClopenRate.FiniteBox.onePoint_twoValuedRate_of_isDLR (leftBox e)
      hq hp0 hp1 _ (measurable_exteriorPartition (G := graph) (leftSupport e : Set Vertex)
        (leftSupport e).finite_toSet) μ (hμ (leftSupport e)) (leftIndex e)
  have hmain := RealDLR.integral_openBitTest_eq_integral_rate_mul (leftBox e) (leftIndex e)
    μ ρ hfin hρmeas hρ0 hρ1 φ (RealDLR.exteriorClosedTest_nonneg _ _ _)
  have hLmeas : MeasurableSet {ω : Configuration graph.edgeSet | ω (leftSpoke e) = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply (leftSpoke e))
  have hRmeas : MeasurableSet {ω : Configuration graph.edgeSet | ω (rightSpoke e) = false} :=
    (measurableSet_singleton false).preimage (measurable_pi_apply (rightSpoke e))
  have hJmeas : MeasurableSet J := hLmeas.inter hRmeas
  have hLFmeas : MeasurableSet {ω : Configuration graph.edgeSet | ω (leftSpoke e) = false} :=
    (measurableSet_singleton false).preimage (measurable_pi_apply (leftSpoke e))
  have hKmeas : MeasurableSet K := hLFmeas.inter hRmeas
  have hleft : ∫ ω, (leftBox e).openBitTest (leftIndex e) φ ω ∂(μ : Measure _) =
      ((μ : Measure _) J).toReal := by
    calc
      _ = ∫ ω, J.indicator (fun _ => (1 : ℝ)) ω ∂(μ : Measure _) := by
        apply integral_congr_ae
        filter_upwards with ω
        change (if ω (leftSpoke e) = true then
          (if ω (rightSpoke e) = false then (1 : ℝ) else 0) else 0) = _
        cases hl : ω (leftSpoke e) <;> cases hr : ω (rightSpoke e) <;>
          simp [J, hl, hr]
      _ = (μ : Measure (Configuration graph.edgeSet)).real J := integral_indicator_one hJmeas
  have hφval : ∀ ω, (leftBox e).offTest (leftIndex e) φ ω =
      if ω (rightSpoke e) = false then (1 : ℝ) else 0 := fun _ => rfl
  have hpoint : ∀ ω, ρ ω * (leftBox e).offTest (leftIndex e) φ ω =
      FK.prime (q : ℝ) (p : ℝ) * (leftBox e).offTest (leftIndex e) φ ω := by
    intro ω
    rw [hφval]
    by_cases hr : ω (rightSpoke e) = false
    · have hnc : ω ∉ C := by
        intro hω
        exact not_openConnected_off_left_of_right_closed e hr
          ((left_specificationConnectionEvent_iff e ω).1 hω)
      change (twoValuedRate (p : ℝ) (FK.prime (q : ℝ) (p : ℝ)) C ω) *
        (if ω (rightSpoke e) = false then (1 : ℝ) else 0) = _
      simp [twoValuedRate, hnc, hr]
    · have hr' : ω (rightSpoke e) = true := by
        cases h : ω (rightSpoke e) <;> simp_all
      change (twoValuedRate (p : ℝ) (FK.prime (q : ℝ) (p : ℝ)) C ω) *
        (if ω (rightSpoke e) = false then (1 : ℝ) else 0) = _
      simp [hr, hr']
  have hoff : ∫ ω, (leftBox e).offTest (leftIndex e) φ ω ∂(μ : Measure _) =
      ((μ : Measure _) R).toReal := by
    calc
      _ = ∫ ω, R.indicator (fun _ => (1 : ℝ)) ω ∂(μ : Measure _) := by
        apply integral_congr_ae
        filter_upwards with ω
        rw [hφval]
        change (if ω (rightSpoke e) = false then (1 : ℝ) else 0) = _
        cases hr : ω (rightSpoke e) <;> simp [R, hr]
      _ = (μ : Measure (Configuration graph.edgeSet)).real R := integral_indicator_one hRmeas
  have hright : ∫ ω, ρ ω * (leftBox e).offTest (leftIndex e) φ ω ∂(μ : Measure _) =
      FK.prime (q : ℝ) (p : ℝ) * ((μ : Measure _) R).toReal := by
    calc
      _ = ∫ ω, FK.prime (q : ℝ) (p : ℝ) * (leftBox e).offTest (leftIndex e) φ ω
          ∂(μ : Measure _) := by
        apply integral_congr_ae
        filter_upwards with ω
        exact hpoint ω
      _ = FK.prime (q : ℝ) (p : ℝ) *
          ∫ ω, (leftBox e).offTest (leftIndex e) φ ω ∂(μ : Measure _) := by
        rw [MeasureTheory.integral_const_mul]
      _ = _ := by rw [hoff]
  rw [hleft, hright] at hmain
  have hRK : R = J ∪ K := by
    ext ω
    cases hl : ω (leftSpoke e) <;> cases hr : ω (rightSpoke e) <;>
      simp [R, J, K, hl, hr]
  have hdisj : Disjoint J K := by
    rw [Set.disjoint_left]
    intro ω hJ hK
    exact Bool.noConfusion (hJ.1.symm.trans hK.1)
  have hunion := measureReal_union (μ := (μ : Measure (Configuration graph.edgeSet)))
    hdisj hKmeas
  rw [← hRK] at hunion
  dsimp [Measure.real] at hunion
  change ((μ : Measure _) K).toReal =
    (1 - FK.prime (q : ℝ) (p : ℝ)) * ((μ : Measure _) R).toReal
  nlinarith

/-- Both spokes being closed has strictly larger mass than the independent
prime-law value `(1-p')^2`. -/
theorem one_sub_prime_sq_lt_measureReal_both_spokes_closed
    {q p : NNReal} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1)
    (μ : ProbabilityMeasure (Configuration graph.edgeSet))
    (hμ : CanonicalRegionDLR (G := graph) hq hp1.le μ) (e : G.edgeSet) :
    (1 - FK.prime (q : ℝ) (p : ℝ)) ^ 2 <
      ((μ : Measure _) {ω : Configuration graph.edgeSet |
        ω (leftSpoke e) = false ∧ ω (rightSpoke e) = false}).toReal := by
  have hgt := one_sub_prime_lt_measureReal_right_closed hq hp0 hp1 hq1 μ hμ e
  have heq := measureReal_both_spokes_closed hq hp0 hp1 hq1 μ hμ e
  have hp'lt : FK.prime (q : ℝ) (p : ℝ) < 1 :=
    FK.Finite.WiredEnhancement.prime_lt_one_interior (by exact_mod_cast hq)
      (by exact_mod_cast hp0) (by exact_mod_cast hp1)
  have hpos : 0 < 1 - FK.prime (q : ℝ) (p : ℝ) := sub_pos.mpr hp'lt
  rw [heq]
  nlinarith

namespace EnhancedUpper

open FK.CactusExplicitGate

/-- The midpoint as a finite exploration base. -/
def midpointBase (e : G.edgeSet) : Finset Vertex := {midpoint e}

lemma interval_upperWeight_leftSpoke_coe {p : NNReal} (hp : IntervalParameter p)
    (Sstar : Set graph.edgeSet) (Delta : ℕ) (e : G.edgeSet) :
    (FK.Phases.upperWeights Sstar cactusSourceDevices.Scycle Delta (cactusSourceDevices.L - 1)
      (by positivity : 0 ≤ (p : ℝ)) (by exact_mod_cast (intervalParameter_lt_one hp).le)
      (by exact_mod_cast gateQ_pos) (leftSpoke e) : ℝ) = FK.prime (gateQ : ℝ) (p : ℝ) := by
  have hp0 : 0 < p := intervalParameter_pos hp
  have hp1 : p < 1 := intervalParameter_lt_one hp
  have hpr : (p : ℝ) < FK.Enhancement.fkPrime (p : ℝ) (gateQ : ℝ) := by
    change (p : ℝ) < FK.prime (gateQ : ℝ) (p : ℝ)
    exact (OneEdgeNoEscape.lt_prime_iff (by exact_mod_cast gateQ_pos)
      (by exact_mod_cast hp0) (by exact_mod_cast hp1)).2 (by exact_mod_cast gateQ_lt_one)
  have hnot : leftSpoke e ∉ Set.range baseEdge := by
    rintro ⟨f, hf⟩
    exact baseEdge_ne_leftSpoke f e hf
  change FK.Phases.upperWeightsReal Sstar cactusSourceDevices.Scycle Delta
    (cactusSourceDevices.L - 1) (p : ℝ) (gateQ : ℝ) (leftSpoke e) = _
  rw [FK.Phases.upperWeightsReal_of_le hpr.le, cactusSourceDevices_Scycle]
  simp [hnot, FK.CactusExplicitGate.cactusSourceDevices_L, FK.Enhancement.fkPrime]
  rfl

lemma interval_upperWeight_rightSpoke_coe {p : NNReal} (hp : IntervalParameter p)
    (Sstar : Set graph.edgeSet) (Delta : ℕ) (e : G.edgeSet) :
    (FK.Phases.upperWeights Sstar cactusSourceDevices.Scycle Delta (cactusSourceDevices.L - 1)
      (by positivity : 0 ≤ (p : ℝ)) (by exact_mod_cast (intervalParameter_lt_one hp).le)
      (by exact_mod_cast gateQ_pos) (rightSpoke e) : ℝ) = FK.prime (gateQ : ℝ) (p : ℝ) := by
  have hp0 : 0 < p := intervalParameter_pos hp
  have hp1 : p < 1 := intervalParameter_lt_one hp
  have hpr : (p : ℝ) < FK.Enhancement.fkPrime (p : ℝ) (gateQ : ℝ) := by
    change (p : ℝ) < FK.prime (gateQ : ℝ) (p : ℝ)
    exact (OneEdgeNoEscape.lt_prime_iff (by exact_mod_cast gateQ_pos)
      (by exact_mod_cast hp0) (by exact_mod_cast hp1)).2 (by exact_mod_cast gateQ_lt_one)
  have hnot : rightSpoke e ∉ Set.range baseEdge := by
    rintro ⟨f, hf⟩
    exact baseEdge_ne_rightSpoke f e hf
  change FK.Phases.upperWeightsReal Sstar cactusSourceDevices.Scycle Delta
    (cactusSourceDevices.L - 1) (p : ℝ) (gateQ : ℝ) (rightSpoke e) = _
  rw [FK.Phases.upperWeightsReal_of_le hpr.le, cactusSourceDevices_Scycle]
  simp [hnot, FK.CactusExplicitGate.cactusSourceDevices_L, FK.Enhancement.fkPrime]
  rfl

/-- On a singleton midpoint region, a closed ambient frontier is precisely the
simultaneous closure of the two incident auxiliary spokes. -/
lemma ambientFrontier_singleton_midpoint (e : G.edgeSet) :
    ambientFrontier (G := graph) (midpointBase e : Set Vertex) ((midpointBase e).finite_toSet) =
      {ω | ω (leftSpoke e) = false ∧ ω (rightSpoke e) = false} := by
  ext ω
  constructor
  · intro h
    constructor
    · apply frontier_closed h
      · exact ⟨midpoint e, by
          change midpoint e ∈ s(left e, midpoint e)
          exact Sym2.mem_mk_right _ _, by simp [midpointBase]⟩
      · exact ⟨left e, by
          change left e ∈ s(left e, midpoint e)
          exact Sym2.mem_mk_left _ _, by
            simpa [midpointBase] using (midpoint_ne_left e).symm⟩
    · apply frontier_closed h
      · exact ⟨midpoint e, by
          change midpoint e ∈ s(midpoint e, right e)
          exact Sym2.mem_mk_left _ _, by simp [midpointBase]⟩
      · exact ⟨right e, by
          change right e ∈ s(midpoint e, right e)
          exact Sym2.mem_mk_right _ _, by
            simpa [midpointBase] using (midpoint_ne_right e).symm⟩
  · rintro ⟨hl, hr⟩
    apply closedBoundary_of_forall_frontier_false
    intro f hin hout
    obtain ⟨⟨a, k⟩, rfl⟩ := bond_surjective f
    fin_cases k
    · exfalso
      rcases hin with ⟨x, hx, hxR⟩
      simp only [midpointBase, Finset.mem_singleton] at hxR
      have hx' : x = midpoint e := by simpa using hxR
      subst x
      simpa [bond, baseEdge_val, CactusTriangleBlock.midpoint] using hx
    · rcases hin with ⟨x, hx, hxR⟩
      simp only [midpointBase, Finset.mem_singleton] at hxR
      have hx' : x = midpoint e := by simpa using hxR
      subst x
      change Sum.inr e ∈ s(Sum.inl (a : Sym2 V).out.1, Sum.inr a) at hx
      have ha : a = e := by
        rw [Sym2.mem_iff] at hx
        rcases hx with h | h
        · exact (Sum.inl_ne_inr h.symm).elim
        · exact (Sum.inr.inj h).symm
      subst a
      exact hl
    · rcases hin with ⟨x, hx, hxR⟩
      simp only [midpointBase, Finset.mem_singleton] at hxR
      have hx' : x = midpoint e := by simpa using hxR
      subst x
      change Sum.inr e ∈ s(Sum.inr a, Sum.inl (a : Sym2 V).out.2) at hx
      have ha : a = e := by
        rw [Sym2.mem_iff] at hx
        rcases hx with h | h
        · exact (Sum.inr.inj h).symm
        · exact (Sum.inl_ne_inr h.symm).elim
      subst a
      exact hr

/-- The literal upper enhanced product has exactly the independent squared
prime closed probability on a midpoint frontier. -/
theorem upperLaw_ambientFrontier_midpoint_toReal {p : NNReal} (hp : IntervalParameter p)
    (Sstar : Set graph.edgeSet) (Delta : ℕ) (e : G.edgeSet) :
    (((FK.SourceWindow.upperLaw Sstar cactusSourceDevices.Scycle Delta cactusSourceDevices.L gateQ_pos
      (intervalParameter_lt_one hp).le : ProbabilityMeasure (Configuration graph.edgeSet)) :
      Measure (Configuration graph.edgeSet))
      (ambientFrontier (G := graph) (midpointBase e : Set Vertex)
        ((midpointBase e).finite_toSet))).toReal =
        (1 - FK.prime (gateQ : ℝ) (p : ℝ)) ^ 2 := by
  have hset : {ω : Configuration graph.edgeSet |
      ω (leftSpoke e) = false ∧ ω (rightSpoke e) = false} =
      (({leftSpoke e, rightSpoke e} : Finset graph.edgeSet) : Set graph.edgeSet).pi
        (fun _ => {false}) := by
    ext ω
    simp
  unfold FK.SourceWindow.upperLaw FKLimit.bernoulliProduct
  change (Measure.infinitePi (fun f : graph.edgeSet => bernoulliMeasure true false
      (FK.Phases.upperWeights Sstar cactusSourceDevices.Scycle (Delta - 1)
        (cactusSourceDevices.L - 1) (by positivity : 0 ≤ (p : ℝ))
        (by exact_mod_cast (intervalParameter_lt_one hp).le)
        (by exact_mod_cast gateQ_pos) f))
      (ambientFrontier (G := graph) (midpointBase e : Set Vertex)
        ((midpointBase e).finite_toSet))).toReal = _
  rw [ambientFrontier_singleton_midpoint, hset,
    Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete), ENNReal.toReal_prod]
  have hprod (r : graph.edgeSet → unitInterval) :
      (∏ f ∈ ({leftSpoke e, rightSpoke e} : Finset graph.edgeSet),
        (bernoulliMeasure true false (r f) ({false} : Set Bool)).toReal) =
        ∏ f ∈ ({leftSpoke e, rightSpoke e} : Finset graph.edgeSet), (1 - (r f : ℝ)) := by
    apply Finset.prod_congr rfl
    intro f hf
    rw [bernoulliMeasure_false, ENNReal.toReal_ofReal]
    exact sub_nonneg.mpr (unitInterval.le_one _)
  classical
  rw [hprod, Finset.prod_insert (by simp [leftSpoke_ne_rightSpoke e e]), Finset.prod_singleton]
  have hl := interval_upperWeight_leftSpoke_coe hp Sstar (Delta - 1) e
  have hr := interval_upperWeight_rightSpoke_coe hp Sstar (Delta - 1) e
  have hpair :
    ((FK.Phases.upperWeights Sstar cactusSourceDevices.Scycle (Delta - 1)
        (cactusSourceDevices.L - 1) (by positivity : 0 ≤ (p : ℝ))
        (by exact_mod_cast (intervalParameter_lt_one hp).le)
        (by exact_mod_cast gateQ_pos) (leftSpoke e) : ℝ),
      (FK.Phases.upperWeights Sstar cactusSourceDevices.Scycle (Delta - 1)
        (cactusSourceDevices.L - 1) (by positivity : 0 ≤ (p : ℝ))
        (by exact_mod_cast (intervalParameter_lt_one hp).le)
        (by exact_mod_cast gateQ_pos) (rightSpoke e) : ℝ)) =
      (FK.prime (gateQ : ℝ) (p : ℝ), FK.prime (gateQ : ℝ) (p : ℝ)) := Prod.ext hl hr
  convert congrArg (fun z : ℝ × ℝ => (1 - z.1) * (1 - z.2)) hpair using 1 <;> norm_num [pow_two]

/-- The singleton-base upper stratum is strictly below the corresponding
canonical-region DLR stratum. -/
theorem midpoint_stratumTerm_lt {p : NNReal} (hp : IntervalParameter p)
    (Sstar : Set graph.edgeSet) (Delta : ℕ)
    (μ : ProbabilityMeasure (Configuration graph.edgeSet))
    (hμ : CanonicalRegionDLR (G := graph) gateQ_pos (intervalParameter_lt_one hp).le μ)
    (e : G.edgeSet) :
    stratumTerm (G := graph) gateQ_pos (intervalParameter_lt_one hp).le
      (FK.SourceWindow.upperLaw Sstar cactusSourceDevices.Scycle Delta cactusSourceDevices.L gateQ_pos
        (intervalParameter_lt_one hp).le) (midpointBase e : Set Vertex) (midpointBase e) <
    stratumTerm (G := graph) gateQ_pos (intervalParameter_lt_one hp).le μ
      (midpointBase e : Set Vertex) (midpointBase e) := by
  have hreal := one_sub_prime_sq_lt_measureReal_both_spokes_closed
    gateQ_pos (intervalParameter_pos hp) (intervalParameter_lt_one hp) gateQ_lt_one μ hμ e
  have hup := upperLaw_ambientFrontier_midpoint_toReal hp Sstar Delta e
  apply (ENNReal.toReal_lt_toReal
    (ArbitraryFrontierDefect.fullTerm_ne_top (G := graph) gateQ_pos
      (intervalParameter_lt_one hp).le _ (midpointBase e : Set Vertex) (midpointBase e))
    (ArbitraryFrontierDefect.fullTerm_ne_top (G := graph) gateQ_pos
      (intervalParameter_lt_one hp).le μ (midpointBase e : Set Vertex) (midpointBase e))).1
  rw [stratumTerm_base_self, stratumTerm_base_self,
    exteriorMeasure_frontierExterior_apply, exteriorMeasure_frontierExterior_apply]
  rw [ambientFrontier_singleton_midpoint]
  rw [ambientFrontier_singleton_midpoint] at hup
  exact hup.trans_lt hreal

/-- Every literal enhanced upper series in the explicit interval is strictly
below one, already at the singleton midpoint base. -/
theorem tsum_midpoint_stratumTerm_lt_one {p : NNReal} (hp : IntervalParameter p)
    (Sstar : Set graph.edgeSet) (Delta : ℕ)
    (μ : ProbabilityMeasure (Configuration graph.edgeSet))
    (hμ : CanonicalRegionDLR (G := graph) gateQ_pos (intervalParameter_lt_one hp).le μ)
    (hμfin : FiniteRegionOnFiniteBases (G := graph) μ)
    (hdom : FKLimit.StochasticallyDominates
      (FK.SourceWindow.upperLaw Sstar cactusSourceDevices.Scycle Delta cactusSourceDevices.L gateQ_pos
        (intervalParameter_lt_one hp).le) μ) (e : G.edgeSet) :
    (∑' s : Finset Vertex, stratumTerm (G := graph) gateQ_pos (intervalParameter_lt_one hp).le
      (FK.SourceWindow.upperLaw Sstar cactusSourceDevices.Scycle Delta cactusSourceDevices.L gateQ_pos
        (intervalParameter_lt_one hp).le) (midpointBase e : Set Vertex) s) < 1 := by
  have hstrict := midpoint_stratumTerm_lt hp Sstar Delta μ hμ e
  have htop := ArbitraryFrontierDefect.tsum_fullTerm_ne_top_of_stochasticallyDominates
    (G := graph) gateQ_pos (intervalParameter_lt_one hp).le
    (T := (midpointBase e : Set Vertex)) (by simp : (midpointBase e : Set Vertex).Finite)
    μ (FK.SourceWindow.upperLaw Sstar cactusSourceDevices.Scycle Delta cactusSourceDevices.L gateQ_pos
      (intervalParameter_lt_one hp).le) hμ hμfin hdom
  have hlt := ENNReal.tsum_lt_tsum (i := midpointBase e) htop
    (fun s => ArbitraryFrontierDefect.fullTerm_le_fullTerm_of_stochasticallyDominates
      (G := graph) gateQ_pos (intervalParameter_lt_one hp).le hdom
      (midpointBase e : Set Vertex) s) hstrict
  rw [tsum_stratumTerm_eq_one (G := graph) gateQ_pos (intervalParameter_lt_one hp).le
    μ hμ hμfin (T := (midpointBase e : Set Vertex)) (by simp)] at hlt
  exact hlt

/-- In particular, the literal enhanced dominant cannot satisfy the unit
normalization hypothesis anywhere in this interval. -/
theorem not_hasUnitStratumTotals_upperLaw {p : NNReal} (hp : IntervalParameter p)
    (Sstar : Set graph.edgeSet) (Delta : ℕ)
    (μ : ProbabilityMeasure (Configuration graph.edgeSet))
    (hμ : CanonicalRegionDLR (G := graph) gateQ_pos (intervalParameter_lt_one hp).le μ)
    (hμfin : FiniteRegionOnFiniteBases (G := graph) μ)
    (hdom : FKLimit.StochasticallyDominates
      (FK.SourceWindow.upperLaw Sstar cactusSourceDevices.Scycle Delta cactusSourceDevices.L gateQ_pos
        (intervalParameter_lt_one hp).le) μ) (e : G.edgeSet) :
    ¬ HasUnitStratumTotals (G := graph) gateQ_pos (intervalParameter_lt_one hp).le
      (FK.SourceWindow.upperLaw Sstar cactusSourceDevices.Scycle Delta cactusSourceDevices.L gateQ_pos
        (intervalParameter_lt_one hp).le) := by
  intro hunits
  exact (ne_of_lt (tsum_midpoint_stratumTerm_lt_one hp Sstar Delta μ hμ hμfin hdom e))
    (hunits (midpointBase e : Set Vertex) (by simp : (midpointBase e : Set Vertex).Finite))

/-- On the actual enhanced gate, the literal upper common dominant fails its
unit stratum-total hypothesis at every original parameter in the interval. -/
theorem interval_actualUpperLaw_not_hasUnitStratumTotals {p : NNReal}
    (hp : IntervalParameter p) :
    ¬ HasUnitStratumTotals (G := graph) gateQ_pos (intervalParameter_lt_one hp).le
      (FK.SourceWindow.upperLaw cactusSourceDevices.Sstar cactusSourceDevices.Scycle
        cactusSourceDevices.Delta cactusSourceDevices.L gateQ_pos
        (intervalParameter_lt_one hp).le) := by
  let _ : Nonempty Vertex := ⟨midpoint rootTreeEdge⟩
  obtain ⟨μ, hμW⟩ := FK.SourceUniqueness.sourceWeakLimits_nonempty
    (G := graph) gateQ_pos (intervalParameter_lt_one hp).le
  have hμsrc : μ ∈ FK.SourceUniqueness.SourceFKMeasures
      (G := graph) gateQ_pos (intervalParameter_lt_one hp).le :=
    FK.SourceUniqueness.mem_sourceFKMeasures_of_weak gateQ_pos
      (intervalParameter_lt_one hp).le hμW
  obtain ⟨hdom, hμnp, hmem⟩ := interval_cactus_sourceFKMeasures_common_dominant
    hp μ hμsrc
  let Φ := FreeSourceConvention.convention (G := graph) gateQ_pos
    (intervalParameter_pos hp) (intervalParameter_lt_one hp)
  have hΦ := FreeSourceConvention.convention_isSourceGeometry (G := graph) gateQ_pos
    (intervalParameter_pos hp) (intervalParameter_lt_one hp)
  have hμdlr : μ ∈ SourceDLRMeasures Φ := hmem Φ hΦ
  have hμcanon : CanonicalRegionDLR (G := graph) gateQ_pos
      (intervalParameter_lt_one hp).le μ := by
    exact FreeSourceConvention.canonicalRegionDLR_of_convention gateQ_pos
      (intervalParameter_pos hp) (intervalParameter_lt_one hp) hμdlr
  have hμfin : FiniteRegionOnFiniteBases (G := graph) μ :=
    finiteRegionOnFiniteBases_of_ae_nonPercolating μ hμnp
  exact not_hasUnitStratumTotals_upperLaw hp cactusSourceDevices.Sstar
    cactusSourceDevices.Delta μ hμcanon hμfin hdom rootTreeEdge

end EnhancedUpper

end CactusProbability

end

end FK.CactusMidpointDefect


#check @FK.CactusMidpointDefect.RealDLR.measureReal_openBit_eq_integral_rate
#print axioms FK.CactusMidpointDefect.RealDLR.measureReal_openBit_eq_integral_rate
#check @FK.CactusMidpointDefect.CactusProbability.EnhancedUpper.upperLaw_ambientFrontier_midpoint_toReal
#print axioms FK.CactusMidpointDefect.CactusProbability.EnhancedUpper.upperLaw_ambientFrontier_midpoint_toReal
#check @FK.CactusMidpointDefect.CactusProbability.EnhancedUpper.midpoint_stratumTerm_lt
#print axioms FK.CactusMidpointDefect.CactusProbability.EnhancedUpper.midpoint_stratumTerm_lt
#check @FK.CactusMidpointDefect.CactusProbability.EnhancedUpper.tsum_midpoint_stratumTerm_lt_one
#print axioms FK.CactusMidpointDefect.CactusProbability.EnhancedUpper.tsum_midpoint_stratumTerm_lt_one
#check @FK.CactusMidpointDefect.CactusProbability.EnhancedUpper.not_hasUnitStratumTotals_upperLaw
#print axioms FK.CactusMidpointDefect.CactusProbability.EnhancedUpper.not_hasUnitStratumTotals_upperLaw
#check @FK.CactusMidpointDefect.CactusProbability.EnhancedUpper.interval_actualUpperLaw_not_hasUnitStratumTotals
#print axioms FK.CactusMidpointDefect.CactusProbability.EnhancedUpper.interval_actualUpperLaw_not_hasUnitStratumTotals


#check @FK.CactusMidpointDefect.FreeSourceConvention.convention
#print axioms FK.CactusMidpointDefect.FreeSourceConvention.convention
#check @FK.CactusMidpointDefect.FreeSourceConvention.convention_isSourceGeometry
#print axioms FK.CactusMidpointDefect.FreeSourceConvention.convention_isSourceGeometry
#check @FK.CactusMidpointDefect.FreeSourceConvention.canonicalRegionDLR_of_convention
#print axioms FK.CactusMidpointDefect.FreeSourceConvention.canonicalRegionDLR_of_convention
#check @FK.CactusMidpointDefect.CactusProbability.one_sub_prime_lt_measureReal_right_closed
#print axioms FK.CactusMidpointDefect.CactusProbability.one_sub_prime_lt_measureReal_right_closed
#check @FK.CactusMidpointDefect.CactusProbability.measureReal_both_spokes_closed
#print axioms FK.CactusMidpointDefect.CactusProbability.measureReal_both_spokes_closed
#check @FK.CactusMidpointDefect.CactusProbability.one_sub_prime_sq_lt_measureReal_both_spokes_closed
#print axioms FK.CactusMidpointDefect.CactusProbability.one_sub_prime_sq_lt_measureReal_both_spokes_closed
