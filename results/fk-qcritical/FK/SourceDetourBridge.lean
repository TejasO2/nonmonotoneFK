import FK.HighParameterBoundaryObstruction
import FK.WideRectangleGeometry
import FK.GibbsOrder

/-!
# Detour-sensitive bridges from source boundaries to free rectangular data

The canonical exterior-component boundary is not the constant-free boundary at
an arbitrary exterior. It is nevertheless exactly free when no two distinct
box vertices are joined by an exterior open path. This condition permits open
edges incident to the box; it is strictly weaker than a closed source boundary.

We also record the valid one-sided alternative at `1 ≤ q`: without discarding
any exterior detours, every actual conditional source FK law lies between the
constant-free and constant-wired laws on the *same* exterior. The comparison
passes to arbitrary-exterior weak limits. No equality of source and free weak
limits, and no source-family uniqueness, is asserted.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology Sym2

namespace FK.InfiniteVolume.SourceDetourBridge

open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.Finite FK.Finite.LabelledMultigraph
open FK.Configuration
open CurvatureVariance.Infra.Percolation

noncomputable section

universe u v

variable {V : Type u} [Countable V] {G : SimpleGraph V}

/-- An exterior detour joins two distinct vertices of the finite box after all
interior edges have been closed. Such detours are precisely what can make the
canonical exterior-component boundary coarser than the free boundary. -/
def HasExteriorDetour {B : FiniteBox G.edgeSet}
    (data : SimpleGraphBoxData G (fun _ : ℕ => B)) (η : B.Exterior) : Prop :=
  ∃ x y : B.Vertex, x ≠ y ∧
    OpenConnected G (closeInside B η) Set.univ (data.vertex 0 x) (data.vertex 0 y)

/-- No exterior open path joins two distinct box vertices. Open exterior
branches, and even infinitely many open edges, are allowed. -/
def DetourFree {B : FiniteBox G.edgeSet}
    (data : SimpleGraphBoxData G (fun _ : ℕ => B)) (η : B.Exterior) : Prop :=
  ∀ {x y : B.Vertex}, x ≠ y →
    ¬ OpenConnected G (closeInside B η) Set.univ (data.vertex 0 x) (data.vertex 0 y)

omit [Countable V] in
lemma not_detourFree_iff {B : FiniteBox G.edgeSet}
    (data : SimpleGraphBoxData G (fun _ : ℕ => B)) (η : B.Exterior) :
    ¬ DetourFree data η ↔ HasExteriorDetour data η := by
  classical
  simp only [DetourFree, HasExteriorDetour, not_forall, not_not]
  constructor
  · rintro ⟨x, y, hxy, hconn⟩
    exact ⟨x, y, hxy, hconn⟩
  · rintro ⟨x, y, hxy, hconn⟩
    exact ⟨x, y, hxy, hconn⟩

omit [Countable V] in
/-- Closing exterior edges preserves detour-freeness. -/
lemma detourFree_of_exterior_le {B : FiniteBox G.edgeSet}
    (data : SimpleGraphBoxData G (fun _ : ℕ => B)) {η ζ : B.Exterior}
    (hle : η ≤ ζ) (hζ : DetourFree data ζ) : DetourFree data η := by
  have hclose : closeInside B η ≤ closeInside B ζ := by
    intro e
    by_cases he : e ∈ B.edges
    · simp [closeInside, FiniteBox.glue, he]
    · simpa [closeInside, FiniteBox.glue, he] using hle ⟨e, he⟩
  intro x y hxy hconn
  exact hζ hxy (OpenConnected.mono_config hconn hclose)

omit [Countable V] in
/-- Global-configuration form of downward stability: every configuration below
a detour-free dominating configuration is itself detour-free. -/
lemma detourFree_of_config_le {B : FiniteBox G.edgeSet}
    (data : SimpleGraphBoxData G (fun _ : ℕ => B)) {ω ζ : Configuration G.edgeSet}
    (hle : ω ≤ ζ)
    (hζ : DetourFree data (FKLimit.exteriorRestriction B.edges ζ)) :
    DetourFree data (FKLimit.exteriorRestriction B.edges ω) := by
  exact detourFree_of_exterior_le data
    (η := FKLimit.exteriorRestriction B.edges ω)
    (ζ := FKLimit.exteriorRestriction B.edges ζ) (fun e => hle e.1) hζ

/-- With no exterior detours, the actual canonical source partition is exactly
the finite graph's free boundary. No closed-boundary hypothesis is needed. -/
theorem free_partition_of_detourFree {B : FiniteBox G.edgeSet}
    (data : SimpleGraphBoxData G (fun _ : ℕ => B)) {η : B.Exterior}
    (hη : DetourFree data η) :
    data.free.partition 0 η = B.graph.freeBoundary := by
  apply Setoid.ext
  intro x y
  change OpenConnected G (closeInside B η) Set.univ
    (data.vertex 0 x) (data.vertex 0 y) ↔ x = y
  constructor
  · intro hxy
    by_contra hne
    exact hη hne hxy
  · rintro rfl
    exact OpenConnected.refl _ _ _

/-- Conversely, every nonfree canonical source partition has an explicit
exterior detour. Thus detour-freeness is not merely a sufficient condition. -/
theorem detourFree_of_free_partition {B : FiniteBox G.edgeSet}
    (data : SimpleGraphBoxData G (fun _ : ℕ => B)) {η : B.Exterior}
    (hη : data.free.partition 0 η = B.graph.freeBoundary) : DetourFree data η := by
  intro x y hxy hconn
  have hr : (data.free.partition 0 η).r x y := hconn
  rw [hη] at hr
  exact hxy hr

/-- Exact detour/free-boundary characterization for the canonical source
exterior-component convention. -/
theorem detourFree_iff_free_partition {B : FiniteBox G.edgeSet}
    (data : SimpleGraphBoxData G (fun _ : ℕ => B)) (η : B.Exterior) :
    DetourFree data η ↔ data.free.partition 0 η = B.graph.freeBoundary :=
  ⟨free_partition_of_detourFree data, detourFree_of_free_partition data⟩

/-- The normalized source conditional law is the free rectangular kernel on a
detour-free exterior, retaining that exterior rather than replacing it by the
closed exterior. -/
theorem conditionalLaw_eq_free_of_detourFree {B : FiniteBox G.edgeSet}
    (data : SimpleGraphBoxData G (fun _ : ℕ => B)) {η : B.Exterior}
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) (hη : DetourFree data η) :
    B.conditionalLaw hq hp (data.free.partition 0) η =
      B.conditionalLaw hq hp (fun _ => B.graph.freeBoundary) η := by
  apply Subtype.ext
  change Measure.map (fun ω : B.Interior => B.glue (η, ω))
      (B.graph.fkMeasure hq hp (data.free.partition 0 η)) =
    Measure.map (fun ω : B.Interior => B.glue (η, ω))
      (B.graph.fkMeasure hq hp B.graph.freeBoundary)
  rw [free_partition_of_detourFree data hη]

/-- A closed source boundary gives a particularly convenient detour-free
exterior. This is only the already-known special case of the characterization
above, included to make the comparison of hypotheses explicit. -/
theorem detourFree_of_boundaryClosed {B : FiniteBox G.edgeSet}
    (data : SimpleGraphBoxData G (fun _ : ℕ => B))
    (hinj : Function.Injective (data.vertex 0)) {ω : Configuration G.edgeSet}
    (hω : BoundaryClosed (SourceBoundary (fun _ : ℕ => B) data) 0 ω) :
    DetourFree data (FKLimit.exteriorRestriction B.edges ω) := by
  apply detourFree_of_free_partition
  change data.geometry.components 0 (FKLimit.exteriorRestriction B.edges ω) =
    B.graph.freeBoundary
  rw [openPathSetoid_components_eq_of_closedBoundary (fun _ : ℕ => B) data hω]
  exact FK.HighParameterSourceDLR.free_partition_closedExterior data hinj

/-- Finite conditional FK laws are stochastically ordered by wiring on every
increasing global event, with the same exterior retained on both sides. -/
theorem stochasticallyDominates_conditionalLaw_of_wiring_le
    {E : Type v} [Countable E] (B : FiniteBox E) {q p : NNReal}
    (hq : 1 ≤ q) (hp0 : 0 < p) (hp1 : p < 1)
    {ξ ζ : B.BoundaryPartition} (hξζ : ξ ≤ ζ) (η : B.Exterior) :
    FKLimit.StochasticallyDominates
      (B.conditionalLaw (lt_of_lt_of_le zero_lt_one hq) hp1.le (fun _ => ζ) η)
      (B.conditionalLaw (lt_of_lt_of_le zero_lt_one hq) hp1.le (fun _ => ξ) η) := by
  classical
  intro A hA hAup
  apply (probMeasure_apply_le_iff _ _ A).mpr
  have hupper : IsUpperSet ((fun x : B.Interior => B.glue (η, x)) ⁻¹' A) := by
    intro x y hxy hx
    exact hAup (B.glue_mono η hxy) hx
  change Measure.map (fun x : B.Interior => B.glue (η, x))
      (B.graph.fkMeasure (lt_of_lt_of_le zero_lt_one hq) hp1.le ξ) A ≤
    Measure.map (fun x : B.Interior => B.glue (η, x))
      (B.graph.fkMeasure (lt_of_lt_of_le zero_lt_one hq) hp1.le ζ) A
  rw [Measure.map_apply (B.measurable_glue_const_left η) hA,
    Measure.map_apply (B.measurable_glue_const_left η) hA]
  exact B.graph.fkMeasure_mono_wiring hq hp0 hp1 hξζ hupper

/-- The detour-sensitive source conditional law has a valid free/wired sandwich
when `1 ≤ q`. The middle partition is arbitrary, so exterior connections are
not silently replaced by free ones. -/
theorem conditionalLaw_free_wired_sandwich {E : Type v} [Countable E] (B : FiniteBox E)
    {q p : NNReal} (hq : 1 ≤ q) (hp0 : 0 < p) (hp1 : p < 1)
    (α : B.Exterior → B.BoundaryPartition) (η : B.Exterior) :
    FKLimit.StochasticallyDominates
        (B.conditionalLaw (lt_of_lt_of_le zero_lt_one hq) hp1.le α η)
        (B.conditionalLaw (lt_of_lt_of_le zero_lt_one hq) hp1.le
          (fun _ => B.graph.freeBoundary) η) ∧
      FKLimit.StochasticallyDominates
        (B.conditionalLaw (lt_of_lt_of_le zero_lt_one hq) hp1.le
          (fun _ => B.graph.wiredBoundary) η)
        (B.conditionalLaw (lt_of_lt_of_le zero_lt_one hq) hp1.le α η) := by
  exact ⟨stochasticallyDominates_conditionalLaw_of_wiring_le B hq hp0 hp1
      (B.graph.freeBoundary_le (α η)) η,
    stochasticallyDominates_conditionalLaw_of_wiring_le B hq hp0 hp1
      (B.graph.le_wiredBoundary (α η)) η⟩

/-- The preceding one-sided bridge passes to arbitrary-exterior conditional
weak limits, including source schedules with arbitrary exterior detours. -/
theorem tendsto_conditionalLaw_free_wired_sandwich {E : Type v} [Countable E]
    (box : ℕ → FiniteBox E) {q p : NNReal}
    (hq : 1 ≤ q) (hp0 : 0 < p) (hp1 : p < 1)
    (α : ∀ n, (box n).Exterior → (box n).BoundaryPartition)
    (η : ∀ n, (box n).Exterior)
    (μfree μ μwired : ProbabilityMeasure (Configuration E))
    (hfree : Tendsto (fun n => (box n).conditionalLaw
      (lt_of_lt_of_le zero_lt_one hq) hp1.le
      (fun _ => (box n).graph.freeBoundary) (η n)) atTop (𝓝 μfree))
    (hμ : Tendsto (fun n => (box n).conditionalLaw
      (lt_of_lt_of_le zero_lt_one hq) hp1.le (α n) (η n)) atTop (𝓝 μ))
    (hwired : Tendsto (fun n => (box n).conditionalLaw
      (lt_of_lt_of_le zero_lt_one hq) hp1.le
      (fun _ => (box n).graph.wiredBoundary) (η n)) atTop (𝓝 μwired)) :
    FKLimit.StochasticallyDominates μ μfree ∧
      FKLimit.StochasticallyDominates μwired μ := by
  constructor
  · exact FKLimit.stochasticallyDominates_of_tendsto hfree hμ
      (fun n => (conditionalLaw_free_wired_sandwich (box n) hq hp0 hp1 (α n) (η n)).1)
  · exact FKLimit.stochasticallyDominates_of_tendsto hμ hwired
      (fun n => (conditionalLaw_free_wired_sandwich (box n) hq hp0 hp1 (α n) (η n)).2)

/-- Eventual detour-freeness gives an eventual equality of the *whole* source
and free conditional-law sequences, at every positive `q` and admissible `p`. -/
theorem eventuallyEq_conditionalLaw_free_of_eventually_detourFree
    (box : ℕ → FiniteBox G.edgeSet)
    (data : ∀ n, SimpleGraphBoxData G (fun _ : ℕ => box n))
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) (η : ∀ n, (box n).Exterior)
    (hη : ∀ᶠ n in atTop, DetourFree (data n) (η n)) :
    (fun n => (box n).conditionalLaw hq hp ((data n).free.partition 0) (η n)) =ᶠ[atTop]
      (fun n => (box n).conditionalLaw hq hp
        (fun _ => (box n).graph.freeBoundary) (η n)) := by
  filter_upwards [hη] with n hn
  exact conditionalLaw_eq_free_of_detourFree (data n) hq hp hn

/-- Consequently, eventual detour-freeness identifies source and free
conditional weak limits to each prescribed law. This is an exact geometric
reduction, not an assertion that arbitrary source limits are free. -/
theorem tendsto_source_iff_tendsto_free_of_eventually_detourFree
    (box : ℕ → FiniteBox G.edgeSet)
    (data : ∀ n, SimpleGraphBoxData G (fun _ : ℕ => box n))
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) (η : ∀ n, (box n).Exterior)
    (hη : ∀ᶠ n in atTop, DetourFree (data n) (η n))
    (μ : ProbabilityMeasure (Configuration G.edgeSet)) :
    Tendsto (fun n => (box n).conditionalLaw hq hp ((data n).free.partition 0) (η n))
        atTop (𝓝 μ) ↔
      Tendsto (fun n => (box n).conditionalLaw hq hp
        (fun _ => (box n).graph.freeBoundary) (η n)) atTop (𝓝 μ) := by
  have heq := eventuallyEq_conditionalLaw_free_of_eventually_detourFree
    box data hq hp η hη
  constructor
  · intro hsource
    exact Tendsto.congr' heq hsource
  · intro hfree
    exact Tendsto.congr' heq.symm hfree

/-- The existence of a conditional weak limit is likewise identical on an
eventually detour-free schedule. -/
theorem exists_source_limit_iff_exists_free_limit_of_eventually_detourFree
    (box : ℕ → FiniteBox G.edgeSet)
    (data : ∀ n, SimpleGraphBoxData G (fun _ : ℕ => box n))
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) (η : ∀ n, (box n).Exterior)
    (hη : ∀ᶠ n in atTop, DetourFree (data n) (η n)) :
    (∃ μ, Tendsto (fun n => (box n).conditionalLaw hq hp
        ((data n).free.partition 0) (η n)) atTop (𝓝 μ)) ↔
      (∃ μ, Tendsto (fun n => (box n).conditionalLaw hq hp
        (fun _ => (box n).graph.freeBoundary) (η n)) atTop (𝓝 μ)) := by
  constructor <;> rintro ⟨μ, hμ⟩ <;> refine ⟨μ, ?_⟩
  · exact (tendsto_source_iff_tendsto_free_of_eventually_detourFree
      box data hq hp η hη μ).mp hμ
  · exact (tendsto_source_iff_tendsto_free_of_eventually_detourFree
      box data hq hp η hη μ).mpr hμ

/-- If detour-freeness occurs infinitely often, one can select a genuine
strictly increasing subsequence on which source and free conditional laws agree
pointwise. The theorem supplies the common cofinal selection but does not claim
existence or uniqueness of its weak limits. -/
theorem exists_strictMono_source_conditionalLaw_eq_free_of_frequently_detourFree
    (box : ℕ → FiniteBox G.edgeSet)
    (data : ∀ n, SimpleGraphBoxData G (fun _ : ℕ => box n))
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) (η : ∀ n, (box n).Exterior)
    (hη : ∃ᶠ n in atTop, DetourFree (data n) (η n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m,
      (box (φ m)).conditionalLaw hq hp ((data (φ m)).free.partition 0) (η (φ m)) =
        (box (φ m)).conditionalLaw hq hp
          (fun _ => (box (φ m)).graph.freeBoundary) (η (φ m)) := by
  obtain ⟨φ, hφ, _hφ0, hφη⟩ := exists_strictMono_of_frequently hη 0
  refine ⟨φ, hφ, fun m => ?_⟩
  exact conditionalLaw_eq_free_of_detourFree (data (φ m)) hq hp (hφη m)

end
end FK.InfiniteVolume.SourceDetourBridge

/-! ## An actual grid example with two open exterior spokes but no detour -/

namespace FK.HighParameterBoundaryObstruction.TwoOpenSpokes

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology Sym2
open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.ConventionGeometry
open FK.InfiniteVolume.SourceDetourBridge
open FK.Finite FK.Finite.LabelledMultigraph
open FK.Configuration
open FK.PlaneTopology.GridFrontier
open CurvatureVariance.Infra.Percolation

noncomputable section

/-- Open precisely the west and east sides of the unit square. Unlike the
three-edge detour, these two branches do not connect `sw` to `se`. -/
def config : Configuration gridGraph.edgeSet := fun e =>
  decide (e = westEdge ∨ e = eastEdge)

/-- The same configuration as an exterior of the one-bond box. -/
noncomputable def exterior : bondBox.Exterior :=
  FKLimit.exteriorRestriction bondBox.edges config

lemma config_west : config westEdge = true := by
  simp [config]

lemma not_boundaryClosed :
    ¬ BoundaryClosed (SourceBoundary (fun _ : ℕ => bondBox) bondData) 0 config := by
  intro hclosed
  have hmem : westEdge ∈ SourceBoundary (fun _ : ℕ => bondBox) bondData 0 := by
    refine ⟨westEdge_not_mem, ⟨false, ?_⟩⟩
    change sw ∈ (westEdge.1 : Sym2 GridV)
    exact Sym2.mem_mk_left _ _
  have hfalse := hclosed westEdge hmem
  rw [config_west] at hfalse
  contradiction

lemma west_or_east_of_closeInside_open {e : gridGraph.edgeSet}
    (he : closeInside bondBox exterior e = true) : e = westEdge ∨ e = eastEdge := by
  by_cases hbox : e ∈ bondBox.edges
  · simp [closeInside, FiniteBox.glue, hbox] at he
  · simpa [closeInside, FiniteBox.glue, hbox, exterior,
      FKLimit.exteriorRestriction, config] using he

/-- Every open walk starting in the western spoke remains in that spoke. -/
lemma end_mem_westernSpoke {a b : GridV} (p : gridGraph.Walk a b)
    (hp : IsOpenIn (closeInside bondBox exterior) Set.univ p)
    (ha : a = sw ∨ a = nw) : b = sw ∨ b = nw := by
  induction p with
  | nil => exact ha
  | @cons a b c hab p ih =>
      rw [isOpenIn_cons] at hp
      have hedge := west_or_east_of_closeInside_open hp.1.2
      let e : gridGraph.edgeSet := ⟨s(a, b), hab⟩
      have hedge' : e = westEdge ∨ e = eastEdge := hedge
      have hb : b = sw ∨ b = nw := by
        rcases hedge' with hw | he
        · have hs := congrArg (fun z : gridGraph.edgeSet => (z.1 : Sym2 GridV)) hw
          change s(a, b) = s(sw, nw) at hs
          rw [Sym2.eq_iff] at hs
          rcases hs with h | h
          · exact Or.inr h.2
          · exact Or.inl h.2
        · have hs := congrArg (fun z : gridGraph.edgeSet => (z.1 : Sym2 GridV)) he
          change s(a, b) = s(ne, se) at hs
          rw [Sym2.eq_iff] at hs
          rcases ha with rfl | rfl <;>
            rcases hs with h | h <;>
            simp [sw, nw, ne, se] at h
      exact ih hp.2 hb

/-- The two open spokes do not form an exterior connection across the box. -/
theorem not_openConnected_sw_se :
    ¬ OpenConnected gridGraph (closeInside bondBox exterior) Set.univ sw se := by
  rintro ⟨p, hp⟩
  have h := end_mem_westernSpoke p hp (Or.inl rfl)
  rcases h with h | h <;> simp [sw, se, nw] at h

/-- The canonical source boundary is free even though two source-boundary
edges are open. -/
theorem detourFree : DetourFree bondData exterior := by
  intro x y hxy hconn
  cases x <;> cases y
  · exact hxy rfl
  · exact not_openConnected_sw_se (by simpa [bondData] using hconn)
  · exact not_openConnected_sw_se (by
      simpa [bondData] using openConnected_symm hconn)
  · exact hxy rfl

theorem free_partition : bondData.free.partition 0 exterior = bondBox.graph.freeBoundary :=
  free_partition_of_detourFree bondData detourFree

/-- Exact free all-open mass at the two-spoke exterior, in contrast to the
three-edge-detour value `p`. -/
theorem free_allOpen_mass {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) :
    bondBox.graph.fkPMF hq hp (bondData.free.partition 0 exterior)
      bondBox.graph.allOpen = FK.Exploration.FKCoupling.primeNN q p := by
  rw [free_partition]
  exact bondBox_free_allOpen_mass hq hp

/-- The two global conditional laws agree while retaining the two open exterior
spokes. This is a restricted source-to-free bridge, not a pointwise assertion
at arbitrary exteriors. -/
theorem conditionalLaw_eq_free {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1) :
    bondBox.conditionalLaw hq hp (bondData.free.partition 0) exterior =
      bondBox.conditionalLaw hq hp (fun _ => bondBox.graph.freeBoundary) exterior :=
  FK.InfiniteVolume.SourceDetourBridge.conditionalLaw_eq_free_of_detourFree
    bondData hq hp detourFree

end
end FK.HighParameterBoundaryObstruction.TwoOpenSpokes

/-! ## Global source data for the actual wide rectangles -/

namespace FK.PlaneTopology.WideRectangleDualLimit

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology Sym2
open FK.InfiniteVolume FK.InfiniteVolume.ConventionTransport
open FK.Finite FK.FinitePlane FK.Configuration
open FK.PlaneTopology.GridFrontier FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair FK.PlaneTopology.GridRectangleCofinal
open FK.PlaneTopology.GridRectangleDualLimit

noncomputable section

/-- The ordinary primal global-vertex data for the non-square wide exhaustion.
The dual-source data already public in `WideRectangleGeometry` is not reused or
renamed: these are the actual primal rectangle vertices and bond labels. -/
noncomputable def widePrimalSourceData : SimpleGraphBoxData gridGraph wideExhaustion.box where
  vertex k := wideVertex k
  endpoint k e := by
    let e' : ↥(wideEdges k) := ⟨e.1, e.2⟩
    have h := (wideGlobalEmbedding k).primal.endpoint ((wideLocalEdgeEquiv k).symm e')
    change s(wideVertex k
        ((rectanglePrimal (wideM k) (wideN k)).source ((wideLocalEdgeEquiv k).symm e')),
      wideVertex k
        ((rectanglePrimal (wideM k) (wideN k)).target ((wideLocalEdgeEquiv k).symm e'))) =
      (widePrimalLabel k ((wideLocalEdgeEquiv k).symm e') : Sym2 GridV) at h
    change s(wideVertex k
        ((rectanglePrimal (wideM k) (wideN k)).source ((wideLocalEdgeEquiv k).symm e')),
      wideVertex k
        ((rectanglePrimal (wideM k) (wideN k)).target ((wideLocalEdgeEquiv k).symm e'))) = e'.1.1
    rw [widePrimalLabel_wideLocalEdgeEquiv_symm] at h
    exact h

lemma widePrimalSourceData_vertex_injective (k : ℕ) :
    Function.Injective (widePrimalSourceData.vertex k) := by
  exact wideVertex_injective k

end
end FK.PlaneTopology.WideRectangleDualLimit

/-! ## Exact instantiations on square and non-square free rectangles -/

namespace FK.InfiniteVolume.SourceDetourBridge.Rectangles

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical Topology Sym2
open FK.InfiniteVolume FK.InfiniteVolume.ConventionTransport
open FK.Finite FK.FinitePlane FK.Configuration
open FK.PlaneTopology.GridFrontier FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.GridRectangleCellRepair FK.PlaneTopology.GridRectangleCofinal
open FK.PlaneTopology.GridRectangleDualLimit
open FK.PlaneTopology.WideRectangleDualLimit

noncomputable section

/-- On a detour-free exterior of an actual square stage, the canonical source
law is literally the previously used free rectangular conditional law. -/
theorem square_conditionalLaw_eq_free_of_detourFree
    (k : ℕ) {η : (stageBox k).Exterior} {q p : NNReal}
    (hq : 0 < q) (hp : p ≤ 1)
    (hη : DetourFree (NestedFinDLR.constantBoxData stagePrimalData k) η) :
    (stageBox k).conditionalLaw hq hp (stagePrimalData.free.partition k) η =
      (stageBox k).conditionalLaw hq hp
        (fun _ => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) η := by
  exact conditionalLaw_eq_free_of_detourFree
    (NestedFinDLR.constantBoxData stagePrimalData k) hq hp hη

/-- The same restricted bridge on the actual `2k × 4k` wide rectangle, with no
square-stage renaming or dual substitution. -/
theorem wide_conditionalLaw_eq_free_of_detourFree
    (k : ℕ) {η : (wideBox k).Exterior} {q p : NNReal}
    (hq : 0 < q) (hp : p ≤ 1)
    (hη : DetourFree (NestedFinDLR.constantBoxData widePrimalSourceData k) η) :
    (wideBox k).conditionalLaw hq hp (widePrimalSourceData.free.partition k) η =
      (wideBox k).conditionalLaw hq hp
        (fun _ => (rectanglePrimal (wideM k) (wideN k)).freeBoundary) η := by
  exact conditionalLaw_eq_free_of_detourFree
    (NestedFinDLR.constantBoxData widePrimalSourceData k) hq hp hη

/-- At `q ≥ 1`, arbitrary-detour canonical source limits along the genuine
square rectangles are sandwiched by constant-free and constant-wired limits on
precisely the same exterior schedule. -/
theorem tendsto_square_source_free_wired_sandwich
    {q p : NNReal} (hq : 1 ≤ q) (hp0 : 0 < p) (hp1 : p < 1)
    (η : ∀ k, (stageBox k).Exterior)
    (μfree μ μwired : ProbabilityMeasure (Configuration gridGraph.edgeSet))
    (hfree : Tendsto (fun k => (stageBox k).conditionalLaw
      (lt_of_lt_of_le zero_lt_one hq) hp1.le
      (fun _ => (rectanglePrimal (stageDim k) (stageDim k)).freeBoundary) (η k))
      atTop (𝓝 μfree))
    (hμ : Tendsto (fun k => (stageBox k).conditionalLaw
      (lt_of_lt_of_le zero_lt_one hq) hp1.le (stagePrimalData.free.partition k) (η k))
      atTop (𝓝 μ))
    (hwired : Tendsto (fun k => (stageBox k).conditionalLaw
      (lt_of_lt_of_le zero_lt_one hq) hp1.le
      (fun _ => (stageBox k).graph.wiredBoundary) (η k)) atTop (𝓝 μwired)) :
    FKLimit.StochasticallyDominates μ μfree ∧
      FKLimit.StochasticallyDominates μwired μ := by
  exact tendsto_conditionalLaw_free_wired_sandwich stageExhaustion.box hq hp0 hp1
    (fun k => stagePrimalData.free.partition k) η μfree μ μwired hfree hμ hwired

end
end FK.InfiniteVolume.SourceDetourBridge.Rectangles

#check @FK.InfiniteVolume.SourceDetourBridge.detourFree_iff_free_partition
#print axioms FK.InfiniteVolume.SourceDetourBridge.detourFree_iff_free_partition
#check @FK.InfiniteVolume.SourceDetourBridge.conditionalLaw_eq_free_of_detourFree
#print axioms FK.InfiniteVolume.SourceDetourBridge.conditionalLaw_eq_free_of_detourFree
#check @FK.InfiniteVolume.SourceDetourBridge.conditionalLaw_free_wired_sandwich
#print axioms FK.InfiniteVolume.SourceDetourBridge.conditionalLaw_free_wired_sandwich
#check @FK.InfiniteVolume.SourceDetourBridge.tendsto_conditionalLaw_free_wired_sandwich
#print axioms FK.InfiniteVolume.SourceDetourBridge.tendsto_conditionalLaw_free_wired_sandwich
#check @FK.HighParameterBoundaryObstruction.TwoOpenSpokes.not_boundaryClosed
#print axioms FK.HighParameterBoundaryObstruction.TwoOpenSpokes.not_boundaryClosed
#check @FK.HighParameterBoundaryObstruction.TwoOpenSpokes.detourFree
#print axioms FK.HighParameterBoundaryObstruction.TwoOpenSpokes.detourFree
#check @FK.HighParameterBoundaryObstruction.TwoOpenSpokes.free_allOpen_mass
#print axioms FK.HighParameterBoundaryObstruction.TwoOpenSpokes.free_allOpen_mass
#check @FK.HighParameterBoundaryObstruction.TwoOpenSpokes.conditionalLaw_eq_free
#print axioms FK.HighParameterBoundaryObstruction.TwoOpenSpokes.conditionalLaw_eq_free

#check @FK.InfiniteVolume.SourceDetourBridge.free_partition_of_detourFree
#print axioms FK.InfiniteVolume.SourceDetourBridge.free_partition_of_detourFree
#check @FK.InfiniteVolume.SourceDetourBridge.detourFree_of_boundaryClosed
#print axioms FK.InfiniteVolume.SourceDetourBridge.detourFree_of_boundaryClosed
#check @FK.InfiniteVolume.SourceDetourBridge.stochasticallyDominates_conditionalLaw_of_wiring_le
#print axioms FK.InfiniteVolume.SourceDetourBridge.stochasticallyDominates_conditionalLaw_of_wiring_le
#check @FK.InfiniteVolume.SourceDetourBridge.eventuallyEq_conditionalLaw_free_of_eventually_detourFree
#print axioms FK.InfiniteVolume.SourceDetourBridge.eventuallyEq_conditionalLaw_free_of_eventually_detourFree
#check @FK.InfiniteVolume.SourceDetourBridge.tendsto_source_iff_tendsto_free_of_eventually_detourFree
#print axioms FK.InfiniteVolume.SourceDetourBridge.tendsto_source_iff_tendsto_free_of_eventually_detourFree
#check @FK.InfiniteVolume.SourceDetourBridge.exists_source_limit_iff_exists_free_limit_of_eventually_detourFree
#print axioms FK.InfiniteVolume.SourceDetourBridge.exists_source_limit_iff_exists_free_limit_of_eventually_detourFree
#check @FK.InfiniteVolume.SourceDetourBridge.exists_strictMono_source_conditionalLaw_eq_free_of_frequently_detourFree
#print axioms FK.InfiniteVolume.SourceDetourBridge.exists_strictMono_source_conditionalLaw_eq_free_of_frequently_detourFree
#check @FK.HighParameterBoundaryObstruction.TwoOpenSpokes.not_openConnected_sw_se
#print axioms FK.HighParameterBoundaryObstruction.TwoOpenSpokes.not_openConnected_sw_se
#check @FK.HighParameterBoundaryObstruction.TwoOpenSpokes.free_partition
#print axioms FK.HighParameterBoundaryObstruction.TwoOpenSpokes.free_partition
#check @FK.PlaneTopology.WideRectangleDualLimit.widePrimalSourceData
#print axioms FK.PlaneTopology.WideRectangleDualLimit.widePrimalSourceData
#check @FK.PlaneTopology.WideRectangleDualLimit.widePrimalSourceData_vertex_injective
#print axioms FK.PlaneTopology.WideRectangleDualLimit.widePrimalSourceData_vertex_injective
#check @FK.InfiniteVolume.SourceDetourBridge.Rectangles.square_conditionalLaw_eq_free_of_detourFree
#print axioms FK.InfiniteVolume.SourceDetourBridge.Rectangles.square_conditionalLaw_eq_free_of_detourFree
#check @FK.InfiniteVolume.SourceDetourBridge.Rectangles.wide_conditionalLaw_eq_free_of_detourFree
#print axioms FK.InfiniteVolume.SourceDetourBridge.Rectangles.wide_conditionalLaw_eq_free_of_detourFree
#check @FK.InfiniteVolume.SourceDetourBridge.Rectangles.tendsto_square_source_free_wired_sandwich
#print axioms FK.InfiniteVolume.SourceDetourBridge.Rectangles.tendsto_square_source_free_wired_sandwich
#check @FK.InfiniteVolume.SourceDetourBridge.detourFree_of_exterior_le
#print axioms FK.InfiniteVolume.SourceDetourBridge.detourFree_of_exterior_le
#check @FK.InfiniteVolume.SourceDetourBridge.detourFree_of_config_le
#print axioms FK.InfiniteVolume.SourceDetourBridge.detourFree_of_config_le
