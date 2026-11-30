import FK.SquareLatticeStarInterval
import FK.SubcriticalPercolation

/-!
# Essential elementary-cycle enhancement with inhomogeneous bond rates

Each elementary square of the square lattice has an independent activation.
Activation opens exactly the four bonds of that square. Adjacent active
squares have connected boundaries, so the active-cell process dominates the
usual independent site process on the same two-dimensional lattice. Unlike
the existing incidence-star example, these devices are source-selected cycles,
and adjoining active cells meet along an edge.

The base bond coordinates may have arbitrary inhomogeneous rates. Coordinatewise
stochastic domination proves a strict ordinary/enhanced contrast uniformly for
all bond profiles bounded by a rate `p < 1/4`. This is a concrete independent
product reference model, not an FK law, an `UpperWindow`, or the general AG
strict-shift theorem.
-/

open Set MeasureTheory ProbabilityTheory
open CurvatureVariance.Infra.Percolation
open scoped Sym2 ENNReal unitInterval

namespace FK.SquareCycleEnhancement

open FK.PlaneTopology.GridFrontier
open FK.EssentialEnhancement
open FK.AGImplant

noncomputable section

/-- The square-lattice origin. -/
def origin : GridV := (0, 0)

/-- East and north neighbours of a vertex. -/
def east (v : GridV) : GridV := (v.1 + 1, v.2)
def north (v : GridV) : GridV := (v.1, v.2 + 1)

/-- The four boundary bonds of the elementary square based at `v`. -/
def southBond (v : GridV) : gridGraph.edgeSet :=
  ⟨s(v, east v), gridAdj_fst_add v.1 v.2⟩

def eastBond (v : GridV) : gridGraph.edgeSet :=
  ⟨s(east v, north (east v)), gridAdj_snd_add (v.1 + 1) v.2⟩

def northBond (v : GridV) : gridGraph.edgeSet :=
  ⟨s(north v, north (east v)), gridAdj_fst_add v.1 (v.2 + 1)⟩

def westBond (v : GridV) : gridGraph.edgeSet :=
  ⟨s(v, north v), gridAdj_snd_add v.1 v.2⟩

/-- A source-selected device opens precisely its elementary square's boundary. -/
def cellSupport (v : GridV) : Set gridGraph.edgeSet :=
  {southBond v, eastBond v, northBond v, westBond v}

lemma cellSupport_finite (v : GridV) : (cellSupport v).Finite := by
  simp [cellSupport]

/-- Uniform finite range: every device has at most four bonds. -/
lemma cellSupport_ncard_le_four (v : GridV) : (cellSupport v).ncard ≤ 4 := by
  unfold cellSupport
  have h1 := Set.ncard_insert_le (southBond v)
    ({eastBond v, northBond v, westBond v} : Set gridGraph.edgeSet)
  have h2 := Set.ncard_insert_le (eastBond v)
    ({northBond v, westBond v} : Set gridGraph.edgeSet)
  have h3 := Set.ncard_insert_le (northBond v)
    ({westBond v} : Set gridGraph.edgeSet)
  have h4 : ({westBond v} : Set gridGraph.edgeSet).ncard = 1 := Set.ncard_singleton _
  omega

lemma southBond_mem_cellSupport (v : GridV) : southBond v ∈ cellSupport v := by
  simp [cellSupport]
lemma eastBond_mem_cellSupport (v : GridV) : eastBond v ∈ cellSupport v := by
  simp [cellSupport]
lemma northBond_mem_cellSupport (v : GridV) : northBond v ∈ cellSupport v := by
  simp [cellSupport]
lemma westBond_mem_cellSupport (v : GridV) : westBond v ∈ cellSupport v := by
  simp [cellSupport]

/-- Activation opens each of the four cell bonds. -/
lemma device_open_cell (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV)
    {v : GridV} (hv : χ (Sum.inr v) = true) {e : gridGraph.edgeSet}
    (he : e ∈ cellSupport v) : deviceConfig cellSupport χ e = true :=
  deviceConfig_eq_true_of_mem cellSupport χ v e hv he

lemma open_southBond (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV)
    {v : GridV} (hv : χ (Sum.inr v) = true) :
    deviceConfig cellSupport χ (southBond v) = true :=
  device_open_cell χ hv (southBond_mem_cellSupport v)

lemma open_eastBond (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV)
    {v : GridV} (hv : χ (Sum.inr v) = true) :
    deviceConfig cellSupport χ (eastBond v) = true :=
  device_open_cell χ hv (eastBond_mem_cellSupport v)

lemma open_northBond (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV)
    {v : GridV} (hv : χ (Sum.inr v) = true) :
    deviceConfig cellSupport χ (northBond v) = true :=
  device_open_cell χ hv (northBond_mem_cellSupport v)

lemma open_westBond (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV)
    {v : GridV} (hv : χ (Sum.inr v) = true) :
    deviceConfig cellSupport χ (westBond v) = true :=
  device_open_cell χ hv (westBond_mem_cellSupport v)

/-- Reversing an open walk preserves open connectedness. -/
lemma openConnected_reverse {ω : gridGraph.edgeSet → Bool} {u v : GridV}
    (h : OpenConnected gridGraph ω Set.univ u v) :
    OpenConnected gridGraph ω Set.univ v u := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by
    intro d hd
    have hd' : d.symm ∈ p.darts := SimpleGraph.Walk.mem_darts_reverse.mp hd
    simpa using hp d.symm hd'⟩

/-- The other corners of an active cell are connected to its base. -/
lemma connected_east (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV)
    {v : GridV} (hv : χ (Sum.inr v) = true) :
    OpenConnected gridGraph (deviceConfig cellSupport χ) Set.univ v (east v) := by
  exact OpenConnected.of_adj (southBond v).property (Set.mem_univ _)
    (open_southBond χ hv)

lemma connected_northeast (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV)
    {v : GridV} (hv : χ (Sum.inr v) = true) :
    OpenConnected gridGraph (deviceConfig cellSupport χ) Set.univ v (north (east v)) := by
  apply (connected_east χ hv).trans
  exact OpenConnected.of_adj (eastBond v).property (Set.mem_univ _)
    (open_eastBond χ hv)

lemma connected_north (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV)
    {v : GridV} (hv : χ (Sum.inr v) = true) :
    OpenConnected gridGraph (deviceConfig cellSupport χ) Set.univ v (north v) := by
  apply (connected_northeast χ hv).trans
  have hadj : gridGraph.Adj (north (east v)) (north v) := (northBond v).property.symm
  apply OpenConnected.of_adj hadj (Set.mem_univ _)
  have he : (⟨s(north (east v), north v), hadj⟩ :
      gridGraph.edgeSet) = northBond v := Subtype.ext Sym2.eq_swap
  rw [he]
  exact open_northBond χ hv

/-- Every elementary-cell device is essential for the actual open-double-ray
property, witnessed by its south bond on a horizontal double ray. -/
theorem cell_essential (v : GridV) : DeviceEssential gridGraph cellSupport v := by
  apply deviceEssential_of_onDoubleRay cellSupport v (southBond_mem_cellSupport v)
  refine ⟨FK.SquareLatticeStarInterval.axisDoubleRayAt v, 0, ?_⟩
  apply Subtype.ext
  simp [southBond, east, DoubleRay.edge,
    FK.SquareLatticeStarInterval.axisDoubleRayAt]

/-- The site label of a cell is its base vertex. -/
def cellOrigin (x : BBR.Site 2) : GridV := (x 0, x 1)

lemma cellOrigin_injective : Function.Injective cellOrigin := by
  intro x y h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  funext i
  fin_cases i
  · exact h0
  · exact h1

lemma cellOrigin_zero : cellOrigin 0 = origin := by
  rfl

lemma cellOrigin_add_single_zero_pos (x : BBR.Site 2) :
    cellOrigin (x + Pi.single (0 : Fin 2) 1) = east (cellOrigin x) := by
  apply Prod.ext <;> simp [cellOrigin, east]

lemma cellOrigin_add_single_zero_neg (x : BBR.Site 2) :
    cellOrigin x = east (cellOrigin (x + Pi.single (0 : Fin 2) (-1))) := by
  apply Prod.ext <;> simp [cellOrigin, east]

lemma cellOrigin_add_single_one_pos (x : BBR.Site 2) :
    cellOrigin (x + Pi.single (1 : Fin 2) 1) = north (cellOrigin x) := by
  apply Prod.ext <;> simp [cellOrigin, north]

lemma cellOrigin_add_single_one_neg (x : BBR.Site 2) :
    cellOrigin x = north (cellOrigin (x + Pi.single (1 : Fin 2) (-1))) := by
  apply Prod.ext <;> simp [cellOrigin, north]

/-- Adjacent active cells have open-connected base vertices. -/
lemma cell_adj_openConnected (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV)
    {x y : BBR.Site 2} (hxy : BBR.Adj x y)
    (hx : χ (Sum.inr (cellOrigin x)) = true)
    (hy : χ (Sum.inr (cellOrigin y)) = true) :
    OpenConnected gridGraph (deviceConfig cellSupport χ) Set.univ
      (cellOrigin x) (cellOrigin y) := by
  obtain ⟨u, hu, rfl⟩ := (BBR.adj_iff_exists_unitVec x y).mp hxy
  obtain ⟨i, t, ht, rfl⟩ := (BBR.isUnitVec_iff u).mp hu
  fin_cases i
  · rcases ht with rfl | rfl
    · change OpenConnected gridGraph (deviceConfig cellSupport χ) Set.univ
        (cellOrigin x) (cellOrigin (x + Pi.single (0 : Fin 2) 1))
      rw [cellOrigin_add_single_zero_pos]
      exact connected_east χ hx
    · change OpenConnected gridGraph (deviceConfig cellSupport χ) Set.univ
        (cellOrigin x) (cellOrigin (x + Pi.single (0 : Fin 2) (-1)))
      have hconn := openConnected_reverse (connected_east χ hy)
      change OpenConnected gridGraph (deviceConfig cellSupport χ) Set.univ
        (east (cellOrigin (x + Pi.single (0 : Fin 2) (-1))))
        (cellOrigin (x + Pi.single (0 : Fin 2) (-1))) at hconn
      rw [← cellOrigin_add_single_zero_neg x] at hconn
      exact hconn
  · rcases ht with rfl | rfl
    · change OpenConnected gridGraph (deviceConfig cellSupport χ) Set.univ
        (cellOrigin x) (cellOrigin (x + Pi.single (1 : Fin 2) 1))
      rw [cellOrigin_add_single_one_pos]
      exact connected_north χ hx
    · change OpenConnected gridGraph (deviceConfig cellSupport χ) Set.univ
        (cellOrigin x) (cellOrigin (x + Pi.single (1 : Fin 2) (-1)))
      have hconn := openConnected_reverse (connected_north χ hy)
      change OpenConnected gridGraph (deviceConfig cellSupport χ) Set.univ
        (north (cellOrigin (x + Pi.single (1 : Fin 2) (-1))))
        (cellOrigin (x + Pi.single (1 : Fin 2) (-1))) at hconn
      rw [← cellOrigin_add_single_one_neg x] at hconn
      exact hconn

/-- Ordinary bonds extracted from a joint bond/activation configuration. -/
def baseBondConfig (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV) :
    gridGraph.edgeSet → Bool := fun e => χ (Sum.inl e)

lemma measurable_baseBondConfig : Measurable baseBondConfig := by
  apply measurable_pi_iff.2
  intro e
  exact measurable_pi_apply (Sum.inl e)

/-- The enhanced bond map is measurable: each bond has only countably many
potential cell activations, with no independence assertion after the OR map. -/
lemma measurable_deviceConfig_cellSupport : Measurable (deviceConfig cellSupport) := by
  classical
  apply measurable_pi_iff.2
  intro e
  change Measurable (fun χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV =>
    if AddsEdge cellSupport χ e then true else χ (Sum.inl e))
  apply Measurable.ite
  · have hset : {χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV |
        AddsEdge cellSupport χ e} =
        ⋃ z ∈ {z : GridV | e ∈ cellSupport z},
          (fun χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV =>
            χ (Sum.inr z)) ⁻¹' {true} := by
      ext χ
      simp only [AddsEdge, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, hz, he⟩
        exact ⟨z, he, hz⟩
      · rintro ⟨z, he, hz⟩
        exact ⟨z, hz, he⟩
    rw [hset]
    exact MeasurableSet.biUnion (Set.to_countable _)
      (fun z _hz => (measurable_pi_apply (Sum.inr z)) (measurableSet_singleton true))
  · exact measurable_const
  · exact measurable_pi_apply _

/-- Independent inhomogeneous bonds and independent inhomogeneous cell
activations. No independence is claimed for the resulting enhanced bonds. -/
def cycleLaw (r : gridGraph.edgeSet → unitInterval) (a : GridV → unitInterval) :
    ProbabilityMeasure (FK.AGPeeling.JointConfig gridGraph.edgeSet GridV) :=
  FKLimit.bernoulliProduct (Sum.elim r a)

/-- The ordinary bond marginal is the original inhomogeneous product law. -/
theorem map_baseBondConfig_cycleLaw (r : gridGraph.edgeSet → unitInterval)
    (a : GridV → unitInterval) :
    Measure.map baseBondConfig (cycleLaw r a : Measure _) =
      (FKLimit.bernoulliProduct r : Measure _) := by
  have hinj : Function.Injective
      (fun e : gridGraph.edgeSet => (Sum.inl e : gridGraph.edgeSet ⊕ GridV)) :=
    fun _ _ h => Sum.inl.inj h
  change Measure.map (fun (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV)
      (e : gridGraph.edgeSet) => χ (Sum.inl e))
    (Measure.infinitePi (fun z : gridGraph.edgeSet ⊕ GridV =>
      bernoulliMeasure true false (Sum.elim r a z))) =
    Measure.infinitePi (fun e : gridGraph.edgeSet => bernoulliMeasure true false (r e))
  rw [Measure.map_infinitePi_infinitePi_of_inj hinj]
  rfl

/-- Root percolation of the enhanced bond configuration, pulled back to the
joint independent bond/activation space. -/
def EnhancedRootEvent : Set (FK.AGPeeling.JointConfig gridGraph.edgeSet GridV) :=
  deviceEvent cellSupport (FK.AGShift.RootPercolating gridGraph origin)

lemma measurableSet_enhancedRootEvent : MeasurableSet EnhancedRootEvent := by
  exact (FK.AGShift.measurableSet_rootPercolating gridGraph origin
    FK.SquareLatticeStar.grid_connected).preimage measurable_deviceConfig_cellSupport

lemma isUpperSet_enhancedRootEvent : IsUpperSet EnhancedRootEvent := by
  exact isUpperSet_deviceEvent cellSupport (isUpperSet_infiniteOpenCluster origin)

/-- The active cells as a site configuration on the same two-dimensional lattice. -/
def coarseActive (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV) : Set (BBR.Site 2) :=
  {x | χ (Sum.inr (cellOrigin x)) = true}

/-- Every active-site path becomes an open enhanced bond path between cell origins. -/
lemma cell_openConnected_of_containsPath
    (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV)
    {x y : BBR.Site 2} (h : BBR.ContainsPath (coarseActive χ) x y) :
    OpenConnected gridGraph (deviceConfig cellSupport χ) Set.univ
      (cellOrigin x) (cellOrigin y) := by
  obtain ⟨P, hP, hx, hy, hA⟩ := h
  induction P generalizing x with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst a
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hy
      subst y
      exact OpenConnected.refl _ _ _
    | cons b t =>
      simp only [List.getLast?_cons_cons] at hy
      have hxb : BBR.Adj x b := hP.1.2.rel
      have hfirst := cell_adj_openConnected χ hxb
        (hA x List.mem_cons_self) (hA b (List.mem_cons_of_mem _ List.mem_cons_self))
      apply hfirst.trans
      apply ih (x := b)
        ⟨⟨List.cons_ne_nil _ _, hP.1.2.of_cons⟩, hP.2.of_cons⟩ rfl hy
      intro z hz
      exact hA z (List.mem_cons_of_mem _ hz)

/-- An infinite active-cell cluster at zero gives an infinite enhanced bond
cluster at the square-lattice origin. -/
lemma root_of_coarse_infinite (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV)
    (h : BBR.OriginInInfiniteCluster (coarseActive χ)) : χ ∈ EnhancedRootEvent := by
  change {v | OpenConnected gridGraph (deviceConfig cellSupport χ) Set.univ origin v}.Infinite
  change {x | BBR.ContainsPath (coarseActive χ) 0 x}.Infinite at h
  have himage : (cellOrigin '' {x | BBR.ContainsPath (coarseActive χ) 0 x}).Infinite :=
    h.image (fun a _ b _ hab => cellOrigin_injective hab)
  apply Set.Infinite.mono
    (s := cellOrigin '' {x | BBR.ContainsPath (coarseActive χ) 0 x})
    (t := {v | OpenConnected gridGraph (deviceConfig cellSupport χ) Set.univ origin v})
    ?_ himage
  rintro v ⟨x, hx, rfl⟩
  rw [← cellOrigin_zero]
  exact cell_openConnected_of_containsPath χ hx

lemma measurable_coarseActive : Measurable coarseActive := by
  change Measurable (fun (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV) =>
    openSet (fun x : BBR.Site 2 => χ (Sum.inr (cellOrigin x))))
  apply measurable_openSet.comp
  exact measurable_pi_iff.2 fun x =>
    measurable_pi_apply (X := fun _ : gridGraph.edgeSet ⊕ GridV => Bool)
      (Sum.inr (cellOrigin x))

/-- With constant activation rate `s`, the active-cell marginal is exactly
BBR's independent site law. -/
theorem map_coarseActive_cycleLaw (r : gridGraph.edgeSet → unitInterval)
    (s : unitInterval) :
    Measure.map coarseActive (cycleLaw r (fun _ => s) : Measure _) = BBR.sitePerc 2 s := by
  have hinj : Function.Injective
      (fun x : BBR.Site 2 => (Sum.inr (cellOrigin x) : gridGraph.edgeSet ⊕ GridV)) :=
    fun _ _ h => cellOrigin_injective (Sum.inr.inj h)
  have hrestrict : Measurable
      (fun (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV) (x : BBR.Site 2) =>
        χ (Sum.inr (cellOrigin x))) :=
    measurable_pi_iff.2 fun x =>
      measurable_pi_apply (X := fun _ : gridGraph.edgeSet ⊕ GridV => Bool)
        (Sum.inr (cellOrigin x))
  have hcomp : coarseActive = openSet ∘
      (fun (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV) (x : BBR.Site 2) =>
        χ (Sum.inr (cellOrigin x))) := rfl
  have hprod : (cycleLaw r (fun _ => s) : Measure _) =
      Measure.infinitePi (fun z : gridGraph.edgeSet ⊕ GridV =>
        bernoulliMeasure true false (Sum.elim r (fun _ => s) z)) := rfl
  rw [hcomp, ← Measure.map_map measurable_openSet hrestrict, hprod,
    Measure.map_infinitePi_infinitePi_of_inj hinj]
  change Measure.map openSet
    (FKLimit.bernoulliProduct (fun _ : BBR.Site 2 => s) : Measure _) = BBR.sitePerc 2 s
  rw [FK.EssentialWindow.map_openSet_bernoulliProduct,
    PercLib.Probability.prodBernoulli_const]
  rfl

/-- Positive BBR site percolation forces positive enhanced root percolation for
every inhomogeneous ordinary bond profile. -/
theorem enhancedRootEvent_ne_zero (r : gridGraph.edgeSet → unitInterval)
    (s : unitInterval) (hs : BBR.theta0 2 s ≠ 0) :
    (cycleLaw r (fun _ => s) : Measure _) EnhancedRootEvent ≠ 0 := by
  have hpre : (cycleLaw r (fun _ => s) : Measure _)
      (coarseActive ⁻¹' {A : Set (BBR.Site 2) | BBR.OriginInInfiniteCluster A}) ≠ 0 := by
    rw [← Measure.map_apply measurable_coarseActive
      FK.SquareLatticeStar.measurableSet_originInfinite, map_coarseActive_cycleLaw]
    intro hzero
    apply hs
    unfold BBR.theta0
    rw [hzero]
    rfl
  intro hevent
  apply hpre
  have hsub : coarseActive ⁻¹'
      {A : Set (BBR.Site 2) | BBR.OriginInInfiniteCluster A} ⊆ EnhancedRootEvent := by
    intro χ hχ
    exact root_of_coarse_infinite χ hχ
  exact measure_mono_null (μ := (cycleLaw r (fun _ => s) : Measure _)) hsub hevent

theorem enhancedRootEvent_pos (r : gridGraph.edgeSet → unitInterval)
    (s : unitInterval) (hs : BBR.theta0 2 s ≠ 0) :
    0 < (cycleLaw r (fun _ => s) : Measure _) EnhancedRootEvent :=
  (pos_iff_ne_zero).2 (enhancedRootEvent_ne_zero r s hs)

/-- One-sided domination upgrades positive enhanced percolation to every
activation profile bounded below by the successful constant rate. -/
theorem enhancedRootEvent_pos_of_activation_le
    {s : unitInterval} (hs : BBR.theta0 2 s ≠ 0)
    (r : gridGraph.edgeSet → unitInterval) (a : GridV → unitInterval)
    (ha : (fun _ => s) ≤ a) :
    0 < (cycleLaw r a : Measure _) EnhancedRootEvent := by
  have hle : (cycleLaw r (fun _ => s) : Measure _) EnhancedRootEvent ≤
      (cycleLaw r a : Measure _) EnhancedRootEvent := by
    apply FK.EssentialWindow.measure_le_of_stochasticallyDominates
      (ν := cycleLaw r a) (μ := cycleLaw r (fun _ => s)) ?_
      measurableSet_enhancedRootEvent isUpperSet_enhancedRootEvent
    apply FK.EssentialWindow.stochasticallyDominates_bernoulliProduct_of_le
    intro z
    cases z with
    | inl e => exact le_rfl
    | inr v => exact ha v
  exact (enhancedRootEvent_pos r s hs).trans_le hle

/-- Coordinatewise domination by a homogeneous first-moment-subcritical rate
makes every inhomogeneous ordinary bond product nonpercolating at the root. -/
theorem baseProduct_root_eq_zero_of_le {p : unitInterval}
    (hp : (p : ℝ) * 4 < 1) (r : gridGraph.edgeSet → unitInterval)
    (hr : r ≤ fun _ => p) :
    (FKLimit.bernoulliProduct r : Measure _)
      (FK.AGShift.RootPercolating gridGraph origin) = 0 := by
  apply FK.EssentialWindow.measure_eq_zero_of_stochasticallyDominates
    (ν := FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet => p))
    (μ := FKLimit.bernoulliProduct r)
    (FK.EssentialWindow.stochasticallyDominates_bernoulliProduct_of_le hr)
    (FK.AGShift.measurableSet_rootPercolating gridGraph origin
      FK.SquareLatticeStar.grid_connected)
    (isUpperSet_infiniteOpenCluster origin)
  change (FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet => p) : Measure _)
    {ω | {x | OpenConnected gridGraph ω Set.univ origin x}.Infinite} = 0
  rw [← FK.EssentialWindow.percolationProb_eq_fkLimit]
  exact FK.SquareLatticeStarInterval.ordinary_nonpercolating_of_first_moment hp

/-- **Strict enhancement comparison for inhomogeneous reference rates.**  One
interior activation lower bound works throughout `0 < p < 1/4`: every ordinary
bond profile `r ≤ p` has zero root percolation, while every cell-activation
profile `a ≥ s` gives positive enhanced root percolation. -/
theorem strict_comparison_inhomogeneous_interval :
    ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧
      ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 / 4 →
        ∀ (r : gridGraph.edgeSet → unitInterval) (a : GridV → unitInterval),
          r ≤ (fun _ => p) → (fun _ => s) ≤ a →
            (FKLimit.bernoulliProduct r : Measure _)
                (FK.AGShift.RootPercolating gridGraph origin) = 0 ∧
              0 < (cycleLaw r a : Measure _) EnhancedRootEvent := by
  obtain ⟨s, hs0, hs1, hs⟩ := FK.SquareLatticeStar.exists_interior_sitePercolating_rate
  refine ⟨s, hs0, hs1, fun p hp0 hp14 r a hr ha => ⟨?_, ?_⟩⟩
  · apply baseProduct_root_eq_zero_of_le (p := p) _ r hr
    norm_num at hp14 ⊢
    linarith
  · exact enhancedRootEvent_pos_of_activation_le hs r a ha

/-- The actual enhanced bond law, obtained by pushing the independent joint law
through the cell-activation OR map. -/
noncomputable def enhancedBondLaw (r : gridGraph.edgeSet → unitInterval)
    (a : GridV → unitInterval) : Measure (gridGraph.edgeSet → Bool) :=
  Measure.map (deviceConfig cellSupport) (cycleLaw r a : Measure _)

theorem enhancedBondLaw_rootPercolating (r : gridGraph.edgeSet → unitInterval)
    (a : GridV → unitInterval) :
    enhancedBondLaw r a (FK.AGShift.RootPercolating gridGraph origin) =
      (cycleLaw r a : Measure _) EnhancedRootEvent := by
  rw [enhancedBondLaw, Measure.map_apply measurable_deviceConfig_cellSupport
    (FK.AGShift.measurableSet_rootPercolating gridGraph origin
      FK.SquareLatticeStar.grid_connected)]
  rfl

/-- The source coupling between the original inhomogeneous bonds and their
cell-enhanced configuration. -/
noncomputable def cycleCoupling (r : gridGraph.edgeSet → unitInterval)
    (a : GridV → unitInterval) :
    Measure ((gridGraph.edgeSet → Bool) × (gridGraph.edgeSet → Bool)) :=
  Measure.map (fun χ => (baseBondConfig χ, deviceConfig cellSupport χ))
    (cycleLaw r a : Measure _)

lemma measurable_cycleCoupling_map :
    Measurable (fun χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV =>
      (baseBondConfig χ, deviceConfig cellSupport χ)) :=
  measurable_baseBondConfig.prodMk measurable_deviceConfig_cellSupport

theorem cycleCoupling_fst (r : gridGraph.edgeSet → unitInterval)
    (a : GridV → unitInterval) :
    Measure.map Prod.fst (cycleCoupling r a) =
      (FKLimit.bernoulliProduct r : Measure _) := by
  rw [cycleCoupling, Measure.map_map measurable_fst measurable_cycleCoupling_map]
  exact map_baseBondConfig_cycleLaw r a

theorem cycleCoupling_snd (r : gridGraph.edgeSet → unitInterval)
    (a : GridV → unitInterval) :
    Measure.map Prod.snd (cycleCoupling r a) = enhancedBondLaw r a := by
  rw [cycleCoupling, Measure.map_map measurable_snd measurable_cycleCoupling_map]
  rfl

/-- The common source configuration orders every coupled pair pointwise. -/
theorem base_le_enhanced (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV) :
    baseBondConfig χ ≤ deviceConfig cellSupport χ := by
  intro e
  simp only [baseBondConfig, deviceConfig]
  split_ifs <;> simp

/-- Strict comparison directly between the ordinary and enhanced bond
marginals of the same independently generated source. -/
theorem exists_cycleCoupling_strict_comparison_inhomogeneous_interval :
    ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧
      ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 / 4 →
        ∀ (r : gridGraph.edgeSet → unitInterval) (a : GridV → unitInterval),
          r ≤ (fun _ => p) → (fun _ => s) ≤ a →
            Measure.map Prod.fst (cycleCoupling r a)
                (FK.AGShift.RootPercolating gridGraph origin) = 0 ∧
              0 < Measure.map Prod.snd (cycleCoupling r a)
                (FK.AGShift.RootPercolating gridGraph origin) := by
  obtain ⟨s, hs0, hs1, hs⟩ := strict_comparison_inhomogeneous_interval
  refine ⟨s, hs0, hs1, fun p hp0 hp14 r a hr ha => ⟨?_, ?_⟩⟩
  · rw [cycleCoupling_fst]
    exact (hs p hp0 hp14 r a hr ha).1
  · rw [cycleCoupling_snd, enhancedBondLaw_rootPercolating]
    exact (hs p hp0 hp14 r a hr ha).2

end

end FK.SquareCycleEnhancement

#check @FK.SquareCycleEnhancement.cell_essential
#print axioms FK.SquareCycleEnhancement.cell_essential

#check @FK.SquareCycleEnhancement.map_baseBondConfig_cycleLaw
#print axioms FK.SquareCycleEnhancement.map_baseBondConfig_cycleLaw

#check @FK.SquareCycleEnhancement.baseProduct_root_eq_zero_of_le
#print axioms FK.SquareCycleEnhancement.baseProduct_root_eq_zero_of_le

#check @FK.SquareCycleEnhancement.strict_comparison_inhomogeneous_interval
#print axioms FK.SquareCycleEnhancement.strict_comparison_inhomogeneous_interval

#check @FK.SquareCycleEnhancement.exists_cycleCoupling_strict_comparison_inhomogeneous_interval
#print axioms FK.SquareCycleEnhancement.exists_cycleCoupling_strict_comparison_inhomogeneous_interval
