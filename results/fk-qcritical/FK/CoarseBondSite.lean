import FK.ClassicalBurtonKeane
import FK.ReferenceBaseline
import FK.SubcriticalBaseline
import FK.SquareLatticeStar
import FK.BernoulliDuality

/-!
# Exact-one ordinary bond percolation on the square lattice

An outgoing-east/outgoing-north two-bond block is planted at every site.  The
blocks are disjoint and their ANDs are independent.  A supercritical coarse
site cluster is therefore a subcluster of ordinary bond percolation.  Together
with the proved Peierls bound and Burton--Keane assembly this gives a genuine
interior ordinary-bond exact-one phase, and exact-one above the repository's
actual root threshold.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.OrdinaryExactOne

open FK.PlaneTopology.GridFrontier
open FK.InfiniteVolume.ConventionGeometry
open FK.InfiniteVolume.ConventionTransport
open FK.ClusterCover
open FK.InfiniteClusterErgodicity

noncomputable section

/-- The usual identification of BBR's two-dimensional sites with `Z²`. -/
def coarseVertex (x : BBR.Site 2) : GridV := (x 0, x 1)

lemma coarseVertex_injective : Function.Injective coarseVertex := by
  intro x y h
  funext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- The east and north endpoints of the block at `x`. -/
def eastVertex (x : BBR.Site 2) : GridV := (x 0 + 1, x 1)
def northVertex (x : BBR.Site 2) : GridV := (x 0, x 1 + 1)

lemma eastAdj (x : BBR.Site 2) : gridGraph.Adj (coarseVertex x) (eastVertex x) :=
  gridAdj_fst_add (x 0) (x 1)

lemma northAdj (x : BBR.Site 2) : gridGraph.Adj (coarseVertex x) (northVertex x) :=
  gridAdj_snd_add (x 0) (x 1)

def eastEdge (x : BBR.Site 2) : gridGraph.edgeSet :=
  ⟨s(coarseVertex x, eastVertex x), eastAdj x⟩
def northEdge (x : BBR.Site 2) : gridGraph.edgeSet :=
  ⟨s(coarseVertex x, northVertex x), northAdj x⟩

lemma site_eq_of_eastEdge_eq {x y : BBR.Site 2} (h : eastEdge x = eastEdge y) : x = y := by
  have hs := congrArg Subtype.val h
  change s((x 0, x 1), (x 0 + 1, x 1)) =
    s((y 0, y 1), (y 0 + 1, y 1)) at hs
  rcases Sym2.eq_iff.mp hs with hp | hp
  · apply coarseVertex_injective
    exact Prod.ext (congrArg Prod.fst hp.1) (congrArg Prod.snd hp.1)
  · have h₀ := congrArg Prod.fst hp.1
    have h₁ := congrArg Prod.fst hp.2
    dsimp at h₀ h₁
    omega

lemma site_eq_of_northEdge_eq {x y : BBR.Site 2} (h : northEdge x = northEdge y) : x = y := by
  have hs := congrArg Subtype.val h
  change s((x 0, x 1), (x 0, x 1 + 1)) =
    s((y 0, y 1), (y 0, y 1 + 1)) at hs
  rcases Sym2.eq_iff.mp hs with hp | hp
  · apply coarseVertex_injective
    exact Prod.ext (congrArg Prod.fst hp.1) (congrArg Prod.snd hp.1)
  · have h₀ := congrArg Prod.snd hp.1
    have h₁ := congrArg Prod.snd hp.2
    dsimp at h₀ h₁
    omega

lemma eastEdge_ne_northEdge (x y : BBR.Site 2) : eastEdge x ≠ northEdge y := by
  intro h
  have hs := congrArg Subtype.val h
  change s((x 0, x 1), (x 0 + 1, x 1)) =
    s((y 0, y 1), (y 0, y 1 + 1)) at hs
  rcases Sym2.eq_iff.mp hs with hp | hp
  · have h₀ := congrArg Prod.fst hp.1
    have h₁ := congrArg Prod.fst hp.2
    dsimp at h₀ h₁
    omega
  · have h₀ := congrArg Prod.fst hp.1
    have h₁ := congrArg Prod.fst hp.2
    dsimp at h₀ h₁
    omega

/-- Every site owns its outgoing east and north bond. -/
def orientedEdge (z : BBR.Site 2 × Fin 2) : gridGraph.edgeSet :=
  match z.2 with
  | 0 => eastEdge z.1
  | 1 => northEdge z.1

lemma orientedEdge_injective : Function.Injective orientedEdge := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  fin_cases i <;> fin_cases j
  · change eastEdge x = eastEdge y at h
    have hxy := site_eq_of_eastEdge_eq h
    subst y
    rfl
  · change eastEdge x = northEdge y at h
    exact (eastEdge_ne_northEdge x y h).elim
  · change northEdge x = eastEdge y at h
    exact (eastEdge_ne_northEdge y x h.symm).elim
  · change northEdge x = northEdge y at h
    have hxy := site_eq_of_northEdge_eq h
    subst y
    rfl

lemma orientedEdge_surjective : Function.Surjective orientedEdge := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
      rcases u with ⟨a, b⟩
      rcases v with ⟨c, d⟩
      change gridAdj (a, b) (c, d) at he
      rcases he with ⟨hac, hbd | hdb⟩ | ⟨hbd, hac | hca⟩
      · refine ⟨(![c, d], 1), ?_⟩
        apply Subtype.ext
        simp [orientedEdge, northEdge, coarseVertex, northVertex] <;> dsimp at * <;> omega
      · refine ⟨(![a, b], 1), ?_⟩
        apply Subtype.ext
        simp [orientedEdge, northEdge, coarseVertex, northVertex] <;> dsimp at * <;> omega
      · refine ⟨(![c, d], 0), ?_⟩
        apply Subtype.ext
        simp [orientedEdge, eastEdge, coarseVertex, eastVertex] <;> dsimp at * <;> omega
      · refine ⟨(![a, b], 0), ?_⟩
        apply Subtype.ext
        simp [orientedEdge, eastEdge, coarseVertex, eastVertex] <;> dsimp at * <;> omega

/-- The outgoing blocks give an exact coordinate equivalence. -/
noncomputable def orientedEdgeEquiv : (BBR.Site 2 × Fin 2) ≃ gridGraph.edgeSet :=
  Equiv.ofBijective orientedEdge ⟨orientedEdge_injective, orientedEdge_surjective⟩

@[simp] lemma orientedEdgeEquiv_zero (x : BBR.Site 2) :
    orientedEdgeEquiv (x, 0) = eastEdge x := rfl

@[simp] lemma orientedEdgeEquiv_one (x : BBR.Site 2) :
    orientedEdgeEquiv (x, 1) = northEdge x := rfl

/-- The square of a unit parameter, as a unit parameter. -/
def squareRate (p : unitInterval) : unitInterval :=
  ⟨(p : ℝ) ^ 2, sq_nonneg _, by nlinarith [p.2.1, p.2.2]⟩

@[simp] lemma coe_squareRate (p : unitInterval) :
    (squareRate p : ℝ) = (p : ℝ) ^ 2 := rfl

/-- The AND of a site's two outgoing bonds. -/
def bothOpen (ω : Fin 2 → Bool) : Bool := ω 0 && ω 1

/-- A two-coordinate Bernoulli product pushed through AND is exactly Bernoulli
at the squared parameter. -/
theorem infinitePi_map_bothOpen (p : unitInterval) :
    (Measure.infinitePi (fun _ : Fin 2 => bernoulliMeasure true false p)).map
      bothOpen = bernoulliMeasure true false (squareRate p) := by
  let z : Fin 2 → Bool := ![false, false]
  let o : Fin 2 → Bool := ![false, true]
  let t : Fin 2 → Bool := ![true, false]
  have hpre : bothOpen ⁻¹' {false} = (↑({z, o, t} : Finset (Fin 2 → Bool)) : Set _) := by
    ext b
    have hb : b = ![b 0, b 1] := by
      funext k
      fin_cases k <;> rfl
    rw [hb]
    cases h0 : b 0 <;> cases h1 : b 1 <;> simp [bothOpen, z, o, t]
  have hfalse :
      (Measure.infinitePi (fun _ : Fin 2 => bernoulliMeasure true false p))
          (bothOpen ⁻¹' {false}) =
        bernoulliMeasure true false (squareRate p) {false} := by
    rw [hpre, ← sum_measure_singleton]
    simp [Measure.infinitePi_singleton_of_fintype, Fin.prod_univ_two,
      bernoulliMeasure_false, z, o, t]
    apply (ENNReal.toReal_eq_toReal_iff'
      (by
        simp only [← ENNReal.coe_mul, ← ENNReal.coe_add]
        exact ENNReal.coe_ne_top)
      (by exact ENNReal.coe_ne_top)).mp
    simp only [← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_toReal]
    norm_cast
    apply Subtype.ext
    simp [squareRate]
    ring
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton b)]
  cases b with
  | false => exact hfalse
  | true =>
      have hpretrue : bothOpen ⁻¹' {true} = (bothOpen ⁻¹' {false})ᶜ := by
        ext b
        cases hb : bothOpen b <;> simp [hb]
      rw [hpretrue, measure_compl (measurableSet_singleton false |>.preimage (by fun_prop))
        (measure_ne_top _ _), hfalse]
      simp only [measure_univ, bernoulliMeasure_true, bernoulliMeasure_false]
      apply ENNReal.sub_eq_of_eq_add (by simp)
      rw [← ENNReal.ofReal_add (unitInterval.nonneg _)
        (sub_nonneg.mpr (unitInterval.le_one _))]
      simp

/-- The independent bond bits grouped by their owning site. -/
def labelLaw (p : unitInterval) : Measure (BBR.Site 2 × Fin 2 → Bool) :=
  Measure.infinitePi (fun _ : BBR.Site 2 × Fin 2 => bernoulliMeasure true false p)

/-- Coarse site occupation on actual bonds and on labelled bonds. -/
def activeConfig (ω : gridGraph.edgeSet → Bool) (x : BBR.Site 2) : Bool :=
  ω (eastEdge x) && ω (northEdge x)

def labelActive (ω : BBR.Site 2 × Fin 2 → Bool) (x : BBR.Site 2) : Bool :=
  ω (x, 0) && ω (x, 1)

lemma measurable_activeConfig : Measurable activeConfig := by
  apply measurable_pi_iff.2
  intro x
  fun_prop [activeConfig]

lemma activeConfig_comp_reindex :
    activeConfig ∘ (MeasurableEquiv.piCongrLeft (fun _ : gridGraph.edgeSet => Bool)
      orientedEdgeEquiv) = labelActive := by
  funext ω x
  have h0 : (MeasurableEquiv.piCongrLeft (fun _ : gridGraph.edgeSet => Bool)
      orientedEdgeEquiv) ω (eastEdge x) = ω (x, 0) := by
    have hb : orientedEdgeEquiv (x, 0) = eastEdge x := rfl
    rw [← hb]
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : gridGraph.edgeSet => Bool) orientedEdgeEquiv ω (x, 0)
  have h1 : (MeasurableEquiv.piCongrLeft (fun _ : gridGraph.edgeSet => Bool)
      orientedEdgeEquiv) ω (northEdge x) = ω (x, 1) := by
    have hb : orientedEdgeEquiv (x, 1) = northEdge x := rfl
    rw [← hb]
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : gridGraph.edgeSet => Bool) orientedEdgeEquiv ω (x, 1)
  change activeConfig ((MeasurableEquiv.piCongrLeft (fun _ : gridGraph.edgeSet => Bool)
    orientedEdgeEquiv) ω) x = labelActive ω x
  unfold activeConfig labelActive
  rw [h0, h1]

/-- Reindexing the labelled product recovers ordinary bond percolation. -/
theorem map_reindex_labelLaw (p : unitInterval) :
    Measure.map (MeasurableEquiv.piCongrLeft (fun _ : gridGraph.edgeSet => Bool)
      orientedEdgeEquiv) (labelLaw p) = percolation gridGraph p := by
  change Measure.map (MeasurableEquiv.piCongrLeft (fun _ : gridGraph.edgeSet => Bool)
    orientedEdgeEquiv) (FK.Configuration.bernoulliProduct (fun _ => p)) = _
  exact FK.Configuration.map_reindex_bernoulliProduct orientedEdgeEquiv (fun _ => p)

/-- The exact independent coarse site law on the labelled coordinates. -/
theorem map_labelActive (p : unitInterval) :
    Measure.map labelActive (labelLaw p) = bernoulliProduct (BBR.Site 2) (squareRate p) := by
  let C := MeasurableEquiv.curry (BBR.Site 2) (Fin 2) Bool
  have hdecomp : labelActive =
      (fun (f : BBR.Site 2 → Fin 2 → Bool) x => bothOpen (f x)) ∘ C := rfl
  rw [hdecomp, labelLaw, ← Measure.map_map (by fun_prop) (by fun_prop)]
  change Measure.map (fun (f : BBR.Site 2 → Fin 2 → Bool) x => bothOpen (f x))
    (Measure.map C (Measure.infinitePi
      (fun _ : BBR.Site 2 × Fin 2 => bernoulliMeasure true false p))) = _
  dsimp only [C]
  rw [Measure.infinitePi_map_curry (fun _ : BBR.Site 2 =>
    fun _ : Fin 2 => bernoulliMeasure true false p)]
  change Measure.map (fun (f : BBR.Site 2 → Fin 2 → Bool) x => bothOpen (f x))
    (Measure.infinitePi (fun _ : BBR.Site 2 => Measure.infinitePi
      (fun _ : Fin 2 => bernoulliMeasure true false p))) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => by fun_prop)]
  simp_rw [infinitePi_map_bothOpen p]
  rfl

/-- The outgoing-block construction samples exactly independent site
percolation at rate `p²`. -/
theorem map_activeConfig (p : unitInterval) :
    Measure.map activeConfig (percolation gridGraph p) =
      bernoulliProduct (BBR.Site 2) (squareRate p) := by
  rw [← map_reindex_labelLaw p, Measure.map_map measurable_activeConfig
    (MeasurableEquiv.measurable _), activeConfig_comp_reindex]
  exact map_labelActive p

/-- Set-valued form of the exact coarse law. -/
theorem map_activeSet (p : unitInterval) :
    Measure.map (fun ω => openSet (activeConfig ω)) (percolation gridGraph p) =
      BBR.sitePerc 2 (squareRate p) := by
  rw [show (fun ω => openSet (activeConfig ω)) = openSet ∘ activeConfig from rfl,
    ← Measure.map_map measurable_openSet measurable_activeConfig, map_activeConfig]
  rw [BBR.sitePerc, setBernoulli_univ_eq_map]

lemma coarseVertex_zero : coarseVertex (0 : BBR.Site 2) = FK.SquareLatticeStar.origin := rfl

lemma openConnected_east_of_active {ω : gridGraph.edgeSet → Bool}
    {x y : BBR.Site 2} (hy : y = x + Pi.single 0 1)
    (hx : x ∈ openSet (activeConfig ω)) :
    OpenConnected gridGraph ω Set.univ (coarseVertex x) (coarseVertex y) := by
  subst y
  have hend : coarseVertex (x + Pi.single (0 : Fin 2) 1) = eastVertex x := by
    apply Prod.ext <;> simp [coarseVertex, eastVertex]
  rw [hend]
  apply OpenConnected.of_adj (eastAdj x) (Set.mem_univ _)
  change ω (eastEdge x) = true
  have hx' : ω (eastEdge x) = true ∧ ω (northEdge x) = true := by
    simpa [openSet, activeConfig] using hx
  exact hx'.1

lemma openConnected_north_of_active {ω : gridGraph.edgeSet → Bool}
    {x y : BBR.Site 2} (hy : y = x + Pi.single 1 1)
    (hx : x ∈ openSet (activeConfig ω)) :
    OpenConnected gridGraph ω Set.univ (coarseVertex x) (coarseVertex y) := by
  subst y
  have hend : coarseVertex (x + Pi.single (1 : Fin 2) 1) = northVertex x := by
    apply Prod.ext <;> simp [coarseVertex, northVertex]
  rw [hend]
  apply OpenConnected.of_adj (northAdj x) (Set.mem_univ _)
  change ω (northEdge x) = true
  have hx' : ω (eastEdge x) = true ∧ ω (northEdge x) = true := by
    simpa [openSet, activeConfig] using hx
  exact hx'.2

/-- Every coarse occupied edge is an actual open bond.  For west/south steps,
use the outgoing bond owned by the other endpoint. -/
lemma openConnected_of_active_adj {ω : gridGraph.edgeSet → Bool}
    {x y : BBR.Site 2} (hxy : BBR.Adj x y)
    (hx : x ∈ openSet (activeConfig ω)) (hy : y ∈ openSet (activeConfig ω)) :
    OpenConnected gridGraph ω Set.univ (coarseVertex x) (coarseVertex y) := by
  obtain ⟨u, hu, hydef⟩ := (BBR.adj_iff_exists_unitVec x y).mp hxy
  obtain ⟨i, s, hs, hudef⟩ := (BBR.isUnitVec_iff u).mp hu
  subst u
  fin_cases i <;> rcases hs with rfl | rfl
  · exact openConnected_east_of_active hydef hx
  · apply openConnected_symm
    apply openConnected_east_of_active (x := y) (y := x) ?_ hy
    rw [hydef]
    funext i
    fin_cases i <;> simp [Pi.single_apply]
  · exact openConnected_north_of_active hydef hx
  · apply openConnected_symm
    apply openConnected_north_of_active (x := y) (y := x) ?_ hy
    rw [hydef]
    funext i
    fin_cases i <;> simp [Pi.single_apply]

/-- Transport a finite occupied coarse walk to an open bond connection. -/
lemma openConnected_of_active_walk {ω : gridGraph.edgeSet → Bool} :
    ∀ {P : List (BBR.Site 2)}, P.IsChain BBR.Adj →
      (∀ z ∈ P, z ∈ openSet (activeConfig ω)) →
      ∀ {x y : BBR.Site 2}, P.head? = some x → P.getLast? = some y →
        OpenConnected gridGraph ω Set.univ (coarseVertex x) (coarseVertex y)
  | [], _, _, x, y, hx, hy => by simp at hx
  | [a], _, hA, x, y, hx, hy => by
      simp only [List.head?_singleton, Option.some.injEq] at hx
      simp only [List.getLast?_singleton, Option.some.injEq] at hy
      subst x
      subst y
      exact OpenConnected.refl _ _ _
  | a :: b :: l, hchain, hA, x, y, hx, hy => by
      simp only [List.head?_cons, Option.some.injEq] at hx
      subst a
      have hab : BBR.Adj x b := hchain.rel
      have hfirst := openConnected_of_active_adj hab
        (hA x (by simp)) (hA b (by simp))
      apply hfirst.trans
      apply openConnected_of_active_walk hchain.of_cons
        (fun z hz => hA z (List.mem_cons_of_mem x hz)) rfl
      simpa only [List.getLast?_cons_cons] using hy

lemma openConnected_of_active_containsPath {ω : gridGraph.edgeSet → Bool}
    {x y : BBR.Site 2}
    (h : BBR.ContainsPath (openSet (activeConfig ω)) x y) :
    OpenConnected gridGraph ω Set.univ (coarseVertex x) (coarseVertex y) := by
  obtain ⟨P, hP, hx, hy, hA⟩ := h
  exact openConnected_of_active_walk hP.1.2 hA hx hy

/-- An infinite coarse cluster at the origin embeds injectively in the actual
open bond cluster of the square-lattice origin. -/
lemma infinite_openCluster_of_originInfinite {ω : gridGraph.edgeSet → Bool}
    (hω : BBR.OriginInInfiniteCluster (openSet (activeConfig ω))) :
    {z | OpenConnected gridGraph ω Set.univ FK.SquareLatticeStar.origin z}.Infinite := by
  have himage : (coarseVertex ''
      {x | BBR.ContainsPath (openSet (activeConfig ω)) 0 x}).Infinite :=
    hω.image coarseVertex_injective.injOn
  rw [← coarseVertex_zero]
  apply himage.mono
  rintro z ⟨x, hx, rfl⟩
  exact openConnected_of_active_containsPath hx

/-- Nonzero coarse site percolation at `p²` forces nonzero ordinary bond
percolation at `p`. -/
theorem percolationProb_ne_zero_of_theta_square (p : unitInterval)
    (hs : BBR.theta0 2 (squareRate p) ≠ 0) :
    percolationProb gridGraph FK.SquareLatticeStar.origin p ≠ 0 := by
  rw [percolationProb_eq]
  intro hzero
  apply hs
  unfold BBR.theta0
  rw [ENNReal.toReal_eq_zero_iff]
  left
  have hm : Measurable (fun ω => openSet (activeConfig ω)) :=
    measurable_openSet.comp measurable_activeConfig
  rw [← map_activeSet p, Measure.map_apply hm
    FK.SquareLatticeStar.measurableSet_originInfinite]
  apply measure_mono_null ?_ hzero
  intro ω hω
  exact infinite_openCluster_of_originInfinite hω

/-- Square root on the unit interval. -/
def sqrtRate (s : unitInterval) : unitInterval :=
  ⟨Real.sqrt (s : ℝ), Real.sqrt_nonneg _, Real.sqrt_le_one.mpr s.2.2⟩

@[simp] lemma coe_sqrtRate (s : unitInterval) :
    (sqrtRate s : ℝ) = Real.sqrt (s : ℝ) := rfl

lemma squareRate_sqrtRate (s : unitInterval) : squareRate (sqrtRate s) = s := by
  apply Subtype.ext
  exact Real.sq_sqrt s.2.1

/-- Peierls' site theorem gives an actual interior ordinary bond parameter
with positive root percolation. -/
theorem exists_interior_percolationProb_ne_zero :
    ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      percolationProb gridGraph FK.SquareLatticeStar.origin p ≠ 0 := by
  obtain ⟨s, hs0, hs1, hsθ⟩ := FK.SquareLatticeStar.exists_interior_sitePercolating_rate
  let p := sqrtRate s
  have hp0 : 0 < (p : ℝ) := Real.sqrt_pos.mpr hs0
  have hsquare : Real.sqrt (s : ℝ) ^ 2 = (s : ℝ) := Real.sq_sqrt s.2.1
  have hp1 : (p : ℝ) < 1 := by
    by_contra hn
    have hge : (1 : ℝ) ≤ Real.sqrt (s : ℝ) := le_of_not_gt hn
    have hsge : (1 : ℝ) ≤ (s : ℝ) := by nlinarith
    exact (not_le_of_gt hs1) hsge
  refine ⟨p, hp0, hp1, percolationProb_ne_zero_of_theta_square p ?_⟩
  rw [squareRate_sqrtRate]
  exact hsθ

/-- Positive root percolation bounds the root threshold from above. -/
theorem criticalProb_le_of_percolationProb_ne_zero
    {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) (o : V) {p : unitInterval}
    (hp : percolationProb G o p ≠ 0) : criticalProb G o ≤ (p : ℝ) := by
  unfold criticalProb
  apply Real.sSup_le _ p.2.1
  rintro x ⟨q, hq, rfl⟩
  by_contra hlt
  have hpq : p ≤ q := by
    exact le_of_lt (not_le.mp hlt)
  have hmono : percolationProb G o p ≤ percolationProb G o q :=
    percolationProb_mono (G := G) (o := o) hG hpq
  rw [hq] at hmono
  exact hp (le_antisymm hmono bot_le)

/-- In particular the actual square-lattice root threshold is nontrivially
below one. -/
theorem grid_criticalProb_lt_one :
    criticalProb gridGraph FK.SquareLatticeStar.origin < 1 := by
  obtain ⟨p, hp0, hp1, hp⟩ := exists_interior_percolationProb_ne_zero
  exact (criticalProb_le_of_percolationProb_ne_zero gridGraph
    FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin hp).trans_lt hp1

/-- The first-moment bound gives the complementary explicit lower endpoint. -/
theorem one_quarter_le_grid_criticalProb :
    (1 : ℝ) / 4 ≤ criticalProb gridGraph FK.SquareLatticeStar.origin := by
  have h := inv_card_le_criticalProb (d := 4)
    (o := FK.SquareLatticeStar.origin) FK.SquareLatticeStar.grid_connected
    FK.SquareLatticeStar.neighborSet_ncard_le_four (by norm_num)
  exact h

/-- The two proved endpoints for the actual root threshold; this does not
assert the unavailable exact value `1/2`. -/
theorem grid_criticalProb_mem_quarter_one :
    (1 : ℝ) / 4 ≤ criticalProb gridGraph FK.SquareLatticeStar.origin ∧
      criticalProb gridGraph FK.SquareLatticeStar.origin < 1 :=
  ⟨one_quarter_le_grid_criticalProb, grid_criticalProb_lt_one⟩

/-- A full-mass measurable event holds almost everywhere. -/
lemma ae_mem_of_measure_eq_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Set Ω}
    (hA : MeasurableSet A) (hone : μ A = 1) : ∀ᵐ ω ∂μ, ω ∈ A := by
  have hnull : μ Aᶜ = 0 := by
    rw [measure_compl hA (measure_ne_top μ _), hone, IsProbabilityMeasure.measure_univ,
      tsub_self]
  have hae := measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [hae] with ω hω
  simpa only [Set.mem_compl_iff, not_not] using hω

/-- Positive root percolation on the square grid supplies full-mass existence
of an infinite cluster, via the proved zero--one law. -/
theorem ae_hasInfiniteCluster_of_percolationProb_ne_zero (p : unitInterval)
    (hp : percolationProb gridGraph FK.SquareLatticeStar.origin p ≠ 0) :
    ∀ᵐ ω ∂(percolation gridGraph p), HasInfiniteCluster gridGraph ω := by
  have hone : (percolation gridGraph p) (FK.EssentialWindow.Percolating gridGraph) = 1 :=
    (FK.PercolationRoot.percolating_measure_eq_one_iff_percolationProb_pos
      FK.SquareLatticeStar.grid_connected p).mpr hp
  rw [FK.PercolationRoot.percolating_eq_hasInfiniteCluster] at hone
  exact ae_mem_of_measure_eq_one (percolation gridGraph p)
    (FK.ClusterTail.measurableSet_hasInfiniteCluster gridGraph) hone

/-- The conventional exact-one event: existence and global uniqueness of the
infinite open cluster. -/
def GlobalExactlyOne {V : Type*} (G : SimpleGraph V) (ω : G.edgeSet → Bool) : Prop :=
  HasInfiniteCluster G ω ∧ GlobalAtMostOne G ω

/-- Existence is exactly a lower bound of one on the full component count. -/
lemma hasInfiniteCluster_iff_one_le_infiniteClusterCount {V : Type*}
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) :
    HasInfiniteCluster G ω ↔ 1 ≤ infiniteClusterCount G ω := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) by norm_num,
    natCast_le_infiniteClusterCount_iff]
  constructor
  · rintro ⟨x, hx⟩
    rw [clusterAvoid_empty_eq] at hx
    refine ⟨![x], ?_, ?_⟩
    · intro i
      fin_cases i
      exact hx
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  · rintro ⟨f, hinf, hsep⟩
    refine ⟨f 0, ?_⟩
    rw [clusterAvoid_empty_eq]
    exact hinf 0

lemma infiniteClusterCount_eq_zero_iff {V : Type*} (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) : infiniteClusterCount G ω = 0 ↔ ¬ HasInfiniteCluster G ω := by
  rw [hasInfiniteCluster_iff_one_le_infiniteClusterCount]
  constructor
  · intro hzero hone
    rw [hzero] at hone
    norm_num at hone
  · intro h
    exact Order.lt_one_iff.mp (lt_of_not_ge h)

/-- The full extended count is one exactly on `GlobalExactlyOne`. -/
theorem globalExactlyOne_iff_infiniteClusterCount_eq_one {V : Type*}
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) :
    GlobalExactlyOne G ω ↔ infiniteClusterCount G ω = 1 := by
  constructor
  · rintro ⟨hexists, hunique⟩
    apply le_antisymm
    · exact FK.BurtonKeane.CountAssembly.globalAtMostOne_iff_infiniteClusterCount_le_one.mp
        hunique
    · exact (hasInfiniteCluster_iff_one_le_infiniteClusterCount G ω).mp hexists
  · intro hcount
    have hexists : HasInfiniteCluster G ω :=
      (hasInfiniteCluster_iff_one_le_infiniteClusterCount G ω).mpr hcount.symm.le
    refine ⟨hexists, ?_⟩
    apply FK.BurtonKeane.CountAssembly.globalAtMostOne_iff_infiniteClusterCount_le_one.mpr
    exact hcount.le

/-- Positive root percolation plus classical Burton--Keane gives actual
exactly-one, not merely at-most-one. -/
theorem ae_globalExactlyOne_of_percolationProb_ne_zero (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hp : percolationProb gridGraph FK.SquareLatticeStar.origin p ≠ 0) :
    ∀ᵐ ω ∂(percolation gridGraph p), GlobalExactlyOne gridGraph ω := by
  have hexists := ae_hasInfiniteCluster_of_percolationProb_ne_zero p hp
  have hunique := FK.BurtonKeane.CountAssembly.SquareGrid.ae_globalAtMostOne_percolation
    p hp0 hp1
  filter_upwards [hexists, hunique] with ω hω hω'
  exact ⟨hω, hω'⟩

/-- Count-one form of the same positive-phase conclusion. -/
theorem ae_infiniteClusterCount_eq_one_of_percolationProb_ne_zero (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hp : percolationProb gridGraph FK.SquareLatticeStar.origin p ≠ 0) :
    ∀ᵐ ω ∂(percolation gridGraph p), infiniteClusterCount gridGraph ω = 1 :=
  (ae_globalExactlyOne_of_percolationProb_ne_zero p hp0 hp1 hp).mono fun _ hω =>
    (globalExactlyOne_iff_infiniteClusterCount_eq_one gridGraph _).mp hω

/-- Above the repository's actual ordinary root threshold, ordinary Bernoulli
bond percolation on `Z²` has exactly one infinite open cluster a.s. -/
theorem ae_globalExactlyOne_of_criticalProb_lt (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ)) :
    ∀ᵐ ω ∂(percolation gridGraph p), GlobalExactlyOne gridGraph ω := by
  apply ae_globalExactlyOne_of_percolationProb_ne_zero p hp0 hp1
  exact FK.ReferenceBaseline.percolationProb_ne_zero_of_criticalProb_lt
    gridGraph FK.SquareLatticeStar.origin hpc

/-- Full-count form above the actual ordinary threshold. -/
theorem ae_infiniteClusterCount_eq_one_of_criticalProb_lt (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ)) :
    ∀ᵐ ω ∂(percolation gridGraph p), infiniteClusterCount gridGraph ω = 1 :=
  (ae_globalExactlyOne_of_criticalProb_lt p hp0 hp1 hpc).mono fun _ hω =>
    (globalExactlyOne_iff_infiniteClusterCount_eq_one gridGraph _).mp hω

/-- The count-one event has full mass above the actual threshold. -/
theorem measure_infiniteClusterCount_eq_one_of_criticalProb_lt (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ)) :
    (percolation gridGraph p) {ω | infiniteClusterCount gridGraph ω = 1} = 1 := by
  have hmeas : MeasurableSet {ω | infiniteClusterCount gridGraph ω = 1} :=
    (measurable_infiniteClusterCount gridGraph) (measurableSet_singleton 1)
  exact (mem_ae_iff_prob_eq_one hmeas).mp
    (ae_infiniteClusterCount_eq_one_of_criticalProb_lt p hp0 hp1 hpc)

/-- Strictly below the actual ordinary threshold, the full cluster count is
almost surely zero.  No statement at equality is made. -/
theorem ae_infiniteClusterCount_eq_zero_of_lt_criticalProb (p : unitInterval)
    (hpc : (p : ℝ) < criticalProb gridGraph FK.SquareLatticeStar.origin) :
    ∀ᵐ ω ∂(percolation gridGraph p), infiniteClusterCount gridGraph ω = 0 := by
  have hzero : (percolation gridGraph p) {ω | HasInfiniteCluster gridGraph ω} = 0 :=
    FK.ReferenceBaseline.percolation_hasInfiniteCluster_eq_zero_of_lt_criticalProb
      gridGraph FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin hpc
  have hae : ∀ᵐ ω ∂(percolation gridGraph p), ¬ HasInfiniteCluster gridGraph ω :=
    measure_eq_zero_iff_ae_notMem.mp hzero
  filter_upwards [hae] with ω hω
  exact (infiniteClusterCount_eq_zero_iff gridGraph ω).mpr hω

/-- The count-zero event has full mass strictly below the actual threshold. -/
theorem measure_infiniteClusterCount_eq_zero_of_lt_criticalProb (p : unitInterval)
    (hpc : (p : ℝ) < criticalProb gridGraph FK.SquareLatticeStar.origin) :
    (percolation gridGraph p) {ω | infiniteClusterCount gridGraph ω = 0} = 1 := by
  have hmeas : MeasurableSet {ω | infiniteClusterCount gridGraph ω = 0} :=
    (measurable_infiniteClusterCount gridGraph) (measurableSet_singleton 0)
  exact (mem_ae_iff_prob_eq_one hmeas).mp
    (ae_infiniteClusterCount_eq_zero_of_lt_criticalProb p hpc)

/-- At the explicit ordinary bond rate `1/8`, there are no infinite clusters
almost surely. -/
theorem ae_infiniteClusterCount_eq_zero_baseRate :
    ∀ᵐ ω ∂(percolation gridGraph FK.SquareLatticeStar.baseRate),
      infiniteClusterCount gridGraph ω = 0 := by
  apply ae_infiniteClusterCount_eq_zero_of_lt_criticalProb
  have hpc := one_quarter_le_grid_criticalProb
  have hp : (FK.SquareLatticeStar.baseRate : ℝ) = 1 / 8 := by
    norm_num [FK.SquareLatticeStar.baseRate]
  rw [hp]
  linarith

/-- The Peierls/coarse-block input yields an exhibited interior parameter at
which the exact-one conclusion holds. -/
theorem exists_interior_globalExactlyOne :
    ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      ∀ᵐ ω ∂(percolation gridGraph p), GlobalExactlyOne gridGraph ω := by
  obtain ⟨p, hp0, hp1, hp⟩ := exists_interior_percolationProb_ne_zero
  exact ⟨p, hp0, hp1, ae_globalExactlyOne_of_percolationProb_ne_zero p hp0 hp1 hp⟩

/-- The genuine supercritical range above the actual threshold is nonempty,
with an explicitly constructed interior parameter above it. -/
theorem exists_interior_above_critical_globalExactlyOne :
    ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ) ∧
      ∀ᵐ ω ∂(percolation gridGraph p), GlobalExactlyOne gridGraph ω := by
  have hc := grid_criticalProb_lt_one
  have hc0 := (criticalProb_mem_Icc gridGraph FK.SquareLatticeStar.origin).1
  let p : unitInterval :=
    ⟨(criticalProb gridGraph FK.SquareLatticeStar.origin + 1) / 2, by linarith,
      by linarith⟩
  have hp0 : 0 < (p : ℝ) := by dsimp [p]; linarith
  have hp1 : (p : ℝ) < 1 := by dsimp [p]; linarith
  have hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ) := by
    dsimp [p]
    linarith
  exact ⟨p, hp0, hp1, hpc, ae_globalExactlyOne_of_criticalProb_lt p hp0 hp1 hpc⟩

end

end FK.OrdinaryExactOne

/-! Fully qualified interface checks and dependency audits. -/

#check @FK.OrdinaryExactOne.orientedEdgeEquiv
#check @FK.OrdinaryExactOne.infinitePi_map_bothOpen
#check @FK.OrdinaryExactOne.map_activeConfig
#check @FK.OrdinaryExactOne.map_activeSet
#check @FK.OrdinaryExactOne.infinite_openCluster_of_originInfinite
#check @FK.OrdinaryExactOne.percolationProb_ne_zero_of_theta_square
#check @FK.OrdinaryExactOne.exists_interior_percolationProb_ne_zero
#check @FK.OrdinaryExactOne.criticalProb_le_of_percolationProb_ne_zero
#check @FK.OrdinaryExactOne.grid_criticalProb_lt_one
#check @FK.OrdinaryExactOne.one_quarter_le_grid_criticalProb
#check @FK.OrdinaryExactOne.globalExactlyOne_iff_infiniteClusterCount_eq_one
#check @FK.OrdinaryExactOne.ae_globalExactlyOne_of_percolationProb_ne_zero
#check @FK.OrdinaryExactOne.ae_globalExactlyOne_of_criticalProb_lt
#check @FK.OrdinaryExactOne.ae_infiniteClusterCount_eq_one_of_criticalProb_lt
#check @FK.OrdinaryExactOne.measure_infiniteClusterCount_eq_one_of_criticalProb_lt
#check @FK.OrdinaryExactOne.ae_infiniteClusterCount_eq_zero_of_lt_criticalProb
#check @FK.OrdinaryExactOne.measure_infiniteClusterCount_eq_zero_of_lt_criticalProb
#check @FK.OrdinaryExactOne.ae_infiniteClusterCount_eq_zero_baseRate
#check @FK.OrdinaryExactOne.exists_interior_globalExactlyOne
#check @FK.OrdinaryExactOne.exists_interior_above_critical_globalExactlyOne

#print axioms FK.OrdinaryExactOne.orientedEdgeEquiv
#print axioms FK.OrdinaryExactOne.infinitePi_map_bothOpen
#print axioms FK.OrdinaryExactOne.map_activeConfig
#print axioms FK.OrdinaryExactOne.map_activeSet
#print axioms FK.OrdinaryExactOne.infinite_openCluster_of_originInfinite
#print axioms FK.OrdinaryExactOne.percolationProb_ne_zero_of_theta_square
#print axioms FK.OrdinaryExactOne.exists_interior_percolationProb_ne_zero
#print axioms FK.OrdinaryExactOne.criticalProb_le_of_percolationProb_ne_zero
#print axioms FK.OrdinaryExactOne.grid_criticalProb_lt_one
#print axioms FK.OrdinaryExactOne.one_quarter_le_grid_criticalProb
#print axioms FK.OrdinaryExactOne.globalExactlyOne_iff_infiniteClusterCount_eq_one
#print axioms FK.OrdinaryExactOne.ae_globalExactlyOne_of_percolationProb_ne_zero
#print axioms FK.OrdinaryExactOne.ae_globalExactlyOne_of_criticalProb_lt
#print axioms FK.OrdinaryExactOne.ae_infiniteClusterCount_eq_one_of_criticalProb_lt
#print axioms FK.OrdinaryExactOne.measure_infiniteClusterCount_eq_one_of_criticalProb_lt
#print axioms FK.OrdinaryExactOne.ae_infiniteClusterCount_eq_zero_of_lt_criticalProb
#print axioms FK.OrdinaryExactOne.measure_infiniteClusterCount_eq_zero_of_lt_criticalProb
#print axioms FK.OrdinaryExactOne.ae_infiniteClusterCount_eq_zero_baseRate
#print axioms FK.OrdinaryExactOne.exists_interior_globalExactlyOne
#print axioms FK.OrdinaryExactOne.exists_interior_above_critical_globalExactlyOne
