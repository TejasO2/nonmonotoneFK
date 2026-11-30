import FK.SquareCycleEnhancement
import FK.StationaryBridgeShift
import FK.SourceWindow
import BBRAG.Summary
import FK.PhasesCoordinate

/-!
# A one-sided coupling of the FK upper profile to an essential BBR model

The cell activations below have exactly the law of BBR's enhanced range-one
bridge, rather than an independent site law.  They are independent of an
ordinary inhomogeneous bond configuration.  Opening the boundaries of active
cells gives an ordered bond coupling.  When the bond rates are the literal FK
upper weights, this is a one-sided FK/BBR comparison, not a law equality.
-/

open Set MeasureTheory ProbabilityTheory
open CurvatureVariance.Infra.Percolation
open scoped Sym2 ENNReal NNReal unitInterval Classical

namespace FK.BBREssentialBridge

open FK.PlaneTopology.GridFrontier
open FK.SquareCycleEnhancement
open FK.Enhancement
open FK.AGImplant

noncomputable section

/-- Inverse of the identification of a two-dimensional BBR site with the
south-west corner of a grid cell. -/
def cellIndex (v : GridV) : BBR.Site 2 := ![v.1, v.2]

@[simp] lemma cellOrigin_cellIndex (v : GridV) : cellOrigin (cellIndex v) = v := by
  rfl

@[simp] lemma cellIndex_cellOrigin (x : BBR.Site 2) : cellIndex (cellOrigin x) = x := by
  funext i
  fin_cases i <;> rfl

/-- Combine independent bonds and a BBR enhanced site configuration into the
public bond/device joint configuration. -/
def toJoint (ω : gridGraph.edgeSet → Bool) (A : Set (BBR.Site 2)) :
    FK.AGPeeling.JointConfig gridGraph.edgeSet GridV := by
  classical
  exact fun z => Sum.elim ω (fun v => if cellIndex v ∈ A then true else false) z

lemma measurable_toJoint :
    Measurable (fun z : (gridGraph.edgeSet → Bool) × Set (BBR.Site 2) =>
      toJoint z.1 z.2) := by
  apply measurable_pi_iff.2
  intro z
  cases z with
  | inl e => exact (measurable_pi_apply e).comp measurable_fst
  | inr v =>
      apply Measurable.ite
      · exact (measurableSet_mem (cellIndex v)).preimage measurable_snd
      · exact measurable_const
      · exact measurable_const

@[simp] lemma baseBondConfig_toJoint (ω : gridGraph.edgeSet → Bool)
    (A : Set (BBR.Site 2)) : baseBondConfig (toJoint ω A) = ω := by
  rfl

@[simp] lemma coarseActive_toJoint (ω : gridGraph.edgeSet → Bool)
    (A : Set (BBR.Site 2)) : coarseActive (toJoint ω A) = A := by
  ext x
  simp [coarseActive, toJoint]

/-- Independent FK-profile bonds and the actual enhanced BBR bridge sites. -/
def bbrJointLaw (r : gridGraph.edgeSet → unitInterval) (b s : unitInterval) :
    Measure (FK.AGPeeling.JointConfig gridGraph.edgeSet GridV) :=
  Measure.map (fun z : (gridGraph.edgeSet → Bool) × Set (BBR.Site 2) =>
      toJoint z.1 z.2)
    ((FKLimit.bernoulliProduct r : Measure _).prod
      (FK.BBRBridge.enhancedLaw
        (FK.BBRStationaryBridge.bridgeAtOrigin (d := 2)) b s))

/-- The bridge is in BBR's verified finite-range class. -/
lemma bridge_measurable_enhanced (b s : unitInterval) :
    Measurable (fun z : Set (BBR.Site 2) × Set (BBR.Site 2) =>
      BBR.enhanced (FK.BBRStationaryBridge.bridgeAtOrigin (d := 2)) z.1 z.2) :=
  FK.BBRBridge.measurable_enhanced _ 1
    (FK.BBRStationaryBridge.bridgeAtOrigin_hasRange_one (by norm_num))

/-- Probability instances for the explicit BBR enhanced pushforward. -/
lemma isProbabilityMeasure_enhancedLaw (b s : unitInterval) :
    IsProbabilityMeasure (FK.BBRBridge.enhancedLaw
      (FK.BBRStationaryBridge.bridgeAtOrigin (d := 2)) b s) := by
  letI : IsProbabilityMeasure (BBR.sitePerc 2 b) := by
    unfold BBR.sitePerc
    infer_instance
  letI : IsProbabilityMeasure (BBR.sitePerc 2 s) := by
    unfold BBR.sitePerc
    infer_instance
  letI : IsProbabilityMeasure (BBR.jointLaw 2 b s) := by
    unfold BBR.jointLaw
    infer_instance
  unfold FK.BBRBridge.enhancedLaw
  infer_instance

attribute [local instance] isProbabilityMeasure_enhancedLaw

/-- The ordinary bond marginal is exactly the supplied inhomogeneous product. -/
theorem map_baseBondConfig_bbrJointLaw (r : gridGraph.edgeSet → unitInterval)
    (b s : unitInterval) :
    Measure.map baseBondConfig (bbrJointLaw r b s) =
      (FKLimit.bernoulliProduct r : Measure _) := by
  rw [bbrJointLaw, Measure.map_map measurable_baseBondConfig measurable_toJoint]
  have hcomp : (baseBondConfig ∘ fun z : (gridGraph.edgeSet → Bool) × Set (BBR.Site 2) =>
      toJoint z.1 z.2) = Prod.fst := by
    funext z
    exact baseBondConfig_toJoint z.1 z.2
  rw [hcomp, Measure.map_fst_prod, measure_univ, one_smul]

/-- The active-cell marginal is exactly BBR's essential enhanced law. -/
theorem map_coarseActive_bbrJointLaw (r : gridGraph.edgeSet → unitInterval)
    (b s : unitInterval) :
    Measure.map coarseActive (bbrJointLaw r b s) =
      FK.BBRBridge.enhancedLaw
        (FK.BBRStationaryBridge.bridgeAtOrigin (d := 2)) b s := by
  rw [bbrJointLaw, Measure.map_map measurable_coarseActive measurable_toJoint]
  have hcomp : (coarseActive ∘ fun z : (gridGraph.edgeSet → Bool) × Set (BBR.Site 2) =>
      toJoint z.1 z.2) = Prod.snd := by
    funext z
    exact coarseActive_toJoint z.1 z.2
  rw [hcomp, Measure.map_snd_prod, measure_univ, one_smul]

/-- The enhanced BBR root event evaluated on its pushforward law. -/
lemma enhancedLaw_originInfinite (b s : unitInterval) :
    FK.BBRBridge.enhancedLaw (FK.BBRStationaryBridge.bridgeAtOrigin (d := 2)) b s
        {A : Set (BBR.Site 2) | BBR.OriginInInfiniteCluster A} =
      BBR.jointLaw 2 b s {z | BBR.OriginInInfiniteCluster
        (BBR.enhanced (FK.BBRStationaryBridge.bridgeAtOrigin (d := 2)) z.1 z.2)} := by
  rw [FK.BBRBridge.enhancedLaw, Measure.map_apply (bridge_measurable_enhanced b s)
    FK.SquareLatticeStar.measurableSet_originInfinite]
  rfl

/-- Positive BBR `theta` is positive mass of the enhanced root event. -/
lemma enhancedLaw_originInfinite_pos {b s : unitInterval}
    (hθ : 0 < BBR.theta (FK.BBRStationaryBridge.bridgeAtOrigin (d := 2)) b s) :
    0 < FK.BBRBridge.enhancedLaw
      (FK.BBRStationaryBridge.bridgeAtOrigin (d := 2)) b s
      {A : Set (BBR.Site 2) | BBR.OriginInInfiniteCluster A} := by
  rw [pos_iff_ne_zero]
  intro hzero
  have hθzero : BBR.theta (FK.BBRStationaryBridge.bridgeAtOrigin (d := 2)) b s = 0 := by
    unfold BBR.theta
    rw [← enhancedLaw_originInfinite, hzero]
    rfl
  exact (ne_of_gt hθ) hθzero

/-- Finite-to-infinite transport gives positive enhanced bond percolation. -/
theorem bbrJointLaw_enhancedRootEvent_pos (r : gridGraph.edgeSet → unitInterval)
    {b s : unitInterval}
    (hθ : 0 < BBR.theta (FK.BBRStationaryBridge.bridgeAtOrigin (d := 2)) b s) :
    0 < bbrJointLaw r b s EnhancedRootEvent := by
  have hpre : bbrJointLaw r b s (coarseActive ⁻¹'
      {A : Set (BBR.Site 2) | BBR.OriginInInfiniteCluster A}) ≠ 0 := by
    rw [← Measure.map_apply measurable_coarseActive
      FK.SquareLatticeStar.measurableSet_originInfinite, map_coarseActive_bbrJointLaw]
    exact ne_of_gt (enhancedLaw_originInfinite_pos hθ)
  apply pos_iff_ne_zero.2
  intro hevent
  apply hpre
  apply measure_mono_null (μ := bbrJointLaw r b s) ?_ hevent
  intro χ hχ
  exact root_of_coarse_infinite χ hχ

/-- The common-source joint law is a genuine probability measure. -/
lemma isProbabilityMeasure_bbrJointLaw (r : gridGraph.edgeSet → unitInterval)
    (b s : unitInterval) : IsProbabilityMeasure (bbrJointLaw r b s) := by
  unfold bbrJointLaw
  infer_instance

/-- The enhanced bond law. -/
def bbrEnhancedBondLaw (r : gridGraph.edgeSet → unitInterval) (b s : unitInterval) :
    Measure (gridGraph.edgeSet → Bool) :=
  Measure.map (deviceConfig cellSupport) (bbrJointLaw r b s)

theorem bbrEnhancedBondLaw_rootPercolating (r : gridGraph.edgeSet → unitInterval)
    (b s : unitInterval) :
    bbrEnhancedBondLaw r b s (FK.AGShift.RootPercolating gridGraph origin) =
      bbrJointLaw r b s EnhancedRootEvent := by
  rw [bbrEnhancedBondLaw, Measure.map_apply measurable_deviceConfig_cellSupport
    (FK.AGShift.measurableSet_rootPercolating gridGraph origin
      FK.SquareLatticeStar.grid_connected)]
  rfl

/-- The ordered ordinary/enhanced bond coupling. -/
def bbrCellCoupling (r : gridGraph.edgeSet → unitInterval) (b s : unitInterval) :
    Measure ((gridGraph.edgeSet → Bool) × (gridGraph.edgeSet → Bool)) :=
  Measure.map (fun χ => (baseBondConfig χ, deviceConfig cellSupport χ))
    (bbrJointLaw r b s)

lemma measurable_bbrCellCoupling_map :
    Measurable (fun χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV =>
      (baseBondConfig χ, deviceConfig cellSupport χ)) :=
  measurable_baseBondConfig.prodMk measurable_deviceConfig_cellSupport

theorem bbrCellCoupling_fst (r : gridGraph.edgeSet → unitInterval)
    (b s : unitInterval) :
    Measure.map Prod.fst (bbrCellCoupling r b s) =
      (FKLimit.bernoulliProduct r : Measure _) := by
  rw [bbrCellCoupling, Measure.map_map measurable_fst measurable_bbrCellCoupling_map]
  exact map_baseBondConfig_bbrJointLaw r b s

theorem bbrCellCoupling_snd (r : gridGraph.edgeSet → unitInterval)
    (b s : unitInterval) :
    Measure.map Prod.snd (bbrCellCoupling r b s) = bbrEnhancedBondLaw r b s := by
  rw [bbrCellCoupling, Measure.map_map measurable_snd measurable_bbrCellCoupling_map]
  rfl

/-- The two-marginal coupling has total mass one. -/
lemma isProbabilityMeasure_bbrCellCoupling (r : gridGraph.edgeSet → unitInterval)
    (b s : unitInterval) : IsProbabilityMeasure (bbrCellCoupling r b s) := by
  unfold bbrCellCoupling
  haveI := isProbabilityMeasure_bbrJointLaw r b s
  infer_instance

/-- Every common-source realization is ordered, before taking the pushforward. -/
theorem bbrCellCoupling_source_ordered (ω : gridGraph.edgeSet → Bool)
    (A : Set (BBR.Site 2)) :
    baseBondConfig (toJoint ω A) ≤ deviceConfig cellSupport (toJoint ω A) :=
  base_le_enhanced (toJoint ω A)

/-- `p'` packaged with the bounds supplied by FK enhancement arithmetic. -/
def primeRate {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q) : unitInterval :=
  ⟨fkPrime p q, fkPrime_nonneg hp0 hp1 hq, fkPrime_le_one hp0 hp1 hq⟩

/-- The literal FK upper law is root-nonpercolating whenever `p' < 1/4`.
The cell enhancements are not needed for this deterministic first-moment bound. -/
theorem fkUpper_root_eq_zero
    (Sstar Scycle : Set gridGraph.edgeSet) (Delta L : ℕ)
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hprime : fkPrime (p : ℝ) (q : ℝ) < 1 / 4) :
    (FK.SourceWindow.upperLaw Sstar Scycle Delta L hq hp1.le : Measure _)
      (FK.AGShift.RootPercolating gridGraph origin) = 0 := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1R : (q : ℝ) ≤ 1 := by exact_mod_cast hq1.le
  have hp0R : 0 ≤ (p : ℝ) := by positivity
  have hp1R : (p : ℝ) ≤ 1 := by exact_mod_cast hp1.le
  have hple : (p : ℝ) ≤ fkPrime (p : ℝ) (q : ℝ) :=
    le_fkPrime_of_q_le_one hp0R hp1R hqR hq1R
  let P : unitInterval := primeRate hp0R hp1R hqR
  let r := FK.Phases.upperWeights Sstar Scycle (Delta - 1) (L - 1) hp0R hp1R hqR
  have hr : r ≤ fun _ => P := by
    intro e
    change FK.Phases.upperWeightsReal Sstar Scycle (Delta - 1) (L - 1)
      (p : ℝ) (q : ℝ) e ≤ fkPrime (p : ℝ) (q : ℝ)
    rw [FK.Phases.upperWeightsReal_of_le hple]
    by_cases he : e ∈ Scycle
    · simp only [if_pos he]
      exact sub_le_self _ (pathEnhancement_nonneg hp0R hp1R hqR (L - 1))
    · simp [he]
  change (FKLimit.bernoulliProduct r : Measure _)
    (FK.AGShift.RootPercolating gridGraph origin) = 0
  apply baseProduct_root_eq_zero_of_le (p := P) _ r hr
  change fkPrime (p : ℝ) (q : ℝ) * 4 < 1
  linarith

/-- A selected edge has strictly smaller open-cylinder mass under the actual
FK upper law than the ordinary reference value `ofReal p'`. -/
theorem fkUpper_selected_open_lt_prime
    (Sstar Scycle : Set gridGraph.edgeSet) (Delta L : ℕ)
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (e : gridGraph.edgeSet) (he : e ∈ Scycle) :
    (FK.SourceWindow.upperLaw Sstar Scycle Delta L hq hp1.le : Measure _)
        {ω : gridGraph.edgeSet → Bool | ω e = true} <
      ENNReal.ofReal (fkPrime (p : ℝ) (q : ℝ)) := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1R : (q : ℝ) ≤ 1 := by exact_mod_cast hq1.le
  have hp0R : 0 < (p : ℝ) := by exact_mod_cast hp0
  have hp1R : (p : ℝ) < 1 := by exact_mod_cast hp1
  have hple : (p : ℝ) ≤ fkPrime (p : ℝ) (q : ℝ) :=
    le_fkPrime_of_q_le_one hp0R.le hp1R.le hqR hq1R
  have hε : 0 < pathEnhancement (p : ℝ) (q : ℝ) (L - 1) :=
    pathEnhancement_pos hp0R hp1R hqR (ne_of_lt hq1) (L - 1)
  change (FKLimit.bernoulliProduct (FK.Phases.upperWeights Sstar Scycle
    (Delta - 1) (L - 1) hp0R.le hp1R.le hqR) : Measure _)
    {ω : gridGraph.edgeSet → Bool | ω e = true} < _
  rw [← FK.MainIntegration.phases_bernoulliProduct_eq_fkLimit,
    FK.Phases.bernoulliProduct_apply_open]
  apply (ENNReal.ofReal_lt_ofReal_iff
    (fkPrime_pos hp0R hp1R.le hqR)).2
  change FK.Phases.upperWeightsReal Sstar Scycle (Delta - 1) (L - 1)
    (p : ℝ) (q : ℝ) e < fkPrime (p : ℝ) (q : ℝ)
  rw [FK.Phases.upperWeightsReal_of_le hple, if_pos he]
  exact sub_lt_self _ hε

/-- The first marginal of the common-source coupling is the literal FK upper law. -/
theorem fkUpper_bbrCellCoupling_fst
    (Sstar Scycle : Set gridGraph.edgeSet) (Delta L : ℕ)
    {q p : NNReal} (hq : 0 < q) (hp1 : p ≤ 1) (b s : unitInterval) :
    let r := FK.Phases.upperWeights Sstar Scycle (Delta - 1) (L - 1)
      (show 0 ≤ (p : ℝ) by positivity)
      (show (p : ℝ) ≤ 1 by exact_mod_cast hp1)
      (show 0 < (q : ℝ) by exact_mod_cast hq)
    Measure.map Prod.fst (bbrCellCoupling r b s) =
      (FK.SourceWindow.upperLaw Sstar Scycle Delta L hq hp1 : Measure _) := by
  exact bbrCellCoupling_fst _ b s

/-- The two marginals of the ordered cell coupling give a strict
zero-versus-positive root-percolation comparison for the literal FK profile. -/
theorem fkUpper_bbrCellCoupling_zero_pos
    (Sstar Scycle : Set gridGraph.edgeSet) (Delta L : ℕ)
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hprime : fkPrime (p : ℝ) (q : ℝ) < 1 / 4)
    (b s : unitInterval)
    (hθ : 0 < BBR.theta (FK.BBRStationaryBridge.bridgeAtOrigin (d := 2)) b s) :
    let r := FK.Phases.upperWeights Sstar Scycle (Delta - 1) (L - 1)
      (show 0 ≤ (p : ℝ) by positivity)
      (show (p : ℝ) ≤ 1 by exact_mod_cast hp1.le)
      (show 0 < (q : ℝ) by exact_mod_cast hq)
    Measure.map Prod.fst (bbrCellCoupling r b s)
        (FK.AGShift.RootPercolating gridGraph origin) = 0 ∧
      0 < Measure.map Prod.snd (bbrCellCoupling r b s)
        (FK.AGShift.RootPercolating gridGraph origin) := by
  dsimp only
  rw [bbrCellCoupling_fst, bbrCellCoupling_snd, bbrEnhancedBondLaw_rootPercolating]
  exact ⟨fkUpper_root_eq_zero Sstar Scycle Delta L hq hq1 hp0 hp1 hprime,
    bbrJointLaw_enhancedRootEvent_pos _ hθ⟩

/-- A nonvacuous strict BBR input, including ordinary site nonpercolation. -/
theorem exists_strict_bbr_bridge_input :
    ∃ b s : unitInterval, 0 < (s : ℝ) ∧ BBR.theta0 2 b = 0 ∧
      0 < BBR.theta (FK.BBRStationaryBridge.bridgeAtOrigin (d := 2)) b s := by
  let s : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hs : 0 < (s : ℝ) := by norm_num [s]
  obtain ⟨π, hπ, hwindow⟩ :=
    FK.BBRStationaryBridge.exists_strict_stationary_bridge_window
      (d := 2) (by norm_num) s hs
  have hpc0 : 0 < BBR.pcSite 2 := BBR.pcSite_pos (d := 2) (by norm_num)
  have hpc1 : BBR.pcSite 2 < 1 := BBR.pcSite_lt_one (d := 2) (by norm_num)
  have hmax : max π 0 < BBR.pcSite 2 := max_lt hπ hpc0
  let b : unitInterval := ⟨(max π 0 + BBR.pcSite 2) / 2, by
    have hm0 : 0 ≤ max π 0 := le_max_right _ _
    linarith, by linarith⟩
  have hbπ : π < (b : ℝ) := by
    change π < (max π 0 + BBR.pcSite 2) / 2
    have hmπ : π ≤ max π 0 := le_max_left _ _
    linarith
  have hbpc : (b : ℝ) < BBR.pcSite 2 := by
    change (max π 0 + BBR.pcSite 2) / 2 < BBR.pcSite 2
    linarith
  exact ⟨b, s, hs, (hwindow b hbπ hbpc).1, (hwindow b hbπ hbpc).2⟩

/-- Explicit nonvacuous FK parameters for the comparison. -/
def exampleQ : NNReal := ⟨1 / 2, by norm_num⟩
def exampleP : NNReal := ⟨1 / 16, by norm_num⟩

@[simp] lemma exampleQ_coe : (exampleQ : ℝ) = 1 / 2 := rfl
@[simp] lemma exampleP_coe : (exampleP : ℝ) = 1 / 16 := rfl

lemma example_hq : 0 < exampleQ := by
  change (0 : ℝ) < (exampleQ : ℝ)
  rw [exampleQ_coe]
  norm_num
lemma example_hq1 : exampleQ < 1 := by
  change (exampleQ : ℝ) < 1
  rw [exampleQ_coe]
  norm_num
lemma example_hp0 : 0 < exampleP := by
  change (0 : ℝ) < (exampleP : ℝ)
  rw [exampleP_coe]
  norm_num
lemma example_hp1 : exampleP < 1 := by
  change (exampleP : ℝ) < 1
  rw [exampleP_coe]
  norm_num

lemma example_prime_lt : fkPrime (exampleP : ℝ) (exampleQ : ℝ) < 1 / 4 := by
  change (1 / 16 : ℝ) / ((1 / 16 : ℝ) + (1 / 2 : ℝ) * (1 - 1 / 16)) < 1 / 4
  norm_num

lemma example_fkPrime_eq : fkPrime (exampleP : ℝ) (exampleQ : ℝ) = 2 / 17 := by
  change (1 / 16 : ℝ) / ((1 / 16 : ℝ) + (1 / 2 : ℝ) * (1 - 1 / 16)) = 2 / 17
  norm_num

lemma example_pathEnhancement_eq :
    pathEnhancement (exampleP : ℝ) (exampleQ : ℝ) 3 = 15 / 1114112 := by
  rw [pathEnhancement, example_fkPrime_eq, exampleP_coe]
  norm_num [abs_of_nonneg, min_eq_left]

/-- The edges selected by at least one elementary-cell device. -/
def allCellEdges : Set gridGraph.edgeSet := {e | ∃ v, e ∈ cellSupport v}

/-- The exact FK rates used in the nonvacuous example: no star set, the
cell-support cycle set, and exponents `n=0`, `m=3` for a four-bond square. -/
def exampleRates : gridGraph.edgeSet → unitInterval :=
  FK.Phases.upperWeights ∅ allCellEdges 0 3
    (show 0 ≤ (exampleP : ℝ) by positivity)
    (show (exampleP : ℝ) ≤ 1 by exact_mod_cast example_hp1.le)
    (show 0 < (exampleQ : ℝ) by exact_mod_cast example_hq)

lemma exampleRates_southBond : (exampleRates (southBond origin) : ℝ) = 131057 / 1114112 := by
  have hple : (exampleP : ℝ) ≤ fkPrime (exampleP : ℝ) (exampleQ : ℝ) := by
    rw [example_fkPrime_eq, exampleP_coe]
    norm_num
  change FK.Phases.upperWeightsReal ∅ allCellEdges 0 3
    (exampleP : ℝ) (exampleQ : ℝ) (southBond origin) = _
  rw [FK.Phases.upperWeightsReal_of_le hple,
    if_pos ⟨origin, southBond_mem_cellSupport origin⟩,
    example_fkPrime_eq, example_pathEnhancement_eq]
  norm_num

/-- Exact open mass at a selected cell bond in the nonvacuous example. -/
theorem example_selected_open_mass :
    (FK.SourceWindow.upperLaw (∅ : Set gridGraph.edgeSet) allCellEdges 1 4
        example_hq example_hp1.le : Measure _)
        {ω : gridGraph.edgeSet → Bool | ω (southBond origin) = true} =
      ENNReal.ofReal (131057 / 1114112) := by
  change (FKLimit.bernoulliProduct exampleRates : Measure _)
    {ω : gridGraph.edgeSet → Bool | ω (southBond origin) = true} = _
  rw [← FK.MainIntegration.phases_bernoulliProduct_eq_fkLimit,
    FK.Phases.bernoulliProduct_apply_open, exampleRates_southBond]

/-- At `q=1/2`, `p=1/16`, the actual upper product and its BBR-cell overlay
have respectively zero and positive root-percolation mass.  The BBR ordinary
site model is simultaneously subcritical. -/
theorem example_strict_fk_bbr_window :
    ∃ b s : unitInterval, BBR.theta0 2 b = 0 ∧
      (Measure.map Prod.fst (bbrCellCoupling exampleRates b s))
        (FK.AGShift.RootPercolating gridGraph origin) = 0 ∧
      0 < (Measure.map Prod.snd (bbrCellCoupling exampleRates b s))
        (FK.AGShift.RootPercolating gridGraph origin) := by
  obtain ⟨b, s, _hs, hb0, hθ⟩ := exists_strict_bbr_bridge_input
  refine ⟨b, s, hb0, ?_⟩
  exact fkUpper_bbrCellCoupling_zero_pos ∅ allCellEdges 1 4
    example_hq example_hq1 example_hp0 example_hp1 example_prime_lt b s hθ

/-- The same explicit example has a strict selected-coordinate decrement. -/
theorem example_selected_open_lt_prime :
    (FK.SourceWindow.upperLaw (∅ : Set gridGraph.edgeSet) allCellEdges 1 4
        example_hq example_hp1.le : Measure _)
        {ω : gridGraph.edgeSet → Bool | ω (southBond origin) = true} <
      ENNReal.ofReal (fkPrime (exampleP : ℝ) (exampleQ : ℝ)) :=
  fkUpper_selected_open_lt_prime ∅ allCellEdges 1 4 example_hq example_hq1
    example_hp0 example_hp1 (southBond origin) ⟨origin, southBond_mem_cellSupport origin⟩

end

end FK.BBREssentialBridge

-- 1
#print axioms FK.BBREssentialBridge.map_baseBondConfig_bbrJointLaw
-- 2
#print axioms FK.BBREssentialBridge.map_coarseActive_bbrJointLaw
-- 3
#print axioms FK.BBREssentialBridge.bbrJointLaw_enhancedRootEvent_pos
-- 4
#print axioms FK.BBREssentialBridge.isProbabilityMeasure_bbrJointLaw
-- 5
#print axioms FK.BBREssentialBridge.bbrCellCoupling_fst
-- 6
#print axioms FK.BBREssentialBridge.bbrCellCoupling_snd
-- 7
#print axioms FK.BBREssentialBridge.bbrCellCoupling_source_ordered
-- 8
#print axioms FK.BBREssentialBridge.isProbabilityMeasure_bbrCellCoupling
-- 9
#print axioms FK.BBREssentialBridge.fkUpper_root_eq_zero
-- 10
#print axioms FK.BBREssentialBridge.fkUpper_selected_open_lt_prime
-- 11
#print axioms FK.BBREssentialBridge.fkUpper_bbrCellCoupling_fst
-- 12
#print axioms FK.BBREssentialBridge.fkUpper_bbrCellCoupling_zero_pos
-- 13
#print axioms FK.BBREssentialBridge.exists_strict_bbr_bridge_input
-- 14
#print axioms FK.BBREssentialBridge.example_fkPrime_eq
-- 15
#print axioms FK.BBREssentialBridge.example_pathEnhancement_eq
-- 16
#print axioms FK.BBREssentialBridge.exampleRates_southBond
-- 17
#print axioms FK.BBREssentialBridge.example_selected_open_mass
-- 18
#print axioms FK.BBREssentialBridge.example_strict_fk_bbr_window
-- 19
#print axioms FK.BBREssentialBridge.example_selected_open_lt_prime
