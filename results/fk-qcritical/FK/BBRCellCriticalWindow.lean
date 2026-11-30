import FK.FKBBREssentialBridge
import FK.CoarseBondSite

/-!
# Synchronized BBR-cell windows below the grid critical point

The public `FK.FKBBREssentialBridge` coupling uses independent parameters for
ordinary bonds and for the BBR site seed.  Its fixed successful seed therefore
need not vanish when the bond parameter is zero.  This file constructs a
synchronized parameter path and applies it both to homogeneous bonds and to
the literal FK upper product.

For a target BBR seed `b` and a positive real `pc`, `diagonalSiteRate b pc` is
linear from zero to `b` at `pc`, then capped at `b`.  We use it with
`pc = criticalProb gridGraph origin`.  Starting from the proved BBR interval
`(τ, pcSite 2)`, a successful seed `b` is chosen strictly inside it.  Pulling
that interval back along the diagonal gives an explicit nonempty interval in
`[0, pc)`.

Throughout this interval the BBR seed is subcritical and its activation is
supercritical.  Consequently the cell-enhanced second bond marginal has
positive root-percolation mass.  The homogeneous ordinary bond marginal has
zero root mass below the actual grid threshold.  More generally, the literal
`SourceWindow.upperLaw` has zero root mass when `p'` is below that threshold,
by its coordinatewise domination by homogeneous `p'` bonds.  The same proved
BBR seed/activation parameters are used with the exact upper weights; no
positivity is transferred between different enhanced marginals.

These are synchronized **reference-law** comparisons.  The enhanced second
marginal is not an FK or DLR law, no critical value is computed, and no general
AG/hAG assertion is made.
-/

open Set MeasureTheory ProbabilityTheory
open CurvatureVariance.Infra.Percolation
open scoped unitInterval ENNReal

namespace FK.BBRCellCriticalWindow

open FK.PlaneTopology.GridFrontier
open FK.SquareCycleEnhancement
open FK.BBREssentialBridge

noncomputable section

/-- A diagonal site-seed path.  Below `pc` it sends `p` to `b * p / pc`;
above `pc` it is capped at `b`.  The cap is needed because no comparison
between `b` and `pc` is assumed. -/
def diagonalSiteRate (b : unitInterval) (pc : ℝ) (hpc : 0 < pc)
    (p : unitInterval) : unitInterval where
  val := (b : ℝ) * min ((p : ℝ) / pc) 1
  property := by
    constructor
    · exact mul_nonneg b.2.1
        (le_min (div_nonneg p.2.1 hpc.le) zero_le_one)
    · calc
        (b : ℝ) * min ((p : ℝ) / pc) 1 ≤ (b : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) b.2.1
        _ = (b : ℝ) := mul_one _
        _ ≤ 1 := b.2.2

@[simp] lemma coe_diagonalSiteRate (b p : unitInterval) (pc : ℝ) (hpc : 0 < pc) :
    (diagonalSiteRate b pc hpc p : ℝ) = (b : ℝ) * min ((p : ℝ) / pc) 1 := rfl

@[simp] lemma diagonalSiteRate_zero (b : unitInterval) (pc : ℝ) (hpc : 0 < pc) :
    diagonalSiteRate b pc hpc 0 = 0 := by
  apply Subtype.ext
  simp [diagonalSiteRate]

/-- The diagonal reaches exactly its target seed at `pc`. -/
lemma diagonalSiteRate_at_critical (b : unitInterval) {pc : ℝ}
    (hpc : 0 < pc) (hpc1 : pc ≤ 1) :
    diagonalSiteRate b pc hpc ⟨pc, hpc.le, hpc1⟩ = b := by
  apply Subtype.ext
  simp [diagonalSiteRate, div_self (ne_of_gt hpc)]

/-- On inputs below `pc`, the cap is inactive. -/
lemma coe_diagonalSiteRate_of_lt (b p : unitInterval) {pc : ℝ} (hpc : 0 < pc)
    (hp : (p : ℝ) < pc) :
    (diagonalSiteRate b pc hpc p : ℝ) = (b : ℝ) * ((p : ℝ) / pc) := by
  have hratio : (p : ℝ) / pc < 1 := (div_lt_one hpc).2 hp
  simp [diagonalSiteRate, min_eq_left hratio.le]

/-- Nondegeneracy of the actual square-grid root threshold, stated at the
cell origin used by the BBR-cell coupling. -/
lemma grid_criticalProb_pos :
    0 < criticalProb gridGraph FK.SquareCycleEnhancement.origin := by
  have h := FK.OrdinaryExactOne.one_quarter_le_grid_criticalProb
  rw [show FK.SquareLatticeStar.origin = FK.SquareCycleEnhancement.origin by rfl] at h
  norm_num at h ⊢
  linarith

lemma grid_criticalProb_lt_one :
    criticalProb gridGraph FK.SquareCycleEnhancement.origin < 1 := by
  simpa only [FK.SquareLatticeStar.origin, FK.SquareCycleEnhancement.origin] using
    FK.OrdinaryExactOne.grid_criticalProb_lt_one

/-- Ordinary root percolation vanishes below the actual critical threshold at
the cell origin. -/
lemma ordinary_root_eq_zero_of_lt_criticalProb {p : unitInterval}
    (hp : (p : ℝ) < criticalProb gridGraph FK.SquareCycleEnhancement.origin) :
    percolationProb gridGraph FK.SquareCycleEnhancement.origin p = 0 :=
  CurvatureVariance.Infra.Percolation.percolationProb_eq_zero_of_lt_criticalProb
    FK.SquareLatticeStar.grid_connected hp

/-- **The synchronized BBR seed window.**  The lower endpoint is explicitly
nonnegative, so the resulting interval is nonempty inside `[0, pc)`. -/
theorem exists_synchronized_bbr_seed_window (s : unitInterval)
    (hs : 0 < (s : ℝ)) :
    ∃ b : unitInterval, 0 < (b : ℝ) ∧ (b : ℝ) < BBR.pcSite 2 ∧
      ∃ π : ℝ, 0 ≤ π ∧ π < criticalProb gridGraph FK.SquareCycleEnhancement.origin ∧
        ∀ p : unitInterval, π < (p : ℝ) →
          (p : ℝ) < criticalProb gridGraph FK.SquareCycleEnhancement.origin →
          BBR.theta0 2 (diagonalSiteRate b
              (criticalProb gridGraph FK.SquareCycleEnhancement.origin)
              grid_criticalProb_pos p) = 0 ∧
          0 < BBR.theta (FK.BBRStationaryBridge.bridgeAtOrigin (d := 2))
            (diagonalSiteRate b
              (criticalProb gridGraph FK.SquareCycleEnhancement.origin)
              grid_criticalProb_pos p) s := by
  obtain ⟨τ, hτ, hwindow⟩ :=
    FK.BBRStationaryBridge.exists_strict_stationary_bridge_window
      (d := 2) (by norm_num) s hs
  have hsite0 : 0 < BBR.pcSite 2 := BBR.pcSite_pos (d := 2) (by norm_num)
  let M : ℝ := max τ 0
  let b0 : ℝ := (M + BBR.pcSite 2) / 2
  have hM0 : 0 ≤ M := le_max_right _ _
  have hτM : τ ≤ M := le_max_left _ _
  have hMsite : M < BBR.pcSite 2 := max_lt hτ hsite0
  have hMb : M < b0 := by
    dsimp [b0]
    linarith
  have hb00 : 0 < b0 := by
    dsimp [b0]
    positivity
  have hb0site : b0 < BBR.pcSite 2 := by
    dsimp [b0]
    linarith
  let b : unitInterval := ⟨b0, hb00.le, hb0site.le.trans
    (BBR.pcSite_lt_one (d := 2) (by norm_num)).le⟩
  have hb : (b : ℝ) = b0 := rfl
  let pc : ℝ := criticalProb gridGraph FK.SquareCycleEnhancement.origin
  have hpc : 0 < pc := grid_criticalProb_pos
  let π : ℝ := pc * M / b0
  have hπ0 : 0 ≤ π := div_nonneg (mul_nonneg hpc.le hM0) hb00.le
  have hπ : π < pc := by
    apply (div_lt_iff₀ hb00).2
    change pc * M < pc * b0
    exact mul_lt_mul_of_pos_left hMb hpc
  refine ⟨b, hb00, hb0site, π, hπ0, hπ, fun p hpπ hppc => ?_⟩
  have hpM : pc * M / b0 < (p : ℝ) := hpπ
  have hMratio : M < b0 * ((p : ℝ) / pc) := by
    rw [show b0 * ((p : ℝ) / pc) = (b0 * (p : ℝ)) / pc by ring]
    apply (lt_div_iff₀ hpc).2
    have hmul := (div_lt_iff₀ hb00).1 hpM
    nlinarith
  have hdiag : (diagonalSiteRate b pc hpc p : ℝ) = b0 * ((p : ℝ) / pc) := by
    rw [coe_diagonalSiteRate_of_lt b p hpc hppc, hb]
  have hdiagτ : τ < (diagonalSiteRate b pc hpc p : ℝ) := by
    rw [hdiag]
    exact hτM.trans_lt hMratio
  have hdiagsite : (diagonalSiteRate b pc hpc p : ℝ) < BBR.pcSite 2 := by
    rw [hdiag]
    calc
      b0 * ((p : ℝ) / pc) < b0 * 1 :=
        mul_lt_mul_of_pos_left ((div_lt_one hpc).2 hppc) hb00
      _ = b0 := mul_one _
      _ < BBR.pcSite 2 := hb0site
  exact hwindow (diagonalSiteRate b pc hpc p) hdiagτ hdiagsite

/-- **Synchronized strict homogeneous reference window.**  Along the
vanishing-at-zero diagonal, the ordinary first marginal has zero root mass,
the BBR seed is subcritical, and the cell-enhanced second marginal has
positive root mass throughout the explicit subcritical interval. -/
theorem exists_synchronized_strict_reference_window (s : unitInterval)
    (hs : 0 < (s : ℝ)) :
    ∃ b : unitInterval, 0 < (b : ℝ) ∧ (b : ℝ) < BBR.pcSite 2 ∧
      ∃ π : ℝ, 0 ≤ π ∧ π < criticalProb gridGraph FK.SquareCycleEnhancement.origin ∧
        ∀ p : unitInterval, π < (p : ℝ) →
          (p : ℝ) < criticalProb gridGraph FK.SquareCycleEnhancement.origin →
          BBR.theta0 2 (diagonalSiteRate b
              (criticalProb gridGraph FK.SquareCycleEnhancement.origin)
              grid_criticalProb_pos p) = 0 ∧
          Measure.map Prod.fst (bbrCellCoupling (fun _ => p)
              (diagonalSiteRate b
                (criticalProb gridGraph FK.SquareCycleEnhancement.origin)
                grid_criticalProb_pos p) s)
              (FK.AGShift.RootPercolating gridGraph
                FK.SquareCycleEnhancement.origin) = 0 ∧
          0 < Measure.map Prod.snd (bbrCellCoupling (fun _ => p)
              (diagonalSiteRate b
                (criticalProb gridGraph FK.SquareCycleEnhancement.origin)
                grid_criticalProb_pos p) s)
              (FK.AGShift.RootPercolating gridGraph
                FK.SquareCycleEnhancement.origin) := by
  obtain ⟨b, hb0, hbsite, π, hπ0, hπ, hseed⟩ :=
    exists_synchronized_bbr_seed_window s hs
  refine ⟨b, hb0, hbsite, π, hπ0, hπ, fun p hpπ hppc => ?_⟩
  have hθ := hseed p hpπ hppc
  have hfst : Measure.map Prod.fst (bbrCellCoupling (fun _ => p)
        (diagonalSiteRate b _ grid_criticalProb_pos p) s)
        (FK.AGShift.RootPercolating gridGraph FK.SquareCycleEnhancement.origin) = 0 := by
    rw [bbrCellCoupling_fst]
    change (FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet => p) : Measure _)
      {ω | {x | OpenConnected gridGraph ω Set.univ
        FK.SquareCycleEnhancement.origin x}.Infinite} = 0
    rw [← FK.EssentialWindow.percolationProb_eq_fkLimit]
    exact ordinary_root_eq_zero_of_lt_criticalProb hppc
  have hsnd : 0 < Measure.map Prod.snd (bbrCellCoupling (fun _ => p)
        (diagonalSiteRate b _ grid_criticalProb_pos p) s)
        (FK.AGShift.RootPercolating gridGraph FK.SquareCycleEnhancement.origin) := by
    rw [bbrCellCoupling_snd, bbrEnhancedBondLaw_rootPercolating]
    exact bbrJointLaw_enhancedRootEvent_pos _ hθ.2
  exact ⟨hθ.1, hfst, hsnd⟩

/-- The real Proposition 4.2 upper rates are pointwise bounded by homogeneous
`p'` rates in the `q < 1` branch. -/
lemma upperWeights_le_prime {E : Type*} (Eb Ee : Set E) (n m : ℕ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q)
    (hple : p ≤ FK.Enhancement.fkPrime p q) :
    FK.Phases.upperWeights Eb Ee n m hp0 hp1 hq ≤
      fun _ => primeRate hp0 hp1 hq := by
  intro e
  change FK.Phases.upperWeightsReal Eb Ee n m p q e ≤ FK.Enhancement.fkPrime p q
  rw [FK.Phases.upperWeightsReal_of_le hple]
  by_cases he : e ∈ Ee
  · simp only [he, ↓reduceIte]
    exact sub_le_self _ (FK.Enhancement.pathEnhancement_nonneg hp0 hp1 hq m)
  · simp [he]

/-- Below the **actual** grid critical threshold, not merely below `1/4`, the
literal FK upper product has zero root-percolation mass. -/
theorem fkUpper_root_eq_zero_of_prime_lt_criticalProb
    (Sstar Scycle : Set gridGraph.edgeSet) (Delta L : ℕ)
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp1 : p ≤ 1)
    (hprime : FK.Enhancement.fkPrime (p : ℝ) (q : ℝ) <
      criticalProb gridGraph FK.SquareCycleEnhancement.origin) :
    (FK.SourceWindow.upperLaw Sstar Scycle Delta L hq hp1 : Measure _)
      (FK.AGShift.RootPercolating gridGraph FK.SquareCycleEnhancement.origin) = 0 := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1R : (q : ℝ) ≤ 1 := by exact_mod_cast hq1.le
  have hp0R : 0 ≤ (p : ℝ) := by positivity
  have hp1R : (p : ℝ) ≤ 1 := by exact_mod_cast hp1
  have hple : (p : ℝ) ≤ FK.Enhancement.fkPrime (p : ℝ) (q : ℝ) :=
    FK.Enhancement.le_fkPrime_of_q_le_one hp0R hp1R hqR hq1R
  let P : unitInterval := primeRate hp0R hp1R hqR
  let r := FK.Phases.upperWeights Sstar Scycle (Delta - 1) (L - 1) hp0R hp1R hqR
  have hr : r ≤ fun _ => P := upperWeights_le_prime Sstar Scycle
    (Delta - 1) (L - 1) hp0R hp1R hqR hple
  change (FKLimit.bernoulliProduct r : Measure _)
    (FK.AGShift.RootPercolating gridGraph FK.SquareCycleEnhancement.origin) = 0
  apply FK.EssentialWindow.measure_eq_zero_of_stochasticallyDominates
    (ν := FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet => P))
    (μ := FKLimit.bernoulliProduct r)
    (FK.EssentialWindow.stochasticallyDominates_bernoulliProduct_of_le hr)
    (FK.AGShift.measurableSet_rootPercolating gridGraph
      FK.SquareCycleEnhancement.origin FK.SquareLatticeStar.grid_connected)
    (CurvatureVariance.Infra.Percolation.isUpperSet_infiniteOpenCluster
      FK.SquareCycleEnhancement.origin)
  change (FKLimit.bernoulliProduct (fun _ : gridGraph.edgeSet => P) : Measure _)
    {ω | {x | OpenConnected gridGraph ω Set.univ
      FK.SquareCycleEnhancement.origin x}.Infinite} = 0
  rw [← FK.EssentialWindow.percolationProb_eq_fkLimit]
  exact ordinary_root_eq_zero_of_lt_criticalProb hprime

/-- **Synchronized strict window for the literal FK upper product.**  The
BBR parameters are those constructed in the seed theorem.  The enhanced law
uses the exact `upperWeights` of the displayed `(q,p)` parameters. -/
theorem exists_synchronized_fkUpper_strict_reference_window
    (Sstar Scycle : Set gridGraph.edgeSet) (Delta L : ℕ)
    (s : unitInterval) (hs : 0 < (s : ℝ)) :
    ∃ b : unitInterval, 0 < (b : ℝ) ∧ (b : ℝ) < BBR.pcSite 2 ∧
      ∃ π : ℝ, 0 ≤ π ∧ π < criticalProb gridGraph FK.SquareCycleEnhancement.origin ∧
        ∀ {q p : NNReal} (hq : 0 < q) (_hq1 : q < 1) (hp1 : p ≤ 1),
          π < FK.Enhancement.fkPrime (p : ℝ) (q : ℝ) →
          FK.Enhancement.fkPrime (p : ℝ) (q : ℝ) <
            criticalProb gridGraph FK.SquareCycleEnhancement.origin →
          BBR.theta0 2 (diagonalSiteRate b
              (criticalProb gridGraph FK.SquareCycleEnhancement.origin)
              grid_criticalProb_pos (primeRate
                (show 0 ≤ (p : ℝ) by positivity)
                (show (p : ℝ) ≤ 1 by exact_mod_cast hp1)
                (show 0 < (q : ℝ) by exact_mod_cast hq))) = 0 ∧
          (FK.SourceWindow.upperLaw Sstar Scycle Delta L hq hp1 : Measure _)
            (FK.AGShift.RootPercolating gridGraph
              FK.SquareCycleEnhancement.origin) = 0 ∧
          0 < bbrEnhancedBondLaw
            (FK.Phases.upperWeights Sstar Scycle (Delta - 1) (L - 1)
              (show 0 ≤ (p : ℝ) by positivity)
              (show (p : ℝ) ≤ 1 by exact_mod_cast hp1)
              (show 0 < (q : ℝ) by exact_mod_cast hq))
            (diagonalSiteRate b
              (criticalProb gridGraph FK.SquareCycleEnhancement.origin)
              grid_criticalProb_pos (primeRate
                (show 0 ≤ (p : ℝ) by positivity)
                (show (p : ℝ) ≤ 1 by exact_mod_cast hp1)
                (show 0 < (q : ℝ) by exact_mod_cast hq))) s
            (FK.AGShift.RootPercolating gridGraph
              FK.SquareCycleEnhancement.origin) := by
  obtain ⟨b, hb0, hbsite, π, hπ0, hπ, hseed⟩ :=
    exists_synchronized_bbr_seed_window s hs
  refine ⟨b, hb0, hbsite, π, hπ0, hπ, fun {q p} hq hq1 hp1 hpπ hprime => ?_⟩
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hp0R : 0 ≤ (p : ℝ) := by positivity
  have hp1R : (p : ℝ) ≤ 1 := by exact_mod_cast hp1
  let P : unitInterval := primeRate hp0R hp1R hqR
  have hθ := hseed P hpπ hprime
  refine ⟨hθ.1,
    fkUpper_root_eq_zero_of_prime_lt_criticalProb Sstar Scycle Delta L
      hq hq1 hp1 hprime, ?_⟩
  rw [bbrEnhancedBondLaw_rootPercolating]
  exact bbrJointLaw_enhancedRootEvent_pos _ hθ.2

end

end FK.BBRCellCriticalWindow

#print axioms FK.BBRCellCriticalWindow.diagonalSiteRate_zero
#print axioms FK.BBRCellCriticalWindow.diagonalSiteRate_at_critical
#print axioms FK.BBRCellCriticalWindow.coe_diagonalSiteRate_of_lt
#print axioms FK.BBRCellCriticalWindow.ordinary_root_eq_zero_of_lt_criticalProb
#print axioms FK.BBRCellCriticalWindow.exists_synchronized_bbr_seed_window
#print axioms FK.BBRCellCriticalWindow.exists_synchronized_strict_reference_window
#print axioms FK.BBRCellCriticalWindow.upperWeights_le_prime
#print axioms FK.BBRCellCriticalWindow.fkUpper_root_eq_zero_of_prime_lt_criticalProb
#print axioms FK.BBRCellCriticalWindow.exists_synchronized_fkUpper_strict_reference_window
