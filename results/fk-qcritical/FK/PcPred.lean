/-
Nonbacktracking refinement of the first-moment bound for Bernoulli bond
percolation. This file is an independent continuation of `FK.PcPos`.
-/
import FK.FSubcriticalPlanar

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace CurvatureVariance.Infra.Percolation

variable {V : Type*}

section Counting

variable {G : SimpleGraph V} [DecidableEq V] [G.LocallyFinite] {o : V} {b : ℕ}

/-- After the first step, the previous vertex is an excluded neighbour of the
current endpoint. Hence a self-avoiding path of degree at most `b + 1` has at
most `b` extensions. -/
theorem card_walkList_extension_le (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ b + 1)
    {n : ℕ} {l : List V} (hl : l ∈ walkLists G o (n + 1)) :
    (((G.neighborSet (l.getLastD o)).toFinite.toFinset.filter fun y => y ∉ l).image
      fun y => l ++ [y]).card ≤ b := by
  classical
  have hlen : l.length = n + 2 := by
    have := walkLists_length hl
    omega
  have hne : l ≠ [] := by
    intro h
    simp [h] at hlen
  have hdrop : l.dropLast ≠ [] := by
    rw [Ne, List.dropLast_eq_nil_iff]
    omega
  let x : V := l.dropLast.getLast hdrop
  have hxmem : x ∈ l := by
    exact List.dropLast_subset l (List.getLast_mem hdrop)
  have hlast : l.getLastD o = l.getLast hne := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
    rfl
  have hxadj : G.Adj x (l.getLastD o) := by
    rw [hlast]
    exact (walkLists_chain hl).rel_getLast_dropLast hdrop
  have hxN : x ∈ (G.neighborSet (l.getLastD o)).toFinite.toFinset := by
    simpa using hxadj.symm
  have hsub : (G.neighborSet (l.getLastD o)).toFinite.toFinset.filter (fun y => y ∉ l) ⊆
      (G.neighborSet (l.getLastD o)).toFinite.toFinset.erase x := by
    intro y hy
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hy
    simp only [Finset.mem_erase, Set.Finite.mem_toFinset]
    exact ⟨fun hyx => hy.2 (hyx ▸ hxmem), hy.1⟩
  refine le_trans Finset.card_image_le ?_
  refine le_trans (Finset.card_le_card hsub) ?_
  rw [Finset.card_erase_of_mem hxN]
  have hcard := ncard_neighborSet_le hdeg (l.getLastD o)
  omega

/-- The nonbacktracking path-count estimate: after one initial choice among at
most `b + 1` neighbours, each subsequent step has at most `b` choices. -/
theorem card_walkLists_succ_le (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ b + 1) :
    ∀ n : ℕ, (walkLists G o (n + 1)).card ≤ (b + 1) * b ^ n
  | 0 => by
      simpa using card_walkLists_le (o := o) hdeg 1
  | n + 1 => by
      classical
      have hstep : (walkLists G o (n + 2)).card ≤
          ∑ l ∈ walkLists G o (n + 1),
            (((G.neighborSet (l.getLastD o)).toFinite.toFinset.filter fun y => y ∉ l).image
              fun y => l ++ [y]).card := by
        rw [show walkLists G o (n + 2) = (walkLists G o (n + 1)).biUnion (fun l =>
            ((G.neighborSet (l.getLastD o)).toFinite.toFinset.filter fun y => y ∉ l).image
              fun y => l ++ [y]) from rfl]
        exact Finset.card_biUnion_le
      have hsum : ∑ l ∈ walkLists G o (n + 1),
            (((G.neighborSet (l.getLastD o)).toFinite.toFinset.filter fun y => y ∉ l).image
              fun y => l ++ [y]).card ≤ (walkLists G o (n + 1)).card * b := by
        calc
          _ ≤ ∑ _l ∈ walkLists G o (n + 1), b := by
            exact Finset.sum_le_sum fun l hl => card_walkList_extension_le hdeg hl
          _ = (walkLists G o (n + 1)).card * b := by simp
      calc
        (walkLists G o (n + 2)).card ≤ (walkLists G o (n + 1)).card * b :=
          le_trans hstep hsum
        _ ≤ ((b + 1) * b ^ n) * b :=
          Nat.mul_le_mul_right b (card_walkLists_succ_le hdeg n)
        _ = (b + 1) * b ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

end Counting

section ArmBound

variable {G : SimpleGraph V} [DecidableEq V] [G.LocallyFinite] {o : V} {b : ℕ}

/-- Geometric arm-mass bound with the nonbacktracking branching number `b`.
The factor `b + 1` accounts only for the first edge. -/
theorem measure_armEvent_succ_le (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ b + 1)
    (p : I) (n : ℕ) :
    percolation G p (armEvent G o (n + 1)) ≤
      (ENNReal.ofReal (p : ℝ) * (b + 1)) * (ENNReal.ofReal (p : ℝ) * b) ^ n := by
  refine le_trans (measure_mono (armEvent_subset_walkLists (n + 1))) ?_
  refine le_trans (measure_biUnion_finset_le _ _) ?_
  have hterm : ∀ l ∈ walkLists G o (n + 1),
      percolation G p (cylEvent G l) = (ENNReal.ofReal (p : ℝ)) ^ (n + 1) := by
    intro l hl
    rw [measure_cylEvent, coordOf_card (walkLists_nodup hl) (walkLists_chain hl),
      walkLists_length hl]
    simp
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_const, nsmul_eq_mul]
  calc
    (walkLists G o (n + 1)).card * (ENNReal.ofReal (p : ℝ)) ^ (n + 1)
        ≤ (((b + 1) * b ^ n : ℕ) : ENNReal) * (ENNReal.ofReal (p : ℝ)) ^ (n + 1) := by
          gcongr
          exact_mod_cast card_walkLists_succ_le hdeg n
    _ = (ENNReal.ofReal (p : ℝ) * (b + 1)) * (ENNReal.ofReal (p : ℝ) * b) ^ n := by
          simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, mul_pow,
            pow_succ]
          ring

end ArmBound

section Critical

variable {G : SimpleGraph V} [G.LocallyFinite] {o : V} {b : ℕ}

/-- If `p * b < 1`, the nonbacktracking first moment tends geometrically to
zero. -/
theorem percolationProb_eq_zero_of_mul_branch_lt_one (hG : G.Connected)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ b + 1) {p : I}
    (hp : (p : ℝ) * b < 1) : percolationProb G o p = 0 := by
  classical
  rw [percolationProb_eq, setOf_infinite_eq_iInter_armEvent hG o]
  refine measure_eq_zero_of_forall_ofReal (fun γ hγ => ?_)
  let c : ℝ := (p : ℝ) * (b + 1)
  let r : ℝ := (p : ℝ) * b
  have hc : 0 ≤ c := mul_nonneg p.2.1 (by positivity)
  have hc1 : 0 < c + 1 := by linarith
  have hr : r < 1 := hp
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hγ hc1) hr
  refine le_trans (measure_mono (Set.iInter_subset _ (n + 1))) ?_
  refine le_trans (measure_armEvent_succ_le hdeg p n) ?_
  have hb : (b : ENNReal) = ENNReal.ofReal (b : ℝ) :=
    (ENNReal.ofReal_natCast b).symm
  have hb1 : (b : ENNReal) + 1 = ENNReal.ofReal ((b : ℝ) + 1) := by
    calc
      (b : ENNReal) + 1 = ((b + 1 : ℕ) : ENNReal) := by simp
      _ = ENNReal.ofReal (((b + 1 : ℕ) : ℝ)) := (ENNReal.ofReal_natCast (b + 1)).symm
      _ = ENNReal.ofReal ((b : ℝ) + 1) := by simp
  have hcast : (ENNReal.ofReal (p : ℝ) * (b + 1)) *
      (ENNReal.ofReal (p : ℝ) * b) ^ n = ENNReal.ofReal (c * r ^ n) := by
    rw [hb1, hb]
    rw [← ENNReal.ofReal_mul p.2.1, ← ENNReal.ofReal_mul p.2.1,
      ← ENNReal.ofReal_pow (mul_nonneg p.2.1 (Nat.cast_nonneg b)),
      ← ENNReal.ofReal_mul hc]
  rw [hcast]
  apply ENNReal.ofReal_le_ofReal
  have hpow : 0 ≤ r ^ n := pow_nonneg (mul_nonneg p.2.1 (Nat.cast_nonneg b)) n
  have hmul : (c + 1) * r ^ n < γ := by
    simpa [mul_comm] using (lt_div_iff₀ hc1).mp hn
  nlinarith

/-- Explicit lower bound for the ordinary Bernoulli critical parameter using
the nonbacktracking branching number. -/
theorem inv_branch_le_criticalProb (hG : G.Connected)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ b + 1) (hb : 0 < b) :
    (1 : ℝ) / (b : ℝ) ≤ criticalProb G o := by
  classical
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  have ha1 : 1 / (b : ℝ) - ε ≤ 1 := by
    have h1 : 1 / (b : ℝ) ≤ 1 := by
      rw [div_le_one hbpos]
      exact_mod_cast hb
    linarith
  have hr0 : (0 : ℝ) ≤ max 0 (1 / (b : ℝ) - ε) := le_max_left _ _
  have hr1 : max 0 (1 / (b : ℝ) - ε) ≤ 1 := max_le zero_le_one ha1
  let s : I := ⟨max 0 (1 / (b : ℝ) - ε), hr0, hr1⟩
  have hsv : (s : ℝ) = max 0 (1 / (b : ℝ) - ε) := rfl
  have hmul : (s : ℝ) * (b : ℝ) < 1 := by
    rw [hsv]
    by_cases h : 1 / (b : ℝ) - ε ≤ 0
    · rw [max_eq_left h, zero_mul]
      exact zero_lt_one
    · rw [max_eq_right (not_le.mp h).le]
      have hexp : (1 / (b : ℝ) - ε) * (b : ℝ) = 1 - ε * (b : ℝ) := by
        field_simp
      rw [hexp]
      have : 0 < ε * (b : ℝ) := mul_pos hε hbpos
      linarith
  have hzero : percolationProb G o s = 0 :=
    percolationProb_eq_zero_of_mul_branch_lt_one hG hdeg hmul
  have hle : (s : ℝ) ≤ criticalProb G o :=
    le_sSup_image_val (s := {q : I | percolationProb G o q = 0}) (p := s) hzero
  have hge : 1 / (b : ℝ) - ε ≤ (s : ℝ) := by
    rw [hsv]
    exact le_max_right _ _
  linarith

/-- Degree-`d` formulation of the refined critical lower bound. -/
theorem inv_pred_le_criticalProb {d : ℕ} (hG : G.Connected)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ d) (hd : 2 ≤ d) :
    (1 : ℝ) / ((d : ℝ) - 1) ≤ criticalProb G o := by
  let b := d - 1
  have hdb : d = b + 1 := by omega
  have hb : 0 < b := by omega
  have hbcast : (b : ℝ) = (d : ℝ) - 1 := by
    rw [hdb]
    simp
  rw [← hbcast]
  exact inv_branch_le_criticalProb (b := b) hG (hdb ▸ hdeg) hb

end Critical

end CurvatureVariance.Infra.Percolation

noncomputable section

namespace FK.PlaneTopology.OrdinaryPrimalSubcritical

open Set MeasureTheory ProbabilityTheory
open FK.Configuration FK.FinitePlane FK.PlaneTopology
open FK.PlaneTopology.GridFrontier
open FK.InfiniteVolume FK.InfiniteVolume.ConventionTransport
open FK.SourceUniqueness
open CurvatureVariance.Infra.Percolation
open scoped ENNReal NNReal unitInterval

/-- Square-lattice arm bound with branching number three. -/
theorem grid_measure_armEvent_succ_le (p : unitInterval) (n : ℕ) :
    percolation gridGraph p (armEvent gridGraph FK.SquareLatticeStar.origin (n + 1)) ≤
      (ENNReal.ofReal (p : ℝ) * 4) * (ENNReal.ofReal (p : ℝ) * 3) ^ n := by
  have hdeg : ∀ v : GridV, (gridGraph.neighborSet v).ncard ≤ 3 + 1 := by
    simpa using FK.SquareLatticeStar.neighborSet_ncard_le_four
  convert measure_armEvent_succ_le (G := gridGraph)
    (o := FK.SquareLatticeStar.origin) hdeg p n using 1
  norm_num

/-- Ordinary square-lattice bond percolation is subcritical throughout the
strict nonbacktracking first-moment window `3p < 1`. -/
theorem ordinary_nonpercolating_of_nonbacktracking {p : unitInterval}
    (hp : (p : ℝ) * 3 < 1) :
    percolationProb gridGraph FK.SquareLatticeStar.origin p = 0 := by
  have hdeg : ∀ v : GridV, (gridGraph.neighborSet v).ncard ≤ 3 + 1 := by
    simpa using FK.SquareLatticeStar.neighborSet_ncard_le_four
  exact percolationProb_eq_zero_of_mul_branch_lt_one
    (o := FK.SquareLatticeStar.origin) FK.SquareLatticeStar.grid_connected hdeg hp

/-- The square-lattice critical parameter is at least one third. -/
theorem one_third_le_grid_criticalProb :
    (1 : ℝ) / 3 ≤ criticalProb gridGraph FK.SquareLatticeStar.origin := by
  have h := inv_branch_le_criticalProb (b := 3)
    (o := FK.SquareLatticeStar.origin) FK.SquareLatticeStar.grid_connected
    (by simpa using FK.SquareLatticeStar.neighborSet_ncard_le_four) (by decide)
  norm_num at h ⊢
  exact h

/-- Almost-sure global nonpercolation of the unique `q = 1` Bernoulli law in
the enlarged window `3p < 1`. -/
theorem ae_nonPercolating_bernoulliConst_grid_of_nonbacktracking
    {p : NNReal} (hp : p ≤ 1) (hp3 : (p : ℝ) * 3 < 1) :
    ∀ᵐ ω ∂(FK.InfiniteVolume.QOne.bernoulliConst (E := gridGraph.edgeSet) p hp :
      Measure (Configuration gridGraph.edgeSet)), ω ∈ FK.NonPercolating gridGraph := by
  let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN p hp
  have hs3 : (s : ℝ) * 3 < 1 := by
    simpa [s, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN] using hp3
  have hzero := ordinary_nonpercolating_of_nonbacktracking (p := s) hs3
  change ∀ᵐ ω ∂(percolation gridGraph s), ω ∈ FK.NonPercolating gridGraph
  exact FK.InfiniteVolume.NestedAssembly.ae_nonPercolating_percolation_of_percolationProb_eq_zero
    s (fun x => (FK.PercolationRoot.percolationProb_eq_zero_iff_root
      (o := FK.SquareLatticeStar.origin) (x := x)
      FK.SquareLatticeStar.grid_connected s).mp hzero)

/-- Full source-FK uniqueness and nonpercolation when the literal upper
Bernoulli rate is below one third. This strictly enlarges the previous explicit
`4 * upperRateNN < 1` criterion. -/
theorem squareGrid_sourceFKMeasures_nonbacktracking
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (hup3 : (FK.Exploration.FKCoupling.upperRateNN q p : ℝ) * 3 < 1) :
    ∃ μ₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) hq hp = {μ₀} ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        GlobalAtMostOne gridGraph ω) := by
  let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
    (FK.Exploration.FKCoupling.upperRateNN q p)
    (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp)
  have hs3 : (s : ℝ) * 3 < 1 := by
    simpa [s, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN] using hup3
  have hzero : percolationProb gridGraph FK.SquareLatticeStar.origin s = 0 :=
    ordinary_nonpercolating_of_nonbacktracking hs3
  obtain ⟨μ₀, hset, hnp⟩ :=
    FK.ClassicalSubcritical.sourceFKMeasures_singleton_of_zero_percolationProb_upper_all
      FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin hq hp hzero
  exact ⟨μ₀, hset, hnp, hnp.mono fun _ hω =>
    FK.SourceUniqueness.globalAtMostOne_of_nonPercolating hω⟩

/-- Interior `q < 1` form with the exact prime upper rate. -/
theorem squareGrid_sourceFKMeasures_q_lt_one_nonbacktracking
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hprime3 : (FK.Exploration.FKCoupling.primeNN q p : ℝ) * 3 < 1) :
    ∃ μ₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) hq hp1.le = {μ₀} ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        GlobalAtMostOne gridGraph ω) := by
  apply squareGrid_sourceFKMeasures_nonbacktracking hq hp1.le
  rwa [FK.ClassicalSubcritical.upperRateNN_eq_primeNN_of_q_lt_one
    hq hp0 hp1 hq1]

/-- At `q = 1/2, p = 1/6`, the prime rate is `2/7`. Thus the refined
criterion applies (`3 * (2/7) < 1`), whereas the former explicit criterion
does not (`4 * (2/7) > 1`). -/
theorem squareGrid_sourceFKMeasures_half_oneSixth :
    ∃ μ₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) (q := (1 : NNReal) / 2) (by positivity)
        (p := (1 : NNReal) / 6) (by
          apply le_of_lt
          rw [div_lt_iff₀ (by norm_num : (0 : NNReal) < 6)]
          norm_num) = {μ₀} ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        GlobalAtMostOne gridGraph ω) := by
  refine squareGrid_sourceFKMeasures_q_lt_one_nonbacktracking
    (q := (1 : NNReal) / 2) (p := (1 : NNReal) / 6)
    (by positivity) ?_ (by positivity) ?_ ?_
  · rw [div_lt_iff₀ (by norm_num : (0 : NNReal) < 2)]
    norm_num
  · rw [div_lt_iff₀ (by norm_num : (0 : NNReal) < 6)]
    norm_num
  · rw [FK.Exploration.FKCoupling.coe_primeNN _ _ (by positivity) (by
      rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 6)]
      norm_num)]
    norm_num [FK.prime]

end FK.PlaneTopology.OrdinaryPrimalSubcritical

#check @CurvatureVariance.Infra.Percolation.card_walkList_extension_le
#check @CurvatureVariance.Infra.Percolation.card_walkLists_succ_le
#check @CurvatureVariance.Infra.Percolation.measure_armEvent_succ_le
#print axioms CurvatureVariance.Infra.Percolation.card_walkList_extension_le
#print axioms CurvatureVariance.Infra.Percolation.card_walkLists_succ_le
#print axioms CurvatureVariance.Infra.Percolation.measure_armEvent_succ_le

#check @CurvatureVariance.Infra.Percolation.percolationProb_eq_zero_of_mul_branch_lt_one
#check @CurvatureVariance.Infra.Percolation.inv_branch_le_criticalProb
#check @CurvatureVariance.Infra.Percolation.inv_pred_le_criticalProb
#print axioms CurvatureVariance.Infra.Percolation.percolationProb_eq_zero_of_mul_branch_lt_one
#print axioms CurvatureVariance.Infra.Percolation.inv_branch_le_criticalProb
#print axioms CurvatureVariance.Infra.Percolation.inv_pred_le_criticalProb

#check @FK.PlaneTopology.OrdinaryPrimalSubcritical.grid_measure_armEvent_succ_le
#check @FK.PlaneTopology.OrdinaryPrimalSubcritical.ordinary_nonpercolating_of_nonbacktracking
#check @FK.PlaneTopology.OrdinaryPrimalSubcritical.one_third_le_grid_criticalProb
#check @FK.PlaneTopology.OrdinaryPrimalSubcritical.ae_nonPercolating_bernoulliConst_grid_of_nonbacktracking
#check @FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_nonbacktracking
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.grid_measure_armEvent_succ_le
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.ordinary_nonpercolating_of_nonbacktracking
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.one_third_le_grid_criticalProb
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.ae_nonPercolating_bernoulliConst_grid_of_nonbacktracking
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_nonbacktracking

#check @FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_q_lt_one_nonbacktracking
#check @FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_half_oneSixth
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_q_lt_one_nonbacktracking
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_half_oneSixth
