import FK.PcPred

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace CurvatureVariance.Infra.Percolation

variable {V : Type*}

open Classical in
/-- The one-step extension family used in `walkLists`, with the default vertex
used only for the empty list. -/
noncomputable def walkStep (G : SimpleGraph V) [G.LocallyFinite] (o : V)
    (l : List V) : Finset (List V) :=
  ((G.neighborSet (l.getLastD o)).toFinite.toFinset.filter fun y => y ∉ l).image
    fun y => l ++ [y]

open Classical in
/-- All `k`-step self-avoiding extensions of a vertex list. -/
noncomputable def walkExtensions (G : SimpleGraph V) [G.LocallyFinite] (o : V)
    (l : List V) : ℕ → Finset (List V)
  | 0 => {l}
  | k + 1 => (walkExtensions G o l k).biUnion (walkStep G o)

lemma mem_walkExtensions_zero {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {l l' : List V} :
    l' ∈ walkExtensions G o l 0 ↔ l' = l := by
  simp [walkExtensions]

lemma mem_walkExtensions_succ {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {l l' : List V} {k : ℕ} :
    l' ∈ walkExtensions G o l (k + 1) ↔
      ∃ l'' ∈ walkExtensions G o l k, ∃ y ∈ G.neighborSet (l''.getLastD o),
        y ∉ l'' ∧ l' = l'' ++ [y] := by
  classical
  simp only [walkExtensions, walkStep, Finset.mem_biUnion, Finset.mem_image,
    Set.Finite.mem_toFinset, Finset.mem_filter]
  constructor
  · rintro ⟨l'', hl'', y, ⟨hy, hyl⟩, rfl⟩
    exact ⟨l'', hl'', y, hy, hyl, rfl⟩
  · rintro ⟨l'', hl'', y, hy, hyl, rfl⟩
    exact ⟨l'', hl'', y, ⟨hy, hyl⟩, rfl⟩

/-- A walk of `n+k` steps is uniquely decomposed at its `n`-step prefix. -/
theorem walkLists_add (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (o : V) (n k : ℕ) :
    walkLists G o (n + k) = (walkLists G o n).biUnion (walkExtensions G o · k) := by
  induction k with
  | zero => simp [walkExtensions]
  | succ k ih =>
      rw [show n + (k + 1) = (n + k) + 1 by omega]
      rw [walkLists, ih]
      simp only [walkExtensions]
      rw [Finset.biUnion_biUnion]
      congr 1
      funext l
      unfold walkStep
      ext z
      simp

end CurvatureVariance.Infra.Percolation

namespace FK.PlaneTopology.OrdinaryPrimalSubcritical

open FK.PlaneTopology.GridFrontier
open FK.Configuration FK.InfiniteVolume FK.SourceUniqueness FK.PlaneTopology
open FK.InfiniteVolume.ConventionTransport FK.FinitePlane
open CurvatureVariance.Infra.Percolation
open scoped NNReal unitInterval

/-- The four unit displacements in the square lattice. -/
def unitSteps : Finset GridV := {(1, 0), (-1, 0), (0, 1), (0, -1)}

lemma gridAdj_iff_sub_mem_unitSteps (a b : GridV) :
    gridGraph.Adj a b ↔ b - a ∈ unitSteps := by
  simp [gridGraph, gridAdj, unitSteps, Prod.ext_iff]
  omega

/-- All lists of four unit displacements. -/
def allFourCodes : Finset (List GridV) :=
  (unitSteps ×ˢ (unitSteps ×ˢ (unitSteps ×ˢ unitSteps))).image
    (fun s => [s.1, s.2.1, s.2.2.1, s.2.2.2])

/-- Four-step codes with no immediate backtrack, no backtrack from the
incoming displacement `s₀`, and no return to the initial endpoint. -/
def goodFourCode (s₀ : GridV) (ds : List GridV) : Bool :=
  match ds with
  | [s₁, s₂, s₃, s₄] =>
      (s₀ + s₁ != 0) && (s₁ + s₂ != 0) && (s₂ + s₃ != 0) &&
        (s₃ + s₄ != 0) && (s₁ + s₂ + s₃ + s₄ != 0)
  | _ => false

/-- The admissible codes after a fixed incoming displacement. -/
def goodFourCodes (s₀ : GridV) : Finset (List GridV) :=
  allFourCodes.filter (fun ds => goodFourCode s₀ ds = true)

/-- Excluding the six square closures leaves `75 = 81 - 6` four-step
extensions after a fixed incoming direction. -/
lemma card_goodFourCodes {s₀ : GridV} (hs₀ : s₀ ∈ unitSteps) :
    (goodFourCodes s₀).card = 75 := by
  simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hs₀
  rcases hs₀ with rfl | rfl | rfl | rfl
  all_goals decide +kernel


/-- Append the vertices reached by a displacement code. -/
def appendCode (a : GridV) : List GridV → List GridV
  | [] => []
  | s :: ds => (a + s) :: appendCode (a + s) ds

/-- Candidate four-step extensions, using only the last two vertices of the
prefix. -/
def fourCandidates (o : GridV) (l : List GridV) : Finset (List GridV) :=
  (goodFourCodes (l.getLastD o - l.dropLast.getLastD o)).image
    (fun ds => l ++ appendCode (l.getLastD o) ds)

lemma card_fourCandidates_le (o : GridV) (l : List GridV)
    (h : l.getLastD o - l.dropLast.getLastD o ∈ unitSteps) :
    (fourCandidates o l).card ≤ 75 := by
  unfold fourCandidates
  calc
    _ ≤ (goodFourCodes (l.getLastD o - l.dropLast.getLastD o)).card :=
      Finset.card_image_le
    _ = 75 := card_goodFourCodes h

/-- A self-avoiding four-step extension has one of the `75` admissible
nonbacktracking, non-square codes. -/
theorem walkExtensions_four_subset_candidates {o : GridV} {l : List GridV}
    (hlen : 2 ≤ l.length) (hchain : l.IsChain gridGraph.Adj) :
    CurvatureVariance.Infra.Percolation.walkExtensions gridGraph o l 4 ⊆
      fourCandidates o l := by
  intro z hz
  rw [CurvatureVariance.Infra.Percolation.mem_walkExtensions_succ] at hz
  obtain ⟨l₃, hl₃, e, heAdj, he, rfl⟩ := hz
  rw [CurvatureVariance.Infra.Percolation.mem_walkExtensions_succ] at hl₃
  obtain ⟨l₂, hl₂, d, hdAdj, hd, rfl⟩ := hl₃
  rw [CurvatureVariance.Infra.Percolation.mem_walkExtensions_succ] at hl₂
  obtain ⟨l₁, hl₁, c, hcAdj, hc, rfl⟩ := hl₂
  rw [CurvatureVariance.Infra.Percolation.mem_walkExtensions_succ] at hl₁
  obtain ⟨l₀, hl₀, b, hbAdj, hb, rfl⟩ := hl₁
  rw [CurvatureVariance.Infra.Percolation.mem_walkExtensions_zero] at hl₀
  subst l₀
  have hlne : l ≠ [] := by
    intro hnil
    simp [hnil] at hlen
  have hdrop : l.dropLast ≠ [] := by
    rw [Ne, List.dropLast_eq_nil_iff]
    omega
  let x : GridV := l.dropLast.getLast hdrop
  have hxmem : x ∈ l := List.dropLast_subset l (List.getLast_mem hdrop)
  have hxD : l.dropLast.getLastD o = x := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hdrop]
    rfl
  have haD : l.getLastD o = l.getLast hlne := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hlne]
    rfl
  have hxa : gridGraph.Adj x (l.getLast hlne) := hchain.rel_getLast_dropLast hdrop
  have hxmemD : l.dropLast.getLastD o ∈ l := hxD ▸ hxmem
  have hbAdj' : gridGraph.Adj (l.getLastD o) b := hbAdj
  have hcAdj' : gridGraph.Adj b c := by simpa using hcAdj
  have hdAdj' : gridGraph.Adj c d := by simpa using hdAdj
  have heAdj' : gridGraph.Adj d e := by simpa using heAdj
  have haMem : l.getLastD o ∈ l := by
    rw [haD]
    exact List.getLast_mem hlne
  have hbneq : b ≠ l.dropLast.getLastD o := by
    intro h
    subst b
    exact hb hxmemD
  have hcne : c ≠ l.getLastD o := by
    intro h
    subst c
    exact hc (List.mem_append_left _ haMem)
  have hdne : d ≠ b := by
    intro h
    apply hd
    simp [h]
  have hene : e ≠ c := by
    intro h
    apply he
    simp [h]
  have he0 : e ≠ l.getLastD o := by
    intro h
    subst e
    exact he (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ haMem)))
  simp only [List.append_assoc, List.singleton_append]
  simp only [fourCandidates, Finset.mem_image]
  refine ⟨[b - l.getLastD o, c - b, d - c, e - d], ?_, ?_⟩
  · apply Finset.mem_filter.2
    constructor
    · simp only [allFourCodes, Finset.mem_image, Finset.mem_product]
      exact ⟨(b - l.getLastD o, c - b, d - c, e - d),
        ⟨gridAdj_iff_sub_mem_unitSteps _ _ |>.1 hbAdj',
         gridAdj_iff_sub_mem_unitSteps _ _ |>.1 hcAdj',
         gridAdj_iff_sub_mem_unitSteps _ _ |>.1 hdAdj',
         gridAdj_iff_sub_mem_unitSteps _ _ |>.1 heAdj'⟩, rfl⟩
    · simp only [goodFourCode, Bool.and_eq_true, bne_iff_ne]
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · intro h
        apply hbneq
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp at h1 h2
        exact Prod.ext (by omega) (by omega)
      · intro h
        apply hcne
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp at h1 h2
        exact Prod.ext (by omega) (by omega)
      · intro h
        apply hdne
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp at h1 h2
        exact Prod.ext (by omega) (by omega)
      · intro h
        apply hene
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp at h1 h2
        exact Prod.ext (by omega) (by omega)
      · intro h
        apply he0
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp at h1 h2
        exact Prod.ext (by omega) (by omega)
  · simp [appendCode]


lemma incoming_sub_mem_unitSteps {o : GridV} {l : List GridV}
    (hlen : 2 ≤ l.length) (hchain : l.IsChain gridGraph.Adj) :
    l.getLastD o - l.dropLast.getLastD o ∈ unitSteps := by
  have hlne : l ≠ [] := by
    intro hnil
    simp [hnil] at hlen
  have hdrop : l.dropLast ≠ [] := by
    rw [Ne, List.dropLast_eq_nil_iff]
    omega
  have hxD : l.dropLast.getLastD o = l.dropLast.getLast hdrop := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hdrop]
    rfl
  have haD : l.getLastD o = l.getLast hlne := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hlne]
    rfl
  rw [hxD, haD]
  exact (gridAdj_iff_sub_mem_unitSteps _ _).1 (hchain.rel_getLast_dropLast hdrop)

lemma card_walkExtensions_four_le {o : GridV} {l : List GridV}
    (hlen : 2 ≤ l.length) (hchain : l.IsChain gridGraph.Adj) :
    (CurvatureVariance.Infra.Percolation.walkExtensions gridGraph o l 4).card ≤ 75 := by
  apply le_trans (Finset.card_le_card (walkExtensions_four_subset_candidates hlen hchain))
  exact card_fourCandidates_le o l (incoming_sub_mem_unitSteps hlen hchain)

/-- The four-block recurrence for the exact square-lattice self-avoiding-list
families. -/
theorem card_grid_walkLists_add_four_le (n : ℕ) :
    (CurvatureVariance.Infra.Percolation.walkLists gridGraph
      FK.SquareLatticeStar.origin (n + 1 + 4)).card ≤
    75 * (CurvatureVariance.Infra.Percolation.walkLists gridGraph
      FK.SquareLatticeStar.origin (n + 1)).card := by
  rw [CurvatureVariance.Infra.Percolation.walkLists_add]
  calc
    _ ≤ ∑ l ∈ CurvatureVariance.Infra.Percolation.walkLists gridGraph
          FK.SquareLatticeStar.origin (n + 1),
        (CurvatureVariance.Infra.Percolation.walkExtensions gridGraph
          FK.SquareLatticeStar.origin l 4).card := Finset.card_biUnion_le
    _ ≤ ∑ _l ∈ CurvatureVariance.Infra.Percolation.walkLists gridGraph
          FK.SquareLatticeStar.origin (n + 1), 75 := by
      apply Finset.sum_le_sum
      intro l hl
      apply card_walkExtensions_four_le
      · have := CurvatureVariance.Infra.Percolation.walkLists_length hl
        omega
      · exact CurvatureVariance.Infra.Percolation.walkLists_chain hl
    _ = 75 * (CurvatureVariance.Infra.Percolation.walkLists gridGraph
          FK.SquareLatticeStar.origin (n + 1)).card := by
      simp [Nat.mul_comm]

/-- Along lengths `4k+1`, at most `4*75^k` self-avoiding lists occur. -/
theorem card_grid_walkLists_four_mul_add_one_le (k : ℕ) :
    (CurvatureVariance.Infra.Percolation.walkLists gridGraph
      FK.SquareLatticeStar.origin (4 * k + 1)).card ≤ 4 * 75 ^ k := by
  induction k with
  | zero =>
      have hdeg : ∀ v : GridV, (gridGraph.neighborSet v).ncard ≤ 3 + 1 := by
        simpa using FK.SquareLatticeStar.neighborSet_ncard_le_four
      simpa using CurvatureVariance.Infra.Percolation.card_walkLists_succ_le
        (G := gridGraph) (o := FK.SquareLatticeStar.origin) hdeg 0
  | succ k ih =>
      rw [show 4 * (k + 1) + 1 = (4 * k) + 1 + 4 by omega]
      calc
        _ ≤ 75 * (CurvatureVariance.Infra.Percolation.walkLists gridGraph
            FK.SquareLatticeStar.origin (4 * k + 1)).card :=
          card_grid_walkLists_add_four_le (4 * k)
        _ ≤ 75 * (4 * 75 ^ k) := Nat.mul_le_mul_left 75 ih
        _ = 4 * 75 ^ (k + 1) := by rw [Nat.pow_succ]; ring

/-- Geometric arm bound at block lengths.  The factor `75` replaces `81 = 3^4`
from plain nonbacktracking. -/
theorem grid_measure_armEvent_four_mul_add_one_le (p : unitInterval) (k : ℕ) :
    CurvatureVariance.Infra.Percolation.percolation gridGraph p
      (CurvatureVariance.Infra.Percolation.armEvent gridGraph
        FK.SquareLatticeStar.origin (4 * k + 1)) ≤
    (ENNReal.ofReal (p : ℝ) * 4) *
      ((75 : ENNReal) * (ENNReal.ofReal (p : ℝ)) ^ 4) ^ k := by
  refine le_trans (measure_mono
    (CurvatureVariance.Infra.Percolation.armEvent_subset_walkLists (4 * k + 1))) ?_
  refine le_trans (measure_biUnion_finset_le _ _) ?_
  have hterm : ∀ l ∈ CurvatureVariance.Infra.Percolation.walkLists gridGraph
      FK.SquareLatticeStar.origin (4 * k + 1),
      CurvatureVariance.Infra.Percolation.percolation gridGraph p
        (CurvatureVariance.Infra.Percolation.cylEvent gridGraph l) =
        (ENNReal.ofReal (p : ℝ)) ^ (4 * k + 1) := by
    intro l hl
    rw [CurvatureVariance.Infra.Percolation.measure_cylEvent,
      CurvatureVariance.Infra.Percolation.coordOf_card
        (CurvatureVariance.Infra.Percolation.walkLists_nodup hl)
        (CurvatureVariance.Infra.Percolation.walkLists_chain hl),
      CurvatureVariance.Infra.Percolation.walkLists_length hl]
    simp
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ ((4 * 75 ^ k : ℕ) : ENNReal) *
        (ENNReal.ofReal (p : ℝ)) ^ (4 * k + 1) := by
      gcongr
      exact_mod_cast card_grid_walkLists_four_mul_add_one_le k
    _ = (ENNReal.ofReal (p : ℝ) * 4) *
        ((75 : ENNReal) * (ENNReal.ofReal (p : ℝ)) ^ 4) ^ k := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, mul_pow]
      ring

/-- Ordinary square-lattice bond percolation vanishes throughout the improved
window `75*p^4 < 1`. -/
theorem ordinary_nonpercolating_of_square_four {p : unitInterval}
    (hp : 75 * (p : ℝ) ^ 4 < 1) :
    CurvatureVariance.Infra.Percolation.percolationProb gridGraph
      FK.SquareLatticeStar.origin p = 0 := by
  classical
  rw [CurvatureVariance.Infra.Percolation.percolationProb_eq,
    CurvatureVariance.Infra.Percolation.setOf_infinite_eq_iInter_armEvent
      FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin]
  refine CurvatureVariance.Infra.Percolation.measure_eq_zero_of_forall_ofReal
    (fun γ hγ => ?_)
  let c : ℝ := (p : ℝ) * 4
  let r : ℝ := 75 * (p : ℝ) ^ 4
  have hc : 0 ≤ c := mul_nonneg p.2.1 (by norm_num)
  have hr : 0 ≤ r := mul_nonneg (by norm_num) (pow_nonneg p.2.1 4)
  have hc1 : 0 < c + 1 := by linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hγ hc1) hp
  refine le_trans (measure_mono (Set.iInter_subset _ (4 * k + 1))) ?_
  refine le_trans (grid_measure_armEvent_four_mul_add_one_le p k) ?_
  have h75 : (75 : ENNReal) = ENNReal.ofReal (75 : ℝ) := by norm_num
  have hcast : (ENNReal.ofReal (p : ℝ) * 4) *
      ((75 : ENNReal) * (ENNReal.ofReal (p : ℝ)) ^ 4) ^ k =
      ENNReal.ofReal (c * r ^ k) := by
    rw [h75]
    rw [show (4 : ENNReal) = ENNReal.ofReal (4 : ℝ) by norm_num]
    rw [← ENNReal.ofReal_mul p.2.1]
    rw [← ENNReal.ofReal_pow p.2.1]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 75)]
    rw [← ENNReal.ofReal_pow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 75)
      (pow_nonneg p.2.1 4))]
    rw [← ENNReal.ofReal_mul hc]
  rw [hcast]
  apply ENNReal.ofReal_le_ofReal
  have hpow : 0 ≤ r ^ k := pow_nonneg hr k
  have hmul : (c + 1) * r ^ k < γ := by
    simpa [r, mul_comm] using (lt_div_iff₀ hc1).mp hk
  nlinarith


/-- An explicit rational lower bound improving the public `1/3` estimate. -/
theorem grid_critical_lower_339_1000 :
    (339 : ℝ) / 1000 ≤ criticalProb gridGraph FK.SquareLatticeStar.origin := by
  let s : unitInterval := ⟨(339 : ℝ) / 1000, by norm_num, by norm_num⟩
  have hp : 75 * (s : ℝ) ^ 4 < 1 := by norm_num [s]
  have hzero : percolationProb gridGraph FK.SquareLatticeStar.origin s = 0 :=
    ordinary_nonpercolating_of_square_four hp
  have hle := le_sSup_image_val
    (s := {t : unitInterval | percolationProb gridGraph
      FK.SquareLatticeStar.origin t = 0}) (p := s) hzero
  simpa [s, criticalProb] using hle

/-- The new explicit lower endpoint is strictly larger than one third. -/
theorem one_third_lt_339_1000 : (1 : ℝ) / 3 < 339 / 1000 := by norm_num

/-- Almost-sure global nonpercolation of the Bernoulli law in the improved
four-block window. -/
theorem ae_nonPercolating_bernoulliConst_grid_of_squareFour
    {p : NNReal} (hp : p ≤ 1) (hp4 : 75 * (p : ℝ) ^ 4 < 1) :
    ∀ᵐ ω ∂(FK.InfiniteVolume.QOne.bernoulliConst (E := gridGraph.edgeSet) p hp :
      Measure (Configuration gridGraph.edgeSet)), ω ∈ FK.NonPercolating gridGraph := by
  let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN p hp
  have hs4 : 75 * (s : ℝ) ^ 4 < 1 := by
    simpa [s, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN] using hp4
  have hzero := ordinary_nonpercolating_of_square_four (p := s) hs4
  change ∀ᵐ ω ∂(percolation gridGraph s), ω ∈ FK.NonPercolating gridGraph
  exact FK.InfiniteVolume.NestedAssembly.ae_nonPercolating_percolation_of_percolationProb_eq_zero
    s (fun x => (FK.PercolationRoot.percolationProb_eq_zero_iff_root
      (o := FK.SquareLatticeStar.origin) (x := x)
      FK.SquareLatticeStar.grid_connected s).mp hzero)

/-- Full square-grid source-FK uniqueness and nonpercolation under the
strictly enlarged upper-rate window `75*upperRate^4 < 1`. -/
theorem squareGrid_sourceFKMeasures_squareFour
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (hup4 : 75 * (FK.Exploration.FKCoupling.upperRateNN q p : ℝ) ^ 4 < 1) :
    ∃ μ₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) hq hp = {μ₀} ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        GlobalAtMostOne gridGraph ω) := by
  let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
    (FK.Exploration.FKCoupling.upperRateNN q p)
    (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp)
  have hs4 : 75 * (s : ℝ) ^ 4 < 1 := by
    simpa [s, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN] using hup4
  have hzero : percolationProb gridGraph FK.SquareLatticeStar.origin s = 0 :=
    ordinary_nonpercolating_of_square_four hs4
  obtain ⟨μ₀, hset, hnp⟩ :=
    FK.ClassicalSubcritical.sourceFKMeasures_singleton_of_zero_percolationProb_upper_all
      FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin hq hp hzero
  exact ⟨μ₀, hset, hnp, hnp.mono fun _ hω =>
    FK.SourceUniqueness.globalAtMostOne_of_nonPercolating hω⟩

/-- Interior `q < 1` form using the actual FK prime rate. -/
theorem squareGrid_sourceFKMeasures_q_lt_one_squareFour
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hprime4 : 75 * (FK.Exploration.FKCoupling.primeNN q p : ℝ) ^ 4 < 1) :
    ∃ μ₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) hq hp1.le = {μ₀} ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        GlobalAtMostOne gridGraph ω) := by
  apply squareGrid_sourceFKMeasures_squareFour hq hp1.le
  rwa [FK.ClassicalSubcritical.upperRateNN_eq_primeNN_of_q_lt_one
    hq hp0 hp1 hq1]

/-- At `q = 1/2, p = 169/831`, the prime rate is `169/500`.  The old test
has `3*prime > 1`, while `75*prime^4 < 1`, so this is a newly covered full
source-family instance. -/
theorem squareGrid_sourceFKMeasures_half_169_831 :
    ∃ μ₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) (q := (1 : NNReal) / 2) (by positivity)
        (p := (169 : NNReal) / 831) (by
          rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 831)]
          norm_num) = {μ₀} ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        GlobalAtMostOne gridGraph ω) := by
  refine squareGrid_sourceFKMeasures_q_lt_one_squareFour
    (q := (1 : NNReal) / 2) (p := (169 : NNReal) / 831)
    (by positivity) (by norm_num) (by positivity) (by
    rw [div_lt_iff₀ (by norm_num : (0 : NNReal) < 831)]
    norm_num) ?_
  rw [FK.Exploration.FKCoupling.coe_primeNN _ _ (by positivity) (by
    rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 831)]
    norm_num)]
  norm_num [FK.prime]

/-- The former nonbacktracking criterion fails at the explicit new instance. -/
theorem old_nonbacktracking_fails_at_169_500 :
    ¬ (FK.Exploration.FKCoupling.primeNN ((1 : NNReal) / 2)
      ((169 : NNReal) / 831) : ℝ) * 3 < 1 := by
  rw [FK.Exploration.FKCoupling.coe_primeNN _ _ (by positivity) (by
    rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 831)]
    norm_num)]
  norm_num [FK.prime]

end FK.PlaneTopology.OrdinaryPrimalSubcritical


#print axioms CurvatureVariance.Infra.Percolation.walkLists_add
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.card_goodFourCodes
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.walkExtensions_four_subset_candidates
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.card_grid_walkLists_four_mul_add_one_le
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.grid_measure_armEvent_four_mul_add_one_le
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.ordinary_nonpercolating_of_square_four
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.grid_critical_lower_339_1000
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.ae_nonPercolating_bernoulliConst_grid_of_squareFour
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_squareFour
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_q_lt_one_squareFour
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_half_169_831
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.old_nonbacktracking_fails_at_169_500
