import FK.PcSquareSixCodes

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace CurvatureVariance.Infra.Percolation

variable {V : Type*}

lemma walkExtensions_nodup {G : SimpleGraph V} [G.LocallyFinite] {o : V}
    {l : List V} (hl : l.Nodup) {k : ℕ} {z : List V}
    (hz : z ∈ walkExtensions G o l k) : z.Nodup := by
  induction k generalizing z with
  | zero =>
      rw [mem_walkExtensions_zero] at hz
      subst z
      exact hl
  | succ k ih =>
      rw [mem_walkExtensions_succ] at hz
      obtain ⟨l', hl', y, hyAdj, hy, rfl⟩ := hz
      apply List.nodup_append.2
      refine ⟨ih hl', List.nodup_singleton y, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst b
      intro hay
      subst a
      exact hy ha

end CurvatureVariance.Infra.Percolation

namespace FK.PlaneTopology.OrdinaryPrimalSubcritical

open FK.PlaneTopology.GridFrontier
open FK.Configuration FK.InfiniteVolume FK.SourceUniqueness FK.PlaneTopology
open FK.InfiniteVolume.ConventionTransport FK.FinitePlane
open CurvatureVariance.Infra.Percolation
open scoped NNReal unitInterval

/-- The two anchor vertices and all vertices reached by a displacement code. -/
def sixPositions (s₀ : GridV) (ds : List GridV) : List GridV :=
  -s₀ :: 0 :: appendCode 0 ds

lemma appendCode_eq_map_zero_add (a : GridV) (ds : List GridV) :
    appendCode a ds = (appendCode 0 ds).map (fun v => a + v) := by
  induction ds generalizing a with
  | nil => rfl
  | cons s ds ih =>
      simp only [appendCode, List.map_cons, zero_add, List.cons.injEq]
      refine ⟨trivial, ?_⟩
      rw [ih (a + s), ih s]
      simp only [List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro v hv
      abel

lemma map_sub_appendCode (a : GridV) (ds : List GridV) :
    (appendCode a ds).map (fun v => v - a) = appendCode 0 ds := by
  rw [appendCode_eq_map_zero_add]
  simp [List.map_map, Function.comp_def]

lemma goodSixCode_eq_true_of_nodup {s₀ s₁ s₂ s₃ s₄ s₅ s₆ : GridV}
    (h : (sixPositions s₀ [s₁, s₂, s₃, s₄, s₅, s₆]).Nodup) :
    goodSixCode s₀ [s₁, s₂, s₃, s₄, s₅, s₆] = true := by
  have h' := h
  simp only [sixPositions, appendCode, List.nodup_cons, List.mem_cons,
    not_or] at h'
  have h02 : (-s₀ : GridV) ≠ s₁ := by aesop
  have h13 : (0 : GridV) ≠ s₁ + s₂ := by aesop
  have h24 : s₁ ≠ s₁ + s₂ + s₃ := by aesop
  have h35 : s₁ + s₂ ≠ s₁ + s₂ + s₃ + s₄ := by aesop
  have h46 : s₁ + s₂ + s₃ ≠ s₁ + s₂ + s₃ + s₄ + s₅ := by aesop
  have h57 : s₁ + s₂ + s₃ + s₄ ≠ s₁ + s₂ + s₃ + s₄ + s₅ + s₆ := by aesop
  have h04 : (-s₀ : GridV) ≠ s₁ + s₂ + s₃ := by aesop
  have h15 : (0 : GridV) ≠ s₁ + s₂ + s₃ + s₄ := by aesop
  have h26 : s₁ ≠ s₁ + s₂ + s₃ + s₄ + s₅ := by aesop
  have h37 : s₁ + s₂ ≠ s₁ + s₂ + s₃ + s₄ + s₅ + s₆ := by aesop
  have h06 : (-s₀ : GridV) ≠ s₁ + s₂ + s₃ + s₄ + s₅ := by aesop
  have h17 : (0 : GridV) ≠ s₁ + s₂ + s₃ + s₄ + s₅ + s₆ := by aesop
  have e01 : s₀ + s₁ ≠ 0 := by
    intro hs
    apply h02
    rw [Prod.ext_iff] at hs ⊢
    dsimp at hs ⊢
    omega
  have e12 : s₁ + s₂ ≠ 0 := by intro hs; exact h13 hs.symm
  have e23 : s₂ + s₃ ≠ 0 := by
    intro hs
    apply h24
    rw [Prod.ext_iff] at hs ⊢
    dsimp at hs ⊢
    omega
  have e34 : s₃ + s₄ ≠ 0 := by
    intro hs
    apply h35
    rw [Prod.ext_iff] at hs ⊢
    dsimp at hs ⊢
    omega
  have e45 : s₄ + s₅ ≠ 0 := by
    intro hs
    apply h46
    rw [Prod.ext_iff] at hs ⊢
    dsimp at hs ⊢
    omega
  have e56 : s₅ + s₆ ≠ 0 := by
    intro hs
    apply h57
    rw [Prod.ext_iff] at hs ⊢
    dsimp at hs ⊢
    omega
  have e03 : s₀ + s₁ + s₂ + s₃ ≠ 0 := by
    intro hs
    apply h04
    rw [Prod.ext_iff] at hs ⊢
    dsimp at hs ⊢
    omega
  have e14 : s₁ + s₂ + s₃ + s₄ ≠ 0 := by intro hs; exact h15 hs.symm
  have e25 : s₂ + s₃ + s₄ + s₅ ≠ 0 := by
    intro hs
    apply h26
    rw [Prod.ext_iff] at hs ⊢
    dsimp at hs ⊢
    omega
  have e36 : s₃ + s₄ + s₅ + s₆ ≠ 0 := by
    intro hs
    apply h37
    rw [Prod.ext_iff] at hs ⊢
    dsimp at hs ⊢
    omega
  have e05 : s₀ + s₁ + s₂ + s₃ + s₄ + s₅ ≠ 0 := by
    intro hs; apply h06
    rw [Prod.ext_iff] at hs ⊢
    dsimp at hs ⊢
    omega
  have e16 : s₁ + s₂ + s₃ + s₄ + s₅ + s₆ ≠ 0 := by
    intro hs; exact h17 hs.symm
  simp [goodSixCode, e01, e12, e23, e34, e45, e56, e03, e14, e25, e36, e05, e16]


/-- Candidate six-step extensions depending only on the final incoming
direction of the prefix. -/
def sixCandidates (o : GridV) (l : List GridV) : Finset (List GridV) :=
  (goodSixCodes (l.getLastD o - l.dropLast.getLastD o)).image
    (fun ds => l ++ appendCode (l.getLastD o) ds)

lemma card_sixCandidates_le (o : GridV) (l : List GridV)
    (h : l.getLastD o - l.dropLast.getLastD o ∈ unitSteps) :
    (sixCandidates o l).card ≤ 543 := by
  unfold sixCandidates
  calc
    _ ≤ (goodSixCodes (l.getLastD o - l.dropLast.getLastD o)).card :=
      Finset.card_image_le
    _ = 543 := card_goodSixCodes h

/-- Every real self-avoiding six-step extension is covered. Besides internal
vertices, the two explicit anchor points make all closures through the
predecessor visible to the finite validator. -/
theorem walkExtensions_six_subset_candidates {o : GridV} {l : List GridV}
    (hlen : 2 ≤ l.length) (hnodup : l.Nodup) (hchain : l.IsChain gridGraph.Adj) :
    CurvatureVariance.Infra.Percolation.walkExtensions gridGraph o l 6 ⊆
      sixCandidates o l := by
  intro z hz
  have hzNodup := CurvatureVariance.Infra.Percolation.walkExtensions_nodup hnodup hz
  rw [CurvatureVariance.Infra.Percolation.mem_walkExtensions_succ] at hz
  obtain ⟨l₅, hl₅, g, hgAdj, hg, rfl⟩ := hz
  rw [CurvatureVariance.Infra.Percolation.mem_walkExtensions_succ] at hl₅
  obtain ⟨l₄, hl₄, f, hfAdj, hf, rfl⟩ := hl₅
  rw [CurvatureVariance.Infra.Percolation.mem_walkExtensions_succ] at hl₄
  obtain ⟨l₃, hl₃, e, heAdj, he, rfl⟩ := hl₄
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
  have hxD : l.dropLast.getLastD o = l.dropLast.getLast hdrop := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hdrop]
    rfl
  have haD : l.getLastD o = l.getLast hlne := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hlne]
    rfl
  let a : GridV := l.getLastD o
  let x : GridV := l.dropLast.getLastD o
  let ds : List GridV := [b - a, c - b, d - c, e - d, f - e, g - f]
  have hxmem : x ∈ l := by
    rw [show x = l.dropLast.getLast hdrop from hxD]
    exact List.dropLast_subset l (List.getLast_mem hdrop)
  have haMem : a ∈ l := by
    rw [show a = l.getLast hlne from haD]
    exact List.getLast_mem hlne
  have hxaAdj : gridGraph.Adj x a := by
    have h := hchain.rel_getLast_dropLast hdrop
    simpa only [haD, hxD, a, x] using h
  have hbAdj' : gridGraph.Adj a b := hbAdj
  have hcAdj' : gridGraph.Adj b c := by simpa using hcAdj
  have hdAdj' : gridGraph.Adj c d := by simpa using hdAdj
  have heAdj' : gridGraph.Adj d e := by simpa using heAdj
  have hfAdj' : gridGraph.Adj e f := by simpa using hfAdj
  have hgAdj' : gridGraph.Adj f g := by simpa using hgAdj
  have hs₁ : b - a ∈ unitSteps := (gridAdj_iff_sub_mem_unitSteps _ _).1 hbAdj'
  have hs₂ : c - b ∈ unitSteps := (gridAdj_iff_sub_mem_unitSteps _ _).1 hcAdj'
  have hs₃ : d - c ∈ unitSteps := (gridAdj_iff_sub_mem_unitSteps _ _).1 hdAdj'
  have hs₄ : e - d ∈ unitSteps := (gridAdj_iff_sub_mem_unitSteps _ _).1 heAdj'
  have hs₅ : f - e ∈ unitSteps := (gridAdj_iff_sub_mem_unitSteps _ _).1 hfAdj'
  have hs₆ : g - f ∈ unitSteps := (gridAdj_iff_sub_mem_unitSteps _ _).1 hgAdj'
  simp only [List.append_assoc, List.singleton_append] at hzNodup ⊢
  have hparts := List.nodup_append.1 hzNodup
  have hxnot : x ∉ [b, c, d, e, f, g] := by
    intro hmem
    exact hparts.2.2 x hxmem x hmem rfl
  have hanot : a ∉ [b, c, d, e, f, g] := by
    intro hmem
    exact hparts.2.2 a haMem a hmem rfl
  have hsN : (x :: a :: [b, c, d, e, f, g]).Nodup := by
    apply List.nodup_cons.2
    refine ⟨?_, List.nodup_cons.2 ⟨hanot, hparts.2.1⟩⟩
    simp only [List.mem_cons, not_or]
    exact ⟨hxaAdj.ne, by simpa only [List.mem_cons, not_or] using hxnot⟩
  have hinj : Function.Injective (fun v : GridV => v - a) := by
    intro u v huv
    have h := congrArg (fun w : GridV => w + a) huv
    simpa only [sub_add_cancel] using h
  have htail : appendCode a ds = [b, c, d, e, f, g] := by
    simp [ds, appendCode]
  have hmap : sixPositions (a - x) ds =
      (x :: a :: [b, c, d, e, f, g]).map (fun v => v - a) := by
    change -(a - x) :: (0 : GridV) :: appendCode 0 ds =
      (x - a) :: (a - a) :: ([b, c, d, e, f, g].map (fun v => v - a))
    rw [← htail, map_sub_appendCode, neg_sub, sub_self]
  have hpos : (sixPositions (a - x) ds).Nodup := by
    rw [hmap]
    exact hsN.map hinj
  have hgood : goodSixCode (a - x) ds = true := by
    dsimp only [ds] at hpos
    exact goodSixCode_eq_true_of_nodup hpos
  simp only [sixCandidates, Finset.mem_image]
  refine ⟨ds, ?_, ?_⟩
  · rw [goodSixCodes]
    apply Finset.mem_biUnion.2
    have hpre : [b - a, c - b] ∈ allTwoCodes := by
      simp only [allTwoCodes, Finset.mem_image, Finset.mem_product]
      exact ⟨(b - a, c - b), ⟨hs₁, hs₂⟩, rfl⟩
    refine ⟨[b - a, c - b], hpre, ?_⟩
    apply Finset.mem_image.2
    refine ⟨[d - c, e - d, f - e, g - f], Finset.mem_filter.2 ⟨?_, ?_⟩, ?_⟩
    · simp only [allFourCodes, Finset.mem_image, Finset.mem_product]
      exact ⟨(d - c, e - d, f - e, g - f), ⟨hs₃, hs₄, hs₅, hs₆⟩, rfl⟩
    · simpa only [sixSuffixes, ds, List.cons_append, List.nil_append] using hgood
    · simp [ds]
  · simp [ds, appendCode, a]

lemma card_walkExtensions_six_le {o : GridV} {l : List GridV}
    (hlen : 2 ≤ l.length) (hnodup : l.Nodup) (hchain : l.IsChain gridGraph.Adj) :
    (CurvatureVariance.Infra.Percolation.walkExtensions gridGraph o l 6).card ≤ 543 := by
  apply le_trans (Finset.card_le_card
    (walkExtensions_six_subset_candidates hlen hnodup hchain))
  exact card_sixCandidates_le o l (incoming_sub_mem_unitSteps hlen hchain)

/-- The exact self-avoiding-list families obey the six-block recurrence. -/
theorem card_grid_walkLists_add_six_le (n : ℕ) :
    (CurvatureVariance.Infra.Percolation.walkLists gridGraph
      FK.SquareLatticeStar.origin (n + 1 + 6)).card ≤
    543 * (CurvatureVariance.Infra.Percolation.walkLists gridGraph
      FK.SquareLatticeStar.origin (n + 1)).card := by
  rw [CurvatureVariance.Infra.Percolation.walkLists_add]
  calc
    _ ≤ ∑ l ∈ CurvatureVariance.Infra.Percolation.walkLists gridGraph
          FK.SquareLatticeStar.origin (n + 1),
        (CurvatureVariance.Infra.Percolation.walkExtensions gridGraph
          FK.SquareLatticeStar.origin l 6).card := Finset.card_biUnion_le
    _ ≤ ∑ _l ∈ CurvatureVariance.Infra.Percolation.walkLists gridGraph
          FK.SquareLatticeStar.origin (n + 1), 543 := by
      apply Finset.sum_le_sum
      intro l hl
      apply card_walkExtensions_six_le
      · have := CurvatureVariance.Infra.Percolation.walkLists_length hl
        omega
      · exact CurvatureVariance.Infra.Percolation.walkLists_nodup hl
      · exact CurvatureVariance.Infra.Percolation.walkLists_chain hl
    _ = 543 * (CurvatureVariance.Infra.Percolation.walkLists gridGraph
          FK.SquareLatticeStar.origin (n + 1)).card := by
      simp [Nat.mul_comm]

/-- At lengths `6*k+1`, at most `4*543^k` self-avoiding lists occur. -/
theorem card_grid_walkLists_six_mul_add_one_le (k : ℕ) :
    (CurvatureVariance.Infra.Percolation.walkLists gridGraph
      FK.SquareLatticeStar.origin (6 * k + 1)).card ≤ 4 * 543 ^ k := by
  induction k with
  | zero =>
      have hdeg : ∀ v : GridV, (gridGraph.neighborSet v).ncard ≤ 3 + 1 := by
        simpa using FK.SquareLatticeStar.neighborSet_ncard_le_four
      simpa using CurvatureVariance.Infra.Percolation.card_walkLists_succ_le
        (G := gridGraph) (o := FK.SquareLatticeStar.origin) hdeg 0
  | succ k ih =>
      rw [show 6 * (k + 1) + 1 = (6 * k) + 1 + 6 by omega]
      calc
        _ ≤ 543 * (CurvatureVariance.Infra.Percolation.walkLists gridGraph
            FK.SquareLatticeStar.origin (6 * k + 1)).card :=
          card_grid_walkLists_add_six_le (6 * k)
        _ ≤ 543 * (4 * 543 ^ k) := Nat.mul_le_mul_left 543 ih
        _ = 4 * 543 ^ (k + 1) := by rw [Nat.pow_succ]; ring


/-- Geometric arm bound at six-block lengths. -/
theorem grid_measure_armEvent_six_mul_add_one_le (p : unitInterval) (k : ℕ) :
    CurvatureVariance.Infra.Percolation.percolation gridGraph p
      (CurvatureVariance.Infra.Percolation.armEvent gridGraph
        FK.SquareLatticeStar.origin (6 * k + 1)) ≤
    (ENNReal.ofReal (p : ℝ) * 4) *
      ((543 : ENNReal) * (ENNReal.ofReal (p : ℝ)) ^ 6) ^ k := by
  refine le_trans (measure_mono
    (CurvatureVariance.Infra.Percolation.armEvent_subset_walkLists (6 * k + 1))) ?_
  refine le_trans (measure_biUnion_finset_le _ _) ?_
  have hterm : ∀ l ∈ CurvatureVariance.Infra.Percolation.walkLists gridGraph
      FK.SquareLatticeStar.origin (6 * k + 1),
      CurvatureVariance.Infra.Percolation.percolation gridGraph p
        (CurvatureVariance.Infra.Percolation.cylEvent gridGraph l) =
        (ENNReal.ofReal (p : ℝ)) ^ (6 * k + 1) := by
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
    _ ≤ ((4 * 543 ^ k : ℕ) : ENNReal) *
        (ENNReal.ofReal (p : ℝ)) ^ (6 * k + 1) := by
      gcongr
      exact_mod_cast card_grid_walkLists_six_mul_add_one_le k
    _ = (ENNReal.ofReal (p : ℝ) * 4) *
        ((543 : ENNReal) * (ENNReal.ofReal (p : ℝ)) ^ 6) ^ k := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, mul_pow]
      ring

/-- Ordinary square-lattice bond percolation vanishes when `543*p^6 < 1`. -/
theorem ordinary_nonpercolating_of_square_six {p : unitInterval}
    (hp : 543 * (p : ℝ) ^ 6 < 1) :
    CurvatureVariance.Infra.Percolation.percolationProb gridGraph
      FK.SquareLatticeStar.origin p = 0 := by
  classical
  rw [CurvatureVariance.Infra.Percolation.percolationProb_eq,
    CurvatureVariance.Infra.Percolation.setOf_infinite_eq_iInter_armEvent
      FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin]
  refine CurvatureVariance.Infra.Percolation.measure_eq_zero_of_forall_ofReal
    (fun γ hγ => ?_)
  let c : ℝ := (p : ℝ) * 4
  let r : ℝ := 543 * (p : ℝ) ^ 6
  have hc : 0 ≤ c := mul_nonneg p.2.1 (by norm_num)
  have hr : 0 ≤ r := mul_nonneg (by norm_num) (pow_nonneg p.2.1 6)
  have hc1 : 0 < c + 1 := by linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hγ hc1) hp
  refine le_trans (measure_mono (Set.iInter_subset _ (6 * k + 1))) ?_
  refine le_trans (grid_measure_armEvent_six_mul_add_one_le p k) ?_
  have h543 : (543 : ENNReal) = ENNReal.ofReal (543 : ℝ) := by norm_num
  have hcast : (ENNReal.ofReal (p : ℝ) * 4) *
      ((543 : ENNReal) * (ENNReal.ofReal (p : ℝ)) ^ 6) ^ k =
      ENNReal.ofReal (c * r ^ k) := by
    rw [h543]
    rw [show (4 : ENNReal) = ENNReal.ofReal (4 : ℝ) by norm_num]
    rw [← ENNReal.ofReal_mul p.2.1]
    rw [← ENNReal.ofReal_pow p.2.1]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 543)]
    rw [← ENNReal.ofReal_pow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 543)
      (pow_nonneg p.2.1 6))]
    rw [← ENNReal.ofReal_mul hc]
  rw [hcast]
  apply ENNReal.ofReal_le_ofReal
  have hpow : 0 ≤ r ^ k := pow_nonneg hr k
  have hmul : (c + 1) * r ^ k < γ := by
    simpa [r, mul_comm] using (lt_div_iff₀ hc1).mp hk
  nlinarith

/-- Explicit lower bound improving both the public nonbacktracking bound and
its four-block refinement. -/
theorem grid_critical_lower_350_1000 :
    (350 : ℝ) / 1000 ≤ criticalProb gridGraph FK.SquareLatticeStar.origin := by
  let s : unitInterval := ⟨(350 : ℝ) / 1000, by norm_num, by norm_num⟩
  have hp : 543 * (s : ℝ) ^ 6 < 1 := by norm_num [s]
  have hzero : percolationProb gridGraph FK.SquareLatticeStar.origin s = 0 :=
    ordinary_nonpercolating_of_square_six hp
  have hle := le_sSup_image_val
    (s := {t : unitInterval | percolationProb gridGraph
      FK.SquareLatticeStar.origin t = 0}) (p := s) hzero
  simpa [s, criticalProb] using hle

theorem old_339_lt_350_1000 : (339 : ℝ) / 1000 < 350 / 1000 := by norm_num

/-- Full square-grid source-FK uniqueness and nonpercolation in the six-block
upper-rate window. -/
theorem squareGrid_sourceFKMeasures_squareSix
    {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)
    (hup6 : 543 * (FK.Exploration.FKCoupling.upperRateNN q p : ℝ) ^ 6 < 1) :
    ∃ μ₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) hq hp = {μ₀} ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        GlobalAtMostOne gridGraph ω) := by
  let s : unitInterval := FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN
    (FK.Exploration.FKCoupling.upperRateNN q p)
    (FK.Exploration.FKCoupling.upperRateNN_le_one hq hp)
  have hs6 : 543 * (s : ℝ) ^ 6 < 1 := by
    simpa [s, FK.InfiniteVolume.NestedFiniteAssembly.unitOfNN] using hup6
  have hzero : percolationProb gridGraph FK.SquareLatticeStar.origin s = 0 :=
    ordinary_nonpercolating_of_square_six hs6
  obtain ⟨μ₀, hset, hnp⟩ :=
    FK.ClassicalSubcritical.sourceFKMeasures_singleton_of_zero_percolationProb_upper_all
      FK.SquareLatticeStar.grid_connected FK.SquareLatticeStar.origin hq hp hzero
  exact ⟨μ₀, hset, hnp, hnp.mono fun _ hω =>
    FK.SourceUniqueness.globalAtMostOne_of_nonPercolating hω⟩

/-- Interior `q < 1` form using the actual FK prime rate. -/
theorem squareGrid_sourceFKMeasures_q_lt_one_squareSix
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hprime6 : 543 * (FK.Exploration.FKCoupling.primeNN q p : ℝ) ^ 6 < 1) :
    ∃ μ₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) hq hp1.le = {μ₀} ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        GlobalAtMostOne gridGraph ω) := by
  apply squareGrid_sourceFKMeasures_squareSix hq hp1.le
  rwa [FK.ClassicalSubcritical.upperRateNN_eq_primeNN_of_q_lt_one
    hq hp0 hp1 hq1]

/-- At `q = 1/2, p = 7/33`, the prime rate is `7/20`. The six-block
criterion holds, although the public four-block criterion fails. -/
theorem squareGrid_sourceFKMeasures_half_7_33 :
    ∃ μ₀ : ProbabilityMeasure (Configuration gridGraph.edgeSet),
      SourceFKMeasures (G := gridGraph) (q := (1 : NNReal) / 2) (by positivity)
        (p := (7 : NNReal) / 33) (by
          rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 33)]
          norm_num) = {μ₀} ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        ω ∈ FK.NonPercolating gridGraph) ∧
      (∀ᵐ ω ∂(μ₀ : Measure (Configuration gridGraph.edgeSet)),
        GlobalAtMostOne gridGraph ω) := by
  refine squareGrid_sourceFKMeasures_q_lt_one_squareSix
    (q := (1 : NNReal) / 2) (p := (7 : NNReal) / 33)
    (by positivity) (by norm_num) (by positivity) (by
    rw [div_lt_iff₀ (by norm_num : (0 : NNReal) < 33)]
    norm_num) ?_
  rw [FK.Exploration.FKCoupling.coe_primeNN _ _ (by positivity) (by
    rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 33)]
    norm_num)]
  norm_num [FK.prime]

/-- The previous `75*r^4 < 1` test genuinely fails at this new instance. -/
theorem old_squareFour_fails_at_7_20 :
    ¬ (75 * (FK.Exploration.FKCoupling.primeNN ((1 : NNReal) / 2)
      ((7 : NNReal) / 33) : ℝ) ^ 4 < 1) := by
  rw [FK.Exploration.FKCoupling.coe_primeNN _ _ (by positivity) (by
    rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 33)]
    norm_num)]
  norm_num [FK.prime]

end FK.PlaneTopology.OrdinaryPrimalSubcritical

#print axioms CurvatureVariance.Infra.Percolation.walkExtensions_nodup
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.goodSixCode_eq_true_of_nodup
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.walkExtensions_six_subset_candidates
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.card_grid_walkLists_six_mul_add_one_le
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.grid_measure_armEvent_six_mul_add_one_le
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.ordinary_nonpercolating_of_square_six
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.grid_critical_lower_350_1000
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_squareSix
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_q_lt_one_squareSix
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.squareGrid_sourceFKMeasures_half_7_33
#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.old_squareFour_fails_at_7_20
