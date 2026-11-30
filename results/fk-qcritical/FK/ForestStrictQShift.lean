import FK.ForestProjective

/-!
# A strict source-level FK phase shift on the reduced-word tree

The free projective law is an actual normalized source-FK law.  In the
antiferromagnetic regime its original-parameter critical surface lies strictly
below the classical bond-percolation threshold.  Thus at one and the same
original edge parameter `p`, an explicit `q < 1` source-FK member percolates
while every classical `q = 1` source-FK member is nonpercolating.

This is a theorem about the acyclic reduced-word tree only.  It does not assert
uniqueness in the supercritical `q < 1` branch, an enhancement theorem on a
cyclic graph, or a square-lattice result.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical BigOperators Topology

noncomputable section

namespace FK.ForestStrictQShift

open FK.SourceUniqueness
open FK.ForestProjective

/-- The original-parameter FK critical surface is strictly below the classical
threshold throughout the interior antiferromagnetic regime. -/
lemma ratio_lt_quarter {q : NNReal} (hq : 0 < q) (hq1 : q < 1) :
    (q : ℝ) / ((q : ℝ) + 3) < 1 / 4 := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1R : (q : ℝ) < 1 := by exact_mod_cast hq1
  have hden : 0 < (q : ℝ) + 3 := by positivity
  rw [div_lt_iff₀ hden]
  nlinarith

/-- The average of `q / (q + 3)` and `1 / 4`, written without clearing
 denominators in the definition itself. -/
def midpointOriginal (q : NNReal) : NNReal := (5 * q + 3) / (8 * (q + 3))

lemma coe_midpointOriginal (q : NNReal) :
    (midpointOriginal q : ℝ) =
      (5 * (q : ℝ) + 3) / (8 * ((q : ℝ) + 3)) := by
  simp [midpointOriginal]

lemma ratio_lt_midpointOriginal {q : NNReal} (hq : 0 < q) (hq1 : q < 1) :
    (q : ℝ) / ((q : ℝ) + 3) < (midpointOriginal q : ℝ) := by
  rw [coe_midpointOriginal]
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1R : (q : ℝ) < 1 := by exact_mod_cast hq1
  have hden : 0 < (q : ℝ) + 3 := by positivity
  rw [div_lt_div_iff₀ hden (by positivity : 0 < 8 * ((q : ℝ) + 3))]
  have hpos : 0 < 3 * ((q : ℝ) + 3) * (1 - (q : ℝ)) := by positivity
  nlinarith

lemma midpointOriginal_lt_quarter {q : NNReal} (hq : 0 < q) (hq1 : q < 1) :
    (midpointOriginal q : ℝ) < 1 / 4 := by
  rw [coe_midpointOriginal, div_lt_iff₀
    (by positivity : 0 < 8 * ((q : ℝ) + 3))]
  have hq1R : (q : ℝ) < 1 := by exact_mod_cast hq1
  nlinarith

lemma midpointOriginal_pos {q : NNReal} (hq : 0 < q) : 0 < midpointOriginal q := by
  unfold midpointOriginal
  positivity

lemma midpointOriginal_lt_one {q : NNReal} (hq : 0 < q) (hq1 : q < 1) :
    midpointOriginal q < 1 := by
  have h := (midpointOriginal_lt_quarter hq hq1).trans (by norm_num : (1 : ℝ) / 4 < 1)
  exact_mod_cast h

/-- At a fixed original parameter strictly between `q / (q + 3)` and `1 / 4`,
the normalized free `q`-FK projective law is an actual percolating source-FK
member, whereas the entire classical source family is the nonpercolating free
forest law. -/
theorem freeForestLaw_percolating_and_classical_singleton_of_between
    {q p : NNReal} (hq : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hlower : (q : ℝ) / ((q : ℝ) + 3) < (p : ℝ))
    (hupper : (p : ℝ) < 1 / 4) :
    (q : ℝ) / ((q : ℝ) + 3) < 1 / 4 ∧
    (freeForestLaw (E := Ultra.G.edgeSet) hq hp0 hp1 ∈
        SourceFKMeasures (G := Ultra.G) hq hp1.le ∧
      0 < (freeForestLaw (E := Ultra.G.edgeSet) hq hp0 hp1 :
        Measure (Ultra.G.edgeSet → Bool)).real
          (FK.EssentialWindow.Percolating Ultra.G)) ∧
    SourceFKMeasures (G := Ultra.G) (q := 1) (p := p) (by positivity) hp1.le =
      {freeForestLaw (E := Ultra.G.edgeSet) (q := 1) (p := p)
        (by positivity) hp0 hp1} ∧
    (∀ᵐ ω ∂(freeForestLaw (E := Ultra.G.edgeSet) (q := 1) (p := p)
        (by positivity) hp0 hp1 : Measure (Ultra.G.edgeSet → Bool)),
      ω ∈ FK.NonPercolating Ultra.G) := by
  let _ : Nonempty Ultra.V := ⟨Ultra.V.root⟩
  have hclassicalRate : (p : ℝ) ≤ ((1 : NNReal) : ℝ) /
      (((1 : NNReal) : ℝ) + 3) := by
    norm_num
    exact hupper.le
  have hclassicalSingleton := ultra_sourceFKMeasures_eq_freeForestLaw_of_le_ratio
    (q := 1) (p := p) (by positivity) le_rfl hp0 hp1 hclassicalRate
  have hclassicalPhase := (ultra_freeFK_phase
    (q := 1) (p := p) (by positivity) hp0 hp1).1 hclassicalRate
  have hpercolating := (ultra_freeFK_phase hq hp0 hp1).2 hlower
  have hsource := freeForestLaw_mem_sourceFKMeasures
    (G := Ultra.G) Ultra.ReducedWordTree.G_isAcyclic hq hp0 hp1
  exact ⟨ratio_lt_quarter hq hq1, ⟨hsource, hpercolating⟩,
    hclassicalSingleton, hclassicalPhase⟩

/-- The strict phase window is nonempty for every interior `q < 1`, with the
explicit midpoint `midpointOriginal q` as a witness. -/
theorem exists_originalParameter_between_critical_surface_and_classical
    {q : NNReal} (hq : 0 < q) (hq1 : q < 1) :
    ∃ p : NNReal, 0 < p ∧ p < 1 ∧
      (q : ℝ) / ((q : ℝ) + 3) < (p : ℝ) ∧ (p : ℝ) < 1 / 4 := by
  exact ⟨midpointOriginal q, midpointOriginal_pos hq, midpointOriginal_lt_one hq hq1,
    ratio_lt_midpointOriginal hq hq1, midpointOriginal_lt_quarter hq hq1⟩

/-- The exact normalized effective edge rate at the literal instance below.
In particular `22 / 67 > 1 / 4`, while the original parameter `11 / 56` is
below `1 / 4`. -/
lemma q_half_p_eleven_effective_rate :
    ((FKEnhancement.actualPrimeParameter (q := 1 / 2) (r := 11 / 56)
      (by norm_num) (by exact (by norm_num : (11 / 56 : NNReal) < 1).le) :
        unitInterval) : ℝ) = 22 / 67 := by
  rw [FKEnhancement.coe_actualPrimeParameter]
  norm_num [FK.prime]

/-- A literal nonvacuous instance: at original parameter `11 / 56`, the
normalized `q = 1 / 2` source-FK member percolates with positive probability,
while the whole classical source family is nonpercolating.  The two bounds are
`1 / 7 < 11 / 56 < 1 / 4`. -/
theorem q_half_p_eleven_over_fiftySix :
    ((1 / 2 : NNReal) : ℝ) / (((1 / 2 : NNReal) : ℝ) + 3) < 1 / 4 ∧
    (freeForestLaw (E := Ultra.G.edgeSet) (q := 1 / 2) (p := 11 / 56)
        (by norm_num) (by norm_num) (by norm_num) ∈
      SourceFKMeasures (G := Ultra.G) (q := 1 / 2) (p := 11 / 56)
        (by norm_num) (by exact (by norm_num : (11 / 56 : NNReal) < 1).le) ∧
      0 < (freeForestLaw (E := Ultra.G.edgeSet) (q := 1 / 2) (p := 11 / 56)
        (by norm_num) (by norm_num) (by norm_num) :
          Measure (Ultra.G.edgeSet → Bool)).real
            (FK.EssentialWindow.Percolating Ultra.G)) ∧
    SourceFKMeasures (G := Ultra.G) (q := 1) (p := 11 / 56)
        (by norm_num) (by exact (by norm_num : (11 / 56 : NNReal) < 1).le) =
      {freeForestLaw (E := Ultra.G.edgeSet) (q := 1) (p := 11 / 56)
        (by norm_num) (by norm_num) (by norm_num)} ∧
    (∀ᵐ ω ∂(freeForestLaw (E := Ultra.G.edgeSet) (q := 1) (p := 11 / 56)
        (by norm_num) (by norm_num) (by norm_num) :
          Measure (Ultra.G.edgeSet → Bool)),
      ω ∈ FK.NonPercolating Ultra.G) := by
  apply freeForestLaw_percolating_and_classical_singleton_of_between
    (q := 1 / 2) (p := 11 / 56) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  · norm_num
  · norm_num

end FK.ForestStrictQShift

#print axioms FK.ForestStrictQShift.ratio_lt_quarter
#print axioms FK.ForestStrictQShift.coe_midpointOriginal
#print axioms FK.ForestStrictQShift.ratio_lt_midpointOriginal
#print axioms FK.ForestStrictQShift.midpointOriginal_lt_quarter
#print axioms FK.ForestStrictQShift.midpointOriginal_pos
#print axioms FK.ForestStrictQShift.midpointOriginal_lt_one
#print axioms FK.ForestStrictQShift.freeForestLaw_percolating_and_classical_singleton_of_between
#print axioms FK.ForestStrictQShift.exists_originalParameter_between_critical_surface_and_classical
#print axioms FK.ForestStrictQShift.q_half_p_eleven_effective_rate
#print axioms FK.ForestStrictQShift.q_half_p_eleven_over_fiftySix
