import FK.AGTree.TwoRateCritical
import FK.AGTree.Spine

/-!
# The degenerate endpoint of the two-rate tree criterion

At activation rate one every activation edge is almost surely open.  The two
activation letters give an alternating reduced-word ray, hence the root has an
infinite forward open cluster almost surely.  This fills the `(0, 1)` endpoint
left open by `FK.AGTree.TwoRateCritical`.
-/

namespace Ultra

open V MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Topology

/-- Every activation edge is open. -/
def AllActivationOpen (ω : G.edgeSet → Bool) : Prop :=
  ∀ e : G.edgeSet, acls (letterOf e) = 1 → ω e = true

/-- At activation rate one, all (countably many) activation coordinates are
simultaneously open almost surely. -/
theorem ae_allActivationOpen (r : Fin 2 → unitInterval) (h1 : (r 1 : ℝ) = 1) :
    ∀ᵐ ω ∂(law r), AllActivationOpen ω := by
  change ∀ᵐ ω ∂(law r), ∀ e : G.edgeSet,
    acls (letterOf e) = 1 → ω e = true
  rw [ae_all_iff]
  intro e
  by_cases he : acls (letterOf e) = 1
  · have hm : law r {ω : G.edgeSet → Bool | ω e = true} = 1 := by
      rw [law_coord, he, h1]
      simp
    filter_upwards [(mem_ae_iff_prob_eq_one (measurableSet_coord e)).2 hm] with ω hω
    intro _
    exact hω
  · exact Filter.Eventually.of_forall (fun _ h => (he h).elim)

/-- The two activation letters. -/
def activationA : A := Sum.inr 0

/-- The second activation letter, used to avoid immediate backtracking. -/
def activationB : A := Sum.inr 1

lemma activationA_ne_activationB : activationA ≠ activationB := by decide

/-- Every letter of the alternating activation word has activation class. -/
lemma acls_altNext_activation (n : ℕ) :
    acls (altNext activationA activationB n) = 1 := by
  unfold altNext
  split <;> rfl

/-- The length-`n` prefix of the alternating activation ray. -/
def activationVertex (n : ℕ) : V :=
  ⟨altWord activationA activationB n,
    altWord_reduced activationA_ne_activationB n⟩

lemma activationVertex_valid (n : ℕ) :
    (activationVertex n).Valid (altNext activationA activationB n) := by
  apply valid_of_append
  change Reduced (altWord activationA activationB n ++
    [altNext activationA activationB n])
  rw [← altWord_succ]
  exact (activationVertex (n + 1)).red

/-- The arbitrary finite prefixes of the alternating activation ray are open
whenever all activation edges are open. -/
lemma chainOpen_activationWord {ω : G.edgeSet → Bool}
    (hω : AllActivationOpen ω) : ∀ n : ℕ,
      ChainOpen ω V.root (altWord activationA activationB n)
  | 0 => by simp [ChainOpen]
  | n + 1 => by
    rw [altWord_succ]
    refine chainOpen_snoc (altWord activationA activationB n) V.root
      (activationVertex n) (altNext activationA activationB n)
      (activationVertex_valid n) (chainOpen_activationWord hω n) rfl ?_
    exact hω _ (by
      rw [letterOf_childE]
      exact acls_altNext_activation n)

/-- The deterministic alternating activation ray exhausts every forward level. -/
lemma cluster_root_of_allActivationOpen {ω : G.edgeSet → Bool}
    (hω : AllActivationOpen ω) : Cluster ω V.root := by
  intro n
  exact ⟨altWord activationA activationB n,
    altWord_length activationA activationB n, chainOpen_activationWord hω n⟩

/-- Full activation makes the root forward cluster almost sure. -/
theorem pr_cluster_root_eq_one_of_activation_one
    (r : Fin 2 → unitInterval) (h1 : (r 1 : ℝ) = 1) :
    pr r {ω : G.edgeSet → Bool | Cluster ω V.root} = 1 := by
  have hae : ∀ᵐ ω ∂(law r), Cluster ω V.root := by
    filter_upwards [ae_allActivationOpen r h1] with ω hω
    exact cluster_root_of_allActivationOpen hω
  have hmeas : MeasurableSet {ω : G.edgeSet → Bool | Cluster ω V.root} := by
    rw [cluster_eq_iInter]
    exact MeasurableSet.iInter (fun n => measurableSet_fwd V.root n)
  have hm : law r {ω : G.edgeSet → Bool | Cluster ω V.root} = 1 :=
    (mem_ae_iff_prob_eq_one hmeas).1 hae
  rw [pr, measureReal_def, hm, ENNReal.toReal_one]

/-- The actual open-percolation event has probability one at activation rate one,
for every base rate. -/
theorem percolation_one_of_activation_one
    (r : Fin 2 → unitInterval) (h1 : (r 1 : ℝ) = 1) :
    pr r {ω : G.edgeSet → Bool | Perc ω} = 1 := by
  apply le_antisymm (pr_le_one r _)
  have hmono : pr r {ω : G.edgeSet → Bool | Cluster ω V.root} ≤
      pr r {ω : G.edgeSet → Bool | Perc ω} :=
    pr_mono r (fun _ hω => ⟨V.root, cluster_infinite hω⟩)
  rw [pr_cluster_root_eq_one_of_activation_one r h1] at hmono
  exact hmono

/-- The formerly excluded critical endpoint `(b, s) = (0, 1)` percolates almost
surely. -/
theorem percolation_at_degenerate_corner :
    pr (enhRate 0 1) {ω : G.edgeSet → Bool | Perc ω} = 1 := by
  apply percolation_one_of_activation_one
  simp [enhRate]

/-- The two-rate criterion including the degenerate critical corner.  On the
critical curve, positive base rate gives zero percolation probability, while
zero base rate forces activation rate one and percolation probability one. -/
theorem two_rate_criterion_complete (r : Fin 2 → unitInterval) :
    (2 * (r 0 : ℝ) + (r 1 : ℝ) + 4 * (r 0 : ℝ) * (r 1 : ℝ) < 1 →
        pr r {ω : G.edgeSet → Bool | Perc ω} = 0) ∧
      (1 < 2 * (r 0 : ℝ) + (r 1 : ℝ) + 4 * (r 0 : ℝ) * (r 1 : ℝ) →
        0 < pr r {ω : G.edgeSet → Bool | Perc ω}) ∧
      (2 * (r 0 : ℝ) + (r 1 : ℝ) + 4 * (r 0 : ℝ) * (r 1 : ℝ) = 1 →
        ((0 < (r 0 : ℝ) → pr r {ω : G.edgeSet → Bool | Perc ω} = 0) ∧
          ((r 0 : ℝ) = 0 → pr r {ω : G.edgeSet → Bool | Perc ω} = 1))) := by
  refine ⟨percolation_zero_of_lt r, percolation_pos_of_one_lt r, ?_⟩
  intro hD
  refine ⟨percolation_zero_of_critical r hD, ?_⟩
  intro hb
  have h1 : (r 1 : ℝ) = 1 := by simpa [hb] using hD
  exact percolation_one_of_activation_one r h1

/-- Positive percolation probability is exactly the strict supercritical
condition, together with the exceptional critical endpoint with zero base rate.
There is no unresolved case on the critical curve. -/
theorem percolation_pos_iff_two_rate (r : Fin 2 → unitInterval) :
    0 < pr r {ω : G.edgeSet → Bool | Perc ω} ↔
      1 < 2 * (r 0 : ℝ) + (r 1 : ℝ) + 4 * (r 0 : ℝ) * (r 1 : ℝ) ∨
        (2 * (r 0 : ℝ) + (r 1 : ℝ) + 4 * (r 0 : ℝ) * (r 1 : ℝ) = 1 ∧
          (r 0 : ℝ) = 0) := by
  constructor
  · intro hp
    by_cases hsuper : 1 < 2 * (r 0 : ℝ) + (r 1 : ℝ) +
        4 * (r 0 : ℝ) * (r 1 : ℝ)
    · exact Or.inl hsuper
    · right
      have hDle : 2 * (r 0 : ℝ) + (r 1 : ℝ) +
          4 * (r 0 : ℝ) * (r 1 : ℝ) ≤ 1 := le_of_not_gt hsuper
      have hD : 2 * (r 0 : ℝ) + (r 1 : ℝ) +
          4 * (r 0 : ℝ) * (r 1 : ℝ) = 1 := by
        by_contra hne
        have hlt : 2 * (r 0 : ℝ) + (r 1 : ℝ) +
            4 * (r 0 : ℝ) * (r 1 : ℝ) < 1 := lt_of_le_of_ne hDle hne
        rw [percolation_zero_of_lt r hlt] at hp
        exact (lt_irrefl 0 hp)
      refine ⟨hD, ?_⟩
      by_contra hbne
      have hb : 0 < (r 0 : ℝ) :=
        lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm hbne)
      rw [percolation_zero_of_critical r hD hb] at hp
      exact (lt_irrefl 0 hp)
  · rintro (hsuper | ⟨hD, hb⟩)
    · exact percolation_pos_of_one_lt r hsuper
    · have h1 : (r 1 : ℝ) = 1 := by simpa [hb] using hD
      rw [percolation_one_of_activation_one r h1]
      exact zero_lt_one

end Ultra

#print axioms Ultra.ae_allActivationOpen
#print axioms Ultra.chainOpen_activationWord
#print axioms Ultra.pr_cluster_root_eq_one_of_activation_one
#print axioms Ultra.percolation_one_of_activation_one
#print axioms Ultra.percolation_at_degenerate_corner
#print axioms Ultra.two_rate_criterion_complete
#print axioms Ultra.percolation_pos_iff_two_rate
