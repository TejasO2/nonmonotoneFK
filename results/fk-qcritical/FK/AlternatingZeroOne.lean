import FK.AlternatingOneShot
import FK.TreeDeactivationShift

/-!
# Zero--one law for the class-alternating tree

The existence of an infinite cluster in `altConfig` is unchanged by finitely
many ambient edge changes.  Cylinder independence for the inhomogeneous
product law therefore upgrades the positive supercritical probability proved
in `FK.AlternatingOneShot` to probability one.  This remains an
independent-product theorem, with no FK or enhancement-shift assertion.
-/

namespace Ultra

open V MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

/-- The two library descriptions of existence of an infinite open cluster
agree on the reduced-word tree. -/
lemma perc_iff_hasInfiniteCluster (ω : G.edgeSet → Bool) :
    Perc ω ↔ FK.ClusterCover.HasInfiniteCluster G ω := by
  simp only [Perc, InfiniteClusterAt, TreeDeactivation.clusterSet_eq_openCluster,
    FK.ClusterCover.HasInfiniteCluster, FK.ClusterCover.clusterAvoid_empty_eq]

/-- Alternating percolation depends only on coordinates outside any prescribed
finite set.  The retained-edge mask is deterministic, so it creates no new
coordinates on which a finite modification could depend. -/
lemma dependsOn_altPerc_compl (S : Set G.edgeSet) (hS : S.Finite) :
    _root_.DependsOn (fun ω : G.edgeSet → Bool =>
      ω ∈ {ω : G.edgeSet → Bool | AltPerc ω}) Sᶜ := by
  intro ω η hagree
  apply propext
  have hcfg : ∀ e : G.edgeSet, (e : Sym2 V) ∉ Subtype.val '' S →
      altConfig ω e = altConfig η e := by
    intro e he
    have hec : e ∈ Sᶜ := by
      intro heS
      exact he ⟨e, heS, rfl⟩
    simp only [altConfig, hagree e hec]
  have hcongr := FK.ClusterCover.hasInfiniteCluster_congr
    (G := G) (ω := altConfig ω) (ω' := altConfig η)
    (A := Subtype.val '' S) (Set.Finite.image Subtype.val hS) hcfg
  change Perc (altConfig ω) ↔ Perc (altConfig η)
  rw [perc_iff_hasInfiniteCluster, perc_iff_hasInfiniteCluster]
  exact hcongr

/-- Kolmogorov's zero--one law for genuine percolation of the alternating
restriction under its actual independent ambient law. -/
theorem altPerc_measure_zero_or_one (r : Fin 2 → unitInterval) :
    law r {ω : G.edgeSet → Bool | AltPerc ω} = 0 ∨
      law r {ω : G.edgeSet → Bool | AltPerc ω} = 1 := by
  refine FK.ClusterTail.measure_eq_zero_or_one_of_cylinder_indep
    measurableSet_altPerc (fun S => ?_) (fun S B hB hBS => ?_)
  · exact dependsOn_altPerc_compl (S : Set G.edgeSet) S.finite_toSet
  · exact FK.AGShift.measure_inter_eq_mul_of_dependsOn_bernoulliProduct
      (edgeRate r) measurableSet_altPerc hB
      (dependsOn_altPerc_compl (S : Set G.edgeSet) S.finite_toSet) hBS
      (Set.disjoint_left.mpr fun a ha ha' => ha ha')

/-- Real-probability form of the alternating zero--one law. -/
theorem pr_altPerc_zero_or_one (r : Fin 2 → unitInterval) :
    pr r {ω : G.edgeSet → Bool | AltPerc ω} = 0 ∨
      pr r {ω : G.edgeSet → Bool | AltPerc ω} = 1 := by
  rcases altPerc_measure_zero_or_one r with h | h
  · left
    rw [pr, measureReal_def, h, ENNReal.toReal_zero]
  · right
    rw [pr, measureReal_def, h, ENNReal.toReal_one]

/-- Strictly above the two-period mean threshold, an infinite alternating
open cluster exists almost surely, not merely with positive probability. -/
theorem altPercolation_eq_one_of_one_lt_six_mul (r : Fin 2 → unitInterval)
    (hsuper : 1 < 6 * (r 0 : ℝ) * (r 1 : ℝ)) :
    pr r {ω : G.edgeSet → Bool | AltPerc ω} = 1 := by
  have hpos := altPercolation_pos_of_one_lt_six_mul r hsuper
  rcases pr_altPerc_zero_or_one r with hzero | hone
  · rw [hzero] at hpos
    exact (lt_irrefl 0 hpos).elim
  · exact hone

/-- The exact global phase of the alternating model: zero throughout the
subcritical and critical range, and one throughout the supercritical range. -/
theorem altPercolation_probability_criterion (r : Fin 2 → unitInterval) :
    (6 * (r 0 : ℝ) * (r 1 : ℝ) ≤ 1 →
        pr r {ω : G.edgeSet → Bool | AltPerc ω} = 0) ∧
      (1 < 6 * (r 0 : ℝ) * (r 1 : ℝ) →
        pr r {ω : G.edgeSet → Bool | AltPerc ω} = 1) :=
  ⟨altPercolation_zero_of_six_mul_le_one r,
    altPercolation_eq_one_of_one_lt_six_mul r⟩

/-- Probability one has exactly the strict supercritical characterization. -/
theorem altPercolation_eq_one_iff (r : Fin 2 → unitInterval) :
    pr r {ω : G.edgeSet → Bool | AltPerc ω} = 1 ↔
      1 < 6 * (r 0 : ℝ) * (r 1 : ℝ) := by
  constructor
  · intro hone
    apply (altPercolation_pos_iff r).1
    rw [hone]
    exact zero_lt_one
  · exact altPercolation_eq_one_of_one_lt_six_mul r

/-- The one-shot OR enhancement also has an almost-sure supercritical phase. -/
theorem oneShot_eq_one_iff (p δ : unitInterval) :
    pr (oneShotRate p δ) {ω : G.edgeSet → Bool | AltPerc ω} = 1 ↔
      1 < 6 * (p : ℝ) * ((p : ℝ) + (1 - (p : ℝ)) * (δ : ℝ)) := by
  rw [← oneShotDiscriminant]
  exact altPercolation_eq_one_iff (oneShotRate p δ)

/-- Above the same threshold, every fixed vertex has positive probability of
lying in an infinite alternating component.  The proof uses the two explicit
class lower bounds, not an unproved transitivity property of `KeepLetter`. -/
theorem altCluster_pos_of_one_lt_six_mul (r : Fin 2 → unitInterval)
    (hsuper : 1 < 6 * (r 0 : ℝ) * (r 1 : ℝ)) (u : V) :
    0 < pr r {ω : G.edgeSet → Bool | AltCluster ω u} := by
  obtain ⟨e0, e1, he00, he10, hbe, hse, h0, h1⟩ :=
    exists_alt_sub_fixed (p := (r 0 : ℝ)) (s := (r 1 : ℝ))
      (unitInterval.nonneg _) (unitInterval.le_one _)
      (unitInterval.nonneg _) (unitInterval.le_one _) hsuper
  have hb := altFwd_ge_of_sub_fixed r e0 e1 he00.le he10.le hbe hse h0 h1
  have hrep0 : 0 < pr r {ω : G.edgeSet → Bool | AltCluster ω (rep 0)} := by
    apply lt_of_lt_of_le he00
    exact ge_of_tendsto (pr_altCluster_tendsto r (rep 0))
      (Filter.Eventually.of_forall
        (fun n => hb.1 n (rep 0) (vclass_rep 0)))
  have hrep1 : 0 < pr r {ω : G.edgeSet → Bool | AltCluster ω (rep 1)} := by
    apply lt_of_lt_of_le he10
    exact ge_of_tendsto (pr_altCluster_tendsto r (rep 1))
      (Filter.Eventually.of_forall
        (fun n => hb.2.1 n (rep 1) (vclass_rep 1)))
  by_cases hu : u.w = []
  · have hur : u = V.root := V.ext hu
    subst u
    rw [pr_altCluster_root]
    exact hrep1
  · let c : Fin 2 := acls (u.w.getLast hu)
    have hclass : VClass u c :=
      ⟨u.w.getLast hu, List.getLast?_eq_some_getLast hu, rfl⟩
    rw [pr_altCluster_class r u (rep c) c hclass (vclass_rep c)]
    have hc : c = 0 ∨ c = 1 := by omega
    rcases hc with hc | hc
    · rw [hc]
      exact hrep0
    · rw [hc]
      exact hrep1

/-- Every fixed-vertex alternating-cluster probability has the same exact
positivity criterion as global percolation.  At and below criticality each such
probability is zero; above it each one is strictly positive. -/
theorem altCluster_pos_iff (r : Fin 2 → unitInterval) (u : V) :
    0 < pr r {ω : G.edgeSet → Bool | AltCluster ω u} ↔
      1 < 6 * (r 0 : ℝ) * (r 1 : ℝ) := by
  constructor
  · intro hu
    apply (altPercolation_pos_iff r).1
    have hmono : pr r {ω : G.edgeSet → Bool | AltCluster ω u} ≤
        pr r {ω : G.edgeSet → Bool | AltPerc ω} := by
      apply pr_mono
      intro ω hω
      exact ⟨u, cluster_infinite ((altCluster_iff_cluster_altConfig ω u).1 hω)⟩
    exact lt_of_lt_of_le hu hmono
  · intro hsuper
    exact altCluster_pos_of_one_lt_six_mul r hsuper u

end Ultra

#print axioms Ultra.perc_iff_hasInfiniteCluster
#print axioms Ultra.dependsOn_altPerc_compl
#print axioms Ultra.altPerc_measure_zero_or_one
#print axioms Ultra.pr_altPerc_zero_or_one
#print axioms Ultra.altPercolation_eq_one_of_one_lt_six_mul
#print axioms Ultra.altPercolation_probability_criterion
#print axioms Ultra.altPercolation_eq_one_iff
#print axioms Ultra.oneShot_eq_one_iff
#print axioms Ultra.altCluster_pos_of_one_lt_six_mul
#print axioms Ultra.altCluster_pos_iff
