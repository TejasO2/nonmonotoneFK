import BBRAG.Final
import FK.BBRProductOnePoint
import FK.EssentialEnhancement
import PercLib.Probability.Coupling.Monotone

/-!
# A stationary range-one essential bridge enhancement

For site percolation on `BBR.Site d = (Fin d → ℤ)`, the local enhancement
`bridgeAtOrigin` inserts the origin when both sites `±e₁` are open.  Its
translates therefore fill an activated one-site gap.  The punctured coordinate
axis proves essentiality, and the full BBR/AG theorem gives enhanced
percolation strictly below the ordinary site critical point.

This is a concrete BBR site-percolation model.  It is not a theorem about FK
source laws or about the upper-path selected-edge profile.
-/

open Set MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal

namespace FK.BBRStationaryBridge

open BBR

noncomputable section

variable {d : ℕ}

/-- At the origin, enhancement fills the one-site gap between its two open
neighbours on the first coordinate axis. -/

def bridgeAtOrigin (ω : Set (Site d)) : Set (Site d) :=
  {x | x = 0 ∧ (e1 : Site d) ∈ ω ∧ -(e1 : Site d) ∈ ω}

/-- The full first coordinate axis. -/
def axis : Set (Site d) := {x | ∃ n : ℤ, n • (e1 : Site d) = x}

/-- The first coordinate axis with its origin deleted. -/
def puncturedAxis : Set (Site d) := {x | ∃ n : ℤ, n ≠ 0 ∧ n • (e1 : Site d) = x}

lemma axis_smul_mem (n : ℤ) : n • (e1 : Site d) ∈ axis := ⟨n, rfl⟩

lemma puncturedAxis_smul_mem {n : ℤ} (hn : n ≠ 0) :
    n • (e1 : Site d) ∈ puncturedAxis := ⟨n, hn, rfl⟩

lemma axis_zero : (0 : Site d) ∈ axis := by
  simpa using (axis_smul_mem (d := d) 0)

lemma puncturedAxis_e1 : (e1 : Site d) ∈ puncturedAxis := by
  simpa using (puncturedAxis_smul_mem (d := d) (show (1 : ℤ) ≠ 0 by norm_num))

lemma puncturedAxis_neg_e1 : -(e1 : Site d) ∈ puncturedAxis := by
  simpa using (puncturedAxis_smul_mem (d := d) (show (-1 : ℤ) ≠ 0 by norm_num))

lemma bridgeAtOrigin_puncturedAxis :
    bridgeAtOrigin (puncturedAxis (d := d)) = {0} := by
  ext x
  simp [bridgeAtOrigin, puncturedAxis_e1, puncturedAxis_neg_e1]

lemma puncturedAxis_union_bridge :
    puncturedAxis (d := d) ∪ bridgeAtOrigin (puncturedAxis (d := d)) = axis := by
  rw [bridgeAtOrigin_puncturedAxis]
  ext x
  constructor
  · rintro (⟨n, -, rfl⟩ | hx)
    · exact axis_smul_mem n
    · have hx0 : x = 0 := hx
      subst x
      exact axis_zero
  · rintro ⟨n, rfl⟩
    by_cases hn : n = 0
    · subst n
      exact Or.inr (by simp)
    · exact Or.inl (puncturedAxis_smul_mem hn)

lemma smul_e1_injective (hd : 1 ≤ d) :
    Function.Injective (fun n : ℤ => n • (e1 : Site d)) := by
  intro m n h
  let i : Fin d := ⟨0, by omega⟩
  have hi := congrFun h i
  simpa [i, e1, Int.zsmul_eq_mul] using hi

lemma adj_smul_e1_succ (hd : 1 ≤ d) (n : ℤ) :
    Adj (n • (e1 : Site d)) ((n + 1) • e1) := by
  rw [Adj, dist1_comm, dist1, ← sub_smul, norm1_smul_e1 hd]
  norm_num

lemma hasBiInfPath_axis (hd : 1 ≤ d) :
    HasBiInfPath (axis (d := d)) := by
  refine ⟨fun n => n • (e1 : Site d), smul_e1_injective hd, ?_, ?_⟩
  · intro n
    exact adj_smul_e1_succ hd n
  · intro n
    exact axis_smul_mem n

lemma puncturedAxis_mem_axis {x : Site d} (hx : x ∈ puncturedAxis) : x ∈ axis := by
  obtain ⟨n, -, rfl⟩ := hx
  exact axis_smul_mem n

lemma adj_smul_e1_iff_abs_sub (hd : 1 ≤ d) (a b : ℤ) :
    Adj (a • (e1 : Site d)) (b • e1) ↔ |a - b| = 1 := by
  rw [Adj, dist1, ← sub_smul, norm1_smul_e1 hd]

/-- No injective doubly infinite nearest-neighbour path can avoid the origin
on a coordinate axis.  Coordinate multipliers form an injective unit-step
sequence on `ℤ`, and such a sequence is surjective. -/
lemma not_hasBiInfPath_puncturedAxis (hd : 1 ≤ d) :
    ¬ HasBiInfPath (puncturedAxis (d := d)) := by
  rintro ⟨f, hf, hadj, hmem⟩
  have hm : ∀ n, ∃ a : ℤ, a ≠ 0 ∧ a • (e1 : Site d) = f n := hmem
  choose a ha0 ha using hm
  have hainj : Function.Injective a := by
    intro m n hmn
    apply hf
    rw [← ha m, ← ha n, hmn]
  have hstep : ∀ n : ℤ, a (n + 1) = a n + 1 ∨ a (n + 1) = a n - 1 := by
    intro n
    have hh := hadj n
    rw [← ha n, ← ha (n + 1), adj_smul_e1_iff_abs_sub hd] at hh
    have hdif : |a n - a (n + 1)| = 1 := hh
    rcases (abs_eq (show (0 : ℤ) ≤ 1 by norm_num)).mp hdif with h | h <;> omega
  obtain ⟨n, hn⟩ := FK.EssentialEnhancement.IntegerRay.surjective hainj hstep 0
  exact ha0 n hn

/-- The two-neighbour rule is genuinely essential in BBR's exact sense:
filling the origin reconnects the two ends of the punctured axis. -/
theorem bridgeAtOrigin_essential (hd : 1 ≤ d) :
    IsEssential (bridgeAtOrigin (d := d)) := by
  refine ⟨puncturedAxis, not_hasBiInfPath_puncturedAxis hd, ?_⟩
  rw [puncturedAxis_union_bridge]
  exact hasBiInfPath_axis hd

/-- The rule has range at most one: its only possible output is the origin and
its only inputs are `±e₁`. -/
theorem bridgeAtOrigin_hasRange_one (hd : 1 ≤ d) :
    HasRange (bridgeAtOrigin (d := d)) 1 := by
  have he1norm : norm1 (e1 : Site d) = 1 := by
    simpa using (norm1_smul_e1 hd (1 : ℤ))
  have hplus : (e1 : Site d) ∈ ball 0 1 := by
    rw [mem_ball, dist1_zero_right, he1norm]
  have hminus : -(e1 : Site d) ∈ ball 0 1 := by
    rw [mem_ball, dist1_zero_right, norm1_neg, he1norm]
  constructor
  · intro ω ω' hωω'
    have hp : ((e1 : Site d) ∈ ω ↔ e1 ∈ ω') := by
      have h := Set.ext_iff.mp hωω' (e1 : Site d)
      simpa [hplus] using h
    have hn : (-(e1 : Site d) ∈ ω ↔ -e1 ∈ ω') := by
      have h := Set.ext_iff.mp hωω' (-(e1 : Site d))
      simpa [hminus] using h
    ext x
    simp only [bridgeAtOrigin, Set.mem_ofPred_eq]
    rw [hp, hn]
  · intro ω x hx
    have hx0 : x = 0 := hx.1
    subst x
    simp

/-- The explicit enhancement is in the exact finite-range class assumed by
BBR, with range witness `1`. -/
theorem bridgeAtOrigin_isEnhancement (hd : 1 ≤ d) :
    IsEnhancement (bridgeAtOrigin (d := d)) := ⟨1, bridgeAtOrigin_hasRange_one hd⟩

/-- The whole enhanced configuration law, not just a crossing probability, is
invariant under every lattice translation. -/
theorem enhancedLaw_translationInvariant (hd : 1 ≤ d) (p s : unitInterval) (v : Site d) :
    Measure.map (fun A : Set (Site d) => translate A v)
      (FK.BBRBridge.enhancedLaw (bridgeAtOrigin (d := d)) p s) =
        FK.BBRBridge.enhancedLaw (bridgeAtOrigin (d := d)) p s :=
  FK.BBRBridge.map_translate_enhancedLaw (bridgeAtOrigin (d := d)) 1
    (bridgeAtOrigin_hasRange_one hd) p s v

/-- **Exact firing rule at every site.**  A site is enhanced precisely when it
was already open, or it is activated and both opposite first-axis neighbours
are open. -/
theorem mem_enhanced_bridge_iff (ω α : Set (Site d)) (v : Site d) :
    v ∈ enhanced (bridgeAtOrigin (d := d)) ω α ↔
      v ∈ ω ∨ (v ∈ α ∧ v + (e1 : Site d) ∈ ω ∧ v - e1 ∈ ω) := by
  simp only [enhanced, Set.mem_union, Set.mem_iUnion, mem_translate,
    bridgeAtOrigin, Set.mem_ofPred_eq]
  constructor
  · rintro (hv | ⟨w, hw, hvw, hp, hn⟩)
    · exact Or.inl hv
    · have hvw' : v = w := sub_eq_zero.mp hvw
      subst w
      exact Or.inr ⟨hw,
        by simpa [sub_neg_eq_add, add_comm] using hp,
        by simpa [sub_eq_add_neg, add_comm] using hn⟩
  · rintro (hv | ⟨hα, hp, hn⟩)
    · exact Or.inl hv
    · apply Or.inr
      refine ⟨v, hα, by simp, ?_, ?_⟩
      · simpa [sub_neg_eq_add, add_comm] using hp
      · simpa [sub_eq_add_neg, add_comm] using hn

/-- The activation rate at every site, including the origin, is exactly `s`;
no activation edge is placed only at a boundary or endpoint. -/
theorem activation_site_mass (s : unitInterval) (v : Site d) :
    sitePerc d s {α | v ∈ α} = ENNReal.ofReal (s : ℝ) := by
  have h := sitePerc_cyl {v} {v} (Finset.Subset.refl _) s
  have hset : {α : Set (Site d) | ∀ x ∈ ({v} : Finset (Site d)),
      (x ∈ α ↔ x ∈ ({v} : Finset (Site d)))} = {α | v ∈ α} := by
    ext α
    simp
  rw [hset] at h
  rw [h]
  congr 1
  simp [wt]

/-- Measurability of finite-path connection on the BBR site lattice. -/
lemma measurableSet_containsPath (x y : Site d) :
    MeasurableSet {A : Set (Site d) | ContainsPath A x y} := by
  classical
  unfold ContainsPath
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun (P : List (Site d)) => ?_
  by_cases hP : IsPath P ∧ P.head? = some x ∧ P.getLast? = some y
  · simp only [hP, true_and]
    have hset : {A : Set (Site d) | ∀ z ∈ P, z ∈ A} =
        ⋂ z ∈ P.toFinset, {A : Set (Site d) | z ∈ A} := by
      ext A
      simp
    rw [hset]
    exact Finset.measurableSet_biInter P.toFinset fun z _ => measurableSet_mem z
  · have hset : {A : Set (Site d) |
        (IsPath P ∧ P.head? = some x ∧ P.getLast? = some y ∧ ∀ z ∈ P, z ∈ A)} = ∅ := by
      ext A
      constructor
      · intro h
        exact (hP ⟨h.1, h.2.1, h.2.2.1⟩).elim
      · intro h
        exact h.elim
    rw [hset]
    exact MeasurableSet.empty

/-- The ordinary origin-infinite-cluster event is measurable. -/
lemma measurableSet_originInfinite :
    MeasurableSet {A : Set (Site d) | OriginInInfiniteCluster A} := by
  apply MeasurableSet.setOfPred_infinite.preimage
  exact measurable_set_iff.mpr fun x => by
    rw [← measurableSet_setOfPred]
    exact measurableSet_containsPath 0 x

/-- Connection by paths is monotone in the site configuration. -/
lemma containsPath_mono {A B : Set (Site d)} (hAB : A ⊆ B) {x y : Site d}
    (h : ContainsPath A x y) : ContainsPath B x y := by
  obtain ⟨P, hP, hx, hy, hmem⟩ := h
  exact ⟨P, hP, hx, hy, fun z hz => hAB (hmem z hz)⟩

/-- Ordinary origin percolation is increasing in the open-site set. -/
lemma originInfinite_mono {A B : Set (Site d)} (hAB : A ⊆ B)
    (h : OriginInInfiniteCluster A) : OriginInInfiniteCluster B := by
  apply h.mono
  intro x hx
  exact containsPath_mono hAB hx

/-- Monotonicity of the ordinary site-percolation probability. -/
theorem theta0_mono {p q : unitInterval} (hpq : p ≤ q) :
    theta0 d p ≤ theta0 d q := by
  letI : IsProbabilityMeasure (sitePerc d q) := by
    unfold sitePerc
    infer_instance
  unfold theta0
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  change sitePerc d p {A | OriginInInfiniteCluster A} ≤
    sitePerc d q {A | OriginInInfiniteCluster A}
  rw [sitePerc, sitePerc, ← PercLib.Probability.prodBernoulli_const p,
    ← PercLib.Probability.prodBernoulli_const q]
  exact PercLib.Probability.prodBernoulli_mono_event _ _ (fun _ => hpq)
    measurableSet_originInfinite (fun _ _ hAB h => originInfinite_mono hAB h)

/-- At zero parameter the ordinary origin-percolation probability is zero. -/
lemma theta0_zero : theta0 d 0 = 0 := by
  have hno : ¬ OriginInInfiniteCluster (∅ : Set (Site d)) := by
    intro h
    obtain ⟨x, hx⟩ := h.nonempty
    exact hx.mem_right
  simp [theta0, sitePerc, hno]

/-- On the entire strict subcritical parameter range, the ordinary
origin-percolation probability is zero.  The proof uses monotonicity and the
supremum definition of `pcSite`, not merely the notation `p < pcSite`. -/
theorem theta0_eq_zero_of_lt_pcSite {p : unitInterval}
    (hp : (p : ℝ) < pcSite d) : theta0 d p = 0 := by
  have hne : {x : ℝ | ∃ q : unitInterval, (q : ℝ) = x ∧ theta0 d q = 0}.Nonempty :=
    ⟨0, 0, rfl, theta0_zero⟩
  unfold pcSite at hp
  obtain ⟨x, ⟨q, rfl, hq⟩, hpx⟩ := exists_lt_of_lt_csSup hne hp
  have hpq : p ≤ q := le_of_lt hpx
  have hle := theta0_mono (d := d) hpq
  rw [hq] at hle
  exact le_antisymm hle ENNReal.toReal_nonneg

/-- **Strict stationary enhancement window.**  For every positive activation
rate `s`, there is a nonempty interval immediately below the ordinary critical
parameter on which the ordinary model has zero origin percolation while the
range-one enhanced model has positive origin percolation. -/
theorem exists_strict_stationary_bridge_window (hd : 2 ≤ d) (s : unitInterval)
    (hs : 0 < (s : ℝ)) :
    ∃ π : ℝ, π < pcSite d ∧ ∀ p : unitInterval,
      π < (p : ℝ) → (p : ℝ) < pcSite d →
        theta0 d p = 0 ∧ 0 < theta (bridgeAtOrigin (d := d)) p s := by
  obtain ⟨π, hπ, hwindow⟩ := BBR.theorem_1_1_unconditional hd
    (bridgeAtOrigin (d := d)) (bridgeAtOrigin_isEnhancement (by omega))
    (bridgeAtOrigin_essential (by omega)) s hs
  refine ⟨π, hπ, fun p hpπ hp => ?_⟩
  exact ⟨theta0_eq_zero_of_lt_pcSite hp, hwindow p hpπ hp⟩

end

end FK.BBRStationaryBridge

/- Numbered axiom audit. -/
-- 1
#print axioms FK.BBRStationaryBridge.bridgeAtOrigin_essential
-- 2
#print axioms FK.BBRStationaryBridge.bridgeAtOrigin_hasRange_one
-- 3
#print axioms FK.BBRStationaryBridge.bridgeAtOrigin_isEnhancement
-- 4
#print axioms FK.BBRStationaryBridge.enhancedLaw_translationInvariant
-- 5
#print axioms FK.BBRStationaryBridge.mem_enhanced_bridge_iff
-- 6
#print axioms FK.BBRStationaryBridge.activation_site_mass
-- 7
#print axioms FK.BBRStationaryBridge.measurableSet_originInfinite
-- 8
#print axioms FK.BBRStationaryBridge.theta0_mono
-- 9
#print axioms FK.BBRStationaryBridge.theta0_eq_zero_of_lt_pcSite
-- 10
#print axioms FK.BBRStationaryBridge.exists_strict_stationary_bridge_window
