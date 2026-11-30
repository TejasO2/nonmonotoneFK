import FK.SquareLatticeStar

/-!
# A genuine parameter interval for the square-lattice star enhancement

The public `FK.SquareLatticeStar` construction proves the strict comparison at
one positive ordinary bond rate.  Here we prove the comparison on the entire
first-moment interval `(0, 1/4)`, retaining the actual infinite-volume joint
product law and the actual enhanced root-percolation event.  We also verify
that every star has finite support of size at most four and is essential in the
infinite open-double-ray sense.

This is a concrete bounded-range device example, not the paper's FK upper-path
profile and not an `UpperWindow` or `RootShift` theorem.
-/

open Set MeasureTheory ProbabilityTheory
open CurvatureVariance.Infra.Percolation
open scoped Sym2 ENNReal unitInterval

namespace FK.SquareLatticeStarInterval

open FK.PlaneTopology.GridFrontier
open FK.EssentialEnhancement
open FK.AGImplant
open FK.SquareLatticeStar

noncomputable section

/-- The horizontal double ray whose zero-th vertex is `v`. -/
def axisDoubleRayAt (v : GridV) : DoubleRay gridGraph where
  vertex n := (v.1 + n, v.2)
  vertex_injective := by
    intro m n h
    have hfst := congrArg Prod.fst h
    change v.1 + m = v.1 + n at hfst
    omega
  adj n := by
    change gridAdj (v.1 + n, v.2) (v.1 + (n + 1), v.2)
    have h := gridAdj_fst_add (v.1 + n) v.2
    rw [show v.1 + n + 1 = v.1 + (n + 1) by ring] at h
    exact h

lemma center_mem_axisDoubleRayAt_edge_zero (v : GridV) :
    v ∈ ((axisDoubleRayAt v).edge 0 : Sym2 GridV) := by
  simp [DoubleRay.edge, axisDoubleRayAt]

/-- Every star device is essential for the genuine infinite open-double-ray
property in the shared-activation device model. -/
theorem star_essential (v : GridV) : DeviceEssential gridGraph starSupport v := by
  apply deviceEssential_of_onDoubleRay starSupport v
    (center_mem_axisDoubleRayAt_edge_zero v)
  exact ⟨axisDoubleRayAt v, 0, rfl⟩

/-- The star support is literally the coercion of the established finite
incidence-edge construction. -/
lemma starSupport_eq_coe_starDevice (v : GridV) :
    starSupport v = (↑(FK.QuasiTransitive.starDevice gridGraph v) :
      Set gridGraph.edgeSet) := by
  ext e
  simp [starSupport]

/-- Every star has finite support. -/
theorem starSupport_finite (v : GridV) : (starSupport v).Finite := by
  rw [starSupport_eq_coe_starDevice]
  exact Finset.finite_toSet _

/-- Uniform bounded range: every star support has at most four edges. -/
theorem starSupport_ncard_le_four (v : GridV) : (starSupport v).ncard ≤ 4 := by
  rw [starSupport_eq_coe_starDevice, Set.ncard_coe_finset,
    FK.QuasiTransitive.card_starDevice]
  calc
    gridGraph.degree v = Fintype.card (gridGraph.neighborSet v) :=
      (gridGraph.card_neighborSet_eq_degree v).symm
    _ = (gridGraph.neighborSet v).ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    _ ≤ 4 := neighborSet_ncard_le_four v

/-- The enhanced configuration map is measurable.  At each bond, the set of
centres whose star contains it is countable; no product-independence claim is
made after taking the pushforward. -/
lemma measurable_deviceConfig_starSupport :
    Measurable (deviceConfig starSupport) := by
  classical
  apply measurable_pi_iff.2
  intro e
  change Measurable (fun χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV =>
    if AddsEdge starSupport χ e then true else χ (Sum.inl e))
  apply Measurable.ite
  · have hset : {χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV |
        AddsEdge starSupport χ e} =
        ⋃ z ∈ {z : GridV | e ∈ starSupport z},
          (fun χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV =>
            χ (Sum.inr z)) ⁻¹' {true} := by
      ext χ
      simp only [AddsEdge, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, hz, he⟩
        exact ⟨z, he, hz⟩
      · rintro ⟨z, he, hz⟩
        exact ⟨z, hz, he⟩
    rw [hset]
    exact MeasurableSet.biUnion (Set.to_countable _)
      (fun z _hz => (measurable_pi_apply (Sum.inr z)) (measurableSet_singleton true))
  · exact measurable_const
  · exact measurable_pi_apply _

/-- Ordinary bonds extracted from the joint state. -/
def baseBondConfig (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV) :
    gridGraph.edgeSet → Bool := fun e => χ (Sum.inl e)

lemma measurable_baseBondConfig : Measurable baseBondConfig := by
  apply measurable_pi_iff.2
  intro e
  exact measurable_pi_apply (Sum.inl e)

/-- The ordinary bond marginal of the independent joint input law is exactly
homogeneous Bernoulli bond percolation at `p`. -/
theorem map_baseBondConfig_starLaw (p s : unitInterval) :
    Measure.map baseBondConfig (starLaw p s) = percolation gridGraph p := by
  have hinj : Function.Injective
      (fun e : gridGraph.edgeSet => (Sum.inl e : gridGraph.edgeSet ⊕ GridV)) :=
    fun _ _ h => Sum.inl.inj h
  change Measure.map (fun (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV)
      (e : gridGraph.edgeSet) => χ (Sum.inl e))
    (Measure.infinitePi (fun z : gridGraph.edgeSet ⊕ GridV =>
      bernoulliMeasure true false
        (Sum.elim (fun _ : gridGraph.edgeSet => p) (fun _ : GridV => s) z))) =
    Measure.infinitePi (fun _ : gridGraph.edgeSet => bernoulliMeasure true false p)
  rw [Measure.map_infinitePi_infinitePi_of_inj hinj]
  rfl

/-- The actual enhanced bond law, as a pushforward of the full joint law. -/
noncomputable def enhancedBondLaw (p s : unitInterval) :
    Measure (gridGraph.edgeSet → Bool) :=
  Measure.map (deviceConfig starSupport) (starLaw p s)

/-- The ordered coupling of ordinary and enhanced bonds induced by the same
ordinary bonds and star activations. -/
noncomputable def starCoupling (p s : unitInterval) :
    Measure ((gridGraph.edgeSet → Bool) × (gridGraph.edgeSet → Bool)) :=
  Measure.map (fun χ => (baseBondConfig χ, deviceConfig starSupport χ)) (starLaw p s)

lemma measurable_starCoupling_map :
    Measurable (fun χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV =>
      (baseBondConfig χ, deviceConfig starSupport χ)) :=
  measurable_baseBondConfig.prodMk measurable_deviceConfig_starSupport

/-- First marginal: ordinary independent bonds. -/
theorem starCoupling_fst (p s : unitInterval) :
    Measure.map Prod.fst (starCoupling p s) = percolation gridGraph p := by
  rw [starCoupling, Measure.map_map measurable_fst measurable_starCoupling_map]
  exact map_baseBondConfig_starLaw p s

/-- Second marginal: the enhanced bond law. -/
theorem starCoupling_snd (p s : unitInterval) :
    Measure.map Prod.snd (starCoupling p s) = enhancedBondLaw p s := by
  rw [starCoupling, Measure.map_map measurable_snd measurable_starCoupling_map]
  rfl

/-- The coupling is ordered on every realisation, not merely almost surely. -/
theorem starCoupling_ordered (χ : FK.AGPeeling.JointConfig gridGraph.edgeSet GridV) :
    baseBondConfig χ ≤ deviceConfig starSupport χ := by
  intro e
  simp only [baseBondConfig, deviceConfig]
  split_ifs <;> simp

/-- Root-percolation mass under the enhanced marginal is exactly the public
joint event mass. -/
theorem enhancedBondLaw_rootPercolating (p s : unitInterval) :
    enhancedBondLaw p s (FK.AGShift.RootPercolating gridGraph origin) =
      (starLaw p s) EnhancedRootEvent := by
  rw [enhancedBondLaw, Measure.map_apply measurable_deviceConfig_starSupport
    (FK.AGShift.measurableSet_rootPercolating gridGraph origin grid_connected)]
  rfl

/-- The first marginal assigns the ordinary root-percolation probability to
exactly the same `RootPercolating` event used for the enhanced marginal. -/
theorem starCoupling_fst_rootPercolating (p s : unitInterval) :
    Measure.map Prod.fst (starCoupling p s)
      (FK.AGShift.RootPercolating gridGraph origin) =
      percolationProb gridGraph origin p := by
  rw [starCoupling_fst, percolationProb_eq]
  rfl

/-- Ordinary square-lattice bond percolation vanishes at every parameter in
`[0, 1/4)`, not only at the public example's rate `1/8`. -/
theorem ordinary_nonpercolating_of_first_moment {p : unitInterval}
    (hp : (p : ℝ) * 4 < 1) : percolationProb gridGraph origin p = 0 :=
  percolationProb_eq_zero_of_mul_card_lt_one grid_connected
    neighborSet_ncard_le_four hp

/-- **Strict ordinary/enhanced contrast on an open parameter interval.**
There is an interior activation rate `s` such that for every ordinary rate
`0 < p < 1/4`, ordinary root percolation has probability zero while enhanced
root percolation under `starLaw p s` has strictly positive probability. -/
theorem exists_interior_activation_strict_comparison_interval :
    ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧
      ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 / 4 →
        percolationProb gridGraph origin p = 0 ∧
          0 < (starLaw p s) EnhancedRootEvent := by
  obtain ⟨s, hs0, hs1, hs⟩ := exists_interior_sitePercolating_rate
  refine ⟨s, hs0, hs1, fun p hp0 hp14 => ⟨?_, enhancedRootEvent_pos p s hs⟩⟩
  apply ordinary_nonpercolating_of_first_moment
  norm_num at hp14 ⊢
  linarith

/-- **Strict comparison of the actual ordinary and enhanced root laws on an
interval.**  The second conjunct is mass of the very same root-percolation event
in the space of enhanced bond configurations. -/
theorem exists_interior_enhancedBondLaw_strict_comparison_interval :
    ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧
      ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 / 4 →
        percolationProb gridGraph origin p = 0 ∧
          0 < (enhancedBondLaw p s) (FK.AGShift.RootPercolating gridGraph origin) := by
  obtain ⟨s, hs0, hs1, hs⟩ := exists_interior_sitePercolating_rate
  refine ⟨s, hs0, hs1, fun p hp0 hp14 => ⟨?_, ?_⟩⟩
  · apply ordinary_nonpercolating_of_first_moment
    norm_num at hp14 ⊢
    linarith
  · rw [enhancedBondLaw_rootPercolating]
    exact enhancedRootEvent_pos p s hs

/-- **Headline coupling theorem.**  One explicit interior activation rate gives
a strict root-percolation contrast between the two marginals of the actual
ordered coupling throughout the ordinary parameter interval `(0, 1/4)`. -/
theorem exists_interior_starCoupling_strict_comparison_interval :
    ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧
      ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 / 4 →
        Measure.map Prod.fst (starCoupling p s)
            (FK.AGShift.RootPercolating gridGraph origin) = 0 ∧
          0 < Measure.map Prod.snd (starCoupling p s)
            (FK.AGShift.RootPercolating gridGraph origin) := by
  obtain ⟨s, hs0, hs1, hs⟩ := exists_interior_sitePercolating_rate
  refine ⟨s, hs0, hs1, fun p hp0 hp14 => ⟨?_, ?_⟩⟩
  · rw [starCoupling_fst_rootPercolating]
    apply ordinary_nonpercolating_of_first_moment
    norm_num at hp14 ⊢
    linarith
  · rw [starCoupling_snd, enhancedBondLaw_rootPercolating]
    exact enhancedRootEvent_pos p s hs

/-- The same comparison also holds on an explicit closed interval bounded
away from `0` and `1`: choose any `p` between `1/16` and `1/8`. -/
theorem strict_comparison_explicit_closed_interval :
    ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧
      ∀ p : unitInterval, 1 / 16 ≤ (p : ℝ) → (p : ℝ) ≤ 1 / 8 →
        percolationProb gridGraph origin p = 0 ∧
          0 < (starLaw p s) EnhancedRootEvent := by
  obtain ⟨s, hs0, hs1, hs⟩ := exists_interior_sitePercolating_rate
  refine ⟨s, hs0, hs1, fun p hp116 hp18 => ⟨?_, enhancedRootEvent_pos p s hs⟩⟩
  apply ordinary_nonpercolating_of_first_moment
  norm_num at hp18 ⊢
  linarith

end

end FK.SquareLatticeStarInterval

/- Statement and axiom report 1. -/
#check @FK.SquareLatticeStarInterval.star_essential
#print axioms FK.SquareLatticeStarInterval.star_essential

/- Statement and axiom report 2. -/
#check @FK.SquareLatticeStarInterval.starSupport_finite
#print axioms FK.SquareLatticeStarInterval.starSupport_finite

/- Statement and axiom report 3. -/
#check @FK.SquareLatticeStarInterval.starSupport_ncard_le_four
#print axioms FK.SquareLatticeStarInterval.starSupport_ncard_le_four

/- Statement and axiom report 4. -/
#check @FK.SquareLatticeStarInterval.measurable_deviceConfig_starSupport
#print axioms FK.SquareLatticeStarInterval.measurable_deviceConfig_starSupport

/- Statement and axiom report 5. -/
#check @FK.SquareLatticeStarInterval.map_baseBondConfig_starLaw
#print axioms FK.SquareLatticeStarInterval.map_baseBondConfig_starLaw

/- Statement and axiom report 6. -/
#check @FK.SquareLatticeStarInterval.starCoupling_fst
#print axioms FK.SquareLatticeStarInterval.starCoupling_fst

/- Statement and axiom report 7. -/
#check @FK.SquareLatticeStarInterval.starCoupling_snd
#print axioms FK.SquareLatticeStarInterval.starCoupling_snd

/- Statement and axiom report 8. -/
#check @FK.SquareLatticeStarInterval.starCoupling_ordered
#print axioms FK.SquareLatticeStarInterval.starCoupling_ordered

/- Statement and axiom report 9. -/
#check @FK.SquareLatticeStarInterval.starCoupling_fst_rootPercolating
#print axioms FK.SquareLatticeStarInterval.starCoupling_fst_rootPercolating

/- Statement and axiom report 10. -/
#check @FK.SquareLatticeStarInterval.enhancedBondLaw_rootPercolating
#print axioms FK.SquareLatticeStarInterval.enhancedBondLaw_rootPercolating

/- Statement and axiom report 11. -/
#check @FK.SquareLatticeStarInterval.ordinary_nonpercolating_of_first_moment
#print axioms FK.SquareLatticeStarInterval.ordinary_nonpercolating_of_first_moment

/- Statement and axiom report 12. -/
#check @FK.SquareLatticeStarInterval.exists_interior_enhancedBondLaw_strict_comparison_interval
#print axioms FK.SquareLatticeStarInterval.exists_interior_enhancedBondLaw_strict_comparison_interval

/- Statement and axiom report 13. -/
#check @FK.SquareLatticeStarInterval.exists_interior_starCoupling_strict_comparison_interval
#print axioms FK.SquareLatticeStarInterval.exists_interior_starCoupling_strict_comparison_interval

/- Statement and axiom report 14. -/
#check @FK.SquareLatticeStarInterval.exists_interior_activation_strict_comparison_interval
#print axioms FK.SquareLatticeStarInterval.exists_interior_activation_strict_comparison_interval

/- Statement and axiom report 15. -/
#check @FK.SquareLatticeStarInterval.strict_comparison_explicit_closed_interval
#print axioms FK.SquareLatticeStarInterval.strict_comparison_explicit_closed_interval
