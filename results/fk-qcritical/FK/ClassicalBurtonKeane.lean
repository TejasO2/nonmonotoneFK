import FK.FixedClumpBurtonKeane
import FK.InfiniteClusterErgodicity

/-!
# Classical Burton--Keane count assembly

This file identifies the repository's separated-root events with finite lower
bounds on the extended number of infinite connected components. It then
combines the three-cluster and exactly-two exclusions to obtain almost-sure
uniqueness, and combines uniqueness with ergodic count constancy to restrict
the deterministic count to zero or one.
-/

open scoped Classical BigOperators ENNReal
open Set MeasureTheory ProbabilityTheory Filter
open CurvatureVariance.Infra.Percolation

namespace FK.BurtonKeane.CountAssembly

open FK.BurtonKeane.Automorphism
open FK.InfiniteClusterErgodicity
open FK.InfiniteVolume.ConventionTransport

universe u
variable {V : Type u} {G : SimpleGraph V} {ω : G.edgeSet → Bool}

/-- Two separated infinite roots are exactly a lower bound of two on the
extended infinite-component count. -/
theorem twoInfiniteClusters_iff_atLeastInfiniteClusters_two :
    TwoInfiniteClusters G ω ↔ AtLeastInfiniteClusters G ω 2 := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    have hyx : ¬ OpenConnected G ω Set.univ y x :=
      fun h => hxy (FK.InfiniteVolume.ConventionGeometry.openConnected_symm h)
    refine ⟨![x, y], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hx
      · exact hy
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  · rintro ⟨f, hinf, hsep⟩
    exact ⟨f 0, f 1, hinf 0, hinf 1, hsep 0 1 (by decide)⟩

/-- Three pairwise-separated infinite roots are exactly a lower bound of three
on the extended infinite-component count. -/
theorem threeInfiniteClusters_iff_atLeastInfiniteClusters_three :
    ThreeInfiniteClusters G ω ↔ AtLeastInfiniteClusters G ω 3 := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩
    have hyx : ¬ OpenConnected G ω Set.univ y x :=
      fun h => hxy (FK.InfiniteVolume.ConventionGeometry.openConnected_symm h)
    have hzx : ¬ OpenConnected G ω Set.univ z x :=
      fun h => hxz (FK.InfiniteVolume.ConventionGeometry.openConnected_symm h)
    have hzy : ¬ OpenConnected G ω Set.univ z y :=
      fun h => hyz (FK.InfiniteVolume.ConventionGeometry.openConnected_symm h)
    refine ⟨![x, y, z], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hx
      · exact hy
      · exact hz
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  · rintro ⟨f, hinf, hsep⟩
    exact ⟨f 0, f 1, f 2, hinf 0, hinf 1, hinf 2,
      hsep 0 1 (by decide), hsep 0 2 (by decide), hsep 1 2 (by decide)⟩

/-- Direct count form of `twoInfiniteClusters_iff_atLeastInfiniteClusters_two`. -/
theorem twoInfiniteClusters_iff_two_le_infiniteClusterCount :
    TwoInfiniteClusters G ω ↔ (2 : ℕ∞) ≤ infiniteClusterCount G ω := by
  change TwoInfiniteClusters G ω ↔ ((2 : ℕ) : ℕ∞) ≤ infiniteClusterCount G ω
  rw [twoInfiniteClusters_iff_atLeastInfiniteClusters_two,
    ← natCast_le_infiniteClusterCount_iff]

/-- Direct count form of `threeInfiniteClusters_iff_atLeastInfiniteClusters_three`. -/
theorem threeInfiniteClusters_iff_three_le_infiniteClusterCount :
    ThreeInfiniteClusters G ω ↔ (3 : ℕ∞) ≤ infiniteClusterCount G ω := by
  change ThreeInfiniteClusters G ω ↔ ((3 : ℕ) : ℕ∞) ≤ infiniteClusterCount G ω
  rw [threeInfiniteClusters_iff_atLeastInfiniteClusters_three,
    ← natCast_le_infiniteClusterCount_iff]

/-- The old exactly-two event is exactly the numeral-two stratum of the full
extended infinite-component count, including exclusion of every larger value. -/
theorem exactlyTwoInfiniteClusters_iff_infiniteClusterCount_eq_two :
    ExactlyTwoInfiniteClusters G ω ↔ infiniteClusterCount G ω = (2 : ℕ∞) := by
  change ExactlyTwoInfiniteClusters G ω ↔ infiniteClusterCount G ω = ((2 : ℕ) : ℕ∞)
  rw [infiniteClusterCount_eq_natCast_iff]
  change TwoInfiniteClusters G ω ∧ ¬ ThreeInfiniteClusters G ω ↔ _
  rw [twoInfiniteClusters_iff_atLeastInfiniteClusters_two,
    threeInfiniteClusters_iff_atLeastInfiniteClusters_three]

/-- Global at-most-one is precisely the absence of two separated infinite
open clusters. -/
theorem globalAtMostOne_iff_not_twoInfiniteClusters :
    GlobalAtMostOne G ω ↔ ¬ TwoInfiniteClusters G ω := by
  constructor
  · rintro huniq ⟨x, y, hx, hy, hxy⟩
    exact hxy (huniq x y hx hy)
  · intro h x y hx hy
    by_contra hxy
    exact h ⟨x, y, hx, hy, hxy⟩

/-- The global uniqueness predicate is exactly the assertion that the full
extended infinite-component count is at most one. -/
theorem globalAtMostOne_iff_infiniteClusterCount_le_one :
    GlobalAtMostOne G ω ↔ infiniteClusterCount G ω ≤ 1 := by
  rw [globalAtMostOne_iff_not_twoInfiniteClusters,
    twoInfiniteClusters_iff_atLeastInfiniteClusters_two,
    ← natCast_le_infiniteClusterCount_iff]
  constructor
  · intro h
    have hlt : infiniteClusterCount G ω < ((2 : ℕ) : ℕ∞) := lt_of_not_ge h
    have hlt' : infiniteClusterCount G ω < ((1 : ℕ) : ℕ∞) + 1 := by
      norm_num only [Nat.cast_one, one_add_one_eq_two, Nat.cast_ofNat]
      exact hlt
    have hle := (ENat.lt_natCast_add_one_iff
      (m := infiniteClusterCount G ω) (n := 1)).mp hlt'
    norm_num at hle ⊢
    exact hle
  · intro h hn
    have h21 : (2 : ℕ∞) ≤ 1 := hn.trans h
    norm_num at h21

/-- Nullity of exactly-two and at-least-three implies nullity of at-least-two. -/
theorem measure_twoInfiniteClusters_eq_zero_of_exclusions
    (μ : Measure (G.edgeSet → Bool))
    (htwo : μ {ω | ExactlyTwoInfiniteClusters G ω} = 0)
    (hthree : μ {ω | ThreeInfiniteClusters G ω} = 0) :
    μ {ω | TwoInfiniteClusters G ω} = 0 := by
  apply measure_mono_null _ (measure_union_null htwo hthree)
  intro ω hω
  by_cases h3 : ThreeInfiniteClusters G ω
  · exact Set.mem_union_right _ h3
  · exact Set.mem_union_left _ ⟨hω, h3⟩

/-- The two exclusions assemble almost-sure global at-most-one. This step
uses neither ergodicity nor count constancy. -/
theorem ae_globalAtMostOne_of_exclusions
    (μ : Measure (G.edgeSet → Bool))
    (htwo : μ {ω | ExactlyTwoInfiniteClusters G ω} = 0)
    (hthree : μ {ω | ThreeInfiniteClusters G ω} = 0) :
    ∀ᵐ ω ∂μ, GlobalAtMostOne G ω := by
  rw [ae_iff]
  apply measure_mono_null _
    (measure_twoInfiniteClusters_eq_zero_of_exclusions μ htwo hthree)
  intro ω hω
  change ¬ GlobalAtMostOne G ω at hω
  change TwoInfiniteClusters G ω
  by_contra htwo
  exact hω (globalAtMostOne_iff_not_twoInfiniteClusters.mpr htwo)

/-- Under one ergodic automorphism and insertion tolerance, three-cluster
exclusion gives full global at-most-one. -/
theorem ae_globalAtMostOne_of_ergodic
    [Countable V] [G.LocallyFinite] (hG : G.Connected)
    (μ : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (hins : FinitePatternInsertionTolerance μ)
    (hthree : μ {ω | ThreeInfiniteClusters G ω} = 0)
    (φ : G ≃g G) (herg : Ergodic (permConfig φ) μ) :
    ∀ᵐ ω ∂μ, GlobalAtMostOne G ω :=
  ae_globalAtMostOne_of_exclusions μ
    (measure_exactlyTwoInfiniteClusters_eq_zero_of_ergodic hG μ hins φ herg)
    hthree

/-- Under one ergodic automorphism, the constant full cluster count belongs to
`{0, 1}` whenever the two exclusions have zero mass. -/
theorem exists_infiniteClusterCount_zero_or_one_of_ergodic
    [Countable V] (μ : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (φ : G ≃g G) (herg : Ergodic (permConfig φ) μ)
    (htwo : μ {ω | ExactlyTwoInfiniteClusters G ω} = 0)
    (hthree : μ {ω | ThreeInfiniteClusters G ω} = 0) :
    ∃ κ : ℕ∞, (κ = 0 ∨ κ = 1) ∧
      ∀ᵐ ω ∂μ, infiniteClusterCount G ω = κ := by
  obtain ⟨κ, hκ⟩ := ae_infiniteClusterCount_const_of_ergodic G μ φ herg
  have hle : ∀ᵐ ω ∂μ, infiniteClusterCount G ω ≤ 1 :=
    (ae_globalAtMostOne_of_exclusions μ htwo hthree).mono fun _ h =>
      globalAtMostOne_iff_infiniteClusterCount_le_one.mp h
  have hκle : κ ≤ 1 := by
    obtain ⟨η, hηcount, hηle⟩ := (hκ.and hle).exists
    rw [← hηcount]
    exact hηle
  exact ⟨κ, Order.le_one_iff.mp hκle, hκ⟩

namespace SquareGrid

open FK.PlaneTopology.GridFrontier
open FK.BernoulliShift.SquareGrid
open FK.BurtonKeane.FixedClumpFolner
open FK.BurtonKeane.FixedClumpBurtonKeane

/-- Translation-invariant, insertion-tolerant probability measures on `Z²`
with one ergodic automorphism have at most one infinite open cluster a.s. -/
theorem ae_globalAtMostOne_of_translationInvariant_ergodic
    (μ : Measure (gridGraph.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (hins : FinitePatternInsertionTolerance μ)
    (hinv : GridTranslationInvariant μ)
    (φ : gridGraph ≃g gridGraph) (herg : Ergodic (permConfig φ) μ) :
    ∀ᵐ ω ∂μ, GlobalAtMostOne gridGraph ω :=
  ae_globalAtMostOne_of_ergodic FK.SquareLatticeStar.grid_connected μ hins
    (measure_threeInfiniteClusters_eq_zero μ hins hinv) φ herg

/-- The full count is a.s. constant and its constant is zero or one for this
exact measure class. -/
theorem exists_infiniteClusterCount_zero_or_one_of_translationInvariant_ergodic
    (μ : Measure (gridGraph.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (hins : FinitePatternInsertionTolerance μ)
    (hinv : GridTranslationInvariant μ)
    (φ : gridGraph ≃g gridGraph) (herg : Ergodic (permConfig φ) μ) :
    ∃ κ : ℕ∞, (κ = 0 ∨ κ = 1) ∧
      ∀ᵐ ω ∂μ, infiniteClusterCount gridGraph ω = κ :=
  exists_infiniteClusterCount_zero_or_one_of_ergodic μ φ herg
    (measure_exactlyTwoInfiniteClusters_eq_zero_of_ergodic
      FK.SquareLatticeStar.grid_connected μ hins φ herg)
    (measure_threeInfiniteClusters_eq_zero μ hins hinv)

/-- Classical Burton--Keane at-most-one for actual interior-rate Bernoulli
bond percolation on `Z²`. -/
theorem ae_globalAtMostOne_percolation (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∀ᵐ ω ∂(percolation gridGraph p), GlobalAtMostOne gridGraph ω := by
  apply ae_globalAtMostOne_of_translationInvariant_ergodic
    (percolation gridGraph p)
    (FK.BurtonKeane.finitePatternInsertionTolerance_bernoulliProduct p hp0 hp1)
    (fun a => measurePreserving_permConfig_gridTranslation p a)
    (gridTranslationIso (1, 0))
  exact ergodic_eastTranslation_percolation p

/-- Classical full-count constancy for actual interior-rate Bernoulli bond
percolation: the almost-sure constant is exactly one of zero or one. -/
theorem exists_infiniteClusterCount_zero_or_one_percolation (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ κ : ℕ∞, (κ = 0 ∨ κ = 1) ∧
      ∀ᵐ ω ∂(percolation gridGraph p), infiniteClusterCount gridGraph ω = κ := by
  apply exists_infiniteClusterCount_zero_or_one_of_translationInvariant_ergodic
    (percolation gridGraph p)
    (FK.BurtonKeane.finitePatternInsertionTolerance_bernoulliProduct p hp0 hp1)
    (fun a => measurePreserving_permConfig_gridTranslation p a)
    (gridTranslationIso (1, 0))
  exact ergodic_eastTranslation_percolation p

end SquareGrid
end FK.BurtonKeane.CountAssembly

#check @FK.BurtonKeane.CountAssembly.twoInfiniteClusters_iff_atLeastInfiniteClusters_two
#check @FK.BurtonKeane.CountAssembly.threeInfiniteClusters_iff_atLeastInfiniteClusters_three
#check @FK.BurtonKeane.CountAssembly.twoInfiniteClusters_iff_two_le_infiniteClusterCount
#check @FK.BurtonKeane.CountAssembly.threeInfiniteClusters_iff_three_le_infiniteClusterCount
#check @FK.BurtonKeane.CountAssembly.exactlyTwoInfiniteClusters_iff_infiniteClusterCount_eq_two
#check @FK.BurtonKeane.CountAssembly.globalAtMostOne_iff_not_twoInfiniteClusters
#check @FK.BurtonKeane.CountAssembly.globalAtMostOne_iff_infiniteClusterCount_le_one
#check @FK.BurtonKeane.CountAssembly.measure_twoInfiniteClusters_eq_zero_of_exclusions
#check @FK.BurtonKeane.CountAssembly.ae_globalAtMostOne_of_exclusions
#check @FK.BurtonKeane.CountAssembly.ae_globalAtMostOne_of_ergodic
#check @FK.BurtonKeane.CountAssembly.exists_infiniteClusterCount_zero_or_one_of_ergodic
#check @FK.BurtonKeane.CountAssembly.SquareGrid.ae_globalAtMostOne_of_translationInvariant_ergodic
#check @FK.BurtonKeane.CountAssembly.SquareGrid.exists_infiniteClusterCount_zero_or_one_of_translationInvariant_ergodic
#check @FK.BurtonKeane.CountAssembly.SquareGrid.ae_globalAtMostOne_percolation
#check @FK.BurtonKeane.CountAssembly.SquareGrid.exists_infiniteClusterCount_zero_or_one_percolation

#print axioms FK.BurtonKeane.CountAssembly.twoInfiniteClusters_iff_atLeastInfiniteClusters_two
#print axioms FK.BurtonKeane.CountAssembly.threeInfiniteClusters_iff_atLeastInfiniteClusters_three
#print axioms FK.BurtonKeane.CountAssembly.twoInfiniteClusters_iff_two_le_infiniteClusterCount
#print axioms FK.BurtonKeane.CountAssembly.threeInfiniteClusters_iff_three_le_infiniteClusterCount
#print axioms FK.BurtonKeane.CountAssembly.exactlyTwoInfiniteClusters_iff_infiniteClusterCount_eq_two
#print axioms FK.BurtonKeane.CountAssembly.globalAtMostOne_iff_not_twoInfiniteClusters
#print axioms FK.BurtonKeane.CountAssembly.globalAtMostOne_iff_infiniteClusterCount_le_one
#print axioms FK.BurtonKeane.CountAssembly.measure_twoInfiniteClusters_eq_zero_of_exclusions
#print axioms FK.BurtonKeane.CountAssembly.ae_globalAtMostOne_of_exclusions
#print axioms FK.BurtonKeane.CountAssembly.ae_globalAtMostOne_of_ergodic
#print axioms FK.BurtonKeane.CountAssembly.exists_infiniteClusterCount_zero_or_one_of_ergodic
#print axioms FK.BurtonKeane.CountAssembly.SquareGrid.ae_globalAtMostOne_of_translationInvariant_ergodic
#print axioms FK.BurtonKeane.CountAssembly.SquareGrid.exists_infiniteClusterCount_zero_or_one_of_translationInvariant_ergodic
#print axioms FK.BurtonKeane.CountAssembly.SquareGrid.ae_globalAtMostOne_percolation
#print axioms FK.BurtonKeane.CountAssembly.SquareGrid.exists_infiniteClusterCount_zero_or_one_percolation
