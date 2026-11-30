import FK.OrdinaryTwoPoint
import FK.ReferenceBaseline
import FK.FolnerSquareGrid

/-!
# Supercritical common-cluster block certificates

An infinite open cluster meets every sufficiently large finite vertex region in
an arbitrary prescribed finite number of vertices, and has an open path out of
any prescribed finite ambient region. Continuity from below turns this into a
block probability limit whenever infinite-cluster existence has mass one.

This is not a crossing RSW estimate, a critical-parameter theorem, or a
Harris/Kesten statement.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

namespace FK.OrdinaryBlockLimit

open CurvatureVariance.Infra.Percolation
open FK.ClusterCover
open FK.OrdinaryTwoPoint
open FK.InfiniteVolume.ConventionGeometry
open FK.PlaneTopology.GridFrontier
open FK.BurtonKeane.Folner.SquareGrid

noncomputable section

variable {V : Type*}

/-- The block `s` contains `k` vertices of one common infinite open cluster.
The root `r` represents that cluster and need not lie in the block. -/
def CommonInfiniteContacts (G : SimpleGraph V) (s : Finset V) (k : ℕ) :
    Set (G.edgeSet → Bool) :=
  {ω | ∃ r : V, ω ∈ InfiniteAt G r ∧ ∃ t : Finset V,
    t ⊆ s ∧ t.card = k ∧ ∀ x ∈ t, OpenConnected G ω Set.univ r x}

/-- A common infinite open cluster has `k + 1` contacts in `s`, and every
contact is openly connected to one common vertex outside the finite ambient
block `S`. -/
def BlockClusterCertificate (G : SimpleGraph V) (s S : Finset V) (k : ℕ) :
    Set (G.edgeSet → Bool) :=
  {ω | ∃ r : V, ω ∈ InfiniteAt G r ∧ ∃ t : Finset V,
    t ⊆ s ∧ t.card = k + 1 ∧ (∀ x ∈ t, OpenConnected G ω Set.univ r x) ∧
    ∃ z : V, z ∉ S ∧ ∀ x ∈ t, OpenConnected G ω Set.univ x z}

lemma measurableSet_commonInfiniteContacts [Countable V]
    (G : SimpleGraph V) (s : Finset V) (k : ℕ) :
    MeasurableSet (CommonInfiniteContacts G s k) := by
  classical
  have heq : CommonInfiniteContacts G s k =
      ⋃ r : V, ⋃ t : Finset V,
        if h : t ⊆ s ∧ t.card = k then
          InfiniteAt G r ∩ ⋂ x ∈ t, ConnectionEvent G r x
        else ∅ := by
    ext ω
    simp only [CommonInfiniteContacts, Set.mem_setOf_eq, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_empty_iff_false]
    constructor
    · rintro ⟨r, hr, t, hts, hcard, hconn⟩
      refine ⟨r, t, ?_⟩
      rw [dif_pos ⟨hts, hcard⟩]
      refine ⟨hr, ?_⟩
      simpa only [Set.mem_iInter, ConnectionEvent, Set.mem_ofPred_eq] using hconn
    · rintro ⟨r, t, ht⟩
      by_cases h : t ⊆ s ∧ t.card = k
      · rw [dif_pos h] at ht
        have hconn : ∀ x ∈ t, OpenConnected G ω Set.univ r x := by
          simpa only [Set.mem_iInter, ConnectionEvent, Set.mem_ofPred_eq] using ht.2
        exact ⟨r, ht.1, t, h.1, h.2, hconn⟩
      · rw [dif_neg h] at ht
        exact False.elim ht
  rw [heq]
  refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun t => ?_
  by_cases h : t ⊆ s ∧ t.card = k
  · rw [dif_pos h]
    exact (measurableSet_infiniteAt G r).inter
      (Finset.measurableSet_biInter t fun x _ => measurableSet_connectionEvent G r x)
  · rw [dif_neg h]
    exact MeasurableSet.empty

lemma commonInfiniteContacts_mono {G : SimpleGraph V} {s u : Finset V}
    (hsu : s ⊆ u) (k : ℕ) :
    CommonInfiniteContacts G s k ⊆ CommonInfiniteContacts G u k := by
  rintro ω ⟨r, hr, t, hts, hcard, hconn⟩
  exact ⟨r, hr, t, hts.trans hsu, hcard, hconn⟩

/-- Every finite contact number is eventually realized by one infinite cluster
along any increasing cofinal vertex exhaustion. -/
lemma eventually_commonInfiniteContacts {G : SimpleGraph V}
    {ω : G.edgeSet → Bool} (hω : HasInfiniteCluster G ω)
    (s : ℕ → Finset V) (hmono : Monotone s) (hcovers : ∀ x, ∃ n, x ∈ s n)
    (k : ℕ) :
    ∀ᶠ n in atTop, ω ∈ CommonInfiniteContacts G (s n) k := by
  classical
  obtain ⟨r, hr⟩ := hω
  rw [clusterAvoid_empty_eq] at hr
  have hr' : ω ∈ InfiniteAt G r := hr
  obtain ⟨t, htC, htcard⟩ := hr.exists_subset_card_eq k
  have ht : ∀ x ∈ t, OpenConnected G ω Set.univ r x := fun x hx => htC hx
  have hev : ∀ᶠ n in atTop, t ⊆ s n := by
    change ∀ᶠ n in atTop, ∀ x ∈ t, x ∈ s n
    rw [Finset.eventually_all]
    intro x hx
    obtain ⟨N, hN⟩ := hcovers x
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hmono hn hN
  filter_upwards [hev] with n hts
  exact ⟨r, hr', t, hts, htcard, ht⟩

lemma iUnion_commonInfiniteContacts (G : SimpleGraph V)
    (s : ℕ → Finset V) (hmono : Monotone s) (hcovers : ∀ x, ∃ n, x ∈ s n)
    (k : ℕ) :
    (⋃ n, CommonInfiniteContacts G (s n) k) = {ω | HasInfiniteCluster G ω} := by
  ext ω
  constructor
  · intro hmem
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨r, hr, t, hts, hcard, hconn⟩ := hn
    refine ⟨r, ?_⟩
    rwa [clusterAvoid_empty_eq]
  · intro hω
    obtain ⟨n, hn⟩ :=
      (eventually_commonInfiniteContacts hω s hmono hcovers k).exists
    exact Set.mem_iUnion.mpr ⟨n, hn⟩

/-- The contact-and-exit certificate is exactly the common-contact event:
an infinite cluster cannot be contained in a finite ambient block. -/
theorem blockClusterCertificate_eq_commonInfiniteContacts
    (G : SimpleGraph V) (s S : Finset V) (k : ℕ) :
    BlockClusterCertificate G s S k = CommonInfiniteContacts G s (k + 1) := by
  ext ω
  constructor
  · rintro ⟨r, hr, t, hts, hcard, hconn, z, hzS, hout⟩
    exact ⟨r, hr, t, hts, hcard, hconn⟩
  · rintro ⟨r, hr, t, hts, hcard, hconn⟩
    have hC : {z | OpenConnected G ω Set.univ r z}.Infinite := hr
    obtain ⟨z, hzC, hzS⟩ := hC.exists_notMem_finset S
    exact ⟨r, hr, t, hts, hcard, hconn, z, hzS, fun x hxt =>
      (openConnected_symm (hconn x hxt)).trans hzC⟩

lemma measurableSet_blockClusterCertificate [Countable V]
    (G : SimpleGraph V) (s S : Finset V) (k : ℕ) :
    MeasurableSet (BlockClusterCertificate G s S k) := by
  rw [blockClusterCertificate_eq_commonInfiniteContacts]
  exact measurableSet_commonInfiniteContacts G s (k + 1)

/-- Continuity from below for common-cluster contacts, in `ℝ≥0∞`. -/
theorem tendsto_measure_commonInfiniteContacts [Countable V]
    (G : SimpleGraph V) (μ : Measure (G.edgeSet → Bool))
    (s : ℕ → Finset V) (hmono : Monotone s) (hcovers : ∀ x, ∃ n, x ∈ s n)
    (k : ℕ) (hfull : μ {ω | HasInfiniteCluster G ω} = 1) :
    Tendsto (fun n => μ (CommonInfiniteContacts G (s n) k)) atTop (𝓝 1) := by
  have hsets : Monotone (fun n => CommonInfiniteContacts G (s n) k) :=
    fun _ _ hmn => commonInfiniteContacts_mono (hmono hmn) k
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hsets
  rw [iUnion_commonInfiniteContacts G s hmono hcovers k, hfull] at ht
  exact ht

/-- Real-valued form of the common-contact block limit. -/
theorem tendsto_measureReal_commonInfiniteContacts [Countable V]
    (G : SimpleGraph V) (μ : Measure (G.edgeSet → Bool))
    (s : ℕ → Finset V) (hmono : Monotone s) (hcovers : ∀ x, ∃ n, x ∈ s n)
    (k : ℕ) (hfull : μ {ω | HasInfiniteCluster G ω} = 1) :
    Tendsto (fun n => μ.real (CommonInfiniteContacts G (s n) k)) atTop (𝓝 1) := by
  have ht := (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞)).comp
    (tendsto_measure_commonInfiniteContacts G μ s hmono hcovers k hfull)
  have heq : (ENNReal.toReal ∘ (μ : Set (G.edgeSet → Bool) → ℝ≥0∞) ∘
      (fun n => CommonInfiniteContacts G (s n) k)) =ᶠ[atTop]
      (fun n => μ.real (CommonInfiniteContacts G (s n) k)) :=
    Eventually.of_forall (fun _ => rfl)
  simpa only [ENNReal.toReal_one] using ht.congr' heq

/-- The ambient finite blocks may vary arbitrarily with the scale. -/
theorem tendsto_measure_blockClusterCertificate [Countable V]
    (G : SimpleGraph V) (μ : Measure (G.edgeSet → Bool))
    (s S : ℕ → Finset V) (hmono : Monotone s) (hcovers : ∀ x, ∃ n, x ∈ s n)
    (k : ℕ) (hfull : μ {ω | HasInfiniteCluster G ω} = 1) :
    Tendsto (fun n => μ (BlockClusterCertificate G (s n) (S n) k))
      atTop (𝓝 1) := by
  simpa only [blockClusterCertificate_eq_commonInfiniteContacts] using
    tendsto_measure_commonInfiniteContacts G μ s hmono hcovers (k + 1) hfull

/-- Real-valued common-cluster contact-and-exit limit. -/
theorem tendsto_measureReal_blockClusterCertificate [Countable V]
    (G : SimpleGraph V) (μ : Measure (G.edgeSet → Bool))
    (s S : ℕ → Finset V) (hmono : Monotone s) (hcovers : ∀ x, ∃ n, x ∈ s n)
    (k : ℕ) (hfull : μ {ω | HasInfiniteCluster G ω} = 1) :
    Tendsto (fun n => μ.real (BlockClusterCertificate G (s n) (S n) k))
      atTop (𝓝 1) := by
  simpa only [blockClusterCertificate_eq_commonInfiniteContacts] using
    tendsto_measureReal_commonInfiniteContacts G μ s hmono hcovers (k + 1) hfull

/-- Complementary bad-block form: failure of the common-cluster certificate
has real probability tending to zero. -/
theorem tendsto_measureReal_compl_blockClusterCertificate [Countable V]
    (G : SimpleGraph V) (μ : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (s S : ℕ → Finset V) (hmono : Monotone s) (hcovers : ∀ x, ∃ n, x ∈ s n)
    (k : ℕ) (hfull : μ {ω | HasInfiniteCluster G ω} = 1) :
    Tendsto (fun n => μ.real (BlockClusterCertificate G (s n) (S n) k)ᶜ)
      atTop (𝓝 0) := by
  have hlim := tendsto_measureReal_blockClusterCertificate
    G μ s S hmono hcovers k hfull
  have hcompl (n : ℕ) :
      μ.real (BlockClusterCertificate G (s n) (S n) k)ᶜ =
        1 - μ.real (BlockClusterCertificate G (s n) (S n) k) :=
    probReal_compl_eq_one_sub (measurableSet_blockClusterCertificate G (s n) (S n) k)
  simp_rw [hcompl]
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa using hone.sub hlim

/-- Supercritical ordinary Bernoulli common-contact limit. -/
theorem tendsto_percolationReal_commonInfiniteContacts_of_criticalProb_lt
    [Countable V] (G : SimpleGraph V) (o : V) (p : unitInterval)
    (hp : criticalProb G o < (p : ℝ))
    (s : ℕ → Finset V) (hmono : Monotone s) (hcovers : ∀ x, ∃ n, x ∈ s n)
    (k : ℕ) :
    Tendsto (fun n => (percolation G p).real (CommonInfiniteContacts G (s n) k))
      atTop (𝓝 1) :=
  tendsto_measureReal_commonInfiniteContacts G (percolation G p) s hmono hcovers k
    (FK.ReferenceBaseline.percolation_hasInfiniteCluster_eq_one_of_criticalProb_lt G o hp)

/-- Supercritical ordinary Bernoulli contact-and-exit limit. -/
theorem tendsto_percolationReal_blockClusterCertificate_of_criticalProb_lt
    [Countable V] (G : SimpleGraph V) (o : V) (p : unitInterval)
    (hp : criticalProb G o < (p : ℝ))
    (s S : ℕ → Finset V) (hmono : Monotone s) (hcovers : ∀ x, ∃ n, x ∈ s n)
    (k : ℕ) :
    Tendsto (fun n => (percolation G p).real
      (BlockClusterCertificate G (s n) (S n) k)) atTop (𝓝 1) :=
  tendsto_measureReal_blockClusterCertificate G (percolation G p) s S hmono hcovers k
    (FK.ReferenceBaseline.percolation_hasInfiniteCluster_eq_one_of_criticalProb_lt G o hp)

lemma coordWindow_mono {m n : ℕ} (hmn : m ≤ n) : coordWindow m ⊆ coordWindow n := by
  intro z hz
  simp only [coordWindow, Finset.mem_Icc] at hz ⊢
  have hmn' : (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast hmn
  omega

lemma squareWindow_mono {m n : ℕ} (hmn : m ≤ n) : squareWindow m ⊆ squareWindow n := by
  intro x hx
  simp only [squareWindow, Finset.mem_product] at hx ⊢
  exact ⟨coordWindow_mono hmn hx.1, coordWindow_mono hmn hx.2⟩

lemma exists_mem_squareWindow (x : GridV) : ∃ n : ℕ, x ∈ squareWindow n := by
  let N := max x.1.natAbs x.2.natAbs
  refine ⟨N, ?_⟩
  have hx₁ : x.1.natAbs ≤ N := Nat.le_max_left _ _
  have hx₂ : x.2.natAbs ≤ N := Nat.le_max_right _ _
  have hxcast₁ : (x.1.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hx₁
  have hxcast₂ : (x.2.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hx₂
  have habs₁ : |x.1| ≤ (N : ℤ) := by simpa only [Int.natCast_natAbs] using hxcast₁
  have habs₂ : |x.2| ≤ (N : ℤ) := by simpa only [Int.natCast_natAbs] using hxcast₂
  simp only [squareWindow, Finset.mem_product, coordWindow, Finset.mem_Icc]
  exact ⟨abs_le.mp habs₁, abs_le.mp habs₂⟩

/-- Centered-square supercritical common-contact limit. -/
theorem tendsto_percolationReal_commonInfiniteContacts_squareWindow
    (p : unitInterval)
    (hp : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ)) (k : ℕ) :
    Tendsto (fun n => (percolation gridGraph p).real
      (CommonInfiniteContacts gridGraph (squareWindow n) k)) atTop (𝓝 1) :=
  tendsto_percolationReal_commonInfiniteContacts_of_criticalProb_lt
    gridGraph FK.SquareLatticeStar.origin p hp squareWindow
    (fun _ _ hmn => squareWindow_mono hmn) exists_mem_squareWindow k

/-- Centered-square supercritical contact-and-exit limit; no relation between
`n` and the ambient-block sizes `S n` is required. -/
theorem tendsto_percolationReal_blockClusterCertificate_squareWindow
    (p : unitInterval)
    (hp : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (S : ℕ → Finset GridV) (k : ℕ) :
    Tendsto (fun n => (percolation gridGraph p).real
      (BlockClusterCertificate gridGraph (squareWindow n) (S n) k)) atTop (𝓝 1) :=
  tendsto_percolationReal_blockClusterCertificate_of_criticalProb_lt
    gridGraph FK.SquareLatticeStar.origin p hp squareWindow S
    (fun _ _ hmn => squareWindow_mono hmn) exists_mem_squareWindow k

/-- Bad centered-square certificates have probability tending to zero. -/
theorem tendsto_percolationReal_compl_blockClusterCertificate_squareWindow
    (p : unitInterval)
    (hp : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (S : ℕ → Finset GridV) (k : ℕ) :
    Tendsto (fun n => (percolation gridGraph p).real
      (BlockClusterCertificate gridGraph (squareWindow n) (S n) k)ᶜ) atTop (𝓝 0) :=
  tendsto_measureReal_compl_blockClusterCertificate
    gridGraph (percolation gridGraph p) squareWindow S
    (fun _ _ hmn => squareWindow_mono hmn) exists_mem_squareWindow k
    (FK.ReferenceBaseline.percolation_hasInfiniteCluster_eq_one_of_criticalProb_lt
      gridGraph FK.SquareLatticeStar.origin hp)

end

end FK.OrdinaryBlockLimit

#check @FK.OrdinaryBlockLimit.measurableSet_commonInfiniteContacts
#check @FK.OrdinaryBlockLimit.eventually_commonInfiniteContacts
#check @FK.OrdinaryBlockLimit.blockClusterCertificate_eq_commonInfiniteContacts
#check @FK.OrdinaryBlockLimit.tendsto_measureReal_commonInfiniteContacts
#check @FK.OrdinaryBlockLimit.tendsto_measure_blockClusterCertificate
#check @FK.OrdinaryBlockLimit.tendsto_measureReal_blockClusterCertificate
#check @FK.OrdinaryBlockLimit.tendsto_percolationReal_blockClusterCertificate_of_criticalProb_lt
#check @FK.OrdinaryBlockLimit.tendsto_percolationReal_blockClusterCertificate_squareWindow

#print axioms FK.OrdinaryBlockLimit.CommonInfiniteContacts
#print axioms FK.OrdinaryBlockLimit.BlockClusterCertificate
#print axioms FK.OrdinaryBlockLimit.measurableSet_commonInfiniteContacts
#print axioms FK.OrdinaryBlockLimit.commonInfiniteContacts_mono
#print axioms FK.OrdinaryBlockLimit.eventually_commonInfiniteContacts
#print axioms FK.OrdinaryBlockLimit.iUnion_commonInfiniteContacts
#print axioms FK.OrdinaryBlockLimit.blockClusterCertificate_eq_commonInfiniteContacts
#print axioms FK.OrdinaryBlockLimit.measurableSet_blockClusterCertificate
#print axioms FK.OrdinaryBlockLimit.tendsto_measure_commonInfiniteContacts
#print axioms FK.OrdinaryBlockLimit.tendsto_measureReal_commonInfiniteContacts
#print axioms FK.OrdinaryBlockLimit.tendsto_measure_blockClusterCertificate
#print axioms FK.OrdinaryBlockLimit.tendsto_measureReal_blockClusterCertificate
#print axioms FK.OrdinaryBlockLimit.tendsto_measureReal_compl_blockClusterCertificate
#print axioms FK.OrdinaryBlockLimit.tendsto_percolationReal_commonInfiniteContacts_of_criticalProb_lt
#print axioms FK.OrdinaryBlockLimit.tendsto_percolationReal_blockClusterCertificate_of_criticalProb_lt
#print axioms FK.OrdinaryBlockLimit.coordWindow_mono
#print axioms FK.OrdinaryBlockLimit.squareWindow_mono
#print axioms FK.OrdinaryBlockLimit.exists_mem_squareWindow
#print axioms FK.OrdinaryBlockLimit.tendsto_percolationReal_commonInfiniteContacts_squareWindow
#print axioms FK.OrdinaryBlockLimit.tendsto_percolationReal_blockClusterCertificate_squareWindow
#print axioms FK.OrdinaryBlockLimit.tendsto_percolationReal_compl_blockClusterCertificate_squareWindow
