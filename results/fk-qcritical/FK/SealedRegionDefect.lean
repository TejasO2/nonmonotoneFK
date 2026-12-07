import FK.ComparableNonpercolating
import FK.RegionFrontierDetermination

/-!
# Sealed-region defect bounds for Theorem 5.1 (Beffara--Faipeur--Oke)

Source scope: a geometric `SourceConvention` of arXiv:2512.16486v1, its source
DLR class, the canonical all-region DLR form, and the free finite-volume FK
kernel `regionFreeMeasure` of the random closed region `region G ω s`.

## Mathematical content

* `sealed`      : the *sealed* event `region G ω s = s`, i.e. the boundary of the
                  finite vertex region `s` is closed;
* `sealed_inter_eq` : for a source-DLR law `μ` and any event `A` depending only on
                  the edges inside `s`,
                  `μ (A ∩ sealed s) = μ (∂s closed) · free_s(A)`;
* `abs_real_sub_le_defect` : the quantitative consequence
                  `|μ(A) - free_s(A)| ≤ μ(¬ sealed s)`, hence for two laws
                  `|μ₁(A) - μ₂(A)| ≤ d₁(s) + d₂(s)`;
* `eq_of_vanishing_defect` : if the defects `dᵢ(s)` vanish along regions that
                  contain the support of `A`, then `μ₁ = μ₂`;
* `defect_le_dominant` : under domination by a probability `P` the defects are
                  bounded by the `P`-defects (the sealed event is a lower set).

The sealed event is a *deterministic* region, so the whole argument is marginal:
no coupling of the two Gibbs laws with a common dominant is used.
-/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace FK.SealedRegionDefect

open FK.InfiniteVolume FK.RandomClosedBoundary FK.SourceRegions FK.ComparableNonpercolating
open CurvatureVariance.Infra.Percolation

universe u

variable {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]

/-- The sealed event of the finite vertex region `s`: the random closed region
based at `s` is exactly `s`, equivalently every edge leaving `s` is closed. -/
def sealed (s : Finset V) : Set (FKLimit.Configuration G.edgeSet) :=
  {ω | FK.RandomClosedBoundary.region G ω (s : Set V) = (s : Set V)}

lemma measurableSet_sealed (s : Finset V) : MeasurableSet (sealed (G := G) s) :=
  FK.RandomClosedBoundary.measurableSet_region_eq (s : Set V) (s : Set V)

/-- The sealed event is exactly the event that the ambient frontier of `s` is
closed, the decreasing event used by the frontier-mass argument. -/
theorem sealed_eq_ambientFrontier (s : Finset V) :
    sealed (G := G) s = FK.ComparableNonpercolating.ambientFrontier (G := G) (s : Set V) s.finite_toSet := by
  ext ω
  show FK.RandomClosedBoundary.region G ω (s : Set V) = (s : Set V) ↔
    ClosedBoundary G (FK.RandomClosedBoundary.openSubgraph G ω) (s : Set V)
  constructor
  · intro h
    rw [← h]
    exact FK.RandomClosedBoundary.region_closedBoundary (G := G) (ω := ω) (s : Set V)
  · intro h
    exact le_antisymm (FK.RandomClosedBoundary.region_minimal (G := G) (ω := ω)
      (Set.Subset.refl _) h) (FK.RandomClosedBoundary.subset_region (G := G) (ω := ω) (s : Set V))

section Kernels

variable {q p : NNReal} (hq : 0 < q) (hp : p ≤ 1)

/-- **Sealed-region identity.** For a source-DLR law `μ` in canonical all-region
form, a finite vertex region `s` and any event `A` supported on the edges inside
`s`, the mass of `A` on the sealed stratum equals the free finite-volume mass of
`A` times the frontier-closed mass of `s`. -/
theorem sealed_inter_eq (s : Finset V)
    (μ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    {A : Set (FKLimit.Configuration G.edgeSet)}
    (hA : FKLimit.DependsOnCoordinates A
      (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges) :
    (μ : Measure (FKLimit.Configuration G.edgeSet)) (A ∩ sealed (G := G) s) =
      ((regionBoxOf (G := G) (s : Set V) s.finite_toSet).exteriorMeasure μ :
          Measure (regionBoxOf (G := G) (s : Set V) s.finite_toSet).Exterior)
          (frontierExterior (G := G) (s : Set V) s.finite_toSet) *
        (regionFreeMeasure (G := G) (s : Set V) s.finite_toSet hq hp)
          ((regionBoxOf (G := G) (s : Set V) s.finite_toSet).interiorRestriction '' A) := by
  have h := FK.M3.stratum_apply_eq (G := G) hq hp s (T := (s : Set V))
    (Set.Subset.refl _) μ (hμ s) hA
  have hconn := interiorConnectSet_base_eq_univ (G := G) s
  rw [hconn, Set.inter_univ] at h
  exact h

/-- The frontier-closed mass of `s` is the mass of the sealed event. -/
theorem exterior_real_eq_sealed_real (s : Finset V)
    (μ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ) :
    ((regionBoxOf (G := G) (s : Set V) s.finite_toSet).exteriorMeasure μ :
        Measure (regionBoxOf (G := G) (s : Set V) s.finite_toSet).Exterior).real
        (frontierExterior (G := G) (s : Set V) s.finite_toSet) =
      (μ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s) := by
  haveI : IsProbabilityMeasure
      (regionFreeMeasure (G := G) (s : Set V) s.finite_toSet hq hp) :=
    FK.Finite.LabelledMultigraph.fkMeasure_isProbabilityMeasure
      (regionBoxOf (G := G) (s : Set V) s.finite_toSet).graph hq hp
      (regionBoxOf (G := G) (s : Set V) s.finite_toSet).graph.freeBoundary
  have h2 : (μ : Measure (FKLimit.Configuration G.edgeSet)) (sealed (G := G) s) =
      ((regionBoxOf (G := G) (s : Set V) s.finite_toSet).exteriorMeasure μ :
          Measure (regionBoxOf (G := G) (s : Set V) s.finite_toSet).Exterior)
          (frontierExterior (G := G) (s : Set V) s.finite_toSet) *
        (regionFreeMeasure (G := G) (s : Set V) s.finite_toSet hq hp) Set.univ := by
    have h := FK.M3.region_stratum_mass (G := G) hq hp (s : Set V) s.finite_toSet μ (hμ s)
      (T := (s : Set V)) (Set.Subset.refl _)
    rw [interiorConnectSet_base_eq_univ (G := G) s] at h
    exact h
  have h1 : (μ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s) =
      ((regionBoxOf (G := G) (s : Set V) s.finite_toSet).exteriorMeasure μ :
        Measure (regionBoxOf (G := G) (s : Set V) s.finite_toSet).Exterior).real
        (frontierExterior (G := G) (s : Set V) s.finite_toSet) := by
    rw [Measure.real, Measure.real, h2, ENNReal.toReal_mul, measure_univ,
      ENNReal.toReal_one, mul_one]
  exact h1.symm


/-- Monotonicity of the real-valued mass. -/
lemma real_mono {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {A B : Set α}
    (h : A ⊆ B) (hB : μ B ≠ ∞) : μ.real A ≤ μ.real B := by
  rw [Measure.real_def, Measure.real_def]
  exact ENNReal.toReal_mono hB (measure_mono h)

/-- The real mass of the whole space under a probability measure. -/
lemma real_univ {α : Type*} {m : MeasurableSpace α} {μ : Measure α} [IsProbabilityMeasure μ] :
    μ.real Set.univ = 1 := by
  rw [Measure.real_def, measure_univ, ENNReal.toReal_one]

/-- The real mass of any set under a probability measure is at most one. -/
lemma real_le_one {α : Type*} {m : MeasurableSpace α} {μ : Measure α} [IsProbabilityMeasure μ]
    (A : Set α) : μ.real A ≤ 1 := by
  have h := real_mono (μ := μ) (A := A) (B := Set.univ) (Set.subset_univ A)
    (by rw [measure_univ]; exact ENNReal.one_ne_top)
  rwa [real_univ] at h

/-- The real mass is nonnegative. -/
lemma real_nonneg {α : Type*} {m : MeasurableSpace α} (μ : Measure α) (A : Set α) :
    0 ≤ μ.real A := ENNReal.toReal_nonneg

/-- Additivity of the real mass over a measurable partition. -/
lemma real_add_compl {α : Type*} {m : MeasurableSpace α} (μ : Measure α) [IsProbabilityMeasure μ]
    {D : Set α} (hD : MeasurableSet D) : μ.real D + μ.real Dᶜ = 1 := by
  haveI : IsFiniteMeasure μ := inferInstance
  have h : μ D + μ Dᶜ = 1 := by
    rw [measure_add_measure_compl (μ := μ) hD, measure_univ]
  rw [Measure.real_def, Measure.real_def,
    ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h, ENNReal.toReal_one]

/-- Splitting the real mass along a measurable set. -/
lemma real_inter_add_sdiff {α : Type*} {m : MeasurableSpace α} (μ : Measure α) [IsFiniteMeasure μ]
    {D : Set α} (hD : MeasurableSet D) (A : Set α) :
    μ.real A = μ.real (A ∩ D) + μ.real (A \ D) := by
  have h := measure_inter_add_sdiff (μ := μ) A hD
  rw [Measure.real_def, Measure.real_def, Measure.real_def, ← h,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

/-- **Sealed-region defect bound.** For a source-DLR law in canonical all-region
form and an event `A` supported on the edges inside the finite vertex region `s`,
the real-valued local mass of `A` differs from the free finite-volume mass by at
most the mass of the non-sealed event of `s`. -/
theorem abs_real_sub_le_defect (s : Finset V)
    (μ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ : CanonicalRegionDLR (G := G) hq hp μ)
    {A : Set (FKLimit.Configuration G.edgeSet)}
    (hA : FKLimit.DependsOnCoordinates A
      (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges) :
    |(μ : Measure (FKLimit.Configuration G.edgeSet)).real A -
        (regionFreeMeasure (G := G) (s : Set V) s.finite_toSet hq hp).real
          ((regionBoxOf (G := G) (s : Set V) s.finite_toSet).interiorRestriction '' A)| ≤
      (μ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ := by
  classical
  haveI : IsProbabilityMeasure
      (regionFreeMeasure (G := G) (s : Set V) s.finite_toSet hq hp) :=
    FK.Finite.LabelledMultigraph.fkMeasure_isProbabilityMeasure
      (regionBoxOf (G := G) (s : Set V) s.finite_toSet).graph hq hp
      (regionBoxOf (G := G) (s : Set V) s.finite_toSet).graph.freeBoundary
  set D : Set (FKLimit.Configuration G.edgeSet) := sealed (G := G) s with hDdef
  have hD : MeasurableSet D := measurableSet_sealed (G := G) s
  set q : ℝ := (regionFreeMeasure (G := G) (s : Set V) s.finite_toSet hq hp).real
    ((regionBoxOf (G := G) (s : Set V) s.finite_toSet).interiorRestriction '' A) with hqdef
  have hq0 : 0 ≤ q := real_nonneg _ _
  have hq1 : q ≤ 1 := real_le_one _
  set d : ℝ := (μ : Measure (FKLimit.Configuration G.edgeSet)).real Dᶜ with hddef
  have hd0 : 0 ≤ d := real_nonneg _ _
  -- the sealed identity in real form
  have hsealed : (μ : Measure (FKLimit.Configuration G.edgeSet)).real (A ∩ D) =
      (μ : Measure (FKLimit.Configuration G.edgeSet)).real D * q := by
    have h := sealed_inter_eq (G := G) hq hp s μ hμ hA
    have hext := exterior_real_eq_sealed_real (G := G) hq hp s μ hμ
    have hqfree : (regionFreeMeasure (G := G) (s : Set V) s.finite_toSet hq hp).real
        ((regionBoxOf (G := G) (s : Set V) s.finite_toSet).interiorRestriction '' A) = q :=
      hqdef.symm
    rw [← hqfree, ← hext]
    rw [Measure.real_def, Measure.real_def, Measure.real_def, h, ENNReal.toReal_mul]
  -- partition of the sealed event
  have hpart : (μ : Measure (FKLimit.Configuration G.edgeSet)).real D + d = 1 :=
    real_add_compl (μ := (μ : Measure (FKLimit.Configuration G.edgeSet))) hD
  have hsplit : (μ : Measure (FKLimit.Configuration G.edgeSet)).real A =
      (μ : Measure (FKLimit.Configuration G.edgeSet)).real (A ∩ D) +
        (μ : Measure (FKLimit.Configuration G.edgeSet)).real (A \ D) :=
    real_inter_add_sdiff _ hD A
  have hsub : A \ D ⊆ Dᶜ := by
    intro ω hω
    exact hω.2
  have hrest : (μ : Measure (FKLimit.Configuration G.edgeSet)).real (A \ D) ≤ d :=
    real_mono hsub (measure_ne_top _ _)
  have hupper : (μ : Measure (FKLimit.Configuration G.edgeSet)).real A ≤ q + d := by
    rw [hsplit, hsealed]
    have hDle : (μ : Measure (FKLimit.Configuration G.edgeSet)).real D ≤ 1 := real_le_one _
    have hprod : (μ : Measure (FKLimit.Configuration G.edgeSet)).real D * q ≤ 1 * q := by
      exact mul_le_mul_of_nonneg_right hDle hq0
    linarith
  have hlower : q - d ≤ (μ : Measure (FKLimit.Configuration G.edgeSet)).real A := by
    have hmono : (μ : Measure (FKLimit.Configuration G.edgeSet)).real (A ∩ D) ≤
        (μ : Measure (FKLimit.Configuration G.edgeSet)).real A :=
      real_mono Set.inter_subset_left (measure_ne_top _ _)
    rw [hsealed] at hmono
    have hDval : (μ : Measure (FKLimit.Configuration G.edgeSet)).real D = 1 - d := by linarith
    rw [hDval] at hmono
    nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩


/-- **Domination and the sealed defect.** A law dominated by `P` gives at least
the `P`-mass to every sealed event, hence its sealed defect is at most the
`P`-defect. -/
theorem sealed_mass_le_of_dominates
    {P μ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet)}
    (hdom : FKLimit.StochasticallyDominates P μ) (s : Finset V) :
    (P : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s) ≤
      (μ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s) := by
  have h := FK.ComparableNonpercolating.exterior_frontier_le_of_stochasticallyDominates
    (G := G) hdom (s : Set V) s.finite_toSet
  rw [FK.ComparableNonpercolating.exteriorMeasure_frontierExterior_apply
    (G := G) P (s : Set V) s.finite_toSet,
    FK.ComparableNonpercolating.exteriorMeasure_frontierExterior_apply
    (G := G) μ (s : Set V) s.finite_toSet] at h
  have h' : (P : Measure (FKLimit.Configuration G.edgeSet)) (sealed (G := G) s) ≤
      (μ : Measure (FKLimit.Configuration G.edgeSet)) (sealed (G := G) s) := by
    rw [sealed_eq_ambientFrontier (G := G) s]
    exact h
  rw [Measure.real_def, Measure.real_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) h'

/-- **Uniqueness from vanishing sealed defect.** If for every finitely supported
event the two source-DLR laws allow finite vertex regions containing its support
on which the sum of their sealed defects is arbitrarily small, then the two laws
coincide. -/
theorem eq_of_vanishing_defect
    (μ₁ μ₂ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ₁ : CanonicalRegionDLR (G := G) hq hp μ₁)
    (hμ₂ : CanonicalRegionDLR (G := G) hq hp μ₂)
    (h : ∀ (F : Finset G.edgeSet) (ε : ℝ), 0 < ε → ∃ s : Finset V,
      F ⊆ (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges ∧
      (μ₁ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ +
        (μ₂ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ ≤ ε) :
    μ₁ = μ₂ := by
  refine ProbabilityMeasure.toMeasure_injective
    (FK.InfiniteVolume.measure_eq_of_forall_dependsOn (fun F A hA => ?_))
  have hreal : (μ₁ : Measure (FKLimit.Configuration G.edgeSet)).real A =
      (μ₂ : Measure (FKLimit.Configuration G.edgeSet)).real A := by
    by_contra hne
    set x : ℝ := (μ₁ : Measure (FKLimit.Configuration G.edgeSet)).real A with hx
    set y : ℝ := (μ₂ : Measure (FKLimit.Configuration G.edgeSet)).real A with hy
    have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨s, hFs, hdef⟩ := h F (|x - y| / 2) (by linarith)
    have hA' : FKLimit.DependsOnCoordinates A
        (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges := hA.mono hFs
    have h1 := abs_real_sub_le_defect (G := G) hq hp s μ₁ hμ₁ hA'
    have h2 := abs_real_sub_le_defect (G := G) hq hp s μ₂ hμ₂ hA'
    set q : ℝ := (regionFreeMeasure (G := G) (s : Set V) s.finite_toSet hq hp).real
      ((regionBoxOf (G := G) (s : Set V) s.finite_toSet).interiorRestriction '' A) with hqdef
    have e1 : |x - q| ≤ (μ₁ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ := by
      rw [hx]; exact h1
    have e2 : |y - q| ≤ (μ₂ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ := by
      rw [hy]; exact h2
    have htri : |x - y| ≤
        (μ₁ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ +
          (μ₂ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ := by
      have htri' : |x - y| ≤ |x - q| + |y - q| := by
        rw [abs_sub_le_iff]
        constructor
        · have h1 := le_abs_self (x - q)
          have h2 := le_abs_self (q - y)
          rw [abs_sub_comm q y] at h2
          linarith
        · have h1 := le_abs_self (y - q)
          have h2 := le_abs_self (q - x)
          rw [abs_sub_comm q x] at h2
          linarith
      linarith
    linarith
  have hreal' : ((μ₁ : Measure (FKLimit.Configuration G.edgeSet)) A).toReal =
      ((μ₂ : Measure (FKLimit.Configuration G.edgeSet)) A).toReal := hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (μ := (μ₁ : Measure _)) A)
    (measure_ne_top (μ := (μ₂ : Measure _)) A)).mp hreal'

/-- **Theorem 5.1 under a vanishing sealed defect of the dominant.** Let `P`
dominate two source-DLR laws in canonical all-region form. If every finitely
supported event is carried by finite vertex regions whose `P`-sealed defect is
arbitrarily small, then the two laws coincide. -/
theorem eq_of_dominant_vanishing_defect
    (P μ₁ μ₂ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ₁ : CanonicalRegionDLR (G := G) hq hp μ₁)
    (hμ₂ : CanonicalRegionDLR (G := G) hq hp μ₂)
    (hdom₁ : FKLimit.StochasticallyDominates P μ₁)
    (hdom₂ : FKLimit.StochasticallyDominates P μ₂)
    (h : ∀ (F : Finset G.edgeSet) (ε : ℝ), 0 < ε → ∃ s : Finset V,
      F ⊆ (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges ∧
      (P : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ ≤ ε / 2) :
    μ₁ = μ₂ := by
  refine eq_of_vanishing_defect (G := G) hq hp μ₁ μ₂ hμ₁ hμ₂ (fun F ε hε => ?_)
  obtain ⟨s, hFs, hP⟩ := h F ε hε
  refine ⟨s, hFs, ?_⟩
  have hP1 := sealed_mass_le_of_dominates (G := G) hdom₁ s
  have hP2 := sealed_mass_le_of_dominates (G := G) hdom₂ s
  have hc1 : (μ₁ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ ≤
      (P : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ := by
    have hpartμ : (μ₁ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s) +
        (μ₁ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ = 1 :=
      real_add_compl (μ := (μ₁ : Measure (FKLimit.Configuration G.edgeSet)))
        (measurableSet_sealed (G := G) s)
    have hpartP : (P : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s) +
        (P : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ = 1 :=
      real_add_compl (μ := (P : Measure (FKLimit.Configuration G.edgeSet)))
        (measurableSet_sealed (G := G) s)
    linarith
  have hc2 : (μ₂ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ ≤
      (P : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ := by
    have hpartμ : (μ₂ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s) +
        (μ₂ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ = 1 :=
      real_add_compl (μ := (μ₂ : Measure (FKLimit.Configuration G.edgeSet)))
        (measurableSet_sealed (G := G) s)
    have hpartP : (P : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s) +
        (P : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ = 1 :=
      real_add_compl (μ := (P : Measure (FKLimit.Configuration G.edgeSet)))
        (measurableSet_sealed (G := G) s)
    linarith
  linarith


/-- **A crossing open edge defeats sealing.** If `x ∈ s`, `y ∉ s` and the edge
`e = {x,y}` is open, then the random region of `s` strictly contains `y`, so the
sealed event of `s` fails. -/
theorem subset_compl_sealed_of_crossing
    (s : Finset V) {x y : V} (hx : x ∈ s) (hy : y ∉ s) (hadj : G.Adj x y)
    (e : G.edgeSet) (he : e.1 = s(x, y)) :
    {ω : FKLimit.Configuration G.edgeSet | ω e = true} ⊆ (sealed (G := G) s)ᶜ := by
  intro ω hω
  simp only [Set.mem_compl_iff, sealed, Set.mem_setOf_eq]
  intro hreg
  have hconn : OpenConnected G ω Set.univ x y := by
    have hxy : (⟨s(x, y), hadj⟩ : G.edgeSet) = e := Subtype.ext he.symm
    refine OpenConnected.of_adj hadj (Set.mem_univ _) ?_
    rw [hxy]
    exact hω
  have hyreg : y ∈ FK.RandomClosedBoundary.region G ω (s : Set V) := by
    rw [FK.RandomClosedBoundary.mem_region_iff]
    exact ⟨x, hx, hconn⟩
  rw [hreg] at hyreg
  exact hy hyreg


/-- **Sharp local obstruction.** The sealed defect of a finite vertex region is at
least the marginal of *every* edge leaving it. No uniformity and no parameter are
needed: a single crossing edge with positive marginal already prevents sealing. -/
theorem edge_marginal_le_sealed_defect
    (P : ProbabilityMeasure (FKLimit.Configuration G.edgeSet)) (s : Finset V)
    {x y : V} (hx : x ∈ s) (hy : y ∉ s) (hadj : G.Adj x y)
    (e : G.edgeSet) (he : e.1 = s(x, y)) :
    (P : Measure (FKLimit.Configuration G.edgeSet)).real {ω | ω e = true} ≤
      (P : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ :=
  real_mono (subset_compl_sealed_of_crossing (G := G) s hx hy hadj e he)
    (measure_ne_top _ _)

/-- **The sealed defect is bounded below by any uniform edge marginal.** In a
graph in which every finite vertex set has an edge leaving it, a law that opens
every edge with probability at least `σ` gives the complement of every sealed
event mass at least `σ`: the sealed defects cannot vanish. -/
theorem uniform_marginal_defect_ge
    (P : ProbabilityMeasure (FKLimit.Configuration G.edgeSet)) (σ : ℝ)
    (hsep : ∀ s : Finset V, ∃ x y : V, x ∈ s ∧ y ∉ s ∧ G.Adj x y)
    (hopen : ∀ e : G.edgeSet, σ ≤ (P : Measure (FKLimit.Configuration G.edgeSet)).real
      {ω | ω e = true})
    (s : Finset V) :
    σ ≤ (P : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ := by
  obtain ⟨x, y, hx, hy, hadj⟩ := hsep s
  set e : G.edgeSet := ⟨s(x, y), hadj⟩ with hedef
  have he : e.1 = s(x, y) := rfl
  have hsub := subset_compl_sealed_of_crossing (G := G) s hx hy hadj e he
  have hmono : (P : Measure (FKLimit.Configuration G.edgeSet)).real {ω | ω e = true} ≤
      (P : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ :=
    real_mono hsub (measure_ne_top _ _)
  exact le_trans (hopen e) hmono

/-- **Obstruction: the deterministic sealed-defect hypothesis cannot hold for a
dominant with uniformly positive edge marginals.** In a graph in which every
finite vertex set has an edge leaving it, no law with all edge marginals at least
`σ > 0` can carry every finitely supported event on finite vertex regions whose
sealed defect is arbitrarily small. Hence the deterministic sealed-region route
to Theorem 5.1 provably cannot apply to such dominants (in particular to the
Bernoulli dominants of Theorem 1.4 / 1.10). -/
theorem not_defect_vanishing_of_uniform_marginal
    (P : ProbabilityMeasure (FKLimit.Configuration G.edgeSet)) (σ : ℝ) (hσ : 0 < σ)
    (hsep : ∀ s : Finset V, ∃ x y : V, x ∈ s ∧ y ∉ s ∧ G.Adj x y)
    (hopen : ∀ e : G.edgeSet, σ ≤ (P : Measure (FKLimit.Configuration G.edgeSet)).real
      {ω | ω e = true}) :
    ¬ (∀ (F : Finset G.edgeSet) (ε : ℝ), 0 < ε → ∃ s : Finset V,
        F ⊆ (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges ∧
        (P : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ ≤ ε / 2) := by
  intro h
  obtain ⟨s, -, hs⟩ := h ∅ σ hσ
  have hge := uniform_marginal_defect_ge (G := G) P σ hsep hopen s
  linarith


/-- **Source-scope uniqueness from vanishing sealed defect.** For a geometric
source convention `Φ`, two almost-surely non-percolating source-DLR laws whose
sealed defects vanish along regions carrying every finitely supported event
coincide.  No domination and no coupling hypothesis appears. -/
theorem source_eq_of_vanishing_defect
    (Φ : SourceConvention G hq hp) (hΦ : IsSourceGeometry Φ)
    (μ₁ μ₂ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ₁ : μ₁ ∈ SourceDLRMeasures Φ) (hμ₂ : μ₂ ∈ SourceDLRMeasures Φ)
    (hnp₁ : ∀ᵐ ω ∂(μ₁ : Measure (FKLimit.Configuration G.edgeSet)), ω ∈ FK.NonPercolating G)
    (hnp₂ : ∀ᵐ ω ∂(μ₂ : Measure (FKLimit.Configuration G.edgeSet)), ω ∈ FK.NonPercolating G)
    (h : ∀ (F : Finset G.edgeSet) (ε : ℝ), 0 < ε → ∃ s : Finset V,
      F ⊆ (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges ∧
      (μ₁ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ +
        (μ₂ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ ≤ ε) :
    μ₁ = μ₂ :=
  eq_of_vanishing_defect (G := G) hq hp μ₁ μ₂
    (canonicalRegionDLR_of_sourceDLR_of_ae_nonPercolating (G := G) hq hp Φ hΦ μ₁ hμ₁ hnp₁)
    (canonicalRegionDLR_of_sourceDLR_of_ae_nonPercolating (G := G) hq hp Φ hΦ μ₂ hμ₂ hnp₂) h


/-- **Quantitative agreement under a dominant.** Two source-DLR laws in canonical
all-region form that are both dominated by a probability `P` agree on any event
`A` supported inside a finite vertex region `s` up to twice the `P`-sealed defect
of `s`. This is the exact quantitative content of the deterministic
sealed-region route to Theorem 5.1. -/
theorem abs_real_sub_le_dominant_defect
    (P μ₁ μ₂ : ProbabilityMeasure (FKLimit.Configuration G.edgeSet))
    (hμ₁ : CanonicalRegionDLR (G := G) hq hp μ₁)
    (hμ₂ : CanonicalRegionDLR (G := G) hq hp μ₂)
    (hdom₁ : FKLimit.StochasticallyDominates P μ₁)
    (hdom₂ : FKLimit.StochasticallyDominates P μ₂)
    (s : Finset V) {A : Set (FKLimit.Configuration G.edgeSet)}
    (hA : FKLimit.DependsOnCoordinates A
      (regionBoxOf (G := G) (s : Set V) s.finite_toSet).edges) :
    |(μ₁ : Measure (FKLimit.Configuration G.edgeSet)).real A -
        (μ₂ : Measure (FKLimit.Configuration G.edgeSet)).real A| ≤
      2 * (P : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ := by
  set q : ℝ := (regionFreeMeasure (G := G) (s : Set V) s.finite_toSet hq hp).real
    ((regionBoxOf (G := G) (s : Set V) s.finite_toSet).interiorRestriction '' A) with hqdef
  have h1 := abs_real_sub_le_defect (G := G) hq hp s μ₁ hμ₁ hA
  have h2 := abs_real_sub_le_defect (G := G) hq hp s μ₂ hμ₂ hA
  have hP1 := sealed_mass_le_of_dominates (G := G) hdom₁ s
  have hP2 := sealed_mass_le_of_dominates (G := G) hdom₂ s
  have hc1 : (μ₁ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ ≤
      (P : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ := by
    have hp1 : (μ₁ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s) +
        (μ₁ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ = 1 :=
      real_add_compl (μ := (μ₁ : Measure (FKLimit.Configuration G.edgeSet)))
        (measurableSet_sealed (G := G) s)
    have hp2 : (P : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s) +
        (P : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ = 1 :=
      real_add_compl (μ := (P : Measure (FKLimit.Configuration G.edgeSet)))
        (measurableSet_sealed (G := G) s)
    linarith
  have hc2 : (μ₂ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ ≤
      (P : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ := by
    have hp1 : (μ₂ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s) +
        (μ₂ : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ = 1 :=
      real_add_compl (μ := (μ₂ : Measure (FKLimit.Configuration G.edgeSet)))
        (measurableSet_sealed (G := G) s)
    have hp2 : (P : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s) +
        (P : Measure (FKLimit.Configuration G.edgeSet)).real (sealed (G := G) s)ᶜ = 1 :=
      real_add_compl (μ := (P : Measure (FKLimit.Configuration G.edgeSet)))
        (measurableSet_sealed (G := G) s)
    linarith
  have htri : |(μ₁ : Measure (FKLimit.Configuration G.edgeSet)).real A -
      (μ₂ : Measure (FKLimit.Configuration G.edgeSet)).real A| ≤
      |(μ₁ : Measure (FKLimit.Configuration G.edgeSet)).real A - q| +
        |(μ₂ : Measure (FKLimit.Configuration G.edgeSet)).real A - q| := by
    rw [abs_sub_le_iff]
    constructor
    · have ha := le_abs_self ((μ₁ : Measure (FKLimit.Configuration G.edgeSet)).real A - q)
      have hb := le_abs_self (q - (μ₂ : Measure (FKLimit.Configuration G.edgeSet)).real A)
      rw [abs_sub_comm q ((μ₂ : Measure (FKLimit.Configuration G.edgeSet)).real A)] at hb
      linarith
    · have ha := le_abs_self ((μ₂ : Measure (FKLimit.Configuration G.edgeSet)).real A - q)
      have hb := le_abs_self (q - (μ₁ : Measure (FKLimit.Configuration G.edgeSet)).real A)
      rw [abs_sub_comm q ((μ₁ : Measure (FKLimit.Configuration G.edgeSet)).real A)] at hb
      linarith
  linarith

end Kernels

end FK.SealedRegionDefect

/-! ## Axiom audit of the principal conclusions -/

#print axioms FK.SealedRegionDefect.sealed_inter_eq
#print axioms FK.SealedRegionDefect.exterior_real_eq_sealed_real
#print axioms FK.SealedRegionDefect.abs_real_sub_le_defect
#print axioms FK.SealedRegionDefect.sealed_mass_le_of_dominates
#print axioms FK.SealedRegionDefect.eq_of_vanishing_defect
#print axioms FK.SealedRegionDefect.eq_of_dominant_vanishing_defect
#print axioms FK.SealedRegionDefect.source_eq_of_vanishing_defect
#print axioms FK.SealedRegionDefect.subset_compl_sealed_of_crossing
#print axioms FK.SealedRegionDefect.uniform_marginal_defect_ge
#print axioms FK.SealedRegionDefect.not_defect_vanishing_of_uniform_marginal
#print axioms FK.SealedRegionDefect.abs_real_sub_le_dominant_defect
#print axioms FK.SealedRegionDefect.edge_marginal_le_sealed_defect
