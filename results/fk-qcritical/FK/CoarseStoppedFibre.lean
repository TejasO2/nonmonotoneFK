import FK.StoppedFKAssembly

/-!
# Normalized interchange on a common coarse stopped fibre

The stopping-time interchange theorem in `FK.StoppedFKAssembly` concerns the
fibre determined by the region being swapped. This file proves the stronger
compatibility statement needed for a tower: a swap on any subregion of the
revealed region preserves the *whole normalized conditional law* on the
coarser history fibre. The proof uses only invariance of the original finite
measure and the exact history fibre; it does not assume conditional
independence.

All positive fibres use `historyCond`, hence are probability measures with
their original history mass as normalizer. Null fibres remain zero. The
weighted residual theorem includes both cases and reconstructs the original
measure exactly. For a monotone family of finite sealed FK selections, every
earlier swap therefore preserves every later normalized stopped fibre.
No infinite-volume, DLR, source-uniqueness, Bernoulli-upper, or independent
fibre assertion is made.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators Classical

noncomputable section

namespace FKLimit.JointStoppedKernel.CoarseStoppedFibre

open FK
open FKLimit.JointStoppedKernel
open FKLimit.JointStoppedKernel.StoppedFKAssembly
open FKLimit.JointStoppedRegion

universe u

variable {E : Type u} [Fintype E]

omit [Fintype E] in
/-- Masking on a larger region erases every coordinate changed by an
interchange on the smaller region. -/
lemma mask_exchangeInside_of_subset {R S : Finset E} (hRS : R ⊆ S)
    (ω ξ : Configuration E) :
    mask S (exchangeInside R ω ξ) = mask S ω := by
  classical
  funext e
  by_cases heR : e ∈ R
  · have heS : e ∈ S := hRS heR
    simp [heS]
  · by_cases heS : e ∈ S <;> simp [heR, heS]

omit [Fintype E] in
/-- A subregion interchange fixes the whole stopped history recorded on the
larger region, including the dominant coordinate and both exterior residuals. -/
lemma history_adaptiveSwap_of_subset
    (T : ℕ → Configuration E → Finset E) (n : ℕ)
    (R : Configuration E → Finset E)
    (hRT : ∀ η, R η ⊆ T n η) (z : Triple E) :
    history T n (adaptiveSwap R z) = history T n z := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact mask_exchangeInside_of_subset (hRT z.2.2) z.1 z.2.1
    · exact mask_exchangeInside_of_subset (hRT z.2.2) z.2.1 z.1

omit [Fintype E] in
/-- Interchanges on disjoint edge regions commute. -/
lemma exchangeInside_exchangeInside_comm_of_disjoint {R S : Finset E}
    (hRS : Disjoint R S) (ω ξ : Configuration E) :
    exchangeInside R (exchangeInside S ω ξ) (exchangeInside S ξ ω) =
      exchangeInside S (exchangeInside R ω ξ) (exchangeInside R ξ ω) := by
  classical
  funext e
  by_cases heR : e ∈ R
  · have heS : e ∉ S := fun heS => Finset.disjoint_left.mp hRS heR heS
    simp [heR, heS]
  · by_cases heS : e ∈ S
    · have heR' : e ∉ R := heR
      simp [heR', heS]
    · simp [heR, heS]

omit [Fintype E] in
/-- Equivalently, transposed disjoint interchanges are the interchange on the
union of their domains. -/
lemma exchangeInside_exchangeInside_eq_union_of_disjoint {R S : Finset E}
    (hRS : Disjoint R S) (ω ξ : Configuration E) :
    exchangeInside R (exchangeInside S ω ξ) (exchangeInside S ξ ω) =
      exchangeInside (R ∪ S) ω ξ := by
  classical
  funext e
  by_cases heR : e ∈ R
  · have heS : e ∉ S := fun heS => Finset.disjoint_left.mp hRS heR heS
    simp [heR, heS]
  · by_cases heS : e ∈ S <;> simp [heR, heS]

omit [Fintype E] in
/-- Disjoint adaptive interchanges commute. The regions remain fixed because
both maps preserve the dominant coordinate. -/
lemma adaptiveSwap_adaptiveSwap_comm_of_disjoint
    (R S : Configuration E → Finset E)
    (hRS : ∀ η, Disjoint (R η) (S η)) (z : Triple E) :
    adaptiveSwap R (adaptiveSwap S z) = adaptiveSwap S (adaptiveSwap R z) := by
  apply Prod.ext
  · exact exchangeInside_exchangeInside_comm_of_disjoint (hRS z.2.2) z.1 z.2.1
  · apply Prod.ext
    · exact exchangeInside_exchangeInside_comm_of_disjoint (hRS z.2.2) z.2.1 z.1
    · rfl

omit [Fintype E] in
/-- The composite of disjoint adaptive interchanges is exactly the adaptive
interchange on their union. -/
lemma adaptiveSwap_adaptiveSwap_eq_union_of_disjoint
    (R S : Configuration E → Finset E)
    (hRS : ∀ η, Disjoint (R η) (S η)) (z : Triple E) :
    adaptiveSwap R (adaptiveSwap S z) =
      adaptiveSwap (fun η => R η ∪ S η) z := by
  apply Prod.ext
  · exact exchangeInside_exchangeInside_eq_union_of_disjoint (hRS z.2.2) z.1 z.2.1
  · apply Prod.ext
    · exact exchangeInside_exchangeInside_eq_union_of_disjoint (hRS z.2.2) z.2.1 z.1
    · rfl

/-- **Common normalized coarse-fibre interchange.** A measure-preserving swap
on a subregion of the revealed region preserves the entire normalized
conditional law on the coarse history fibre. The zero normalization on null
fibres is unchanged, and no conditional-independence premise is used. -/
theorem map_adaptiveSwap_historyCond_of_subset
    (ν : Measure (Triple E)) [IsFiniteMeasure ν]
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (n : ℕ) (R : Configuration E → Finset E)
    (hRT : ∀ η, R η ⊆ T n η)
    (hswap : MeasurePreserving (adaptiveSwap R) ν ν)
    (h : Triple E) :
    Measure.map (adaptiveSwap R) (historyCond ν (history T n) h) =
      historyCond ν (history T n) h := by
  let σ : Triple E → Triple E := adaptiveSwap R
  let F : Set (Triple E) := historyFibre (history T n) h
  have hH : Measurable (history T n) := measurable_history T hT n
  have hF : MeasurableSet F := measurable_historyFibre hH h
  have hpreF : σ ⁻¹' F = F := by
    ext z
    change history T n (adaptiveSwap R z) = h ↔ history T n z = h
    rw [history_adaptiveSwap_of_subset T n R hRT]
  have hres : MeasurePreserving σ (ν.restrict F) (ν.restrict F) := by
    have hr := hswap.restrict_preimage hF
    rw [hpreF] at hr
    exact hr
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (measurable_of_finite _) hA]
  have hmass := hres.measure_preimage_emb
    (adaptiveSwapMeasurableEquiv R).measurableEmbedding A
  rw [Measure.restrict_apply MeasurableSet.of_discrete,
    Measure.restrict_apply MeasurableSet.of_discrete] at hmass
  rw [historyCond_apply ν hH, historyCond_apply ν hH]
  have hmass' : ν (F ∩ σ ⁻¹' A) = ν (F ∩ A) := by
    simpa only [Set.inter_comm] using hmass
  rw [hmass']

/-- The exact weighted residual decomposition is invariant under the same
subregion interchange. In particular, the normalization weights are the
original coarse-history masses, not unit-total or independently normalized
surrogate weights. -/
theorem weighted_historyCond_map_adaptiveSwap_of_subset
    (ν : Measure (Triple E)) [IsFiniteMeasure ν]
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (n : ℕ) (R : Configuration E → Finset E)
    (hRT : ∀ η, R η ⊆ T n η)
    (hswap : MeasurePreserving (adaptiveSwap R) ν ν) :
    Measure.sum (fun h => ν (historyFibre (history T n) h) •
      Measure.map (adaptiveSwap R) (historyCond ν (history T n) h)) = ν := by
  have hmap : ∀ h,
      Measure.map (adaptiveSwap R) (historyCond ν (history T n) h) =
        historyCond ν (history T n) h :=
    map_adaptiveSwap_historyCond_of_subset ν T hT n R hRT hswap
  calc
    Measure.sum (fun h => ν (historyFibre (history T n) h) •
        Measure.map (adaptiveSwap R) (historyCond ν (history T n) h)) =
      Measure.sum (fun h => ν (historyFibre (history T n) h) •
        historyCond ν (history T n) h) := by simp_rw [hmap]
    _ = ν := measure_sum_weighted_historyCond ν (measurable_history T hT n)

/-- **Disjoint-domain composite transport.** Two disjoint swaps commute, and
either order preserves the whole normalized conditional law on any history
coarse enough to contain both domains. -/
theorem map_comp_adaptiveSwap_historyCond_of_disjoint
    (ν : Measure (Triple E)) [IsFiniteMeasure ν]
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (n : ℕ) (R S : Configuration E → Finset E)
    (hRT : ∀ η, R η ⊆ T n η) (hST : ∀ η, S η ⊆ T n η)
    (hRS : ∀ η, Disjoint (R η) (S η))
    (hswapR : MeasurePreserving (adaptiveSwap R) ν ν)
    (hswapS : MeasurePreserving (adaptiveSwap S) ν ν)
    (h : Triple E) :
    Measure.map (adaptiveSwap R ∘ adaptiveSwap S)
        (historyCond ν (history T n) h) = historyCond ν (history T n) h ∧
      Measure.map (adaptiveSwap S ∘ adaptiveSwap R)
        (historyCond ν (history T n) h) = historyCond ν (history T n) h := by
  have hR := map_adaptiveSwap_historyCond_of_subset
    ν T hT n R hRT hswapR h
  have hS := map_adaptiveSwap_historyCond_of_subset
    ν T hT n S hST hswapS h
  have hforward : Measure.map (adaptiveSwap R ∘ adaptiveSwap S)
      (historyCond ν (history T n) h) = historyCond ν (history T n) h := by
    rw [← Measure.map_map (measurable_of_finite _) (measurable_of_finite _), hS, hR]
  have hcomm : adaptiveSwap R ∘ adaptiveSwap S = adaptiveSwap S ∘ adaptiveSwap R := by
    funext z
    exact adaptiveSwap_adaptiveSwap_comm_of_disjoint R S hRS z
  exact ⟨hforward, by rw [← hcomm]; exact hforward⟩

/-- The exact original-weight residual formula for either disjoint composite
uses the same coarse-history normalizers as the untransported law. -/
theorem weighted_historyCond_map_comp_adaptiveSwap_of_disjoint
    (ν : Measure (Triple E)) [IsFiniteMeasure ν]
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (n : ℕ) (R S : Configuration E → Finset E)
    (hRT : ∀ η, R η ⊆ T n η) (hST : ∀ η, S η ⊆ T n η)
    (hRS : ∀ η, Disjoint (R η) (S η))
    (hswapR : MeasurePreserving (adaptiveSwap R) ν ν)
    (hswapS : MeasurePreserving (adaptiveSwap S) ν ν) :
    Measure.sum (fun h => ν (historyFibre (history T n) h) •
      Measure.map (adaptiveSwap R ∘ adaptiveSwap S)
        (historyCond ν (history T n) h)) = ν := by
  have hmap : ∀ h, Measure.map (adaptiveSwap R ∘ adaptiveSwap S)
      (historyCond ν (history T n) h) = historyCond ν (history T n) h :=
    fun h => (map_comp_adaptiveSwap_historyCond_of_disjoint
      ν T hT n R S hRT hST hRS hswapR hswapS h).1
  calc
    Measure.sum (fun h => ν (historyFibre (history T n) h) •
        Measure.map (adaptiveSwap R ∘ adaptiveSwap S)
          (historyCond ν (history T n) h)) =
      Measure.sum (fun h => ν (historyFibre (history T n) h) •
        historyCond ν (history T n) h) := by simp_rw [hmap]
    _ = ν := measure_sum_weighted_historyCond ν (measurable_history T hT n)

/-- Candidate cylinder masses agree on every normalized coarse fibre whenever
the observation is enclosed in the smaller interchange region. -/
theorem historyCond_first_eq_second_of_subset
    (ν : Measure (Triple E)) [IsFiniteMeasure ν]
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (n : ℕ) (R : Configuration E → Finset E)
    (hRT : ∀ η, R η ⊆ T n η)
    (hswap : MeasurePreserving (adaptiveSwap R) ν ν)
    (h : Triple E) {S : Finset E} {A : Set (Configuration E)}
    (hAS : FKLimit.DependsOnCoordinates A S) (henclose : S ⊆ R h.1) :
    historyCond ν (history T n) h (firstEvent A) =
      historyCond ν (history T n) h (secondEvent A) := by
  let σ : Triple E → Triple E := adaptiveSwap R
  let F : Set (Triple E) := historyFibre (history T n) h
  have hH : Measurable (history T n) := measurable_history T hT n
  have hF : MeasurableSet F := measurable_historyFibre hH h
  have hpreF : σ ⁻¹' F = F := by
    ext z
    change history T n (adaptiveSwap R z) = h ↔ history T n z = h
    rw [history_adaptiveSwap_of_subset T n R hRT]
  have hres : MeasurePreserving σ (ν.restrict F) (ν.restrict F) := by
    have hr := hswap.restrict_preimage hF
    rw [hpreF] at hr
    exact hr
  have hpre : σ ⁻¹' (F ∩ secondEvent A) = F ∩ firstEvent A := by
    ext z
    change (history T n (adaptiveSwap R z) = h ∧
        (adaptiveSwap R z).2.1 ∈ A) ↔
      (history T n z = h ∧ z.1 ∈ A)
    rw [history_adaptiveSwap_of_subset T n R hRT]
    constructor
    · rintro ⟨hzh, hzA⟩
      refine ⟨hzh, ?_⟩
      have hzR : z.2.2 = h.1 := congrArg Prod.fst hzh
      have hdep : FKLimit.DependsOnCoordinates A (R z.2.2) := by
        intro x y hxy
        apply hAS
        intro e he
        exact hxy e (by rw [hzR]; exact henclose he)
      exact (mem_secondEvent_swapInside_of_dependsOn z hdep).mp hzA
    · rintro ⟨hzh, hzA⟩
      refine ⟨hzh, ?_⟩
      have hzR : z.2.2 = h.1 := congrArg Prod.fst hzh
      have hdep : FKLimit.DependsOnCoordinates A (R z.2.2) := by
        intro x y hxy
        apply hAS
        intro e he
        exact hxy e (by rw [hzR]; exact henclose he)
      exact (mem_secondEvent_swapInside_of_dependsOn z hdep).mpr hzA
  have hmass := hres.measure_preimage_emb
    (adaptiveSwapMeasurableEquiv R).measurableEmbedding (F ∩ secondEvent A)
  rw [hpre] at hmass
  rw [Measure.restrict_apply MeasurableSet.of_discrete,
    Measure.restrict_apply MeasurableSet.of_discrete] at hmass
  rw [show F ∩ firstEvent A ∩ F = F ∩ firstEvent A by
      ext z; simp [and_comm, and_left_comm],
    show F ∩ secondEvent A ∩ F = F ∩ secondEvent A by
      ext z; simp [and_comm, and_left_comm]] at hmass
  rw [historyCond_apply ν hH, historyCond_apply ν hH, hmass]

/-- In a monotone stopped region tower, the `m`-th swap preserves the entire
normalized `n`-th fibre for every `m ≤ n`. -/
theorem map_adaptiveSwap_historyCond_tower
    (ν : Measure (Triple E)) [IsFiniteMeasure ν]
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (hmono : ∀ η, Monotone (fun n => T n η))
    {m n : ℕ} (hmn : m ≤ n)
    (hswap : MeasurePreserving (adaptiveSwap (T m)) ν ν)
    (h : Triple E) :
    Measure.map (adaptiveSwap (T m)) (historyCond ν (history T n) h) =
      historyCond ν (history T n) h :=
  map_adaptiveSwap_historyCond_of_subset ν T hT n (T m)
    (fun η => hmono η hmn) hswap h

/-- The weighted residuals at every later stage of a monotone tower are fixed
by every earlier interchange. -/
theorem weighted_historyCond_map_adaptiveSwap_tower
    (ν : Measure (Triple E)) [IsFiniteMeasure ν]
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (hmono : ∀ η, Monotone (fun n => T n η))
    {m n : ℕ} (hmn : m ≤ n)
    (hswap : MeasurePreserving (adaptiveSwap (T m)) ν ν) :
    Measure.sum (fun h => ν (historyFibre (history T n) h) •
      Measure.map (adaptiveSwap (T m)) (historyCond ν (history T n) h)) = ν :=
  weighted_historyCond_map_adaptiveSwap_of_subset ν T hT n (T m)
    (fun η => hmono η hmn) hswap

/-- A cylinder enclosed at stage `m` has the same two candidate masses on every
normalized fibre at every later stage `n ≥ m`. -/
theorem historyCond_first_eq_second_tower
    (ν : Measure (Triple E)) [IsFiniteMeasure ν]
    (T : ℕ → Configuration E → Finset E) (hT : ∀ n, Measurable (T n))
    (hmono : ∀ η, Monotone (fun n => T n η))
    {m n : ℕ} (hmn : m ≤ n)
    (hswap : MeasurePreserving (adaptiveSwap (T m)) ν ν)
    (h : Triple E) {S : Finset E} {A : Set (Configuration E)}
    (hAS : FKLimit.DependsOnCoordinates A S) (henclose : S ⊆ T m h.1) :
    historyCond ν (history T n) h (firstEvent A) =
      historyCond ν (history T n) h (secondEvent A) :=
  historyCond_first_eq_second_of_subset ν T hT n (T m)
    (fun η => hmono η hmn) hswap h hAS henclose

open FK.Finite FK.Finite.LabelledMultigraph
open FK.Disagreement.FiniteFibre
open FK.Disagreement.StoppedFKAssembly
open FKLimit.JointStoppedKernel.NonexchangeableFinite

variable {G : LabelledMultigraph}

/-- **Actual sealed-FK tower.** Every earlier sealed regionwise-free FK swap
preserves each later normalized stopped fibre. The common upper coordinate
here is the proved finite product--join history; no Bernoulli-upper claim is
made. -/
theorem fk_map_stoppedSwap_historyCond_tower
    (U : ℕ → G.Configuration → Set G.Vertex)
    (α β : G.BoundaryPartition) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hseal : ∀ n, SealedSelection (U n))
    (hwireα : ∀ n, FreeSelection α (U n))
    (hwireβ : ∀ n, FreeSelection β (U n))
    (hmono : ∀ η, Monotone (fun n => U n η))
    {m n : ℕ} (hmn : m ≤ n) (h : Triple G.Edge) :
    Measure.map (stoppedSwap (U m))
      (historyCond (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure
        (history (fun k η => regionLabels (G := G) (U k η)) n) h) =
      historyCond (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure
        (history (fun k η => regionLabels (G := G) (U k η)) n) h := by
  classical
  let T : ℕ → Configuration G.Edge → Finset G.Edge :=
    fun k η => regionLabels (G := G) (U k η)
  have hT : ∀ n, Measurable (T n) := fun _ => measurable_of_finite _
  have hTmono : ∀ η, Monotone (fun n => T n η) := by
    intro η k l hkl e he
    rw [mem_regionLabels] at he ⊢
    exact ⟨hmono η hkl he.1, hmono η hkl he.2⟩
  change Measure.map (adaptiveSwap (T m))
    (historyCond (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure
      (history T n) h) = _
  exact map_adaptiveSwap_historyCond_tower _ T hT hTmono hmn
    (measurePreserving_stoppedSwap_law (U m) α β hq hp₀ hp₁
      (hseal m) (hwireα m) (hwireβ m)) h

/-- Exact original-weight residual formula for the actual finite sealed-FK
product--join law at every later fibre of the tower. -/
theorem fk_weighted_historyCond_map_stoppedSwap_tower
    (U : ℕ → G.Configuration → Set G.Vertex)
    (α β : G.BoundaryPartition) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hseal : ∀ n, SealedSelection (U n))
    (hwireα : ∀ n, FreeSelection α (U n))
    (hwireβ : ∀ n, FreeSelection β (U n))
    (hmono : ∀ η, Monotone (fun n => U n η))
    {m n : ℕ} (hmn : m ≤ n) :
    Measure.sum (fun h =>
      (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure
        (historyFibre (history (fun k η => regionLabels (G := G) (U k η)) n) h) •
      Measure.map (stoppedSwap (U m))
        (historyCond (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure
          (history (fun k η => regionLabels (G := G) (U k η)) n) h)) =
      (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure := by
  classical
  let T : ℕ → Configuration G.Edge → Finset G.Edge :=
    fun k η => regionLabels (G := G) (U k η)
  have hT : ∀ n, Measurable (T n) := fun _ => measurable_of_finite _
  have hTmono : ∀ η, Monotone (fun n => T n η) := by
    intro η k l hkl e he
    rw [mem_regionLabels] at he ⊢
    exact ⟨hmono η hkl he.1, hmono η hkl he.2⟩
  change Measure.sum (fun h =>
    (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure
      (historyFibre (history T n) h) •
    Measure.map (adaptiveSwap (T m))
      (historyCond (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure
        (history T n) h)) = _
  exact weighted_historyCond_map_adaptiveSwap_tower _ T hT hTmono hmn
    (measurePreserving_stoppedSwap_law (U m) α β hq hp₀ hp₁
      (hseal m) (hwireα m) (hwireβ m))

/-- Candidate cylinder equality on every later normalized fibre of the actual
sealed-FK tower. -/
theorem fk_historyCond_first_eq_second_tower
    (U : ℕ → G.Configuration → Set G.Vertex)
    (α β : G.BoundaryPartition) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hseal : ∀ n, SealedSelection (U n))
    (hwireα : ∀ n, FreeSelection α (U n))
    (hwireβ : ∀ n, FreeSelection β (U n))
    (hmono : ∀ η, Monotone (fun n => U n η))
    {m n : ℕ} (hmn : m ≤ n) (h : Triple G.Edge)
    {S : Finset G.Edge} {A : Set (Configuration G.Edge)}
    (hAS : FKLimit.DependsOnCoordinates A S)
    (henclose : S ⊆ regionLabels (G := G) (U m h.1)) :
    historyCond (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure
        (history (fun k η => regionLabels (G := G) (U k η)) n) h (firstEvent A) =
      historyCond (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure
        (history (fun k η => regionLabels (G := G) (U k η)) n) h (secondEvent A) := by
  classical
  let T : ℕ → Configuration G.Edge → Finset G.Edge :=
    fun k η => regionLabels (G := G) (U k η)
  have hT : ∀ n, Measurable (T n) := fun _ => measurable_of_finite _
  have hTmono : ∀ η, Monotone (fun n => T n η) := by
    intro η k l hkl e he
    rw [mem_regionLabels] at he ⊢
    exact ⟨hmono η hkl he.1, hmono η hkl he.2⟩
  change historyCond (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure
    (history T n) h (firstEvent A) = _
  exact historyCond_first_eq_second_tower _ T hT hTmono hmn
    (measurePreserving_stoppedSwap_law (U m) α β hq hp₀ hp₁
      (hseal m) (hwireα m) (hwireβ m)) h hAS henclose

/-- **Actual disjoint sealed-FK fibre transport.** Two regionwise-free,
disjoint FK selections can be interchanged in either order on their common
coarse normalized history fibre. The third conjunct is the exact residual
formula with the original history weights. No independence of the two stopped
fibres is asserted or needed. -/
theorem fk_disjoint_map_and_weighted_historyCond
    (U V : G.Configuration → Set G.Vertex)
    (T : ℕ → Configuration G.Edge → Finset G.Edge) (n : ℕ)
    (α β : G.BoundaryPartition) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hT : ∀ n, Measurable (T n))
    (hUT : ∀ η, regionLabels (G := G) (U η) ⊆ T n η)
    (hVT : ∀ η, regionLabels (G := G) (V η) ⊆ T n η)
    (hUV : ∀ η, Disjoint (regionLabels (G := G) (U η))
      (regionLabels (G := G) (V η)))
    (hsealU : SealedSelection U) (hsealV : SealedSelection V)
    (hwireαU : FreeSelection α U) (hwireαV : FreeSelection α V)
    (hwireβU : FreeSelection β U) (hwireβV : FreeSelection β V)
    (h : Triple G.Edge) :
    Measure.map (stoppedSwap U ∘ stoppedSwap V)
        (historyCond (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure
          (history T n) h) =
        historyCond (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure
          (history T n) h ∧
      Measure.map (stoppedSwap V ∘ stoppedSwap U)
        (historyCond (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure
          (history T n) h) =
        historyCond (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure
          (history T n) h ∧
      Measure.sum (fun h =>
        (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure
          (historyFibre (history T n) h) •
        Measure.map (stoppedSwap U ∘ stoppedSwap V)
          (historyCond (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure
            (history T n) h)) =
        (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure := by
  classical
  let R : Configuration G.Edge → Finset G.Edge :=
    fun η => regionLabels (G := G) (U η)
  let S : Configuration G.Edge → Finset G.Edge :=
    fun η => regionLabels (G := G) (V η)
  let ν := (law (G.fkPMF hq hp₁.le α) (G.fkPMF hq hp₁.le β)).toMeasure
  have hswapR : MeasurePreserving (adaptiveSwap R) ν ν := by
    simpa only [R, ν, stoppedSwap] using
      (measurePreserving_stoppedSwap_law U α β hq hp₀ hp₁
        hsealU hwireαU hwireβU)
  have hswapS : MeasurePreserving (adaptiveSwap S) ν ν := by
    simpa only [S, ν, stoppedSwap] using
      (measurePreserving_stoppedSwap_law V α β hq hp₀ hp₁
        hsealV hwireαV hwireβV)
  have hpair := map_comp_adaptiveSwap_historyCond_of_disjoint
    ν T hT n R S hUT hVT hUV hswapR hswapS h
  have hweighted := weighted_historyCond_map_comp_adaptiveSwap_of_disjoint
    ν T hT n R S hUT hVT hUV hswapR hswapS
  have hp : Measure.map (adaptiveSwap R ∘ adaptiveSwap S)
      (historyCond ν (history T n) h) = historyCond ν (history T n) h ∧
      Measure.map (adaptiveSwap S ∘ adaptiveSwap R)
        (historyCond ν (history T n) h) = historyCond ν (history T n) h ∧
      Measure.sum (fun h => ν (historyFibre (history T n) h) •
        Measure.map (adaptiveSwap R ∘ adaptiveSwap S)
          (historyCond ν (history T n) h)) = ν :=
    ⟨hpair.1, hpair.2, hweighted⟩
  simpa only [R, S, ν, stoppedSwap] using hp

end FKLimit.JointStoppedKernel.CoarseStoppedFibre

#print axioms FKLimit.JointStoppedKernel.CoarseStoppedFibre.mask_exchangeInside_of_subset
#print axioms FKLimit.JointStoppedKernel.CoarseStoppedFibre.history_adaptiveSwap_of_subset
#print axioms FKLimit.JointStoppedKernel.CoarseStoppedFibre.exchangeInside_exchangeInside_comm_of_disjoint
#print axioms FKLimit.JointStoppedKernel.CoarseStoppedFibre.exchangeInside_exchangeInside_eq_union_of_disjoint
#print axioms FKLimit.JointStoppedKernel.CoarseStoppedFibre.adaptiveSwap_adaptiveSwap_comm_of_disjoint
#print axioms FKLimit.JointStoppedKernel.CoarseStoppedFibre.adaptiveSwap_adaptiveSwap_eq_union_of_disjoint
#print axioms FKLimit.JointStoppedKernel.CoarseStoppedFibre.map_adaptiveSwap_historyCond_of_subset
#print axioms FKLimit.JointStoppedKernel.CoarseStoppedFibre.weighted_historyCond_map_adaptiveSwap_of_subset
#print axioms FKLimit.JointStoppedKernel.CoarseStoppedFibre.map_comp_adaptiveSwap_historyCond_of_disjoint
#print axioms FKLimit.JointStoppedKernel.CoarseStoppedFibre.weighted_historyCond_map_comp_adaptiveSwap_of_disjoint
#print axioms FKLimit.JointStoppedKernel.CoarseStoppedFibre.historyCond_first_eq_second_of_subset
#print axioms FKLimit.JointStoppedKernel.CoarseStoppedFibre.map_adaptiveSwap_historyCond_tower
#print axioms FKLimit.JointStoppedKernel.CoarseStoppedFibre.weighted_historyCond_map_adaptiveSwap_tower
#print axioms FKLimit.JointStoppedKernel.CoarseStoppedFibre.historyCond_first_eq_second_tower
#print axioms FKLimit.JointStoppedKernel.CoarseStoppedFibre.fk_map_stoppedSwap_historyCond_tower
#print axioms FKLimit.JointStoppedKernel.CoarseStoppedFibre.fk_weighted_historyCond_map_stoppedSwap_tower
#print axioms FKLimit.JointStoppedKernel.CoarseStoppedFibre.fk_historyCond_first_eq_second_tower
#print axioms FKLimit.JointStoppedKernel.CoarseStoppedFibre.fk_disjoint_map_and_weighted_historyCond
