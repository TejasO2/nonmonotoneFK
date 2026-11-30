import FK.UpperProfilePeriodization
import FK.SquareLatticePhaseObstruction
import FK.BernoulliShift

/-!
# What finite-translation periodization does and does not prove

This file has two parts.  First, a common stochastic upper bound passes through
an arbitrary finite uniform mixture of inhomogeneous Bernoulli measures.  Thus
nonpercolation of a common majorant implies nonpercolation of the mixture.

Second, an explicit periodic family on the square lattice shows that a small
*averaged one-edge rate* is not such a componentwise majorant.  Component `j`
opens exactly the horizontal edges whose row is congruent to `j.2` modulo `k`.
Every component almost surely contains an infinite open row.  The uniform
mixture is invariant under every actual lattice translation and has full mass
on percolation, but its horizontal-edge probability is only `1/k`.

The example deliberately uses endpoint weights zero and one.  It refutes the
mean-rate shortcut at exactly those parameters; it is not an interior strict
critical-shift theorem or a counterexample to essential enhancement.
-/

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal NNReal unitInterval Classical Topology BigOperators Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.PeriodizedMean

open FK.PlaneTopology.GridFrontier
open FK.BernoulliShift FK.BernoulliShift.SquareGrid

section FiniteUniform

variable {G E : Type*} [Fintype G] [Nonempty G]
variable [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The probability-measure form of the existing finite uniform clock. -/
noncomputable def clockLaw : ProbabilityMeasure G :=
  ⟨(FKEnhancement.CanonicalDynamics.uniformClock G).toPMF.toMeasure, inferInstance⟩

/-- An inhomogeneous product law regarded as a kernel on its profile index. -/
noncomputable def productKernel (r : G → E → unitInterval) :
    ProbabilityTheory.Kernel G (FKLimit.Configuration E) where
  toFun g := FKLimit.bernoulliProduct (r g)
  measurable' := Measurable.of_discrete

instance productKernel_isMarkov (r : G → E → unitInterval) :
    ProbabilityTheory.IsMarkovKernel (productKernel r) := by
  apply ProbabilityTheory.IsMarkovKernel.mk
  intro g
  change IsProbabilityMeasure (Measure.infinitePi
    (fun e => bernoulliMeasure true false (r g e)))
  infer_instance

/-- A uniform finite mixture of inhomogeneous Bernoulli product laws. -/
noncomputable def uniformProductMixture (r : G → E → unitInterval) :
    ProbabilityMeasure (FKLimit.Configuration E) :=
  FKLimit.kernelMixture (clockLaw (G := G)) (productKernel r)

@[simp] lemma clockLaw_apply_singleton (g : G) :
    (clockLaw (G := G) : Measure G) {g} =
      ENNReal.ofReal (Fintype.card G : ℝ)⁻¹ := by
  change (FKEnhancement.CanonicalDynamics.uniformClock G).toPMF.toMeasure {g} = _
  rw [PMF.toMeasure_apply_singleton _ _ (by simp)]
  rfl

lemma clockLaw_map_equiv (e : G ≃ G) :
    Measure.map e (clockLaw (G := G) : Measure G) = clockLaw (G := G) := by
  have h : (FKEnhancement.CanonicalDynamics.uniformClock G).map e =
      FKEnhancement.CanonicalDynamics.uniformClock G := by
    apply OpenPath.FinProb.ext
    intro g
    rw [OpenPath.FinProb.mass_map_equiv]
    rfl
  change Measure.map e (FKEnhancement.CanonicalDynamics.uniformClock G).toPMF.toMeasure = _
  rw [PMF.toMeasure_map (p := (FKEnhancement.CanonicalDynamics.uniformClock G).toPMF)
    (fun x => e x) Measurable.of_discrete, ← OpenPath.FinProb.toPMF_map, h]
  rfl

/-- A common upper law majorizes the entire finite mixture. -/
theorem uniformProductMixture_upper_bound (r : G → E → unitInterval)
    {ν : ProbabilityMeasure (FKLimit.Configuration E)}
    (hdom : ∀ g, FKLimit.StochasticallyDominates ν (FKLimit.bernoulliProduct (r g))) :
    FKLimit.StochasticallyDominates ν (uniformProductMixture r) := by
  apply FKLimit.kernelMixture_upper_bound
  exact hdom

/-- In particular, every common pointwise Bernoulli majorant passes through
periodization. -/
theorem uniformProductMixture_bernoulli_upper_bound (r : G → E → unitInterval)
    [Countable E] (s : E → unitInterval) (hrs : ∀ g e, r g e ≤ s e) :
    FKLimit.StochasticallyDominates (FKLimit.bernoulliProduct s)
      (uniformProductMixture r) := by
  apply uniformProductMixture_upper_bound
  intro g
  exact FK.EssentialWindow.stochasticallyDominates_bernoulliProduct_of_le (hrs g)

/-- Reindexing the profiles by a permutation does not change the uniform
mixture. -/
theorem uniformProductMixture_reindex (r : G → E → unitInterval) (e : G ≃ G) :
    uniformProductMixture (fun g => r (e g)) = uniformProductMixture r := by
  apply Subtype.ext
  let ρ : ProbabilityMeasure G := clockLaw (G := G)
  let κ := productKernel r
  change (ρ : Measure G).bind (fun g => κ (e g)) = (ρ : Measure G).bind κ
  calc
    (ρ : Measure G).bind (fun g => κ (e g)) =
        (Measure.map e (ρ : Measure G)).bind κ := by
      ext A hA
      rw [Measure.bind_apply (m := (ρ : Measure G)) (f := fun g => κ (e g)) hA
          (κ.aemeasurable.comp_measurable Measurable.of_discrete),
        Measure.bind_apply (m := Measure.map e (ρ : Measure G)) (f := κ) hA κ.aemeasurable,
        lintegral_map (κ.measurable_coe hA) Measurable.of_discrete]
    _ = (ρ : Measure G).bind κ := by rw [clockLaw_map_equiv]

/-- Mapping every component by the same measurable map and reindexing the
corresponding profiles preserves the uniform mixture. -/
theorem map_uniformProductMixture (r : G → E → unitInterval)
    (T : FKLimit.Configuration E → FKLimit.Configuration E)
    (hT : Measurable T) (e : G ≃ G)
    (hmap : ∀ g, Measure.map T (FKLimit.bernoulliProduct (r g) :
      Measure (FKLimit.Configuration E)) = FKLimit.bernoulliProduct (r (e g))) :
    Measure.map T (uniformProductMixture r : Measure (FKLimit.Configuration E)) =
      (uniformProductMixture r : Measure (FKLimit.Configuration E)) := by
  change Measure.map T ((clockLaw (G := G) : Measure G).bind (productKernel r)) = _
  rw [Measure.map_bind (productKernel r).aemeasurable hT.aemeasurable]
  have hcomp : (fun g => Measure.map T (productKernel r g)) =
      (fun g => productKernel r (e g)) := by
    funext g
    exact hmap g
  rw [hcomp]
  exact congrArg Subtype.val (uniformProductMixture_reindex r e)

/-! ### A standard nonpercolation consequence -/

/-- A zero-mass increasing event for a common majorant remains null after
periodization. -/
theorem uniformProductMixture_measure_eq_zero (r : G → E → unitInterval)
    {ν : ProbabilityMeasure (FKLimit.Configuration E)}
    {A : Set (FKLimit.Configuration E)} (hA : MeasurableSet A) (hAup : IsUpperSet A)
    (hdom : ∀ g, FKLimit.StochasticallyDominates ν (FKLimit.bernoulliProduct (r g)))
    (hzero : (ν : Measure (FKLimit.Configuration E)) A = 0) :
    (uniformProductMixture r : Measure (FKLimit.Configuration E)) A = 0 := by
  exact FK.EssentialWindow.measure_eq_zero_of_stochasticallyDominates
    (uniformProductMixture_upper_bound r hdom) hA hAup hzero

end FiniteUniform

/-! ## The explicit square-lattice example -/

/-- The two translation indices of the period. -/
abbrev ShiftIndex (k : ℕ) := ZMod k × ZMod k

local instance shiftIndexMeasurableSpace (k : ℕ) : MeasurableSpace (ShiftIndex k) := ⊤
local instance shiftIndexDiscreteMeasurable (k : ℕ) : DiscreteMeasurableSpace (ShiftIndex k) :=
  ⟨fun _ => MeasurableSet.of_discrete⟩

/-- An edge lies on the distinguished horizontal congruence class of rows. -/
def OnPeriodRow {k : ℕ} (j : ZMod k) (e : gridGraph.edgeSet) : Prop :=
  Sym2.lift ⟨fun u v : GridV => (u.2 : ZMod k) = j ∧ (v.2 : ZMod k) = j,
    fun u v => by simp only [and_comm]⟩ e.1

@[simp] lemma onPeriodRow_mk {k : ℕ} (j : ZMod k) {u v : GridV}
    (h : gridGraph.Adj u v) :
    OnPeriodRow j (⟨s(u, v), h⟩ : gridGraph.edgeSet) ↔
      (u.2 : ZMod k) = j ∧ (v.2 : ZMod k) = j := by
  simp only [OnPeriodRow, Sym2.lift_mk]

/-- Zero off the selected rows, one on their horizontal edges. -/
def rowProfile {k : ℕ} (j : ShiftIndex k) : gridGraph.edgeSet → unitInterval :=
  fun e => if OnPeriodRow j.2 e then 1 else 0

/-- The actual infinite-volume uniform-translation law of the row profiles. -/
noncomputable def rowMixture (k : ℕ) [NeZero k] :
    ProbabilityMeasure (FKLimit.Configuration gridGraph.edgeSet) :=
  uniformProductMixture (fun j : ShiftIndex k => rowProfile j)

/-- A representative integer row for a translation class. -/
def classRow {k : ℕ} (j : ZMod k) : ℤ := j.val

@[simp] lemma cast_classRow {k : ℕ} [NeZero k] (j : ZMod k) :
    (classRow j : ZMod k) = j := by
  change (((j.val : ℕ) : ℤ) : ZMod k) = j
  rw [Int.cast_natCast]
  exact (ZMod.natCast_val (R := ZMod k) j).trans (ZMod.cast_id k j)

lemma rowProfile_on_classRow {k : ℕ} [NeZero k] (j : ShiftIndex k) (m : ℤ) :
    rowProfile j (⟨s((m, classRow j.2), (m + 1, classRow j.2)),
      gridAdj_fst_add m (classRow j.2)⟩ : gridGraph.edgeSet) = 1 := by
  rw [rowProfile, ite_eq_left]
  exact (onPeriodRow_mk j.2 (gridAdj_fst_add m (classRow j.2))).mpr
    ⟨cast_classRow j.2, cast_classRow j.2⟩

/-- Almost surely, the distinguished row is entirely open in its component. -/
theorem ae_classRow_open {k : ℕ} [NeZero k] (j : ShiftIndex k) :
    ∀ᵐ ω ∂(FKLimit.bernoulliProduct (rowProfile j) :
      Measure (FKLimit.Configuration gridGraph.edgeSet)),
      ∀ m : ℤ, ω (⟨s((m, classRow j.2), (m + 1, classRow j.2)),
        gridAdj_fst_add m (classRow j.2)⟩ : gridGraph.edgeSet) = true := by
  rw [ae_all_iff]
  intro m
  rw [ae_iff]
  have h := FK.Phases.bernoulliProduct_apply_closed (rowProfile j)
    (⟨s((m, classRow j.2), (m + 1, classRow j.2)),
      gridAdj_fst_add m (classRow j.2)⟩ : gridGraph.edgeSet)
  rw [rowProfile_on_classRow] at h
  simpa [FKLimit.bernoulliProduct, FK.Phases.bernoulliProduct] using h

/-- Every component has full mass on the actual infinite-cluster event. -/
theorem rowProfile_percolating {k : ℕ} [NeZero k] (j : ShiftIndex k) :
    (FKLimit.bernoulliProduct (rowProfile j) :
      Measure (FKLimit.Configuration gridGraph.edgeSet))
      (FK.EssentialWindow.Percolating gridGraph) = 1 := by
  apply (mem_ae_iff_prob_eq_one
    (FK.EssentialWindow.measurableSet_percolating gridGraph
      FK.SquareLatticeStar.grid_connected)).mp
  filter_upwards [ae_classRow_open j] with ω hω
  refine ⟨(0, classRow j.2), ?_⟩
  apply Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => ((n : ℤ), classRow j.2))
  · intro a b hab
    have h := congrArg Prod.fst hab
    change (a : ℤ) = (b : ℤ) at h
    exact_mod_cast h
  · intro n
    exact FK.PlaneTopology.StaircaseConnected.row_open hω 0 (n : ℤ)

/-- The distinguished horizontal bond used to evaluate the one-edge mean. -/
def testEdge : gridGraph.edgeSet :=
  ⟨s((0, 0), (1, 0)), gridAdj_fst_add 0 0⟩

lemma rowProfile_testEdge {k : ℕ} (j : ShiftIndex k) :
    rowProfile j testEdge = if j.2 = 0 then 1 else 0 := by
  have hP : OnPeriodRow j.2 testEdge ↔ j.2 = 0 := by
    unfold OnPeriodRow testEdge
    rw [Sym2.lift_mk]
    simp [eq_comm]
  simp only [rowProfile, hP]

/-- The mixture has full mass on percolation, not merely positive mass. -/
theorem rowMixture_percolating (k : ℕ) [NeZero k] :
    (rowMixture k : Measure (FKLimit.Configuration gridGraph.edgeSet))
      (FK.EssentialWindow.Percolating gridGraph) = 1 := by
  change ((clockLaw (G := ShiftIndex k) : Measure (ShiftIndex k)).bind
    (productKernel (fun j : ShiftIndex k => rowProfile j)))
      (FK.EssentialWindow.Percolating gridGraph) = 1
  rw [Measure.bind_apply
    (FK.EssentialWindow.measurableSet_percolating gridGraph
      FK.SquareLatticeStar.grid_connected)
    (productKernel (fun j : ShiftIndex k => rowProfile j)).aemeasurable]
  simp only [productKernel]
  calc
    (∫⁻ a, (FKLimit.bernoulliProduct (rowProfile a) : Measure _)
        (FK.EssentialWindow.Percolating gridGraph) ∂(clockLaw (G := ShiftIndex k) :
          Measure (ShiftIndex k))) =
        ∫⁻ _a : ShiftIndex k, (1 : ℝ≥0∞) ∂(clockLaw (G := ShiftIndex k) :
          Measure (ShiftIndex k)) := by
      apply lintegral_congr
      intro a
      exact rowProfile_percolating a
    _ = 1 := by simp

/-- Reindexing an inhomogeneous product by an equivalence gives the expected
transported profile. -/
lemma map_coordShift_bernoulliProduct {E : Type*} (T : E ≃ E)
    (r : E → unitInterval) :
    Measure.map (coordShift (X := Bool) T)
      (FKLimit.bernoulliProduct r : Measure (FKLimit.Configuration E)) =
      FKLimit.bernoulliProduct (fun e => r (T.symm e)) := by
  have h := Measure.infinitePi_map_piCongrLeft
    (fun e => bernoulliMeasure true false (r (T.symm e))) T
  have heq : coordShift (X := Bool) T =
      MeasurableEquiv.piCongrLeft (fun _ : E => Bool) T := by
    funext ω e
    have h' := Equiv.piCongrLeft_apply_apply (fun _ : E => Bool) T ω (T.symm e)
    rw [Equiv.apply_symm_apply] at h'
    exact h'.symm
  rw [heq]
  change Measure.map (MeasurableEquiv.piCongrLeft (fun _ : E => Bool) T)
    (Measure.infinitePi (fun e => bernoulliMeasure true false (r e))) =
      Measure.infinitePi (fun e => bernoulliMeasure true false (r (T.symm e)))
  simpa only [Equiv.symm_apply_apply] using h

/-- Test whether a translated bond lies on the selected row. -/
@[simp] lemma onPeriodRow_translate_symm {k : ℕ} (a : GridV) (j : ZMod k)
    (e : gridGraph.edgeSet) :
    OnPeriodRow j ((edgeTranslation a).symm e) ↔
      OnPeriodRow (j + (a.2 : ZMod k)) e := by
  rw [edgeTranslation_symm]
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ u v =>
      simp [OnPeriodRow, edgeTranslation, gridTranslationIso,
        SimpleGraph.Iso.mapEdgeSet_apply, SimpleGraph.Hom.mapEdgeSet, Int.cast_add]
      constructor
      · rintro ⟨hu, hv⟩
        constructor
        · have h := congrArg (fun z : ZMod k => z + (a.2 : ZMod k)) hu
          simpa [add_assoc, add_comm, add_left_comm] using h
        · have h := congrArg (fun z : ZMod k => z + (a.2 : ZMod k)) hv
          simpa [add_assoc, add_comm, add_left_comm] using h
      · rintro ⟨hu, hv⟩
        constructor
        · have h := congrArg (fun z : ZMod k => z - (a.2 : ZMod k)) hu
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
        · have h := congrArg (fun z : ZMod k => z - (a.2 : ZMod k)) hv
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h

/-- Translation by `a` shifts the row index by the class of `a.2`. -/
lemma map_rowProfile_translation {k : ℕ} (a : GridV) (j : ShiftIndex k) :
    Measure.map (coordShift (X := Bool) (edgeTranslation a))
      (FKLimit.bernoulliProduct (rowProfile j) :
        Measure (FKLimit.Configuration gridGraph.edgeSet)) =
      FKLimit.bernoulliProduct (rowProfile (j + (0, (a.2 : ZMod k)))) := by
  rw [map_coordShift_bernoulliProduct]
  apply congrArg (fun r : gridGraph.edgeSet → unitInterval =>
    (FKLimit.bernoulliProduct r : Measure (FKLimit.Configuration gridGraph.edgeSet)))
  funext e
  apply Subtype.ext
  by_cases h : OnPeriodRow (j.2 + (a.2 : ZMod k)) e
  · have h' : OnPeriodRow j.2 ((edgeTranslation a).symm e) :=
      (onPeriodRow_translate_symm a j.2 e).mpr h
    simp [rowProfile, h, h']
  · have h' : ¬ OnPeriodRow j.2 ((edgeTranslation a).symm e) := by
      intro h'
      exact h ((onPeriodRow_translate_symm a j.2 e).mp h')
    simp [rowProfile, h, h']

/-- The periodized law is invariant under every actual square-lattice
translation, not merely under shifts of its labels. -/
theorem map_rowMixture_translation (k : ℕ) [NeZero k] (a : GridV) :
    Measure.map (coordShift (X := Bool) (edgeTranslation a))
      (rowMixture k : Measure (FKLimit.Configuration gridGraph.edgeSet)) =
      (rowMixture k : Measure (FKLimit.Configuration gridGraph.edgeSet)) := by
  let e : ShiftIndex k ≃ ShiftIndex k :=
    Equiv.addRight (0, (a.2 : ZMod k))
  exact map_uniformProductMixture (fun j : ShiftIndex k => rowProfile j)
    (coordShift (X := Bool) (edgeTranslation a))
    (measurable_coordShift (edgeTranslation a)) e (fun j => map_rowProfile_translation a j)

/-- The exact horizontal one-edge probability is `1/k`. -/
theorem rowMixture_testEdge_measure (k : ℕ) [NeZero k] :
    (rowMixture k : Measure (FKLimit.Configuration gridGraph.edgeSet))
      {ω | ω testEdge = true} = ENNReal.ofReal (k : ℝ)⁻¹ := by
  change ((clockLaw (G := ShiftIndex k) : Measure (ShiftIndex k)).bind
    (productKernel (fun j : ShiftIndex k => rowProfile j))) {ω | ω testEdge = true} = _
  have hm : MeasurableSet {ω : FKLimit.Configuration gridGraph.edgeSet |
      ω testEdge = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply testEdge)
  rw [Measure.bind_apply hm (productKernel (fun j : ShiftIndex k => rowProfile j)).aemeasurable,
    lintegral_fintype]
  have hterm (j : ShiftIndex k) :
      (productKernel (fun j : ShiftIndex k => rowProfile j) j) {ω | ω testEdge = true} =
        if j.2 = 0 then 1 else 0 := by
    change (↑(FK.Phases.bernoulliProduct (rowProfile j)) :
      Measure (FKLimit.Configuration gridGraph.edgeSet))
      {ω | ω testEdge = true} = if j.2 = 0 then 1 else 0
    rw [FK.Phases.bernoulliProduct_apply_open, rowProfile_testEdge]
    split_ifs <;> simp
  simp_rw [hterm, clockLaw_apply_singleton]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (0 : ZMod k)]
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [ZMod.card, Fintype.card_prod, Nat.cast_mul, mul_inv]
    simp only [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg k)), ite_true, one_mul]
    rw [← ENNReal.ofReal_natCast, ← mul_assoc]
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
    have hkk : (k : ℝ) * (k : ℝ)⁻¹ = 1 := by field_simp
    rw [hkk]
    simp
  · intro b _ hb
    simp [hb]
  · simp

/-- Packaged no-go: an arbitrarily small horizontal one-edge mean coexists
with almost-sure percolation of the same translation-invariant mixture. -/
theorem small_mean_not_subcritical_certificate {k : ℕ} [NeZero k]
    (hk : (k : ℝ)⁻¹ < criticalProb gridGraph FK.SquareLatticeStar.origin) :
    (rowMixture k : Measure (FKLimit.Configuration gridGraph.edgeSet))
      {ω | ω testEdge = true} < ENNReal.ofReal (criticalProb gridGraph
        FK.SquareLatticeStar.origin) ∧
    (rowMixture k : Measure (FKLimit.Configuration gridGraph.edgeSet))
      (FK.EssentialWindow.Percolating gridGraph) = 1 := by
  refine ⟨?_, rowMixture_percolating k⟩
  rw [rowMixture_testEdge_measure]
  have hpc : 0 < criticalProb gridGraph FK.SquareLatticeStar.origin :=
    criticalProb_pos FK.SquareLatticeStar.grid_connected
      (fun v => FK.SquareLatticeStar.neighborSet_ncard_le_four v) (by decide : 0 < 4)
  exact (ENNReal.ofReal_lt_ofReal_iff hpc).mpr hk

/-- Suitable periods exist from positivity of the ordinary critical point. -/
theorem exists_small_mean_not_subcritical_certificate :
    ∃ k : ℕ, ∃ _ : NeZero k,
      (rowMixture k : Measure (FKLimit.Configuration gridGraph.edgeSet))
        {ω | ω testEdge = true} < ENNReal.ofReal (criticalProb gridGraph
          FK.SquareLatticeStar.origin) ∧
      (rowMixture k : Measure (FKLimit.Configuration gridGraph.edgeSet))
        (FK.EssentialWindow.Percolating gridGraph) = 1 := by
  have hpc : 0 < criticalProb gridGraph FK.SquareLatticeStar.origin :=
    criticalProb_pos FK.SquareLatticeStar.grid_connected
      (fun v => FK.SquareLatticeStar.neighborSet_ncard_le_four v) (by decide : 0 < 4)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpc
  let k := n + 1
  let _ : NeZero k := ⟨Nat.succ_ne_zero n⟩
  refine ⟨k, inferInstance, small_mean_not_subcritical_certificate ?_⟩
  simpa [k, one_div, Nat.cast_add, Nat.cast_one] using hn


/-- The valid subcritical criterion for a periodized Bernoulli model: some
single homogeneous subcritical law majorizes every component.  The conclusion
is nonpercolation of the actual mixture. -/
theorem uniformProductMixture_nonpercolating_of_const_subcritical
    {ι V : Type*} {G : SimpleGraph V}
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Countable V] [G.LocallyFinite] (hGconn : G.Connected) (o : V)
    (r : ι → G.edgeSet → unitInterval) (s : unitInterval)
    (hrs : ∀ i e, r i e ≤ s) (hs : (s : ℝ) < criticalProb G o) :
    (uniformProductMixture r : Measure (FKLimit.Configuration G.edgeSet))
      (FK.EssentialWindow.Percolating G) = 0 := by
  have hdom := uniformProductMixture_bernoulli_upper_bound r (fun _ => s) hrs
  apply FK.EssentialWindow.measure_eq_zero_of_stochasticallyDominates hdom
    (FK.EssentialWindow.measurableSet_percolating G hGconn)
    (FK.EssentialWindow.isUpperSet_percolating G)
  exact FK.PercolationRoot.percolation_percolating_eq_zero hGconn s.2.1 hs

/-- The complete counterexample package: actual lattice-translation invariance,
an arbitrarily small horizontal edge mean, and percolation with probability one. -/
theorem exists_translationInvariant_smallMean_percolating :
    ∃ k : ℕ, ∃ _ : NeZero k,
      (∀ a : GridV, Measure.map (coordShift (X := Bool) (edgeTranslation a))
        (rowMixture k : Measure (FKLimit.Configuration gridGraph.edgeSet)) =
          (rowMixture k : Measure (FKLimit.Configuration gridGraph.edgeSet))) ∧
      (rowMixture k : Measure (FKLimit.Configuration gridGraph.edgeSet))
        {ω | ω testEdge = true} < ENNReal.ofReal (criticalProb gridGraph
          FK.SquareLatticeStar.origin) ∧
      (rowMixture k : Measure (FKLimit.Configuration gridGraph.edgeSet))
        (FK.EssentialWindow.Percolating gridGraph) = 1 := by
  obtain ⟨k, hk, hmean, hper⟩ := exists_small_mean_not_subcritical_certificate
  exact ⟨k, hk, map_rowMixture_translation k, hmean, hper⟩

end FK.PeriodizedMean
