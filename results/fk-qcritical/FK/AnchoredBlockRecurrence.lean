import FK.AnchoredBlockLimit
import FK.ArbitraryGridTranslation
import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Spatial recurrence of positive-mass anchored block certificates

A positive-measure measurable event recurs along almost every orbit of a
measure-preserving ergodic system.  We apply this to a fixed anchored block
certificate and prove the covariance needed to interpret the visits as
translated finite cores, open attachments and incidence-avoiding infinite arms.
No independence between the translated nonlocal events is used.
-/

open Set MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal NNReal unitInterval Classical Topology Sym2

namespace FK.AnchoredBlockRecurrence

open CurvatureVariance.Infra.Percolation
open FK.AnchoredBlockLimit
open FK.BurtonKeane
open FK.BurtonKeane.Automorphism
open FK.BurtonKeane.BoxTrifurcation

noncomputable section

/-- The orbit of `x` visits `A` at arbitrarily large times. -/
def RecurrentOrbit {Ω : Type*} (f : Ω → Ω) (A : Set Ω) : Set Ω :=
  {x | ∃ᶠ n in atTop, f^[n] x ∈ A}

lemma recurrentOrbit_eq_limsup {Ω : Type*} (f : Ω → Ω) (A : Set Ω) :
    RecurrentOrbit f A = limsup (fun n => f^[n] ⁻¹' A) atTop := by
  ext x
  simp only [RecurrentOrbit, mem_limsup_iff_frequently_mem, mem_preimage,
    mem_ofPred_eq]

lemma measurableSet_recurrentOrbit {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → Ω} (hf : Measurable f) {A : Set Ω} (hA : MeasurableSet A) :
    MeasurableSet (RecurrentOrbit f A) := by
  rw [recurrentOrbit_eq_limsup, limsup_eq_iInf_iSup_of_nat]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun _ => hA.preimage (hf.iterate i)

lemma preimage_recurrentOrbit {Ω : Type*} (f : Ω → Ω) (A : Set Ω) :
    f ⁻¹' RecurrentOrbit f A = RecurrentOrbit f A := by
  ext x
  simp only [RecurrentOrbit, mem_preimage, mem_ofPred_eq]
  constructor
  · intro h
    rw [frequently_atTop] at h ⊢
    intro N
    obtain ⟨n, hn, hmem⟩ := h (N + 1)
    refine ⟨n + 1, by omega, ?_⟩
    rwa [iterate_succ_apply]
  · intro h
    rw [frequently_atTop] at h ⊢
    intro N
    obtain ⟨n, hn, hmem⟩ := h (N + 1)
    have hn0 : n ≠ 0 := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    refine ⟨m, by omega, ?_⟩
    simpa only [iterate_succ_apply] using hmem

/-- Poincaré recurrence makes the recurrent-visit event positive, and
ergodicity then makes it full.  The positive-measure set itself need not be
invariant, and no independence is assumed. -/
theorem ae_recurrentOrbit_of_ergodic {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → Ω}
    (hf : MeasurePreserving f μ μ) (herg : Ergodic f μ)
    {A : Set Ω} (hA : MeasurableSet A) (hpos : 0 < μ A) :
    ∀ᵐ x ∂μ, x ∈ RecurrentOrbit f A := by
  let R := RecurrentOrbit f A
  have hR : MeasurableSet R := measurableSet_recurrentOrbit hf.measurable hA
  have hpre : f ⁻¹' R = R := preimage_recurrentOrbit f A
  have hinter : A ∩ R =ᵐ[μ] A := by
    exact hf.conservative.inter_frequently_image_mem_ae_eq hA.nullMeasurableSet
  have hpos' : 0 < μ (A ∩ R) := by
    rwa [measure_congr hinter]
  have hRne : μ R ≠ 0 := by
    apply ne_of_gt
    exact hpos'.trans_le (measure_mono inter_subset_right)
  have hRone : μ R = 1 := by
    rcases herg.toPreErgodic.prob_eq_zero_or_one hR.nullMeasurableSet
      (Eq.eventuallyEq hpre) with hzero | hone
    · exact False.elim (hRne hzero)
    · exact hone
  exact (ae_mem_iff_measure_eq hR.nullMeasurableSet).2 (by simp [hRone])

/-- Unfolded frequently-at-top form of `ae_recurrentOrbit_of_ergodic`. -/
theorem ae_frequently_visit_of_ergodic {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → Ω}
    (hf : MeasurePreserving f μ μ) (herg : Ergodic f μ)
    {A : Set Ω} (hA : MeasurableSet A) (hpos : 0 < μ A) :
    ∀ᵐ x ∂μ, ∃ᶠ n in atTop, f^[n] x ∈ A :=
  ae_recurrentOrbit_of_ergodic hf herg hA hpos

variable {V : Type*} {G : SimpleGraph V}

/-- The identity graph automorphism fixes every configuration. -/
lemma permConfig_one (ω : G.edgeSet → Bool) : permConfig (1 : G ≃g G) ω = ω := by
  funext e
  change ω ((1 : G ≃g G).symm.mapEdgeSet e) = ω e
  apply congrArg ω
  apply Subtype.ext
  change Sym2.map id (e : Sym2 V) = (e : Sym2 V)
  exact congrFun Sym2.map_id (e : Sym2 V)

/-- `permConfig` respects multiplication of graph automorphisms. -/
lemma permConfig_mul (φ ψ : G ≃g G) (ω : G.edgeSet → Bool) :
    permConfig φ (permConfig ψ ω) = permConfig (φ * ψ) ω := by
  funext e
  have he : ψ.symm.mapEdgeSet (φ.symm.mapEdgeSet e) =
      (φ * ψ).symm.mapEdgeSet e := by
    apply Subtype.ext
    simp only [FK.QuasiTransitive.iso_coe_mapEdgeSet, Sym2.map_map]
    congr 1
  rw [permConfig, permConfig, permConfig, he]

/-- Powers of an automorphism and iterates of its configuration map agree. -/
lemma permConfig_iterate (φ : G ≃g G) (n : ℕ) (ω : G.edgeSet → Bool) :
    (permConfig φ)^[n] ω = permConfig (φ ^ n) ω := by
  induction n with
  | zero =>
      simpa only [iterate_zero, id_eq, pow_zero] using (permConfig_one (G := G) ω).symm
  | succ n ih =>
      rw [iterate_succ_apply', ih, pow_succ', permConfig_mul]

/-- Open-connected finite contact cores are covariant under automorphisms. -/
theorem connectedContacts_image_permConfig (φ : G ≃g G)
    (ω : G.edgeSet → Bool) {D s : Finset V} {k : ℕ}
    (h : ω ∈ ConnectedContacts G D s k) :
    permConfig φ ω ∈ ConnectedContacts G (D.image φ) (s.image φ) k := by
  obtain ⟨t, hts, htcard, htD, hconn⟩ := h
  refine ⟨t.image φ, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨y, hts hy, rfl⟩
  · rw [Finset.card_image_of_injective _ φ.injective, htcard]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨y, htD hy, rfl⟩
  · simpa only [Finset.coe_image] using
      pairwiseOpenConnectedOn_image_permConfig φ ω hconn

/-- An open attachment is transported to the corresponding mapped edge. -/
theorem permConfig_edgeOf (φ : G ≃g G) (ω : G.edgeSet → Bool)
    {a b : V} (hab : G.Adj a b) (hopen : ω (edgeOf hab) = true) :
    permConfig φ ω (edgeOf (φ.toHom.map_adj hab)) = true := by
  have hsame : edgeOf (φ.symm.toHom.map_adj (φ.toHom.map_adj hab)) = edgeOf hab := by
    apply Subtype.ext
    simp
  rw [permConfig, edgeOf_mapEdgeSet (φ := φ.symm) (φ.toHom.map_adj hab), hsame]
  exact hopen

/-- The near field is covariant, including its fixed attachment. -/
theorem nearAnchoredBlockAt_image_permConfig (φ : G ≃g G)
    (ω : G.edgeSet → Bool) {D s : Finset V} {k : ℕ} {a b : V}
    {hab : G.Adj a b} (h : ω ∈ NearAnchoredBlockAt G D s k hab) :
    permConfig φ ω ∈ NearAnchoredBlockAt G (D.image φ) (s.image φ) k
      (φ.toHom.map_adj hab) :=
  ⟨connectedContacts_image_permConfig φ ω h.1, permConfig_edgeOf φ ω hab h.2⟩

/-- The infinite arm avoiding every core-incident edge is covariant. -/
theorem exteriorInfiniteAt_image_permConfig (φ : G ≃g G)
    (ω : G.edgeSet → Bool) {D : Finset V} {b : V}
    (h : ω ∈ ExteriorInfiniteAt G D b) :
    permConfig φ ω ∈ ExteriorInfiniteAt G (D.image φ) (φ b) := by
  change {z | OpenConnected G (permConfig φ ω)
    (Set.univ \ incidence G ((D.image φ : Finset V) : Set V)) (φ b) z}.Infinite
  rw [Finset.coe_image, incidence_image_permConfig]
  exact (infinite_avoid_permConfig_iff φ ω (incidence G (D : Set V)) b).2 h

/-- Fixed anchored certificates are covariant under graph automorphisms. -/
theorem fixedAnchoredBlockAt_image_permConfig (φ : G ≃g G)
    (ω : G.edgeSet → Bool) {D s : Finset V} {k : ℕ} {a b : V}
    {hab : G.Adj a b} (h : ω ∈ FixedAnchoredBlockAt G D s k hab) :
    permConfig φ ω ∈ FixedAnchoredBlockAt G (D.image φ) (s.image φ) k
      (φ.toHom.map_adj hab) :=
  ⟨nearAnchoredBlockAt_image_permConfig φ ω h.1,
    exteriorInfiniteAt_image_permConfig φ ω h.2⟩

/-- Exact covariance, not just forward preservation. -/
theorem fixedAnchoredBlockAt_image_permConfig_iff (φ : G ≃g G)
    (ω : G.edgeSet → Bool) (D s : Finset V) (k : ℕ) {a b : V}
    (hab : G.Adj a b) :
    permConfig φ ω ∈ FixedAnchoredBlockAt G (D.image φ) (s.image φ) k
      (φ.toHom.map_adj hab) ↔ ω ∈ FixedAnchoredBlockAt G D s k hab := by
  constructor
  · intro h
    have hD : (D.image φ).image φ.symm = D := by ext x; simp
    have hs : (s.image φ).image φ.symm = s := by ext x; simp
    have hc := connectedContacts_image_permConfig φ.symm (permConfig φ ω) h.1.1
    have he := exteriorInfiniteAt_image_permConfig φ.symm (permConfig φ ω) h.2
    have ho := permConfig_edgeOf φ.symm (permConfig φ ω)
      (φ.toHom.map_adj hab) h.1.2
    have hsame : edgeOf (φ.symm.toHom.map_adj (φ.toHom.map_adj hab)) = edgeOf hab := by
      apply Subtype.ext
      simp
    rw [hsame] at ho
    have hb : φ.symm (φ.toHom b) = b := φ.symm_apply_apply b
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa only [permConfig_symm_permConfig, hD, hs] using hc
    · change ω (edgeOf hab) = true
      simpa only [permConfig_symm_permConfig] using ho
    · simpa only [permConfig_symm_permConfig, hD, hb] using he
  · exact fixedAnchoredBlockAt_image_permConfig φ ω

/-- The seed certificate transported by the inverse of `φ ^ j`. -/
def TranslatedFixedAnchoredBlockAt (G : SimpleGraph V) (φ : G ≃g G) (j : ℕ)
    (D s : Finset V) (k : ℕ) {a b : V} (hab : G.Adj a b) :
    Set (G.edgeSet → Bool) :=
  FixedAnchoredBlockAt G (D.image (φ ^ j).symm) (s.image (φ ^ j).symm) k
    ((φ ^ j).symm.toHom.map_adj hab)

/-- A visit of the forward orbit to the seed certificate is precisely an
anchored certificate at the corresponding inverse-power translate. -/
theorem fixedAnchoredBlockAt_of_iterate_permConfig_mem (φ : G ≃g G)
    (ω : G.edgeSet → Bool) (D s : Finset V) (k : ℕ) {a b : V}
    (hab : G.Adj a b) (j : ℕ)
    (h : (permConfig φ)^[j] ω ∈ FixedAnchoredBlockAt G D s k hab) :
    ω ∈ TranslatedFixedAnchoredBlockAt G φ j D s k hab := by
  unfold TranslatedFixedAnchoredBlockAt
  rw [permConfig_iterate] at h
  have h' := (fixedAnchoredBlockAt_image_permConfig_iff (G := G) (φ ^ j).symm
    (permConfig (φ ^ j) ω) D s k hab).2 h
  simpa only [permConfig_symm_permConfig] using h'

/-- Every positive-mass fixed anchored certificate has infinitely recurring
inverse-automorphism translates along almost every orbit of an ergodic law. -/
theorem ae_frequently_fixedAnchoredBlockAt_translates [Countable V]
    (G : SimpleGraph V) (μ : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (φ : G ≃g G) (hmp : MeasurePreserving (permConfig φ) μ μ)
    (herg : Ergodic (permConfig φ) μ) {D s : Finset V} {k : ℕ} {a b : V}
    {hab : G.Adj a b} (hpos : 0 < μ (FixedAnchoredBlockAt G D s k hab)) :
    ∀ᵐ ω ∂μ, ∃ᶠ j in atTop,
      ω ∈ TranslatedFixedAnchoredBlockAt G φ j D s k hab := by
  filter_upwards [ae_frequently_visit_of_ergodic hmp herg
    (measurableSet_fixedAnchoredBlockAt G D s k hab) hpos] with ω hω
  exact hω.mono fun j hj =>
    fixedAnchoredBlockAt_of_iterate_permConfig_mem φ ω D s k hab j hj

namespace SquareGrid

open FK.PlaneTopology.GridFrontier
open FK.BernoulliShift.SquareGrid

/-- Above the actual ordinary square-grid threshold, there is a deterministic
finite-scale anchored seed whose inverse translates along any prescribed
nonzero lattice vector occur infinitely often almost surely.  The displayed
core, contacts and attachment are exact; no disjointness of different
translates is asserted. -/
theorem exists_recurrent_fixedAnchoredBlockAt_percolation
    (p : unitInterval)
    (hp : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (s U : ℕ → Finset GridV) (hs : Monotone s) (hscovers : ∀ x, ∃ n, x ∈ s n)
    (hU : Monotone U) (hUcovers : ∀ x, ∃ n, x ∈ U n) (k : ℕ)
    (v : GridV) (hv : v ≠ 0) :
    ∃ n : ℕ, ∃ D : Finset GridV, ∃ a : GridV, ∃ b : GridV,
      ∃ hab : gridGraph.Adj a b, D ⊆ U n ∧ a ∈ D ∧ b ∉ D ∧
        0 < percolation gridGraph p (FixedAnchoredBlockAt gridGraph D (s n) k hab) ∧
        ∀ᵐ ω ∂(percolation gridGraph p), ∃ᶠ j in atTop,
          ω ∈ TranslatedFixedAnchoredBlockAt gridGraph (gridTranslationIso v) j
            D (s n) k hab := by
  obtain ⟨n, D, a, b, hab, hDU, haD, hbD, hfixed⟩ :=
    exists_fixedAnchoredBlockAt_pos gridGraph (percolation gridGraph p) s U
      hs hscovers hU hUcovers k
      (FK.ReferenceBaseline.percolation_hasInfiniteCluster_eq_one_of_criticalProb_lt
        gridGraph FK.SquareLatticeStar.origin hp)
  refine ⟨n, D, a, b, hab, hDU, haD, hbD, hfixed, ?_⟩
  exact ae_frequently_fixedAnchoredBlockAt_translates gridGraph
    (percolation gridGraph p) (gridTranslationIso v)
    (measurePreserving_permConfig_percolation p (gridTranslationIso v))
    (ergodic_translation_percolation p hv) hfixed

end SquareGrid

end

end FK.AnchoredBlockRecurrence

#print axioms FK.AnchoredBlockRecurrence.RecurrentOrbit
#print axioms FK.AnchoredBlockRecurrence.measurableSet_recurrentOrbit
#print axioms FK.AnchoredBlockRecurrence.preimage_recurrentOrbit
#print axioms FK.AnchoredBlockRecurrence.ae_recurrentOrbit_of_ergodic
#print axioms FK.AnchoredBlockRecurrence.ae_frequently_visit_of_ergodic
#print axioms FK.AnchoredBlockRecurrence.permConfig_one
#print axioms FK.AnchoredBlockRecurrence.permConfig_mul
#print axioms FK.AnchoredBlockRecurrence.permConfig_iterate
#print axioms FK.AnchoredBlockRecurrence.connectedContacts_image_permConfig
#print axioms FK.AnchoredBlockRecurrence.nearAnchoredBlockAt_image_permConfig
#print axioms FK.AnchoredBlockRecurrence.exteriorInfiniteAt_image_permConfig
#print axioms FK.AnchoredBlockRecurrence.fixedAnchoredBlockAt_image_permConfig
#print axioms FK.AnchoredBlockRecurrence.fixedAnchoredBlockAt_image_permConfig_iff
#print axioms FK.AnchoredBlockRecurrence.TranslatedFixedAnchoredBlockAt
#print axioms FK.AnchoredBlockRecurrence.fixedAnchoredBlockAt_of_iterate_permConfig_mem
#print axioms FK.AnchoredBlockRecurrence.ae_frequently_fixedAnchoredBlockAt_translates
#print axioms FK.AnchoredBlockRecurrence.SquareGrid.exists_recurrent_fixedAnchoredBlockAt_percolation
