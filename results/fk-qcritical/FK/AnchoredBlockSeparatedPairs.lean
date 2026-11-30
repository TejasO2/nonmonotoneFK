import FK.AnchoredBlockDensity
import FK.WideCrossingSymmetry

/-!
# Recurring pairs of finitely separated anchored blocks

A fixed anchored certificate is intersected with a remote translate.  Ordinary
product FKG makes the intersection positive, and the anchored-block upper
frequency theorem applies to that more stringent event.  The finite incidence
supports are proved disjoint.  The two infinite arms are not proved disjoint.
-/

open Set MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal NNReal unitInterval Classical Topology Sym2 BigOperators

namespace FK.AnchoredBlockSeparatedPairs

open CurvatureVariance.Infra.Percolation
open FK.AnchoredBlockLimit
open FK.AnchoredBlockRecurrence
open FK.AnchoredBlockDensity
open FK.BurtonKeane
open FK.BurtonKeane.Automorphism
open FK.BurtonKeane.BoxTrifurcation

noncomputable section

variable {V : Type*} {G : SimpleGraph V}

/-- Adding open edges preserves a finite internally connected contact core. -/
theorem isUpperSet_connectedContacts (G : SimpleGraph V) (D s : Finset V) (k : ℕ) :
    IsUpperSet (ConnectedContacts G D s k) := by
  rintro ω η hωη ⟨t, hts, htcard, htD, hconn⟩
  refine ⟨t, hts, htcard, htD, ?_⟩
  intro x hx y hy
  exact (hconn x hx y hy).mono_config hωη

/-- Adding open edges preserves an incidence-avoiding infinite arm. -/
theorem isUpperSet_exteriorInfiniteAt (G : SimpleGraph V) (D : Finset V) (b : V) :
    IsUpperSet (ExteriorInfiniteAt G D b) := by
  intro ω η hωη hω
  exact hω.mono fun z hz => hz.mono_config hωη

/-- Fixed anchored certificates are increasing events. -/
theorem isUpperSet_fixedAnchoredBlockAt (G : SimpleGraph V) (D s : Finset V) (k : ℕ)
    {a b : V} (hab : G.Adj a b) :
    IsUpperSet (FixedAnchoredBlockAt G D s k hab) := by
  rintro ω η hωη ⟨⟨hcontacts, hopen⟩, harm⟩
  refine ⟨⟨isUpperSet_connectedContacts G D s k hωη hcontacts, ?_⟩,
    isUpperSet_exteriorInfiniteAt G D b hωη harm⟩
  exact (Bool.le_iff_imp.mp (hωη (edgeOf hab))) hopen

/-- The finite incidence coordinates of an automorphism image are precisely the
image of the original finite incidence coordinates. -/
theorem incidenceCoordinates_image_permConfig (φ : G ≃g G) (D : Finset V) :
    incidenceCoordinates G ((D.image φ : Finset V) : Set V) =
      φ.mapEdgeSet '' incidenceCoordinates G (D : Set V) := by
  ext e
  constructor
  · intro he
    change (e : Sym2 V) ∈ incidence G ((D.image φ : Finset V) : Set V) at he
    rw [Finset.coe_image, incidence_image_permConfig] at he
    obtain ⟨z, hz, hze⟩ := he
    refine ⟨⟨z, hz.1⟩, hz, ?_⟩
    exact Subtype.ext hze
  · rintro ⟨f, hf, rfl⟩
    change (φ.mapEdgeSet f : G.edgeSet).1 ∈
      incidence G ((D.image φ : Finset V) : Set V)
    rw [Finset.coe_image, incidence_image_permConfig]
    exact ⟨f.1, hf, rfl⟩

/-- Edge-set transport commutes with natural powers of a graph automorphism. -/
theorem mapEdgeSet_pow (φ : G ≃g G) (n : ℕ) :
    (φ ^ n).mapEdgeSet = φ.mapEdgeSet ^ n := by
  induction n with
  | zero =>
      apply Equiv.ext
      intro e
      apply Subtype.ext
      simp [SimpleGraph.Iso.mapEdgeSet_apply, SimpleGraph.Hom.mapEdgeSet]
  | succ n ih =>
      rw [pow_succ, pow_succ, ← ih]
      apply Equiv.ext
      intro e
      apply Subtype.ext
      simp [SimpleGraph.Iso.mapEdgeSet_apply, SimpleGraph.Hom.mapEdgeSet,
        Sym2.map_map]

/-- A fixed anchored certificate together with its `ψ`-translate. -/
def FixedTranslatedPairAt (G : SimpleGraph V) (ψ : G ≃g G)
    (D s : Finset V) (k : ℕ) {a b : V} (hab : G.Adj a b) :
    Set (G.edgeSet → Bool) :=
  FixedAnchoredBlockAt G D s k hab ∩
    FixedAnchoredBlockAt G (D.image ψ) (s.image ψ) k (ψ.toHom.map_adj hab)

/-- The pair event translated by the inverse `j`-th power of `φ`. -/
def TranslatedFixedTranslatedPairAt (G : SimpleGraph V) (φ ψ : G ≃g G) (j : ℕ)
    (D s : Finset V) (k : ℕ) {a b : V} (hab : G.Adj a b) :
    Set (G.edgeSet → Bool) :=
  TranslatedFixedAnchoredBlockAt G φ j D s k hab ∩
    TranslatedFixedAnchoredBlockAt G φ j (D.image ψ) (s.image ψ) k
      (ψ.toHom.map_adj hab)

/-- An orbit visit to the pair event is exactly a pair of certificates at the
corresponding common inverse-power translate. -/
theorem fixedTranslatedPairAt_of_iterate_permConfig_mem
    (φ ψ : G ≃g G) (ω : G.edgeSet → Bool) (D s : Finset V) (k : ℕ)
    {a b : V} (hab : G.Adj a b) (j : ℕ)
    (h : (permConfig φ)^[j] ω ∈ FixedTranslatedPairAt G ψ D s k hab) :
    ω ∈ TranslatedFixedTranslatedPairAt G φ ψ j D s k hab := by
  exact ⟨fixedAnchoredBlockAt_of_iterate_permConfig_mem φ ω D s k hab j h.1,
    fixedAnchoredBlockAt_of_iterate_permConfig_mem φ ω
      (D.image ψ) (s.image ψ) k (ψ.toHom.map_adj hab) j h.2⟩

lemma measurableSet_fixedTranslatedPairAt [Countable V]
    (G : SimpleGraph V) (ψ : G ≃g G) (D s : Finset V) (k : ℕ)
    {a b : V} (hab : G.Adj a b) :
    MeasurableSet (FixedTranslatedPairAt G ψ D s k hab) :=
  (measurableSet_fixedAnchoredBlockAt G D s k hab).inter
    (measurableSet_fixedAnchoredBlockAt G (D.image ψ) (s.image ψ) k
      (ψ.toHom.map_adj hab))

/-- The pair of certificates is increasing. -/
theorem isUpperSet_fixedTranslatedPairAt (G : SimpleGraph V) (ψ : G ≃g G)
    (D s : Finset V) (k : ℕ) {a b : V} (hab : G.Adj a b) :
    IsUpperSet (FixedTranslatedPairAt G ψ D s k hab) := by
  intro ω η hωη hω
  exact ⟨isUpperSet_fixedAnchoredBlockAt G D s k hab hωη hω.1,
    isUpperSet_fixedAnchoredBlockAt G (D.image ψ) (s.image ψ) k
      (ψ.toHom.map_adj hab) hωη hω.2⟩

/-- Edge transport commutes with taking inverse graph automorphisms. -/
theorem mapEdgeSet_symm (φ : G ≃g G) :
    φ.symm.mapEdgeSet = φ.mapEdgeSet.symm := rfl

/-- Translation invariance gives the exact marginal mass of a transported fixed
anchored certificate, independently of any separation hypothesis. -/
theorem measure_fixedAnchoredBlockAt_image_permConfig [Countable V]
    (G : SimpleGraph V) (p : unitInterval) (φ : G ≃g G)
    (D s : Finset V) (k : ℕ) {a b : V} (hab : G.Adj a b) :
    percolation G p
      (FixedAnchoredBlockAt G (D.image φ) (s.image φ) k (φ.toHom.map_adj hab)) =
    percolation G p (FixedAnchoredBlockAt G D s k hab) := by
  let A := FixedAnchoredBlockAt G D s k hab
  let B := FixedAnchoredBlockAt G (D.image φ) (s.image φ) k (φ.toHom.map_adj hab)
  have hBmeas : MeasurableSet B :=
    measurableSet_fixedAnchoredBlockAt G (D.image φ) (s.image φ) k
      (φ.toHom.map_adj hab)
  have hpre : permConfig φ ⁻¹' B = A := by
    ext ω
    exact fixedAnchoredBlockAt_image_permConfig_iff φ ω D s k hab
  calc
    percolation G p B = percolation G p (permConfig φ ⁻¹' B) :=
      ((measurePreserving_permConfig_percolation (G := G) p φ).measure_preimage
        hBmeas.nullMeasurableSet).symm
    _ = percolation G p A := congrArg (percolation G p) hpre

/-- Disjoint incidence supports give exact independence of the two finite near
fields, including their attachments.  This does not factor the two infinite
arms or the full pair event. -/
theorem measure_nearAnchoredPairAt_eq_mul [Countable V]
    (G : SimpleGraph V) (p : unitInterval) (ψ : G ≃g G)
    (D s : Finset V) (k : ℕ) {a b : V} (hab : G.Adj a b) (ha : a ∈ D)
    (hdisj : Disjoint (incidenceCoordinates G (D : Set V))
      (incidenceCoordinates G ((D.image ψ : Finset V) : Set V))) :
    percolation G p
      (NearAnchoredBlockAt G D s k hab ∩
        NearAnchoredBlockAt G (D.image ψ) (s.image ψ) k (ψ.toHom.map_adj hab)) =
    percolation G p (NearAnchoredBlockAt G D s k hab) *
      percolation G p (NearAnchoredBlockAt G (D.image ψ) (s.image ψ) k
        (ψ.toHom.map_adj hab)) := by
  exact measure_inter_eq_mul_of_dependsOn
    (measurableSet_nearAnchoredBlockAt G D s k hab)
    (measurableSet_nearAnchoredBlockAt G (D.image ψ) (s.image ψ) k
      (ψ.toHom.map_adj hab))
    (dependsOn_nearAnchoredBlockAt (G := G) ha)
    (dependsOn_nearAnchoredBlockAt (G := G) (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
    hdisj p

/-- Edge transport of inverse powers agrees with the square-grid bond
translation used by the wandering theorem. -/
theorem mapEdgeSet_inverseTranslation_pow (v : FK.PlaneTopology.GridFrontier.GridV)
    (r : ℕ) :
    ((FK.BernoulliShift.SquareGrid.gridTranslationIso v).symm ^ r).mapEdgeSet =
      (FK.BernoulliShift.SquareGrid.edgeTranslation v).symm ^ r := by
  rw [mapEdgeSet_pow, mapEdgeSet_symm]
  rfl

namespace SquareGrid

local instance : DecidableEq FK.PlaneTopology.GridFrontier.GridV :=
  fun a b => Classical.propDecidable (a = b)

open FK.PlaneTopology.GridFrontier
open FK.BernoulliShift.SquareGrid
open FK.OrdinaryWideCrossingSymmetry

/-- Ordinary-product FKG gives a positive lower bound for two anchored
certificates.  This is positive association, not an independence identity. -/
theorem mul_self_le_measure_fixedTranslatedPairAt
    (p : unitInterval) (ψ : gridGraph ≃g gridGraph)
    (D s : Finset GridV) (k : ℕ) {a b : GridV} (hab : gridGraph.Adj a b)
    (hpos : 0 < percolation gridGraph p (FixedAnchoredBlockAt gridGraph D s k hab)) :
    percolation gridGraph p (FixedAnchoredBlockAt gridGraph D s k hab) *
        percolation gridGraph p (FixedAnchoredBlockAt gridGraph D s k hab) ≤
      percolation gridGraph p (FixedTranslatedPairAt gridGraph ψ D s k hab) ∧
    0 < percolation gridGraph p (FixedTranslatedPairAt gridGraph ψ D s k hab) := by
  let A := FixedAnchoredBlockAt gridGraph D s k hab
  let B := FixedAnchoredBlockAt gridGraph (D.image ψ) (s.image ψ) k
    (ψ.toHom.map_adj hab)
  have hBmass : percolation gridGraph p B = percolation gridGraph p A := by
    dsimp only [A, B]
    exact measure_fixedAnchoredBlockAt_image_permConfig gridGraph p ψ D s k hab
  have hfkg : percolation gridGraph p A * percolation gridGraph p B ≤
      percolation gridGraph p (FixedTranslatedPairAt gridGraph ψ D s k hab) := by
    simpa only [A, B, FixedTranslatedPairAt] using
      (mul_le_inter_percolation p
        (measurableSet_fixedAnchoredBlockAt gridGraph D s k hab)
        (isUpperSet_fixedAnchoredBlockAt gridGraph D s k hab)
        (measurableSet_fixedAnchoredBlockAt gridGraph (D.image ψ) (s.image ψ) k
          (ψ.toHom.map_adj hab))
        (isUpperSet_fixedAnchoredBlockAt gridGraph (D.image ψ) (s.image ψ) k
          (ψ.toHom.map_adj hab)))
  rw [hBmass] at hfkg
  exact ⟨hfkg, (ENNReal.mul_pos (ne_of_gt hpos) (ne_of_gt hpos)).trans_le hfkg⟩

/-- Every finite incidence support has an arbitrarily remote inverse-power
translate under a nonzero grid translation. -/
theorem exists_inverseTranslation_separating_incidenceCoordinates
    {v : GridV} (hv : v ≠ 0) (D : Finset GridV) :
    ∃ r : ℕ,
      Disjoint (incidenceCoordinates gridGraph (D : Set GridV))
        (incidenceCoordinates gridGraph
          ((D.image ((gridTranslationIso v).symm ^ r) : Finset GridV) : Set GridV)) := by
  let hfin := finite_incidenceCoordinates (G := gridGraph) D.finite_toSet
  let S : Finset gridGraph.edgeSet := hfin.toFinset
  obtain ⟨r, hr⟩ := wandering_edgeTranslation_of_ne_zero hv S
  refine ⟨r, ?_⟩
  rw [incidenceCoordinates_image_permConfig (G := gridGraph)
    ((gridTranslationIso v).symm ^ r) D]
  refine Set.disjoint_left.mpr ?_
  intro e he himage
  obtain ⟨f, hf, rfl⟩ := himage
  have heS : ((gridTranslationIso v).symm ^ r).mapEdgeSet f ∈ S :=
    hfin.mem_toFinset.mpr he
  have hfS : f ∈ S := hfin.mem_toFinset.mpr hf
  have himg : ((gridTranslationIso v).symm ^ r).mapEdgeSet f ∈
      S.image ((edgeTranslation v).symm ^ r) := by
    rw [← mapEdgeSet_inverseTranslation_pow]
    exact Finset.mem_image.mpr ⟨f, hfS, rfl⟩
  apply Finset.disjoint_left.mp hr heS
  convert himg using 1
  ext
  simp

/-- A positive fixed anchored seed has a remote translate whose finite
incidence support is disjoint, and the simultaneous pair has positive upper
translation frequency bounded below by the square of the seed mass.

Only the finite supports are separated.  The two infinite arms may overlap. -/
theorem exists_separated_pair_positiveUpperFrequency
    (p : unitInterval) {v : GridV} (hv : v ≠ 0)
    (D s : Finset GridV) (k : ℕ) {a b : GridV} (hab : gridGraph.Adj a b)
    (hpos : 0 < percolation gridGraph p (FixedAnchoredBlockAt gridGraph D s k hab)) :
    ∃ r : ℕ,
      Disjoint (incidenceCoordinates gridGraph (D : Set GridV))
          (incidenceCoordinates gridGraph
            ((D.image ((gridTranslationIso v).symm ^ r) : Finset GridV) : Set GridV)) ∧
      0 < percolation gridGraph p
          (FixedTranslatedPairAt gridGraph ((gridTranslationIso v).symm ^ r) D s k hab) ∧
      ∀ᵐ ω ∂(percolation gridGraph p),
        percolation gridGraph p (FixedAnchoredBlockAt gridGraph D s k hab) *
            percolation gridGraph p (FixedAnchoredBlockAt gridGraph D s k hab) ≤
          OrbitUpperFrequency (permConfig (gridTranslationIso v))
            (FixedTranslatedPairAt gridGraph ((gridTranslationIso v).symm ^ r)
              D s k hab) ω := by
  obtain ⟨r, hsep⟩ := exists_inverseTranslation_separating_incidenceCoordinates hv D
  let ψ := (gridTranslationIso v).symm ^ r
  let A := FixedAnchoredBlockAt gridGraph D s k hab
  let P := FixedTranslatedPairAt gridGraph ψ D s k hab
  obtain ⟨hmul, hPpos⟩ := mul_self_le_measure_fixedTranslatedPairAt p ψ D s k hab hpos
  have hmean := ae_measure_le_orbitUpperFrequency_of_ergodic
    (measurePreserving_permConfig_percolation p (gridTranslationIso v))
    (ergodic_translation_percolation p hv)
    (measurableSet_fixedTranslatedPairAt gridGraph ψ D s k hab)
  refine ⟨r, hsep, hPpos, ?_⟩
  filter_upwards [hmean] with ω hω
  exact hmul.trans hω


/-- Above the ordinary square-grid threshold, the separated-pair upper
frequency theorem is nonvacuous for a deterministic finite-scale seed. -/
theorem exists_separated_pair_positiveUpperFrequency_percolation
    (p : unitInterval)
    (hp : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (s U : ℕ → Finset GridV) (hs : Monotone s) (hscovers : ∀ x, ∃ n, x ∈ s n)
    (hU : Monotone U) (hUcovers : ∀ x, ∃ n, x ∈ U n) (k : ℕ)
    (v : GridV) (hv : v ≠ 0) :
    ∃ n : ℕ, ∃ D : Finset GridV, ∃ a : GridV, ∃ b : GridV,
      ∃ hab : gridGraph.Adj a b, ∃ r : ℕ,
        D ⊆ U n ∧ a ∈ D ∧ b ∉ D ∧
        Disjoint (incidenceCoordinates gridGraph (D : Set GridV))
            (incidenceCoordinates gridGraph
              ((D.image ((gridTranslationIso v).symm ^ r) : Finset GridV) : Set GridV)) ∧
        0 < percolation gridGraph p
            (FixedTranslatedPairAt gridGraph ((gridTranslationIso v).symm ^ r)
              D (s n) k hab) ∧
        ∀ᵐ ω ∂(percolation gridGraph p),
          percolation gridGraph p (FixedAnchoredBlockAt gridGraph D (s n) k hab) *
              percolation gridGraph p (FixedAnchoredBlockAt gridGraph D (s n) k hab) ≤
            OrbitUpperFrequency (permConfig (gridTranslationIso v))
              (FixedTranslatedPairAt gridGraph ((gridTranslationIso v).symm ^ r)
                D (s n) k hab) ω := by
  obtain ⟨n, D, a, b, hab, hDU, haD, hbD, hpos, _hrec⟩ :=
    FK.AnchoredBlockRecurrence.SquareGrid.exists_recurrent_fixedAnchoredBlockAt_percolation
      p hp s U hs hscovers hU hUcovers k v hv
  obtain ⟨r, hsep, hPpos, hfreq⟩ :=
    exists_separated_pair_positiveUpperFrequency p hv D (s n) k hab hpos
  exact ⟨n, D, a, b, hab, r, hDU, haD, hbD, hsep, hPpos, hfreq⟩

end SquareGrid

end

end FK.AnchoredBlockSeparatedPairs

#print axioms FK.AnchoredBlockSeparatedPairs.FixedTranslatedPairAt
#print axioms FK.AnchoredBlockSeparatedPairs.TranslatedFixedTranslatedPairAt
#print axioms FK.AnchoredBlockSeparatedPairs.incidenceCoordinates_image_permConfig
#print axioms FK.AnchoredBlockSeparatedPairs.fixedTranslatedPairAt_of_iterate_permConfig_mem
#print axioms FK.AnchoredBlockSeparatedPairs.measure_nearAnchoredPairAt_eq_mul
#print axioms FK.AnchoredBlockSeparatedPairs.SquareGrid.mul_self_le_measure_fixedTranslatedPairAt
#print axioms FK.AnchoredBlockSeparatedPairs.SquareGrid.exists_inverseTranslation_separating_incidenceCoordinates
#print axioms FK.AnchoredBlockSeparatedPairs.SquareGrid.exists_separated_pair_positiveUpperFrequency
#print axioms FK.AnchoredBlockSeparatedPairs.SquareGrid.exists_separated_pair_positiveUpperFrequency_percolation
