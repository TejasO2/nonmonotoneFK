import FK.ExplicitPeierls
import FK.WideCrossingSymmetry

/-!
# A uniform two-point estimate in the ordinary supercritical phase

For an ordinary Bernoulli law with at most one infinite open cluster, FKG
bounds the connection probability of two vertices below by the product of
their rooted infinite-cluster probabilities. On the square lattice every
root has the same percolation probability, by explicit lattice translations.
Consequently the lower bound is independent of the distance between the two
vertices.

The final numerical corollary uses only the already verified outgoing-block
comparison at `ExplicitPeierls.explicitBondRate`. It does not identify the
critical parameter, prove Harris' theorem, or assert a bound at `1/2`.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.OrdinaryTwoPoint

open FK.PlaneTopology.GridFrontier
open FK.InfiniteVolume.ConventionGeometry
open FK.InfiniteVolume.ConventionTransport
open FK.Configuration
open FK.BurtonKeane.Automorphism
open FK.BernoulliShift.SquareGrid
open FK.OrdinaryWideCrossingSymmetry
open FK.OrdinaryExactOne

noncomputable section

/-- The event that the open cluster rooted at `x` is infinite. -/
def InfiniteAt {V : Type*} (G : SimpleGraph V) (x : V) :
    Set (G.edgeSet → Bool) :=
  {ω | {z | OpenConnected G ω Set.univ x z}.Infinite}

/-- The event that two vertices are joined by an open path. -/
def ConnectionEvent {V : Type*} (G : SimpleGraph V) (x y : V) :
    Set (G.edgeSet → Bool) :=
  {ω | OpenConnected G ω Set.univ x y}

/-- Every root in the finite set has an infinite open cluster. -/
def JointInfinite {V : Type*} (G : SimpleGraph V) (s : Finset V) :
    Set (G.edgeSet → Bool) :=
  {ω | ∀ x ∈ s, ω ∈ InfiniteAt G x}

/-- Every pair of roots in the finite set is openly connected. -/
def PairwiseConnected {V : Type*} (G : SimpleGraph V) (s : Finset V) :
    Set (G.edgeSet → Bool) :=
  {ω | ∀ x ∈ s, ∀ y ∈ s, OpenConnected G ω Set.univ x y}

lemma mem_infiniteAt {V : Type*} {G : SimpleGraph V} {x : V}
    {ω : G.edgeSet → Bool} :
    ω ∈ InfiniteAt G x ↔ {z | OpenConnected G ω Set.univ x z}.Infinite :=
  Iff.rfl

lemma measurableSet_infiniteAt {V : Type*} [Countable V]
    (G : SimpleGraph V) (x : V) : MeasurableSet (InfiniteAt G x) :=
  FK.BurtonKeane.Automorphism.measurableSet_rootedInfiniteCluster x

lemma isUpperSet_infiniteAt {V : Type*} (G : SimpleGraph V) (x : V) :
    IsUpperSet (InfiniteAt G x) :=
  isUpperSet_infiniteOpenCluster x

lemma measurableSet_connectionEvent {V : Type*} [Countable V]
    (G : SimpleGraph V) (x y : V) : MeasurableSet (ConnectionEvent G x y) :=
  measurableSet_openConnected (G := G) Set.univ x y

lemma measurableSet_jointInfinite {V : Type*} [Countable V]
    (G : SimpleGraph V) (s : Finset V) : MeasurableSet (JointInfinite G s) := by
  have heq : JointInfinite G s = ⋂ x ∈ s, InfiniteAt G x := by
    ext ω
    simp [JointInfinite]
  rw [heq]
  exact Finset.measurableSet_biInter s fun x _ => measurableSet_infiniteAt G x

lemma isUpperSet_jointInfinite {V : Type*} (G : SimpleGraph V) (s : Finset V) :
    IsUpperSet (JointInfinite G s) := by
  intro ω η hωη hω x hx
  exact isUpperSet_infiniteAt G x hωη (hω x hx)

lemma measurableSet_pairwiseConnected {V : Type*} [Countable V]
    (G : SimpleGraph V) (s : Finset V) : MeasurableSet (PairwiseConnected G s) := by
  have heq : PairwiseConnected G s = ⋂ x ∈ s, ⋂ y ∈ s, ConnectionEvent G x y := by
    ext ω
    simp [PairwiseConnected, ConnectionEvent]
  rw [heq]
  exact Finset.measurableSet_biInter s fun x _ =>
    Finset.measurableSet_biInter s fun y _ => measurableSet_connectionEvent G x y

/-- **FKG plus uniqueness gives a two-point lower bound.**

No independence of the two rooted-arm events is assumed: their intersection
is controlled by positive association. On that intersection uniqueness makes
the two infinite clusters coincide, and hence connects their roots. -/
theorem mul_percolationProb_le_connection (p : unitInterval) (x y : GridV)
    (hunique : ∀ᵐ ω ∂(percolation gridGraph p), GlobalAtMostOne gridGraph ω) :
    percolationProb gridGraph x p * percolationProb gridGraph y p ≤
      percolation gridGraph p (ConnectionEvent gridGraph x y) := by
  rw [percolationProb_eq (G := gridGraph) (o := x),
    percolationProb_eq (G := gridGraph) (o := y)]
  have hFKG :
      (percolation gridGraph p) (InfiniteAt gridGraph x) *
          (percolation gridGraph p) (InfiniteAt gridGraph y) ≤
        (percolation gridGraph p)
          (InfiniteAt gridGraph x ∩ InfiniteAt gridGraph y) :=
    mul_le_inter_percolation p
      (measurableSet_infiniteAt gridGraph x) (isUpperSet_infiniteAt gridGraph x)
      (measurableSet_infiniteAt gridGraph y) (isUpperSet_infiniteAt gridGraph y)
  have hsub : ∀ᵐ ω ∂(percolation gridGraph p),
      ω ∈ InfiniteAt gridGraph x ∩ InfiniteAt gridGraph y →
        ω ∈ ConnectionEvent gridGraph x y := by
    filter_upwards [hunique] with ω hω hωxy
    exact hω x y hωxy.1 hωxy.2
  exact hFKG.trans (measure_mono_ae hsub)

/-- A graph automorphism preserves every rooted percolation probability of a
constant-rate Bernoulli product. -/
theorem percolationProb_map_iso {V : Type*} [Countable V]
    (G : SimpleGraph V) (p : unitInterval) (φ : G ≃g G) (x : V) :
    percolationProb G (φ x) p = percolationProb G x p := by
  rw [percolationProb_eq (G := G) (o := φ x),
    percolationProb_eq (G := G) (o := x)]
  have hmeasure :=
    (measurePreserving_permConfig_percolation (G := G) p φ).measure_preimage
      (measurableSet_infiniteAt G (φ x)).nullMeasurableSet
  change (percolation G p) (InfiniteAt G (φ x)) =
    (percolation G p) (InfiniteAt G x)
  calc
    (percolation G p) (InfiniteAt G (φ x)) =
        (percolation G p) (permConfig φ ⁻¹' InfiniteAt G (φ x)) := hmeasure.symm
    _ = (percolation G p) (InfiniteAt G x) := by
      congr 1
      ext ω
      exact infiniteClusterAt_permConfig_iff φ ω x

/-- Exact translation invariance of the square-lattice rooted arm mass. -/
theorem percolationProb_translate (p : unitInterval) (a x : GridV) :
    percolationProb gridGraph (a + x) p = percolationProb gridGraph x p := by
  simpa only [gridTranslationIso_apply] using
    percolationProb_map_iso gridGraph p (gridTranslationIso a) x

/-- Every square-lattice root has the same arm mass as the distinguished
origin used by the outgoing-block coupling. -/
theorem percolationProb_eq_origin (p : unitInterval) (x : GridV) :
    percolationProb gridGraph x p =
      percolationProb gridGraph FK.SquareLatticeStar.origin p := by
  have h := percolationProb_translate p x FK.SquareLatticeStar.origin
  have hx : x + FK.SquareLatticeStar.origin = x := by
    apply Prod.ext <;> simp [FK.SquareLatticeStar.origin]
  rwa [hx] at h

/-- **Distance-free square-grid two-point bound.** -/
theorem origin_mul_origin_le_connection (p : unitInterval) (x y : GridV)
    (hunique : ∀ᵐ ω ∂(percolation gridGraph p), GlobalAtMostOne gridGraph ω) :
    percolationProb gridGraph FK.SquareLatticeStar.origin p *
        percolationProb gridGraph FK.SquareLatticeStar.origin p ≤
      percolation gridGraph p (ConnectionEvent gridGraph x y) := by
  calc
    percolationProb gridGraph FK.SquareLatticeStar.origin p *
        percolationProb gridGraph FK.SquareLatticeStar.origin p =
      percolationProb gridGraph x p * percolationProb gridGraph y p :=
        congrArg₂ (· * ·) (percolationProb_eq_origin p x).symm
          (percolationProb_eq_origin p y).symm
    _ ≤ _ := mul_percolationProb_le_connection p x y hunique

/-- Above the repository's actual root threshold, uniqueness is supplied by
Burton--Keane, so the distance-free bound is unconditional. -/
theorem origin_mul_origin_le_connection_of_criticalProb_lt
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (x y : GridV) :
    percolationProb gridGraph FK.SquareLatticeStar.origin p *
        percolationProb gridGraph FK.SquareLatticeStar.origin p ≤
      percolation gridGraph p (ConnectionEvent gridGraph x y) :=
  origin_mul_origin_le_connection p x y
    ((ae_globalExactlyOne_of_criticalProb_lt p hp0 hp1 hpc).mono
      fun _ hω => hω.2)

/-- **Finite-family FKG induction.**  The product of the rooted arm masses is
a lower bound for the probability that all those roots have infinite open
clusters.  No disjoint supports or independence of the arm events is used. -/
theorem prod_percolationProb_le_jointInfinite (p : unitInterval) (s : Finset GridV) :
    (∏ x ∈ s, percolationProb gridGraph x p) ≤
      percolation gridGraph p (JointInfinite gridGraph s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [JointInfinite]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      calc
        percolationProb gridGraph a p * (∏ x ∈ s, percolationProb gridGraph x p) ≤
            percolation gridGraph p (InfiniteAt gridGraph a) *
              percolation gridGraph p (JointInfinite gridGraph s) := by
          have haθ : percolationProb gridGraph a p =
              percolation gridGraph p (InfiniteAt gridGraph a) := by
            simpa only [InfiniteAt] using
              (percolationProb_eq (G := gridGraph) (o := a) p)
          rw [haθ]
          exact mul_le_mul le_rfl ih bot_le bot_le
        _ ≤ percolation gridGraph p
              (InfiniteAt gridGraph a ∩ JointInfinite gridGraph s) :=
          mul_le_inter_percolation p
            (measurableSet_infiniteAt gridGraph a) (isUpperSet_infiniteAt gridGraph a)
            (measurableSet_jointInfinite gridGraph s) (isUpperSet_jointInfinite gridGraph s)
        _ = percolation gridGraph p (JointInfinite gridGraph (insert a s)) := by
          congr 1
          ext ω
          simp [JointInfinite]

/-- At almost every configuration with at most one infinite cluster, joint
infinitude of a finite family forces all its pairs to be connected. -/
theorem jointInfinite_le_pairwiseConnected (p : unitInterval) (s : Finset GridV)
    (hunique : ∀ᵐ ω ∂(percolation gridGraph p), GlobalAtMostOne gridGraph ω) :
    percolation gridGraph p (JointInfinite gridGraph s) ≤
      percolation gridGraph p (PairwiseConnected gridGraph s) := by
  apply measure_mono_ae
  filter_upwards [hunique] with ω hω hωs x hx y hy
  exact hω x y (hωs x hx) (hωs y hy)

/-- Product-arm lower bound for a genuine finite-family cluster collision. -/
theorem prod_percolationProb_le_pairwiseConnected (p : unitInterval)
    (s : Finset GridV)
    (hunique : ∀ᵐ ω ∂(percolation gridGraph p), GlobalAtMostOne gridGraph ω) :
    (∏ x ∈ s, percolationProb gridGraph x p) ≤
      percolation gridGraph p (PairwiseConnected gridGraph s) :=
  (prod_percolationProb_le_jointInfinite p s).trans
    (jointInfinite_le_pairwiseConnected p s hunique)

/-- Translation makes the finite-family lower bound depend only on the number
of roots, not on their locations or mutual distances. -/
theorem origin_pow_card_le_pairwiseConnected (p : unitInterval)
    (s : Finset GridV)
    (hunique : ∀ᵐ ω ∂(percolation gridGraph p), GlobalAtMostOne gridGraph ω) :
    percolationProb gridGraph FK.SquareLatticeStar.origin p ^ s.card ≤
      percolation gridGraph p (PairwiseConnected gridGraph s) := by
  calc
    percolationProb gridGraph FK.SquareLatticeStar.origin p ^ s.card =
        ∏ x ∈ s, percolationProb gridGraph x p := by
      symm
      calc
        (∏ x ∈ s, percolationProb gridGraph x p) =
            ∏ _x ∈ s, percolationProb gridGraph FK.SquareLatticeStar.origin p :=
          Finset.prod_congr rfl fun x _ => percolationProb_eq_origin p x
        _ = _ := by simp
    _ ≤ _ := prod_percolationProb_le_pairwiseConnected p s hunique

/-- The finite-family collision bound is unconditional above the actual
square-lattice root threshold. -/
theorem origin_pow_card_le_pairwiseConnected_of_criticalProb_lt
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hpc : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (s : Finset GridV) :
    percolationProb gridGraph FK.SquareLatticeStar.origin p ^ s.card ≤
      percolation gridGraph p (PairwiseConnected gridGraph s) :=
  origin_pow_card_le_pairwiseConnected p s
    ((ae_globalExactlyOne_of_criticalProb_lt p hp0 hp1 hpc).mono
      fun _ hω => hω.2)

/-- An explicit positive constant, independent of `x` and `y`, lower bounds
ordinary open connection at the verified outgoing-block supercritical rate. -/
theorem explicit_twoPoint_lower (x y : GridV) :
    ENNReal.ofReal (564911 / 608400) * ENNReal.ofReal (564911 / 608400) ≤
      percolation gridGraph FK.ExplicitPeierls.explicitBondRate
        (ConnectionEvent gridGraph x y) := by
  have hunique : ∀ᵐ ω ∂(percolation gridGraph FK.ExplicitPeierls.explicitBondRate),
      GlobalAtMostOne gridGraph ω :=
    FK.ExplicitPeierls.ae_explicitBondRate_globalExactlyOne.mono fun _ hω => hω.2
  exact (mul_le_mul FK.ExplicitPeierls.explicit_bond_percolationProb_lower
    FK.ExplicitPeierls.explicit_bond_percolationProb_lower bot_le bot_le).trans
      (origin_mul_origin_le_connection FK.ExplicitPeierls.explicitBondRate x y hunique)

/-- In particular, every pair of vertices has strictly positive connection
probability at that single fixed rate. -/
theorem explicit_connection_pos (x y : GridV) :
    0 < percolation gridGraph FK.ExplicitPeierls.explicitBondRate
      (ConnectionEvent gridGraph x y) := by
  apply (show 0 < ENNReal.ofReal (564911 / 608400) *
      ENNReal.ofReal (564911 / 608400) by
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne').trans_le
  exact explicit_twoPoint_lower x y

/-- The explicit outgoing-block estimate also controls the collision of an
arbitrary finite family of open clusters, with exponent exactly its size. -/
theorem explicit_familyCollision_lower (s : Finset GridV) :
    ENNReal.ofReal (564911 / 608400) ^ s.card ≤
      percolation gridGraph FK.ExplicitPeierls.explicitBondRate
        (PairwiseConnected gridGraph s) := by
  have hunique : ∀ᵐ ω ∂(percolation gridGraph FK.ExplicitPeierls.explicitBondRate),
      GlobalAtMostOne gridGraph ω :=
    FK.ExplicitPeierls.ae_explicitBondRate_globalExactlyOne.mono fun _ hω => hω.2
  exact (pow_le_pow_left₀ bot_le
    FK.ExplicitPeierls.explicit_bond_percolationProb_lower s.card).trans
      (origin_pow_card_le_pairwiseConnected FK.ExplicitPeierls.explicitBondRate s hunique)

end

end FK.OrdinaryTwoPoint

#check @FK.OrdinaryTwoPoint.mul_percolationProb_le_connection
#check @FK.OrdinaryTwoPoint.percolationProb_map_iso
#check @FK.OrdinaryTwoPoint.origin_mul_origin_le_connection_of_criticalProb_lt
#check @FK.OrdinaryTwoPoint.explicit_twoPoint_lower
#check @FK.OrdinaryTwoPoint.explicit_connection_pos
#check @FK.OrdinaryTwoPoint.prod_percolationProb_le_jointInfinite
#check @FK.OrdinaryTwoPoint.origin_pow_card_le_pairwiseConnected_of_criticalProb_lt
#check @FK.OrdinaryTwoPoint.explicit_familyCollision_lower

#print axioms FK.OrdinaryTwoPoint.mul_percolationProb_le_connection
#print axioms FK.OrdinaryTwoPoint.percolationProb_map_iso
#print axioms FK.OrdinaryTwoPoint.origin_mul_origin_le_connection_of_criticalProb_lt
#print axioms FK.OrdinaryTwoPoint.explicit_twoPoint_lower
#print axioms FK.OrdinaryTwoPoint.explicit_connection_pos
#print axioms FK.OrdinaryTwoPoint.prod_percolationProb_le_jointInfinite
#print axioms FK.OrdinaryTwoPoint.jointInfinite_le_pairwiseConnected
#print axioms FK.OrdinaryTwoPoint.origin_pow_card_le_pairwiseConnected_of_criticalProb_lt
#print axioms FK.OrdinaryTwoPoint.explicit_familyCollision_lower
