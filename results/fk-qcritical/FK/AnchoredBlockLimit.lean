import FK.SupercriticalBlockLimit
import FK.DisjointTrifurcationClumps

/-!
# Anchored supercritical block certificates

A finite connected hull of contacts in one infinite open cluster has an open
attachment to an infinite cluster avoiding every edge incident to the hull.
The last-exit decomposition supplies the attachment. Unlike a certificate
using arbitrary global paths, this one has a fixed finite near-field and an
infinite arm supported on the complementary coordinates.

Along two monotone cofinal vertex exhaustions, these certificates capture
existence of an infinite open cluster exactly. Their masses therefore tend to
one under full-mass existence. For a fixed attachment, Bernoulli independence
gives an exact near-field/exterior-arm product formula.

This is not a side-crossing or RSW estimate, and no cluster uniqueness is used.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators Sym2

namespace FK.AnchoredBlockLimit

open CurvatureVariance.Infra.Percolation
open FK.ClusterCover
open FK.OrdinaryTwoPoint
open FK.InfiniteVolume.ConventionGeometry
open FK.InfiniteVolume.ConventionTransport
open FK.BurtonKeane
open FK.BurtonKeane.BoxTrifurcation
open FK.BurtonKeane.DisjointTrifurcationClumps
open FK.PlaneTopology.GridFrontier
open FK.BurtonKeane.Folner.SquareGrid

noncomputable section

variable {V : Type*} {G : SimpleGraph V}

/-- A finite core carries `k + 1` contacts in `s` and is internally
open-connected. The core itself is the block whose incident edges will later
be forbidden for the exterior arm. -/
def ConnectedContacts (G : SimpleGraph V) (D s : Finset V) (k : ℕ) :
    Set (G.edgeSet → Bool) :=
  {ω | ∃ t : Finset V, t ⊆ s ∧ t.card = k + 1 ∧ t ⊆ D ∧
    PairwiseOpenConnectedOn G ω (D : Set V)}

/-- The avoided open cluster at `b` is infinite. -/
def ExteriorInfiniteAt (G : SimpleGraph V) (D : Finset V) (b : V) :
    Set (G.edgeSet → Bool) :=
  {ω | {z | OpenConnected G ω (Set.univ \ incidence G (D : Set V)) b z}.Infinite}

/-- The near field consists of the connected contacts and one specified open
attachment edge. -/
def NearAnchoredBlockAt (G : SimpleGraph V) (D s : Finset V) (k : ℕ)
    {a b : V} (hab : G.Adj a b) : Set (G.edgeSet → Bool) :=
  ConnectedContacts G D s k ∩ {ω | ω (⟨s(a, b), hab⟩ : G.edgeSet) = true}

/-- A fixed-attachment anchored certificate. -/
def FixedAnchoredBlockAt (G : SimpleGraph V) (D s : Finset V) (k : ℕ)
    {a b : V} (hab : G.Adj a b) : Set (G.edgeSet → Bool) :=
  NearAnchoredBlockAt G D s k hab ∩ ExteriorInfiniteAt G D b

/-- Some boundary attachment joins the finite connected contact core to an
infinite cluster avoiding all edges incident to the core. -/
def AnchoredBlockAt (G : SimpleGraph V) (D s : Finset V) (k : ℕ) :
    Set (G.edgeSet → Bool) :=
  {ω | ∃ a : V, a ∈ D ∧ ∃ b : V, b ∉ D ∧ ∃ hab : G.Adj a b,
    ω ∈ FixedAnchoredBlockAt G D s k hab}

/-- The finite core lies in the ambient block `U`. -/
def AnchoredBlockWithin (G : SimpleGraph V) (s U : Finset V) (k : ℕ) :
    Set (G.edgeSet → Bool) :=
  {ω | ∃ D : Finset V, D ⊆ U ∧ ω ∈ AnchoredBlockAt G D s k}

lemma measurableSet_connectedContacts [Countable V]
    (G : SimpleGraph V) (D s : Finset V) (k : ℕ) :
    MeasurableSet (ConnectedContacts G D s k) := by
  classical
  have heq : ConnectedContacts G D s k =
      ⋃ t : Finset V, if h : t ⊆ s ∧ t.card = k + 1 ∧ t ⊆ D then
        {ω | PairwiseOpenConnectedOn G ω (D : Set V)} else ∅ := by
    ext ω
    simp only [ConnectedContacts, Set.mem_setOf_eq, Set.mem_iUnion,
      Set.mem_ite_empty_right]
    constructor
    · rintro ⟨t, hts, hcard, htD, hconn⟩
      exact ⟨t, by simp [hts, hcard, htD, hconn]⟩
    · rintro ⟨t, ht⟩
      by_cases h : t ⊆ s ∧ t.card = k + 1 ∧ t ⊆ D
      · rw [dif_pos h] at ht
        exact ⟨t, h.1, h.2.1, h.2.2, ht⟩
      · rw [dif_neg h] at ht
        exact False.elim ht
  rw [heq]
  refine MeasurableSet.iUnion fun t => ?_
  by_cases h : t ⊆ s ∧ t.card = k + 1 ∧ t ⊆ D
  · rw [dif_pos h]
    exact measurableSet_pairwiseOpenConnectedOn (D : Set V)
  · rw [dif_neg h]
    exact MeasurableSet.empty

lemma measurableSet_exteriorInfiniteAt [Countable V]
    (G : SimpleGraph V) (D : Finset V) (b : V) :
    MeasurableSet (ExteriorInfiniteAt G D b) := by
  exact measurableSet_infinite_avoid (Set.univ \ incidence G (D : Set V)) b

lemma measurableSet_nearAnchoredBlockAt [Countable V]
    (G : SimpleGraph V) (D s : Finset V) (k : ℕ) {a b : V} (hab : G.Adj a b) :
    MeasurableSet (NearAnchoredBlockAt G D s k hab) := by
  exact (measurableSet_connectedContacts G D s k).inter
    ((measurable_pi_apply (X := fun _ : G.edgeSet => Bool)
      (⟨s(a, b), hab⟩ : G.edgeSet)) (measurableSet_singleton true))

lemma measurableSet_fixedAnchoredBlockAt [Countable V]
    (G : SimpleGraph V) (D s : Finset V) (k : ℕ) {a b : V} (hab : G.Adj a b) :
    MeasurableSet (FixedAnchoredBlockAt G D s k hab) := by
  exact (measurableSet_nearAnchoredBlockAt G D s k hab).inter
    (measurableSet_exteriorInfiniteAt G D b)

lemma measurableSet_anchoredBlockAt [Countable V]
    (G : SimpleGraph V) (D s : Finset V) (k : ℕ) :
    MeasurableSet (AnchoredBlockAt G D s k) := by
  classical
  have heq : AnchoredBlockAt G D s k =
      ⋃ a : V, ⋃ b : V, if h : a ∈ D ∧ b ∉ D ∧ G.Adj a b then
        FixedAnchoredBlockAt G D s k h.2.2 else ∅ := by
    ext ω
    simp only [AnchoredBlockAt, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨a, ha, b, hb, hab, hω⟩
      exact ⟨a, b, by simp [ha, hb, hab, hω]⟩
    · rintro ⟨a, b, hω⟩
      by_cases h : a ∈ D ∧ b ∉ D ∧ G.Adj a b
      · rw [dif_pos h] at hω
        exact ⟨a, h.1, b, h.2.1, h.2.2, hω⟩
      · rw [dif_neg h] at hω
        exact False.elim hω
  rw [heq]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
  by_cases h : a ∈ D ∧ b ∉ D ∧ G.Adj a b
  · rw [dif_pos h]
    exact measurableSet_fixedAnchoredBlockAt G D s k h.2.2
  · rw [dif_neg h]
    exact MeasurableSet.empty

lemma measurableSet_anchoredBlockWithin [Countable V]
    (G : SimpleGraph V) (s U : Finset V) (k : ℕ) :
    MeasurableSet (AnchoredBlockWithin G s U k) := by
  classical
  have heq : AnchoredBlockWithin G s U k =
      ⋃ D : Finset V, if D ⊆ U then AnchoredBlockAt G D s k else ∅ := by
    ext ω
    simp only [AnchoredBlockWithin, Set.mem_setOf_eq, Set.mem_iUnion,
      Set.mem_ite_empty_right]
  rw [heq]
  refine MeasurableSet.iUnion fun D => ?_
  by_cases hDU : D ⊆ U
  · rw [if_pos hDU]
    exact measurableSet_anchoredBlockAt G D s k
  · rw [if_neg hDU]
    exact MeasurableSet.empty

lemma pairwiseOpenConnectedOn_congr_of_incidence {D : Set V} {ω η : G.edgeSet → Bool}
    (h : ∀ e : G.edgeSet, (e : Sym2 V) ∈ incidence G D → ω e = η e) :
    PairwiseOpenConnectedOn G ω D ↔ PairwiseOpenConnectedOn G η D := by
  constructor <;> intro hconn x hx y hy
  · exact (hconn x hx y hy).congr fun e he =>
      h e (internal_subset_incidence G he)
  · exact (hconn x hx y hy).congr fun e he =>
      (h e (internal_subset_incidence G he)).symm

lemma connectedContacts_congr_of_incidence {D s : Finset V} {k : ℕ}
    {ω η : G.edgeSet → Bool}
    (h : ∀ e : G.edgeSet, (e : Sym2 V) ∈ incidence G (D : Set V) → ω e = η e) :
    ω ∈ ConnectedContacts G D s k ↔ η ∈ ConnectedContacts G D s k := by
  have hp := pairwiseOpenConnectedOn_congr_of_incidence (G := G) h
  constructor <;> rintro ⟨t, hts, hcard, htD, hconn⟩
  · exact ⟨t, hts, hcard, htD, hp.mp hconn⟩
  · exact ⟨t, hts, hcard, htD, hp.mpr hconn⟩

lemma exteriorInfiniteAt_congr_of_not_incidence {D : Finset V} {b : V}
    {ω η : G.edgeSet → Bool}
    (h : ∀ e : G.edgeSet, (e : Sym2 V) ∉ incidence G (D : Set V) → ω e = η e) :
    ω ∈ ExteriorInfiniteAt G D b ↔ η ∈ ExteriorInfiniteAt G D b := by
  have hset : {z | OpenConnected G ω (Set.univ \ incidence G (D : Set V)) b z} =
      {z | OpenConnected G η (Set.univ \ incidence G (D : Set V)) b z} := by
    ext z
    constructor <;> intro hz
    · exact hz.congr fun e he => h e he.2
    · exact hz.congr fun e he => (h e he.2).symm
  change {z | OpenConnected G ω (Set.univ \ incidence G (D : Set V)) b z}.Infinite ↔
    {z | OpenConnected G η (Set.univ \ incidence G (D : Set V)) b z}.Infinite
  rw [hset]

/-- The near field depends only on the finite set of coordinates incident to
its core, including the attachment edge. -/
lemma dependsOn_nearAnchoredBlockAt {D s : Finset V} {k : ℕ} {a b : V}
    {hab : G.Adj a b} (ha : a ∈ D) :
    DependsOn (· ∈ NearAnchoredBlockAt G D s k hab)
      (incidenceCoordinates G (D : Set V)) := by
  intro ω η hωη
  apply propext
  have hc := connectedContacts_congr_of_incidence (G := G) (s := s) (k := k)
    (fun e he => hωη e he)
  have hopen : ω (⟨s(a, b), hab⟩ : G.edgeSet) = η (⟨s(a, b), hab⟩ : G.edgeSet) := by
    apply hωη
    exact ⟨hab, a, by simpa using ha, by simp⟩
  change (ω ∈ ConnectedContacts G D s k ∧ ω (⟨s(a, b), hab⟩ : G.edgeSet) = true) ↔
    (η ∈ ConnectedContacts G D s k ∧ η (⟨s(a, b), hab⟩ : G.edgeSet) = true)
  rw [hc, hopen]

/-- The exterior infinite arm depends only on coordinates not incident to the
core. -/
lemma dependsOn_exteriorInfiniteAt {D : Finset V} {b : V} :
    DependsOn (· ∈ ExteriorInfiniteAt G D b)
      {e : G.edgeSet | (e : Sym2 V) ∉ incidence G (D : Set V)} := by
  intro ω η hωη
  apply propext
  exact exteriorInfiniteAt_congr_of_not_incidence (fun e he => hωη e he)

lemma disjoint_incidenceCoordinates_not_incidence (G : SimpleGraph V) (D : Finset V) :
    Disjoint (incidenceCoordinates G (D : Set V))
      {e : G.edgeSet | (e : Sym2 V) ∉ incidence G (D : Set V)} := by
  refine Set.disjoint_left.mpr ?_
  intro e he hnot
  exact hnot he

/-- Exact Bernoulli factorization for each fixed attachment: connected
contacts and the attachment are independent of the incidence-avoiding
infinite arm. -/
theorem measure_fixedAnchoredBlockAt_eq_mul [Countable V]
    (G : SimpleGraph V) (p : unitInterval) (D s : Finset V) (k : ℕ)
    {a b : V} (hab : G.Adj a b) (ha : a ∈ D) :
    percolation G p (FixedAnchoredBlockAt G D s k hab) =
      percolation G p (NearAnchoredBlockAt G D s k hab) *
        percolation G p (ExteriorInfiniteAt G D b) := by
  exact measure_inter_eq_mul_of_dependsOn
    (measurableSet_nearAnchoredBlockAt G D s k hab)
    (measurableSet_exteriorInfiniteAt G D b)
    (dependsOn_nearAnchoredBlockAt (G := G) ha)
    (dependsOn_exteriorInfiniteAt (G := G))
    (disjoint_incidenceCoordinates_not_incidence G D) p

/-- A finite set is eventually contained in a monotone cofinal exhaustion. -/
lemma eventually_subset_of_finite {T : Set V} (hT : T.Finite)
    (U : ℕ → Finset V) (hmono : Monotone U) (hcovers : ∀ x, ∃ n, x ∈ U n) :
    ∀ᶠ n in atTop, T ⊆ (U n : Set V) := by
  have hev : ∀ᶠ n in atTop, ∀ x ∈ hT.toFinset, x ∈ U n := by
    rw [Finset.eventually_all]
    intro x hx
    obtain ⟨N, hN⟩ := hcovers x
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hmono hn hN
  filter_upwards [hev] with n hn x hx
  exact hn x (hT.mem_toFinset.mpr hx)

/-- Every infinite open cluster contains an arbitrarily large finite
internally connected contact core with an open attachment to an infinite arm
avoiding that same core. -/
theorem exists_anchoredBlockAt_of_infiniteAt [G.LocallyFinite]
    {ω : G.edgeSet → Bool} {r : V} (hr : ω ∈ InfiniteAt G r) (k : ℕ) :
    ∃ D t : Finset V, t.card = k + 1 ∧ t ⊆ D ∧
      ∃ a : V, a ∈ D ∧ ∃ b : V, b ∉ D ∧ ∃ hab : G.Adj a b,
        PairwiseOpenConnectedOn G ω (D : Set V) ∧
        ω (⟨s(a, b), hab⟩ : G.edgeSet) = true ∧ ω ∈ ExteriorInfiniteAt G D b := by
  classical
  have hrInf : {z | OpenConnected G ω Set.univ r z}.Infinite := hr
  obtain ⟨t, htC, htcard⟩ := hrInf.exists_subset_card_eq (k + 1)
  have hrS : ∀ x ∈ (t : Set V), OpenConnected G ω Set.univ r x := by
    intro x hx
    exact htC hx
  obtain ⟨D, htD, hrD, hDfin, hDconn⟩ :=
    exists_finite_openConnectedHull t.finite_toSet r hrS
  obtain ⟨z, hzD, hzInf, p, hp⟩ := exists_external_root hDfin hrInf
  obtain ⟨a, haD, q, hq, hqtail⟩ := exists_lastIncidenceSuffix p hp hrD hzD
  cases q with
  | nil =>
      exact False.elim (hzD (by simpa using haD))
  | @cons a b z hab q =>
      rw [isOpenIn_cons] at hq
      have hbD : b ∉ D := by
        apply hqtail b
        exact q.start_mem_support
      have hbz : OpenConnected G ω (Set.univ \ incidence G D) b z := by
        refine ⟨q, isOpenIn_avoidIncidence_of_tail q hq.2 hbD ?_⟩
        intro x hx
        apply hqtail
        simpa using List.mem_of_mem_tail hx
      have hbInf : (clusterAvoid G ω (incidence G D) b).Infinite := by
        apply hzInf.mono
        intro x hx
        change OpenConnected G ω (Set.univ \ incidence G D) z x at hx
        change OpenConnected G ω (Set.univ \ incidence G D) b x
        exact hbz.trans hx
      refine ⟨hDfin.toFinset, t, htcard, ?_, a, ?_, b, ?_, hab, ?_, hq.1.2, ?_⟩
      · intro x hx
        exact hDfin.mem_toFinset.mpr (htD (by exact_mod_cast hx))
      · exact hDfin.mem_toFinset.mpr haD
      · intro hb
        exact hbD (hDfin.mem_toFinset.mp hb)
      · simpa only [Set.Finite.coe_toFinset] using hDconn
      · change (clusterAvoid G ω (incidence G (hDfin.toFinset : Set V)) b).Infinite
        simpa only [Set.Finite.coe_toFinset, clusterAvoid] using hbInf

/-- Infinite-cluster existence gives anchored certificates eventually along
any two independent monotone cofinal vertex exhaustions. -/
theorem eventually_anchoredBlockWithin [G.LocallyFinite]
    {ω : G.edgeSet → Bool} (hω : HasInfiniteCluster G ω)
    (s U : ℕ → Finset V) (hs : Monotone s) (hscovers : ∀ x, ∃ n, x ∈ s n)
    (hU : Monotone U) (hUcovers : ∀ x, ∃ n, x ∈ U n) (k : ℕ) :
    ∀ᶠ n in atTop, ω ∈ AnchoredBlockWithin G (s n) (U n) k := by
  obtain ⟨r, hr⟩ := hω
  rw [clusterAvoid_empty_eq] at hr
  obtain ⟨D, t, htcard, htD, a, haD, b, hbD, hab, hconn, hopen, hinf⟩ :=
    exists_anchoredBlockAt_of_infiniteAt (G := G) (r := r) (ω := ω) hr k
  have hts : ∀ᶠ n in atTop, t ⊆ s n := by
    have h := eventually_subset_of_finite t.finite_toSet s hs hscovers
    filter_upwards [h] with n hn x hx
    exact hn (by exact_mod_cast hx)
  have hDU : ∀ᶠ n in atTop, D ⊆ U n := by
    have h := eventually_subset_of_finite D.finite_toSet U hU hUcovers
    filter_upwards [h] with n hn x hx
    exact hn (by exact_mod_cast hx)
  filter_upwards [hts, hDU] with n htn hDUn
  refine ⟨D, hDUn, a, haD, b, hbD, hab, ?_⟩
  refine ⟨⟨⟨t, htn, htcard, htD, hconn⟩, hopen⟩, hinf⟩

lemma hasInfiniteCluster_of_mem_anchoredBlockWithin
    {s U : Finset V} {k : ℕ} {ω : G.edgeSet → Bool}
    (h : ω ∈ AnchoredBlockWithin G s U k) : HasInfiniteCluster G ω := by
  obtain ⟨D, hDU, a, haD, b, hbD, hab, hnear, hinf⟩ := h
  refine ⟨b, ?_⟩
  rw [clusterAvoid_empty_eq]
  apply hinf.mono
  intro z hz
  exact hz.mono_edges (Set.subset_univ _)

/-- The exhaustion union is exactly existence of an infinite cluster. This
uses no uniqueness, FKG, independence, or local geometry. -/
theorem iUnion_anchoredBlockWithin (G : SimpleGraph V) [G.LocallyFinite]
    (s U : ℕ → Finset V) (hs : Monotone s) (hscovers : ∀ x, ∃ n, x ∈ s n)
    (hU : Monotone U) (hUcovers : ∀ x, ∃ n, x ∈ U n) (k : ℕ) :
    (⋃ n, AnchoredBlockWithin G (s n) (U n) k) = {ω | HasInfiniteCluster G ω} := by
  ext ω
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
    exact hasInfiniteCluster_of_mem_anchoredBlockWithin hn
  · intro h
    obtain ⟨n, hn⟩ :=
      (eventually_anchoredBlockWithin (G := G) (ω := ω)
        h s U hs hscovers hU hUcovers k).exists
    exact Set.mem_iUnion.mpr ⟨n, hn⟩

lemma anchoredBlockWithin_mono {s u U W : Finset V} (hsu : s ⊆ u) (hUW : U ⊆ W)
    (k : ℕ) : AnchoredBlockWithin G s U k ⊆ AnchoredBlockWithin G u W k := by
  rintro ω ⟨D, hDU, a, haD, b, hbD, hab, hnear, hinf⟩
  refine ⟨D, hDU.trans hUW, a, haD, b, hbD, hab, ?_, hinf⟩
  obtain ⟨t, hts, htcard, htD, hconn⟩ := hnear.1
  exact ⟨⟨t, hts.trans hsu, htcard, htD, hconn⟩, hnear.2⟩

open Classical in
/-- The existential certificate is a countable union of its fixed-core,
fixed-attachment versions. -/
lemma anchoredBlockWithin_eq_iUnion_fixed (G : SimpleGraph V)
    (s U : Finset V) (k : ℕ) :
    AnchoredBlockWithin G s U k =
      ⋃ D : Finset V, ⋃ a : V, ⋃ b : V,
        if h : D ⊆ U ∧ a ∈ D ∧ b ∉ D ∧ G.Adj a b then
          FixedAnchoredBlockAt G D s k h.2.2.2 else ∅ := by
  ext ω
  simp only [AnchoredBlockWithin, AnchoredBlockAt, Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨D, hDU, a, haD, b, hbD, hab, hω⟩
    exact ⟨D, a, b, by simp [hDU, haD, hbD, hab, hω]⟩
  · rintro ⟨D, a, b, hω⟩
    by_cases h : D ⊆ U ∧ a ∈ D ∧ b ∉ D ∧ G.Adj a b
    · rw [dif_pos h] at hω
      exact ⟨D, h.1, a, h.2.1, b, h.2.2.1, h.2.2.2, hω⟩
    · rw [dif_neg h] at hω
      exact False.elim hω

/-- Positive mass of an existential certificate selects one fixed core and
attachment of positive mass. No measurability of the union is needed. -/
lemma exists_fixedAnchoredBlockAt_pos_of_pos [Countable V]
    (G : SimpleGraph V) (μ : Measure (G.edgeSet → Bool))
    (s U : Finset V) (k : ℕ) (hpos : 0 < μ (AnchoredBlockWithin G s U k)) :
    ∃ D : Finset V, ∃ a : V, ∃ b : V, ∃ hab : G.Adj a b,
      D ⊆ U ∧ a ∈ D ∧ b ∉ D ∧ 0 < μ (FixedAnchoredBlockAt G D s k hab) := by
  classical
  have hne : μ (⋃ D : Finset V, ⋃ a : V, ⋃ b : V,
      if h : D ⊆ U ∧ a ∈ D ∧ b ∉ D ∧ G.Adj a b then
        FixedAnchoredBlockAt G D s k h.2.2.2 else ∅) ≠ 0 := by
    rw [← anchoredBlockWithin_eq_iUnion_fixed G s U k]
    exact ne_of_gt hpos
  obtain ⟨D, hD⟩ := exists_measure_pos_of_not_measure_iUnion_null hne
  obtain ⟨a, ha⟩ := exists_measure_pos_of_not_measure_iUnion_null hD.ne'
  obtain ⟨b, hb⟩ := exists_measure_pos_of_not_measure_iUnion_null ha.ne'
  by_cases h : D ⊆ U ∧ a ∈ D ∧ b ∉ D ∧ G.Adj a b
  · rw [dif_pos h] at hb
    exact ⟨D, a, b, h.2.2.2, h.1, h.2.1, h.2.2.1, hb⟩
  · rw [dif_neg h] at hb
    simp at hb

/-- Full-mass existence supplies a fixed positive-mass anchored certificate
at some finite scale. -/
theorem exists_fixedAnchoredBlockAt_pos [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (μ : Measure (G.edgeSet → Bool))
    (s U : ℕ → Finset V) (hs : Monotone s) (hscovers : ∀ x, ∃ n, x ∈ s n)
    (hU : Monotone U) (hUcovers : ∀ x, ∃ n, x ∈ U n)
    (k : ℕ) (hfull : μ {ω | HasInfiniteCluster G ω} = 1) :
    ∃ n : ℕ, ∃ D : Finset V, ∃ a : V, ∃ b : V, ∃ hab : G.Adj a b,
      D ⊆ U n ∧ a ∈ D ∧ b ∉ D ∧
        0 < μ (FixedAnchoredBlockAt G D (s n) k hab) := by
  have hne : μ (⋃ n, AnchoredBlockWithin G (s n) (U n) k) ≠ 0 := by
    rw [iUnion_anchoredBlockWithin G s U hs hscovers hU hUcovers k, hfull]
    exact one_ne_zero
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hne
  obtain ⟨D, a, b, hab, hDU, haD, hbD, hfixed⟩ :=
    exists_fixedAnchoredBlockAt_pos_of_pos G μ (s n) (U n) k hn
  exact ⟨n, D, a, b, hab, hDU, haD, hbD, hfixed⟩

/-- Full-mass existence gives anchored-block mass one in the limit. -/
theorem tendsto_measure_anchoredBlockWithin [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (μ : Measure (G.edgeSet → Bool))
    (s U : ℕ → Finset V) (hs : Monotone s) (hscovers : ∀ x, ∃ n, x ∈ s n)
    (hU : Monotone U) (hUcovers : ∀ x, ∃ n, x ∈ U n)
    (k : ℕ) (hfull : μ {ω | HasInfiniteCluster G ω} = 1) :
    Tendsto (fun n => μ (AnchoredBlockWithin G (s n) (U n) k)) atTop (𝓝 1) := by
  have hsets : Monotone (fun n => AnchoredBlockWithin G (s n) (U n) k) :=
    fun _ _ hmn => anchoredBlockWithin_mono (hs hmn) (hU hmn) k
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hsets
  rw [iUnion_anchoredBlockWithin G s U hs hscovers hU hUcovers k, hfull] at ht
  exact ht

/-- Real-valued anchored-block limit. -/
theorem tendsto_measureReal_anchoredBlockWithin [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (μ : Measure (G.edgeSet → Bool))
    (s U : ℕ → Finset V) (hs : Monotone s) (hscovers : ∀ x, ∃ n, x ∈ s n)
    (hU : Monotone U) (hUcovers : ∀ x, ∃ n, x ∈ U n)
    (k : ℕ) (hfull : μ {ω | HasInfiniteCluster G ω} = 1) :
    Tendsto (fun n => μ.real (AnchoredBlockWithin G (s n) (U n) k)) atTop (𝓝 1) := by
  have ht := (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞)).comp
    (tendsto_measure_anchoredBlockWithin G μ s U hs hscovers hU hUcovers k hfull)
  have heq : (ENNReal.toReal ∘ (μ : Set (G.edgeSet → Bool) → ℝ≥0∞) ∘
      (fun n => AnchoredBlockWithin G (s n) (U n) k)) =ᶠ[atTop]
      (fun n => μ.real (AnchoredBlockWithin G (s n) (U n) k)) :=
    Eventually.of_forall (fun _ => rfl)
  simpa only [ENNReal.toReal_one] using ht.congr' heq

/-- Failure of the anchored certificate has real probability tending to
zero. -/
theorem tendsto_measureReal_compl_anchoredBlockWithin [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (μ : Measure (G.edgeSet → Bool))
    [IsProbabilityMeasure μ]
    (s U : ℕ → Finset V) (hs : Monotone s) (hscovers : ∀ x, ∃ n, x ∈ s n)
    (hU : Monotone U) (hUcovers : ∀ x, ∃ n, x ∈ U n)
    (k : ℕ) (hfull : μ {ω | HasInfiniteCluster G ω} = 1) :
    Tendsto (fun n => μ.real (AnchoredBlockWithin G (s n) (U n) k)ᶜ)
      atTop (𝓝 0) := by
  have hlim := tendsto_measureReal_anchoredBlockWithin
    G μ s U hs hscovers hU hUcovers k hfull
  have hcompl (n : ℕ) :
      μ.real (AnchoredBlockWithin G (s n) (U n) k)ᶜ =
        1 - μ.real (AnchoredBlockWithin G (s n) (U n) k) :=
    probReal_compl_eq_one_sub (measurableSet_anchoredBlockWithin G (s n) (U n) k)
  simp_rw [hcompl]
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa using hone.sub hlim

/-- Ordinary Bernoulli supercritical anchored-block limit. -/
theorem tendsto_percolationReal_anchoredBlockWithin_of_criticalProb_lt
    [Countable V] (G : SimpleGraph V) [G.LocallyFinite] (o : V) (p : unitInterval)
    (hp : criticalProb G o < (p : ℝ))
    (s U : ℕ → Finset V) (hs : Monotone s) (hscovers : ∀ x, ∃ n, x ∈ s n)
    (hU : Monotone U) (hUcovers : ∀ x, ∃ n, x ∈ U n) (k : ℕ) :
    Tendsto (fun n => (percolation G p).real
      (AnchoredBlockWithin G (s n) (U n) k)) atTop (𝓝 1) :=
  tendsto_measureReal_anchoredBlockWithin G (percolation G p) s U
    hs hscovers hU hUcovers k
    (FK.ReferenceBaseline.percolation_hasInfiniteCluster_eq_one_of_criticalProb_lt G o hp)

/-- Above the ordinary threshold, a fixed finite near-field certificate and
its complementary exterior-arm event both have positive probability at some
scale. Their product is exactly the corresponding fixed anchored mass. -/
theorem exists_fixedAnchoredBlockAt_percolation_profile_pos
    [Countable V] (G : SimpleGraph V) [G.LocallyFinite] (o : V) (p : unitInterval)
    (hp : criticalProb G o < (p : ℝ))
    (s U : ℕ → Finset V) (hs : Monotone s) (hscovers : ∀ x, ∃ n, x ∈ s n)
    (hU : Monotone U) (hUcovers : ∀ x, ∃ n, x ∈ U n) (k : ℕ) :
    ∃ n : ℕ, ∃ D : Finset V, ∃ a : V, ∃ b : V, ∃ hab : G.Adj a b,
      D ⊆ U n ∧ a ∈ D ∧ b ∉ D ∧
        0 < percolation G p (NearAnchoredBlockAt G D (s n) k hab) ∧
        0 < percolation G p (ExteriorInfiniteAt G D b) := by
  obtain ⟨n, D, a, b, hab, hDU, haD, hbD, hfixed⟩ :=
    exists_fixedAnchoredBlockAt_pos G (percolation G p) s U
      hs hscovers hU hUcovers k
      (FK.ReferenceBaseline.percolation_hasInfiniteCluster_eq_one_of_criticalProb_lt G o hp)
  have hmul : 0 < percolation G p (NearAnchoredBlockAt G D (s n) k hab) *
      percolation G p (ExteriorInfiniteAt G D b) := by
    rwa [← measure_fixedAnchoredBlockAt_eq_mul G p D (s n) k hab haD]
  have hne := ne_of_gt hmul
  have hnear : 0 < percolation G p (NearAnchoredBlockAt G D (s n) k hab) :=
    pos_iff_ne_zero.mpr (fun hzero => hne (by simp [hzero]))
  have hext : 0 < percolation G p (ExteriorInfiniteAt G D b) :=
    pos_iff_ne_zero.mpr (fun hzero => hne (by simp [hzero]))
  exact ⟨n, D, a, b, hab, hDU, haD, hbD, hnear, hext⟩

/-- Centered-square contact blocks, with an arbitrary monotone cofinal outer
exhaustion, carry anchored certificates with probability tending to one above
the repository's actual ordinary root threshold. -/
theorem tendsto_percolationReal_anchoredBlockWithin_squareWindow
    (p : unitInterval)
    (hp : criticalProb gridGraph FK.SquareLatticeStar.origin < (p : ℝ))
    (U : ℕ → Finset GridV) (hU : Monotone U) (hUcovers : ∀ x, ∃ n, x ∈ U n)
    (k : ℕ) :
    Tendsto (fun n => (percolation gridGraph p).real
      (AnchoredBlockWithin gridGraph (squareWindow n) (U n) k)) atTop (𝓝 1) :=
  tendsto_percolationReal_anchoredBlockWithin_of_criticalProb_lt
    gridGraph FK.SquareLatticeStar.origin p hp squareWindow U
    (fun _ _ hmn => FK.OrdinaryBlockLimit.squareWindow_mono hmn)
    FK.OrdinaryBlockLimit.exists_mem_squareWindow hU hUcovers k

end

end FK.AnchoredBlockLimit

#check @FK.AnchoredBlockLimit.exists_anchoredBlockAt_of_infiniteAt
#check @FK.AnchoredBlockLimit.eventually_anchoredBlockWithin
#check @FK.AnchoredBlockLimit.iUnion_anchoredBlockWithin
#check @FK.AnchoredBlockLimit.tendsto_measure_anchoredBlockWithin
#check @FK.AnchoredBlockLimit.measure_fixedAnchoredBlockAt_eq_mul

#print axioms FK.AnchoredBlockLimit.ConnectedContacts
#print axioms FK.AnchoredBlockLimit.ExteriorInfiniteAt
#print axioms FK.AnchoredBlockLimit.NearAnchoredBlockAt
#print axioms FK.AnchoredBlockLimit.FixedAnchoredBlockAt
#print axioms FK.AnchoredBlockLimit.AnchoredBlockAt
#print axioms FK.AnchoredBlockLimit.AnchoredBlockWithin
#print axioms FK.AnchoredBlockLimit.measurableSet_connectedContacts
#print axioms FK.AnchoredBlockLimit.measurableSet_exteriorInfiniteAt
#print axioms FK.AnchoredBlockLimit.measurableSet_nearAnchoredBlockAt
#print axioms FK.AnchoredBlockLimit.measurableSet_fixedAnchoredBlockAt
#print axioms FK.AnchoredBlockLimit.dependsOn_nearAnchoredBlockAt
#print axioms FK.AnchoredBlockLimit.dependsOn_exteriorInfiniteAt
#print axioms FK.AnchoredBlockLimit.measure_fixedAnchoredBlockAt_eq_mul
#print axioms FK.AnchoredBlockLimit.eventually_subset_of_finite
#print axioms FK.AnchoredBlockLimit.exists_anchoredBlockAt_of_infiniteAt
#print axioms FK.AnchoredBlockLimit.eventually_anchoredBlockWithin
#print axioms FK.AnchoredBlockLimit.iUnion_anchoredBlockWithin
#print axioms FK.AnchoredBlockLimit.tendsto_measure_anchoredBlockWithin

#check @FK.AnchoredBlockLimit.tendsto_measureReal_anchoredBlockWithin
#check @FK.AnchoredBlockLimit.tendsto_measureReal_compl_anchoredBlockWithin
#check @FK.AnchoredBlockLimit.tendsto_percolationReal_anchoredBlockWithin_squareWindow

#print axioms FK.AnchoredBlockLimit.measurableSet_anchoredBlockAt
#print axioms FK.AnchoredBlockLimit.measurableSet_anchoredBlockWithin
#print axioms FK.AnchoredBlockLimit.pairwiseOpenConnectedOn_congr_of_incidence
#print axioms FK.AnchoredBlockLimit.connectedContacts_congr_of_incidence
#print axioms FK.AnchoredBlockLimit.exteriorInfiniteAt_congr_of_not_incidence
#print axioms FK.AnchoredBlockLimit.disjoint_incidenceCoordinates_not_incidence
#print axioms FK.AnchoredBlockLimit.hasInfiniteCluster_of_mem_anchoredBlockWithin
#print axioms FK.AnchoredBlockLimit.anchoredBlockWithin_mono
#print axioms FK.AnchoredBlockLimit.tendsto_measureReal_anchoredBlockWithin
#print axioms FK.AnchoredBlockLimit.tendsto_measureReal_compl_anchoredBlockWithin
#print axioms FK.AnchoredBlockLimit.tendsto_percolationReal_anchoredBlockWithin_of_criticalProb_lt
#print axioms FK.AnchoredBlockLimit.tendsto_percolationReal_anchoredBlockWithin_squareWindow

#check @FK.AnchoredBlockLimit.exists_fixedAnchoredBlockAt_percolation_profile_pos

#print axioms FK.AnchoredBlockLimit.anchoredBlockWithin_eq_iUnion_fixed
#print axioms FK.AnchoredBlockLimit.exists_fixedAnchoredBlockAt_pos_of_pos
#print axioms FK.AnchoredBlockLimit.exists_fixedAnchoredBlockAt_pos
#print axioms FK.AnchoredBlockLimit.exists_fixedAnchoredBlockAt_percolation_profile_pos
