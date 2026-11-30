import FK.ForestProjective
import FK.AGTree.Invariant
import FK.SourceAutomorphismInvariance

/-!
# Supercritical free FK on the reduced-word tree has separated clusters

The exact projective free law on `Ultra.G` is the homogeneous Bernoulli
product.  Above its critical rate this module constructs two rooted
forward-survival events in disjoint child subtrees and closes both parent
edges.  Independence gives the intersection positive probability, while the
common-open-ancestor characterization of paths in a tree proves that the two
infinite clusters are distinct.

The conclusion concerns the constructed free source law only.  It does not
assert source uniqueness, an almost-sure cluster count, or a planar theorem.
-/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval Classical BigOperators Topology

noncomputable section

namespace FK.ForestSupercriticalClusters

open Ultra Ultra.V
open CurvatureVariance.Infra.Percolation

/-- A child's forward subtree survives while its parent edge is closed. -/
def isolatedBranch (u : Ultra.V) (a : Ultra.A) (ha : u.Valid a) :
    Set (Ultra.G.edgeSet → Bool) :=
  {ω | ω (Ultra.childE (⟨(u, a), ha⟩ : Ultra.Echild)) = false} ∩
    {ω | Ultra.Cluster ω (u.snoc a ha)}

/-- The infinite forward-cluster event is measurable and uses only the edges
of its own descendant subtree. -/
lemma measurableSet_cluster (u : Ultra.V) :
    MeasurableSet {ω : Ultra.G.edgeSet → Bool | Ultra.Cluster ω u} := by
  rw [Ultra.cluster_eq_iInter]
  exact MeasurableSet.iInter (fun n => Ultra.measurableSet_fwd u n)

lemma dependsOn_cluster (u : Ultra.V) :
    Ultra.DependsOn {ω : Ultra.G.edgeSet → Bool | Ultra.Cluster ω u}
      (Ultra.subE u) := by
  intro ω η hagree
  constructor <;> intro hc n
  · exact (Ultra.fwd_dependsOn u n ω η hagree).1 (hc n)
  · exact (Ultra.fwd_dependsOn u n ω η hagree).2 (hc n)

lemma measurableSet_isolatedBranch (u : Ultra.V) (a : Ultra.A) (ha : u.Valid a) :
    MeasurableSet (isolatedBranch u a ha) := by
  exact (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter
    (measurableSet_cluster _)

/-- The precise support of an isolated branch, including its closed parent
edge. -/
lemma dependsOn_isolatedBranch (u : Ultra.V) (a : Ultra.A) (ha : u.Valid a) :
    Ultra.DependsOn (isolatedBranch u a ha)
      (({Ultra.childE (⟨(u, a), ha⟩ : Ultra.Echild)} : Set Ultra.G.edgeSet) ∪
        Ultra.subE (u.snoc a ha)) := by
  apply Ultra.DependsOn.inter
  · have hclosed : {ω : Ultra.G.edgeSet → Bool |
        ω (Ultra.childE (⟨(u, a), ha⟩ : Ultra.Echild)) = false} =
        {ω : Ultra.G.edgeSet → Bool |
          ω (Ultra.childE (⟨(u, a), ha⟩ : Ultra.Echild)) = true}ᶜ := by
      ext ω
      cases h : ω (Ultra.childE (⟨(u, a), ha⟩ : Ultra.Echild)) <;> simp [h]
    rw [hclosed]
    have h := Ultra.DependsOn.compl
      (Ultra.dependsOn_coord (Ultra.childE (⟨(u, a), ha⟩ : Ultra.Echild)))
    apply h.mono
    intro e he
    exact Set.mem_union_left _ he
  · exact (dependsOn_cluster _).mono Set.subset_union_right

/-- Exact isolated-branch mass for any two-class product law. -/
theorem pr_isolatedBranch (r : Fin 2 → unitInterval)
    (u : Ultra.V) (a : Ultra.A) (ha : u.Valid a) :
    Ultra.pr r (isolatedBranch u a ha) =
      (1 - (r (Ultra.acls a) : ℝ)) *
        Ultra.pr r {ω | Ultra.Cluster ω (u.snoc a ha)} := by
  let e : Ultra.G.edgeSet := Ultra.childE (⟨(u, a), ha⟩ : Ultra.Echild)
  have hclosed : {ω : Ultra.G.edgeSet → Bool | ω e = false} =
      {ω : Ultra.G.edgeSet → Bool | ω e = true}ᶜ := by
    ext ω
    cases h : ω e <;> simp [h]
  have hd : Disjoint ({e} : Set Ultra.G.edgeSet)
      (Ultra.subE (u.snoc a ha)) := by
    rw [Set.disjoint_singleton_left]
    exact Ultra.childE_notMem_subE_snoc ha
  have hm : MeasurableSet {ω : Ultra.G.edgeSet → Bool | ω e = true} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hpr := Ultra.pr_inter r hm.compl (measurableSet_cluster _)
    (Ultra.DependsOn.compl (Ultra.dependsOn_coord e)) (dependsOn_cluster _) hd
  change Ultra.pr r ({ω : Ultra.G.edgeSet → Bool | ω e = false} ∩
    {ω | Ultra.Cluster ω (u.snoc a ha)}) = _
  rw [hclosed, hpr, Ultra.pr_compl_eq _ _ hm, Ultra.pr_coord]
  dsimp [e]
  rw [Ultra.letterOf_childE]

/-- Two isolated branches with different first letters have independent
coordinate support. -/
theorem pr_isolatedBranch_inter (r : Fin 2 → unitInterval)
    (u : Ultra.V) {a b : Ultra.A} (hab : a ≠ b) (ha : u.Valid a) (hb : u.Valid b) :
    Ultra.pr r (isolatedBranch u a ha ∩ isolatedBranch u b hb) =
      Ultra.pr r (isolatedBranch u a ha) * Ultra.pr r (isolatedBranch u b hb) := by
  apply Ultra.pr_inter r (measurableSet_isolatedBranch u a ha)
    (measurableSet_isolatedBranch u b hb)
    (dependsOn_isolatedBranch u a ha) (dependsOn_isolatedBranch u b hb)
  have h := Ultra.disjoint_Dblk u hab
  simpa only [Ultra.Dblk, dif_pos ha, dif_pos hb] using h

/-- Above the homogeneous critical rate, every vertex has positive forward
survival probability.  The two-class sub-fixed vector is essential here: at
non-root vertices ordinary infinite-cluster homogeneity would not distinguish
escape through the parent from forward survival. -/
theorem pr_cluster_pos_homogeneous (t : unitInterval) (ht : (1 / 4 : ℝ) < t)
    (u : Ultra.V) :
    0 < Ultra.pr (Ultra.TreeDeactivation.homogeneousRates t)
      {ω | Ultra.Cluster ω u} := by
  let r := Ultra.TreeDeactivation.homogeneousRates t
  have hD : 1 < 2 * (r 0 : ℝ) + (r 1 : ℝ) + 4 * (r 0 : ℝ) * (r 1 : ℝ) := by
    simp only [r, Ultra.TreeDeactivation.homogeneousRates_zero,
      Ultra.TreeDeactivation.homogeneousRates_one]
    have hfac : 0 < 4 * (t : ℝ) + 4 := by positivity
    have hprod : 0 < ((t : ℝ) - 1 / 4) * (4 * (t : ℝ) + 4) :=
      mul_pos (by linarith) hfac
    nlinarith
  obtain ⟨e, he0, he1, hbe, hse, h0, h1⟩ := Ultra.exists_sub_fixed
    (r 0 : ℝ) (r 1 : ℝ) (unitInterval.nonneg _) (unitInterval.le_one _)
    (unitInterval.nonneg _) (unitInterval.le_one _) hD
  have hkey := Ultra.fwd_ge_of_sub_fixed r e he0.le he1.le hbe hse h0 h1
  by_cases hu : u.w = []
  · have hur : u = Ultra.V.root := Ultra.V.ext hu
    subst u
    apply he1.trans_le
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (Ultra.pr_cluster_tendsto r _)
      (Eventually.of_forall (fun n => hkey.2 n))
  · let j : Fin 2 := Ultra.acls (u.w.getLast hu)
    have hj : Ultra.VClass u j :=
      ⟨u.w.getLast hu, List.getLast?_eq_some_getLast hu, rfl⟩
    have hej : 0 < e j := by
      rcases (show j = 0 ∨ j = 1 from by omega) with hj0 | hj1
      · rw [hj0]
        exact he0
      · rw [hj1]
        exact he1
    apply hej.trans_le
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (Ultra.pr_cluster_tendsto r _)
      (Eventually.of_forall (fun n => hkey.1 n u j hj))

/-- Any open descent from the root to a prescribed child uses that child's
parent edge. -/
lemma open_of_downOpen_root_snoc {ω : Ultra.G.edgeSet → Bool}
    (a : Ultra.A) (ha : Ultra.V.root.Valid a)
    (h : Ultra.DownOpen ω Ultra.V.root (Ultra.V.root.snoc a ha)) :
    ω (Ultra.childE (⟨(Ultra.V.root, a), ha⟩ : Ultra.Echild)) = true := by
  obtain ⟨l, hl, hc⟩ := h
  have hl' : [a] = l := by
    simpa only [Ultra.V.snoc_w, Ultra.V.root, List.nil_append] using hl
  subst l
  obtain ⟨ha', hopen, _⟩ := hc
  exact hopen

/-- Distinct root children with a closed first parent edge cannot be openly
connected.  Any such connection would have a common open ancestor; the two
prefixes force that ancestor to be the root. -/
theorem not_oReach_root_snoc_of_closed {ω : Ultra.G.edgeSet → Bool}
    {a b : Ultra.A} (hab : a ≠ b)
    (ha : Ultra.V.root.Valid a) (hb : Ultra.V.root.Valid b)
    (hclosed : ω (Ultra.childE (⟨(Ultra.V.root, a), ha⟩ : Ultra.Echild)) = false)
    (hor : Ultra.OReach ω (Ultra.V.root.snoc a ha) (Ultra.V.root.snoc b hb)) :
    False := by
  obtain ⟨m, hma, hmb⟩ := (Ultra.oReach_iff_exists_downOpen ω _ _).1 hor
  have hle : m.w.length ≤ 1 := by
    have h := Ultra.length_le_of_downOpen hma
    simpa only [Ultra.V.snoc_w, Ultra.V.root, List.length_append,
      List.length_singleton, List.length_nil, zero_add] using h
  by_cases hm1 : m.w.length = 1
  · have hma' : m.w = (Ultra.V.root.snoc a ha).w :=
      Ultra.Pref.eq_of_len (Ultra.Pref_of_downOpen hma) (Ultra.Pref.refl _) hm1
    have hmb' : m.w = (Ultra.V.root.snoc b hb).w := by
      apply Ultra.Pref.eq_of_len (Ultra.Pref_of_downOpen hmb) (Ultra.Pref.refl _)
      simpa only [Ultra.V.snoc_w, Ultra.V.root, List.length_append,
        List.length_singleton, List.length_nil, zero_add] using hm1
    have hwords : (Ultra.V.root.snoc a ha).w = (Ultra.V.root.snoc b hb).w :=
      hma'.symm.trans hmb'
    have hsing : [a] = [b] := by
      simpa only [Ultra.V.snoc_w, Ultra.V.root, List.nil_append] using hwords
    exact hab (List.singleton_inj.mp hsing)
  · have hm0 : m.w = [] := by
      have : m.w.length = 0 := by omega
      exact List.eq_nil_of_length_eq_zero this
    have hm : m = Ultra.V.root := Ultra.V.ext hm0
    subst m
    rw [open_of_downOpen_root_snoc a ha hma] at hclosed
    exact Bool.noConfusion hclosed

/-- The intersection of two isolated root branches consists of configurations
with two genuinely separated infinite open clusters. -/
theorem twoInfiniteClusters_of_isolatedBranch_inter {ω : Ultra.G.edgeSet → Bool}
    {a b : Ultra.A} (hab : a ≠ b)
    (ha : Ultra.V.root.Valid a) (hb : Ultra.V.root.Valid b)
    (hω : ω ∈ isolatedBranch Ultra.V.root a ha ∩ isolatedBranch Ultra.V.root b hb) :
    FK.BurtonKeane.Automorphism.TwoInfiniteClusters Ultra.G ω := by
  rcases hω with ⟨⟨hac, hca⟩, hbc, hcb⟩
  refine ⟨Ultra.V.root.snoc a ha, Ultra.V.root.snoc b hb, ?_, ?_, ?_⟩
  · rw [← Ultra.TreeDeactivation.clusterSet_eq_openCluster]
    exact Ultra.cluster_infinite hca
  · rw [← Ultra.TreeDeactivation.clusterSet_eq_openCluster]
    exact Ultra.cluster_infinite hcb
  · intro hconn
    have hor := (Ultra.TreeDeactivation.oReach_iff_openConnected ω _ _).2 hconn
    exact not_oReach_root_snoc_of_closed hab ha hb hac hor

/-- Positive probability of two prescribed isolated branches above the
homogeneous critical rate and below one. -/
theorem pr_isolatedBranch_pair_pos (t : unitInterval)
    (ht : (1 / 4 : ℝ) < t) (ht1 : (t : ℝ) < 1)
    (u : Ultra.V) {a b : Ultra.A} (hab : a ≠ b) (ha : u.Valid a) (hb : u.Valid b) :
    0 < Ultra.pr (Ultra.TreeDeactivation.homogeneousRates t)
      (isolatedBranch u a ha ∩ isolatedBranch u b hb) := by
  rw [pr_isolatedBranch_inter _ u hab ha hb, pr_isolatedBranch, pr_isolatedBranch]
  have hca := pr_cluster_pos_homogeneous t ht (u.snoc a ha)
  have hcb := pr_cluster_pos_homogeneous t ht (u.snoc b hb)
  simp only [Ultra.TreeDeactivation.homogeneousRates]
  exact mul_pos (mul_pos (sub_pos.mpr ht1) hca) (mul_pos (sub_pos.mpr ht1) hcb)

/-- Above the homogeneous critical rate, the product law gives positive mass
to the full separated-two-cluster event. -/
theorem pr_twoInfiniteClusters_pos (t : unitInterval)
    (ht : (1 / 4 : ℝ) < t) (ht1 : (t : ℝ) < 1) :
    0 < Ultra.pr (Ultra.TreeDeactivation.homogeneousRates t)
      {ω | FK.BurtonKeane.Automorphism.TwoInfiniteClusters Ultra.G ω} := by
  let ha : Ultra.V.root.Valid Ultra.spineA := Ultra.root_valid _
  let hb : Ultra.V.root.Valid Ultra.spineB := Ultra.root_valid _
  have hpos := pr_isolatedBranch_pair_pos t ht ht1 Ultra.V.root
    Ultra.spineA_ne_spineB ha hb
  apply hpos.trans_le
  apply Ultra.pr_mono
  intro ω hω
  exact twoInfiniteClusters_of_isolatedBranch_inter
    Ultra.spineA_ne_spineB ha hb hω

/-- Two separated infinite clusters refute `GlobalAtMostOne`. -/
lemma not_globalAtMostOne_of_twoInfiniteClusters {ω : Ultra.G.edgeSet → Bool}
    (hω : FK.BurtonKeane.Automorphism.TwoInfiniteClusters Ultra.G ω) :
    ¬ FK.InfiniteVolume.ConventionTransport.GlobalAtMostOne Ultra.G ω := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hω
  intro h
  exact hxy (h x y hx hy)

/-- **Supercritical free FK source phase on the reduced-word tree.**  The
actual free projective source law assigns positive probability to two
separated infinite open clusters above prime rate `1/4`. -/
theorem freeForestLaw_ultra_twoInfiniteClusters_pos {q p : NNReal}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hcrit : (1 / 4 : ℝ) <
      ((FKEnhancement.actualPrimeParameter hq hp1.le : unitInterval) : ℝ)) :
    0 < (FK.ForestProjective.freeForestLaw (E := Ultra.G.edgeSet) hq hp0 hp1 :
      Measure (Ultra.G.edgeSet → Bool)).real
        {ω | FK.BurtonKeane.Automorphism.TwoInfiniteClusters Ultra.G ω} := by
  rw [FK.ForestProjective.freeForestLaw_ultra_eq_law hq hp0 hp1]
  apply pr_twoInfiniteClusters_pos _ hcrit
  rw [FKEnhancement.coe_actualPrimeParameter]
  exact FK.Finite.WiredEnhancement.prime_lt_one_interior
    (by exact_mod_cast hq) (by exact_mod_cast hp0) (by exact_mod_cast hp1)

/-- The same positive-mass statement in the original FK parameters. -/
theorem freeForestLaw_ultra_twoInfiniteClusters_pos_of_ratio_lt {q p : NNReal}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : (q : ℝ) / ((q : ℝ) + 3) < (p : ℝ)) :
    0 < (FK.ForestProjective.freeForestLaw (E := Ultra.G.edgeSet) hq hp0 hp1 :
      Measure (Ultra.G.edgeSet → Bool)).real
        {ω | FK.BurtonKeane.Automorphism.TwoInfiniteClusters Ultra.G ω} :=
  freeForestLaw_ultra_twoInfiniteClusters_pos hq hp0 hp1
    ((FK.ForestProjective.quarter_lt_actualPrime_iff hq hp0 hp1).2 hp)

/-- In particular `GlobalAtMostOne` is not almost sure for this source law. -/
theorem not_ae_globalAtMostOne_freeForestLaw_ultra {q p : NNReal}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hcrit : (1 / 4 : ℝ) <
      ((FKEnhancement.actualPrimeParameter hq hp1.le : unitInterval) : ℝ)) :
    ¬ (∀ᵐ ω ∂(FK.ForestProjective.freeForestLaw (E := Ultra.G.edgeSet) hq hp0 hp1 :
      Measure (Ultra.G.edgeSet → Bool)),
      FK.InfiniteVolume.ConventionTransport.GlobalAtMostOne Ultra.G ω) := by
  intro hae
  have hnull := (ae_iff.mp hae)
  have hzero :
      (FK.ForestProjective.freeForestLaw (E := Ultra.G.edgeSet) hq hp0 hp1 :
        Measure (Ultra.G.edgeSet → Bool))
        {ω | FK.BurtonKeane.Automorphism.TwoInfiniteClusters Ultra.G ω} = 0 := by
    apply measure_mono_null _ hnull
    intro ω hω hbad
    exact not_globalAtMostOne_of_twoInfiniteClusters hω hbad
  have hpos := freeForestLaw_ultra_twoInfiniteClusters_pos hq hp0 hp1 hcrit
  rw [Measure.real, hzero, ENNReal.toReal_zero] at hpos
  exact (lt_irrefl 0 hpos)

/-- There is an actual member of the full source family with positive mass of
separated infinite clusters.  The member is the explicit free projective law;
this theorem says nothing about other source members. -/
theorem exists_sourceFKMeasure_twoInfiniteClusters_pos_of_ratio_lt {q p : NNReal}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : (q : ℝ) / ((q : ℝ) + 3) < (p : ℝ)) :
    ∃ μ : ProbabilityMeasure (Ultra.G.edgeSet → Bool),
      μ ∈ FK.SourceUniqueness.SourceFKMeasures (G := Ultra.G) hq hp1.le ∧
      0 < (μ : Measure (Ultra.G.edgeSet → Bool)).real
        {ω | FK.BurtonKeane.Automorphism.TwoInfiniteClusters Ultra.G ω} := by
  let _ : Nonempty Ultra.V := ⟨Ultra.V.root⟩
  refine ⟨FK.ForestProjective.freeForestLaw hq hp0 hp1,
    FK.ForestProjective.freeForestLaw_mem_sourceFKMeasures
      Ultra.ReducedWordTree.G_isAcyclic hq hp0 hp1, ?_⟩
  exact freeForestLaw_ultra_twoInfiniteClusters_pos_of_ratio_lt hq hp0 hp1 hp

end FK.ForestSupercriticalClusters

#print axioms FK.ForestSupercriticalClusters.pr_isolatedBranch
#print axioms FK.ForestSupercriticalClusters.pr_isolatedBranch_inter
#print axioms FK.ForestSupercriticalClusters.pr_cluster_pos_homogeneous
#print axioms FK.ForestSupercriticalClusters.not_oReach_root_snoc_of_closed
#print axioms FK.ForestSupercriticalClusters.twoInfiniteClusters_of_isolatedBranch_inter
#print axioms FK.ForestSupercriticalClusters.pr_isolatedBranch_pair_pos
#print axioms FK.ForestSupercriticalClusters.pr_twoInfiniteClusters_pos
#print axioms FK.ForestSupercriticalClusters.freeForestLaw_ultra_twoInfiniteClusters_pos
#print axioms FK.ForestSupercriticalClusters.freeForestLaw_ultra_twoInfiniteClusters_pos_of_ratio_lt
#print axioms FK.ForestSupercriticalClusters.not_ae_globalAtMostOne_freeForestLaw_ultra
#print axioms FK.ForestSupercriticalClusters.exists_sourceFKMeasure_twoInfiniteClusters_pos_of_ratio_lt
