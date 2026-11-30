import FK.EncounterProbability
import FK.SourceAutomorphismInvariance
import FK.GridOpenCuts
import FK.SquareLatticeStar

/-!
# Genuine finite-box trifurcations

A box trifurcation is witnessed by three infinite open clusters which remain
after all edges incident to the box are forbidden, and which are connected in
the original configuration. Thus the box really splits one cluster; pairwise
arms or patched `openInternal` arms are not enough.

The deterministic patch below opens every internal edge of a connected finite
box, retains three selected attachment edges, closes every other incident edge,
and leaves the exterior unchanged. It turns three separated infinite clusters
into a box trifurcation. Since the incidence set is finite, this is a finite
Boolean coordinate patch and finite-pattern insertion tolerance gives the event
positive probability.

The all-open square grid has no such box. This is proved using the actual
closed-incidence configuration and its at-most-one-infinite-cluster theorem,
not by reasoning about disjoint rays.
-/

open scoped Classical ENNReal
open Set MeasureTheory ProbabilityTheory unitInterval
open CurvatureVariance.Infra.Percolation

namespace FK.BurtonKeane.BoxTrifurcation

open FK.ClusterCover

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Three infinite clusters in the graph with every edge incident to `U`
removed, whose representatives belong to one cluster before that removal.
Only two ambient connections are needed; the third follows by transitivity. -/
def TrifurcationBoxAt (G : SimpleGraph V) (ω : G.edgeSet → Bool) (U : Set V) :
    Prop :=
  U.Finite ∧ ∃ r₀ r₁ r₂ : V,
    {z | OpenConnected G ω (Set.univ \ incidence G U) r₀ z}.Infinite ∧
    {z | OpenConnected G ω (Set.univ \ incidence G U) r₁ z}.Infinite ∧
    {z | OpenConnected G ω (Set.univ \ incidence G U) r₂ z}.Infinite ∧
    ¬ OpenConnected G ω (Set.univ \ incidence G U) r₀ r₁ ∧
    ¬ OpenConnected G ω (Set.univ \ incidence G U) r₀ r₂ ∧
    ¬ OpenConnected G ω (Set.univ \ incidence G U) r₁ r₂ ∧
    OpenConnected G ω Set.univ r₀ r₁ ∧ OpenConnected G ω Set.univ r₀ r₂

/-- The event that some finite box is a genuine trifurcation box. -/
def TrifurcationBoxEvent (G : SimpleGraph V) : Set (G.edgeSet → Bool) :=
  {ω | ∃ U : Set V, TrifurcationBoxAt G ω U}

/-- Open all edges internal to `U`, open exactly the selected incident edges
`A`, close all other incident edges, and retain every edge outside the
incidence set. -/
noncomputable def boxPatch (U : Set V) (A : Set G.edgeSet) (ω : G.edgeSet → Bool) :
    G.edgeSet → Bool := fun e =>
  if (e : Sym2 V) ∈ internal G U then true
  else if (e : Sym2 V) ∈ incidence G U then decide (e ∈ A)
  else ω e

lemma boxPatch_of_internal {U : Set V} {A : Set G.edgeSet} {ω : G.edgeSet → Bool}
    (e : G.edgeSet) (he : (e : Sym2 V) ∈ internal G U) : boxPatch U A ω e = true := by
  simp [boxPatch, he]

lemma boxPatch_of_notMem_incidence {U : Set V} {A : Set G.edgeSet}
    {ω : G.edgeSet → Bool} (e : G.edgeSet)
    (he : (e : Sym2 V) ∉ incidence G U) : boxPatch U A ω e = ω e := by
  have hi : (e : Sym2 V) ∉ internal G U :=
    fun h => he (internal_subset_incidence G h)
  simp [boxPatch, he, hi]

lemma boxPatch_of_mem_incidence {U : Set V} {A : Set G.edgeSet}
    {ω : G.edgeSet → Bool} (e : G.edgeSet)
    (he : (e : Sym2 V) ∈ incidence G U) (hA : e ∈ A) : boxPatch U A ω e = true := by
  by_cases hi : (e : Sym2 V) ∈ internal G U
  · simp [boxPatch, hi]
  · simp [boxPatch, he, hi, hA]

/-- The patch changes no edge used by an incidence-avoiding connection. -/
lemma openConnected_boxPatch_avoid_iff {U : Set V} {A : Set G.edgeSet}
    {ω : G.edgeSet → Bool} {x y : V} :
    OpenConnected G (boxPatch U A ω) (Set.univ \ incidence G U) x y ↔
      OpenConnected G ω (Set.univ \ incidence G U) x y := by
  constructor <;> intro h
  · exact OpenConnected.congr h fun e he =>
      boxPatch_of_notMem_incidence e he.2
  · exact OpenConnected.congr h fun e he =>
      (boxPatch_of_notMem_incidence e he.2).symm

lemma infinite_avoid_boxPatch_iff {U : Set V} {A : Set G.edgeSet}
    {ω : G.edgeSet → Bool} {x : V} :
    {z | OpenConnected G (boxPatch U A ω) (Set.univ \ incidence G U) x z}.Infinite ↔
      {z | OpenConnected G ω (Set.univ \ incidence G U) x z}.Infinite := by
  have heq : {z | OpenConnected G (boxPatch U A ω) (Set.univ \ incidence G U) x z} =
      {z | OpenConnected G ω (Set.univ \ incidence G U) x z} := by
    ext z
    exact openConnected_boxPatch_avoid_iff
  rw [heq]

/-- Every walk in the induced connected box is open after the patch. -/
lemma isOpenIn_boxPatch_induce {U : Set V} {A : Set G.edgeSet}
    {ω : G.edgeSet → Bool} {a b : U} (w : (G.induce U).Walk a b) :
    IsOpenIn (boxPatch U A ω) Set.univ
      (w.map (SimpleGraph.Embedding.induce U).toHom) := by
  induction w with
  | nil => exact isOpenIn_nil
  | @cons a b c hab q ih =>
    rw [SimpleGraph.Walk.map_cons, isOpenIn_cons]
    refine ⟨⟨Set.mem_univ _, ?_⟩, ih⟩
    apply boxPatch_of_internal
    exact ⟨hab, Sym2.forall_mem_pair.mpr ⟨a.2, b.2⟩⟩

/-- If both attachment edges are selected, two exterior stems are connected
through the fully open connected box. -/
lemma openConnected_boxPatch_stems {U : Set V} {A : Set G.edgeSet}
    {ω : G.edgeSet → Bool} (B B' : AssemblyBranch G ω U)
    (hconn : (G.induce U).Connected)
    (hB : (⟨s(B.parent, B.stem), B.adj⟩ : G.edgeSet) ∈ A)
    (hB' : (⟨s(B'.parent, B'.stem), B'.adj⟩ : G.edgeSet) ∈ A) :
    OpenConnected G (boxPatch U A ω) Set.univ B.stem B'.stem := by
  let η := boxPatch U A ω
  have hopenB : η ⟨s(B.parent, B.stem), B.adj⟩ = true :=
    boxPatch_of_mem_incidence _ ⟨B.adj, B.parent, B.parent_mem, by simp⟩ hB
  have hopenB' : η ⟨s(B'.parent, B'.stem), B'.adj⟩ = true :=
    boxPatch_of_mem_incidence _ ⟨B'.adj, B'.parent, B'.parent_mem, by simp⟩ hB'
  have hleft : OpenConnected G η Set.univ B.stem B.parent :=
    OpenConnected.of_adj B.adj.symm (Set.mem_univ _) (by
      simpa only [Sym2.eq_swap] using hopenB)
  obtain ⟨w⟩ := hconn.preconnected ⟨B.parent, B.parent_mem⟩
    ⟨B'.parent, B'.parent_mem⟩
  have hmiddle : OpenConnected G η Set.univ B.parent B'.parent :=
    ⟨w.map (SimpleGraph.Embedding.induce U).toHom, isOpenIn_boxPatch_induce w⟩
  have hright : OpenConnected G η Set.univ B'.parent B'.stem :=
    OpenConnected.of_adj B'.adj (Set.mem_univ _) hopenB'
  exact hleft.trans (hmiddle.trans hright)

/-- Three assembly branches whose original clusters were separated give a
true trifurcation after selecting their three attachment edges. -/
lemma trifurcationBoxAt_boxPatch {U : Set V} {ω : G.edgeSet → Bool}
    (hU : U.Finite) (hconn : (G.induce U).Connected)
    (B₀ B₁ B₂ : AssemblyBranch G ω U)
    (h₀₁ : ¬ OpenConnected G ω (Set.univ \ incidence G U) B₀.stem B₁.stem)
    (h₀₂ : ¬ OpenConnected G ω (Set.univ \ incidence G U) B₀.stem B₂.stem)
    (h₁₂ : ¬ OpenConnected G ω (Set.univ \ incidence G U) B₁.stem B₂.stem) :
    let A : Set G.edgeSet := {
      ⟨s(B₀.parent, B₀.stem), B₀.adj⟩,
      ⟨s(B₁.parent, B₁.stem), B₁.adj⟩,
      ⟨s(B₂.parent, B₂.stem), B₂.adj⟩}
    TrifurcationBoxAt G (boxPatch U A ω) U := by
  dsimp only
  let A : Set G.edgeSet := {
    ⟨s(B₀.parent, B₀.stem), B₀.adj⟩,
    ⟨s(B₁.parent, B₁.stem), B₁.adj⟩,
    ⟨s(B₂.parent, B₂.stem), B₂.adj⟩}
  have hmem₀ : (⟨s(B₀.parent, B₀.stem), B₀.adj⟩ : G.edgeSet) ∈ A := by simp [A]
  have hmem₁ : (⟨s(B₁.parent, B₁.stem), B₁.adj⟩ : G.edgeSet) ∈ A := by simp [A]
  have hmem₂ : (⟨s(B₂.parent, B₂.stem), B₂.adj⟩ : G.edgeSet) ∈ A := by simp [A]
  refine ⟨hU, B₀.stem, B₁.stem, B₂.stem,
    infinite_avoid_boxPatch_iff.mpr B₀.stemInf,
    infinite_avoid_boxPatch_iff.mpr B₁.stemInf,
    infinite_avoid_boxPatch_iff.mpr B₂.stemInf, ?_, ?_, ?_,
    openConnected_boxPatch_stems B₀ B₁ hconn hmem₀ hmem₁,
    openConnected_boxPatch_stems B₀ B₂ hconn hmem₀ hmem₂⟩
  · exact fun h => h₀₁ (openConnected_boxPatch_avoid_iff.mp h)
  · exact fun h => h₀₂ (openConnected_boxPatch_avoid_iff.mp h)
  · exact fun h => h₁₂ (openConnected_boxPatch_avoid_iff.mp h)

/-- Deterministic three-cluster-to-box construction. -/
theorem exists_boxPatch_trifurcationBoxAt_of_threeInfinite [G.LocallyFinite]
    (hG : G.Connected) {ω : G.edgeSet → Bool} (hω : ThreeInfiniteClusters G ω) :
    ∃ U : Set V, ∃ A : Set G.edgeSet, TrifurcationBoxAt G (boxPatch U A ω) U := by
  obtain ⟨r₀, r₁, r₂, hinf₀, hinf₁, hinf₂, h₀₁, h₀₂, h₁₂⟩ := hω
  obtain ⟨U, hU, hr₀, hr₁, hr₂, hconn⟩ := exists_connected_support hG r₀ r₁ r₂
  obtain ⟨B₀, hB₀⟩ := AssemblyBranch.exists_at_original hG hU hr₀ hinf₀
  obtain ⟨B₁, hB₁⟩ := AssemblyBranch.exists_at_original hG hU hr₁ hinf₁
  obtain ⟨B₂, hB₂⟩ := AssemblyBranch.exists_at_original hG hU hr₂ hinf₂
  have hn₀₁ : ¬ OpenConnected G ω (Set.univ \ incidence G U) B₀.stem B₁.stem := by
    apply AssemblyBranch.avoiding_nonConnected_stems_of_original
    simpa only [hB₀, hB₁] using h₀₁
  have hn₀₂ : ¬ OpenConnected G ω (Set.univ \ incidence G U) B₀.stem B₂.stem := by
    apply AssemblyBranch.avoiding_nonConnected_stems_of_original
    simpa only [hB₀, hB₂] using h₀₂
  have hn₁₂ : ¬ OpenConnected G ω (Set.univ \ incidence G U) B₁.stem B₂.stem := by
    apply AssemblyBranch.avoiding_nonConnected_stems_of_original
    simpa only [hB₁, hB₂] using h₁₂
  exact ⟨U, {
    ⟨s(B₀.parent, B₀.stem), B₀.adj⟩,
    ⟨s(B₁.parent, B₁.stem), B₁.adj⟩,
    ⟨s(B₂.parent, B₂.stem), B₂.adj⟩},
    trifurcationBoxAt_boxPatch hU hconn B₀ B₁ B₂ hn₀₁ hn₀₂ hn₁₂⟩

/-! ## Finite-coordinate and probabilistic form -/

/-- Configuration coordinates whose underlying edge meets `U`. -/
def incidenceCoordinates (G : SimpleGraph V) (U : Set V) : Set G.edgeSet :=
  {e | (e : Sym2 V) ∈ incidence G U}

lemma finite_incidenceCoordinates [G.LocallyFinite] {U : Set V} (hU : U.Finite) :
    (incidenceCoordinates G U).Finite :=
  (finite_incidence hU).preimage Subtype.val_injective.injOn

/-- The finite support of every box patch on `U`. -/
noncomputable def incidenceFinset [G.LocallyFinite] {U : Set V} (hU : U.Finite) :
    Finset G.edgeSet := (finite_incidenceCoordinates (G := G) hU).toFinset

lemma mem_incidenceFinset [G.LocallyFinite] {U : Set V} (hU : U.Finite)
    (e : G.edgeSet) : e ∈ incidenceFinset (G := G) hU ↔
      (e : Sym2 V) ∈ incidence G U := by
  simp [incidenceFinset, incidenceCoordinates]

/-- Values prescribed on the incidence coordinates by a box patch. -/
noncomputable def boxPatchValues [G.LocallyFinite] {U : Set V} (hU : U.Finite)
    (A : Set G.edgeSet) : ∀ _ : incidenceFinset (G := G) hU, Bool := fun e =>
  if (e.1.1 : Sym2 V) ∈ internal G U then true else decide (e.1 ∈ A)

/-- A box patch is literally a finite coordinate update. -/
lemma boxPatch_eq_updateFinset [G.LocallyFinite] {U : Set V} (hU : U.Finite)
    (A : Set G.edgeSet) (ω : G.edgeSet → Bool) :
    boxPatch U A ω = @Function.updateFinset G.edgeSet (fun _ => Bool)
      (fun a b => Classical.propDecidable (a = b)) ω
      (incidenceFinset (G := G) hU) (boxPatchValues hU A) := by
  funext e
  by_cases he : e ∈ incidenceFinset (G := G) hU
  · have heI : (e : Sym2 V) ∈ incidence G U := (mem_incidenceFinset hU e).mp he
    by_cases hi : (e : Sym2 V) ∈ internal G U
    · simp [boxPatch, boxPatchValues, Function.updateFinset, he, hi]
    · simp [boxPatch, boxPatchValues, Function.updateFinset, he, heI, hi]
  · have heI : (e : Sym2 V) ∉ incidence G U := by
      intro h
      exact he ((mem_incidenceFinset hU e).mpr h)
    have hi : (e : Sym2 V) ∉ internal G U :=
      fun h => heI (internal_subset_incidence G h)
    simp [boxPatch, Function.updateFinset, he, heI, hi]

/-- Every three-cluster configuration has a finite coordinate patch in the
true box-trifurcation event. -/
theorem exists_finitePatch_trifurcationBoxEvent_of_threeInfinite [G.LocallyFinite]
    (hG : G.Connected) {ω : G.edgeSet → Bool} (hω : ThreeInfiniteClusters G ω) :
    ∃ j : PatchIndex G.edgeSet,
      @Function.updateFinset G.edgeSet (fun _ => Bool)
        (fun a b => Classical.propDecidable (a = b)) ω j.1 j.2 ∈
          TrifurcationBoxEvent G := by
  obtain ⟨U, A, htri⟩ := exists_boxPatch_trifurcationBoxAt_of_threeInfinite hG hω
  refine ⟨⟨incidenceFinset (G := G) htri.1, boxPatchValues htri.1 A⟩, ?_⟩
  rw [← boxPatch_eq_updateFinset htri.1 A ω]
  exact ⟨U, htri⟩

/-- Infinitude of any fixed avoided open cluster is measurable. -/
lemma measurableSet_infinite_avoid [Countable V] (A : Set (Sym2 V)) (x : V) :
    MeasurableSet {ω : G.edgeSet → Bool |
      {z | OpenConnected G ω A x z}.Infinite} := by
  have hm : Measurable (fun ω : G.edgeSet → Bool =>
      {z | OpenConnected G ω A x z}) := measurable_set_iff.mpr fun z => by
    rw [← measurableSet_setOfPred]
    exact measurableSet_openConnected (G := G) A x z
  exact MeasurableSet.setOfPred_infinite.preimage hm

/-- For a fixed finite box, the exact exterior-splitting event is measurable. -/
lemma measurableSet_trifurcationBoxAt [Countable V] (U : Set V) (hU : U.Finite) :
    MeasurableSet {ω : G.edgeSet → Bool | TrifurcationBoxAt G ω U} := by
  let infEvent : V → Set (G.edgeSet → Bool) := fun x => {ω |
    {z | OpenConnected G ω (Set.univ \ incidence G U) x z}.Infinite}
  let avoidEvent : V → V → Set (G.edgeSet → Bool) := fun x y => {ω |
    OpenConnected G ω (Set.univ \ incidence G U) x y}
  let connEvent : V → V → Set (G.edgeSet → Bool) := fun x y => {ω |
    OpenConnected G ω Set.univ x y}
  have hinf : ∀ x, MeasurableSet (infEvent x) := fun x =>
    measurableSet_infinite_avoid (Set.univ \ incidence G U) x
  have hav : ∀ x y, MeasurableSet (avoidEvent x y) := fun x y =>
    measurableSet_openConnected (G := G) (Set.univ \ incidence G U) x y
  have hcon : ∀ x y, MeasurableSet (connEvent x y) := fun x y =>
    measurableSet_openConnected (G := G) Set.univ x y
  have heq : {ω : G.edgeSet → Bool | TrifurcationBoxAt G ω U} =
      ⋃ r₀ : V, ⋃ r₁ : V, ⋃ r₂ : V,
        infEvent r₀ ∩ infEvent r₁ ∩ infEvent r₂ ∩
          (avoidEvent r₀ r₁)ᶜ ∩ (avoidEvent r₀ r₂)ᶜ ∩ (avoidEvent r₁ r₂)ᶜ ∩
          connEvent r₀ r₁ ∩ connEvent r₀ r₂ := by
    ext ω
    simp only [TrifurcationBoxAt, hU, true_and, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_ofPred_eq, infEvent, avoidEvent, connEvent]
    constructor
    · rintro ⟨r₀, r₁, r₂, h0, h1, h2, ha01, ha02, ha12, hc01, hc02⟩
      refine ⟨r₀, r₁, r₂, ?_⟩
      exact ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, ha01⟩, ha02⟩, ha12⟩, hc01⟩, hc02⟩
    · rintro ⟨r₀, r₁, r₂, h⟩
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, ha01⟩, ha02⟩, ha12⟩, hc01⟩, hc02⟩
      exact ⟨r₀, r₁, r₂, h0, h1, h2, ha01, ha02, ha12, hc01, hc02⟩
  rw [heq]
  exact MeasurableSet.iUnion fun r₀ => MeasurableSet.iUnion fun r₁ =>
    MeasurableSet.iUnion fun r₂ =>
      (((((((hinf r₀).inter (hinf r₁)).inter (hinf r₂)).inter
        (hav r₀ r₁).compl).inter (hav r₀ r₂).compl).inter
        (hav r₁ r₂).compl).inter (hcon r₀ r₁)).inter (hcon r₀ r₂)

/-- The some-finite-box trifurcation event is measurable on a countable graph. -/
lemma measurableSet_trifurcationBoxEvent [Countable V] :
    MeasurableSet (TrifurcationBoxEvent G) := by
  have heq : TrifurcationBoxEvent G =
      ⋃ U ∈ {U : Set V | U.Finite}, {ω | TrifurcationBoxAt G ω U} := by
    ext ω
    simp only [TrifurcationBoxEvent, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨U, hU, htri⟩
      exact ⟨U, hU, hU, htri⟩
    · rintro ⟨U, _hU, hU', htri⟩
      exact ⟨U, hU', htri⟩
  rw [heq]
  exact MeasurableSet.biUnion Set.Countable.ofPred_finite fun U hU =>
    measurableSet_trifurcationBoxAt U hU

/-- **Positive probability from finite energy.** Three separated infinite
clusters with positive probability and finite-pattern insertion tolerance imply
positive probability of a genuine finite trifurcation box. -/
theorem measure_pos_trifurcationBoxEvent_of_threeInfinite [Countable V]
    [G.LocallyFinite] (hG : G.Connected) (μ : Measure (G.edgeSet → Bool))
    (hμ : FinitePatternInsertionTolerance μ)
    (hS : 0 < μ {ω | ThreeInfiniteClusters G ω}) :
    0 < μ (TrifurcationBoxEvent G) := by
  exact measure_pos_of_forall_exists_patch_of_finitePatternInsertionTolerance
    μ hμ (measurableSet_trifurcationBoxEvent (G := G)) hS
    (fun _ hω => exists_finitePatch_trifurcationBoxEvent_of_threeInfinite hG hω)

/-- Bernoulli finite-energy specialization at an interior rate. -/
theorem measure_pos_trifurcationBoxEvent_of_threeInfinite_bernoulli [Countable V]
    [G.LocallyFinite] (hG : G.Connected) (p : I)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hS : 0 < percolation G p {ω | ThreeInfiniteClusters G ω}) :
    0 < percolation G p (TrifurcationBoxEvent G) := by
  exact measure_pos_trifurcationBoxEvent_of_threeInfinite hG (percolation G p)
    (finitePatternInsertionTolerance_bernoulliProduct p hp0 hp1) hS

/-! ## Automorphism covariance and rooted positive probability -/

open FK.BurtonKeane.Automorphism

/-- Mapping an open walk also transports avoidance of a symmetric edge set. -/
lemma isOpenIn_map_permConfig_avoid (φ : G ≃g G) (ω : G.edgeSet → Bool)
    (A : Set (Sym2 V)) {x y : V} (w : G.Walk x y)
    (hw : IsOpenIn ω (Set.univ \ A) w) :
    IsOpenIn (permConfig φ ω) (Set.univ \ (Sym2.map φ '' A)) (w.map φ.toHom) := by
  induction w with
  | nil => exact isOpenIn_nil
  | @cons x y z hxy w ih =>
    rw [SimpleGraph.Walk.map_cons, isOpenIn_cons]
    rw [isOpenIn_cons] at hw
    refine ⟨⟨⟨Set.mem_univ _, ?_⟩, ?_⟩, ih hw.2⟩
    · intro him
      rcases him with ⟨e, heA, heq⟩
      apply hw.1.1.2
      have he : e = s(x, y) := (Sym2.map.injective φ.injective) (by
        simpa using heq)
      exact he ▸ heA
    · have hsame : edgeOf (φ.symm.toHom.map_adj (φ.toHom.map_adj hxy)) = edgeOf hxy := by
        apply Subtype.ext
        simp
      change (permConfig φ ω) (edgeOf (φ.toHom.map_adj hxy)) = true
      rw [permConfig, edgeOf_mapEdgeSet (φ := φ.symm) (φ.toHom.map_adj hxy), hsame]
      exact hw.1.2

/-- Avoiding open connection is exactly automorphism equivariant when the
forbidden edge set is mapped as well. -/
theorem openConnected_permConfig_avoid_iff (φ : G ≃g G) (ω : G.edgeSet → Bool)
    (A : Set (Sym2 V)) (x y : V) :
    OpenConnected G (permConfig φ ω) (Set.univ \ (Sym2.map φ '' A)) (φ x) (φ y) ↔
      OpenConnected G ω (Set.univ \ A) x y := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := h
    have h' : OpenConnected G (permConfig φ.symm (permConfig φ ω))
        (Set.univ \ (Sym2.map φ.symm '' (Sym2.map φ '' A)))
        (φ.symm (φ x)) (φ.symm (φ y)) :=
      ⟨w.map φ.symm.toHom, isOpenIn_map_permConfig_avoid φ.symm
        (permConfig φ ω) (Sym2.map φ '' A) w hw⟩
    have hA : Sym2.map φ.symm '' (Sym2.map φ '' A) = A := by
      ext e
      constructor
      · rintro ⟨f, ⟨a, ha, rfl⟩, rfl⟩
        simpa [Sym2.map_map, Function.comp_def] using ha
      · intro he
        exact ⟨Sym2.map φ e, ⟨e, he, rfl⟩, by
          simp [Sym2.map_map]⟩
    simpa [hA] using h'
  · rintro ⟨w, hw⟩
    exact ⟨w.map φ.toHom, isOpenIn_map_permConfig_avoid φ ω A w hw⟩

/-- Incidence to an image box is the image of incidence to the box. -/
lemma incidence_image_permConfig (φ : G ≃g G) (U : Set V) :
    incidence G (φ '' U) = Sym2.map φ '' incidence G U := by
  ext e
  constructor
  · rintro ⟨heG, x, hxU, hxe⟩
    rcases hxU with ⟨u, huU, rfl⟩
    refine ⟨Sym2.map φ.symm e, ?_, ?_⟩
    · refine ⟨?_, u, huU, ?_⟩
      · exact (φ.symm.mapEdgeSet ⟨e, heG⟩).property
      · rw [Sym2.mem_map]
        exact ⟨φ u, hxe, by simp⟩
    · simp [Sym2.map_map]
  · rintro ⟨f, ⟨hfG, u, huU, huE⟩, rfl⟩
    refine ⟨?_, φ u, ⟨u, huU, rfl⟩, ?_⟩
    · exact (φ.mapEdgeSet ⟨f, hfG⟩).property
    · rw [Sym2.mem_map]
      exact ⟨u, huE, rfl⟩

/-- Infinitude of an avoided cluster is automorphism equivariant. -/
lemma infinite_avoid_permConfig_iff (φ : G ≃g G) (ω : G.edgeSet → Bool)
    (A : Set (Sym2 V)) (x : V) :
    {z | OpenConnected G (permConfig φ ω) (Set.univ \ (Sym2.map φ '' A))
      (φ x) z}.Infinite ↔ {z | OpenConnected G ω (Set.univ \ A) x z}.Infinite := by
  have heq : {z | OpenConnected G (permConfig φ ω)
      (Set.univ \ (Sym2.map φ '' A)) (φ x) z} =
      φ '' {z | OpenConnected G ω (Set.univ \ A) x z} := by
    ext z
    constructor
    · intro hz
      refine ⟨φ.symm z, ?_, by simp⟩
      have h := (openConnected_permConfig_avoid_iff φ ω A x (φ.symm z)).mp (by
        simpa using hz)
      simpa using h
    · rintro ⟨y, hy, rfl⟩
      exact (openConnected_permConfig_avoid_iff φ ω A x y).mpr hy
  rw [heq]
  exact Set.infinite_image_iff (fun _a _ _b _ h => φ.injective h)

/-- Forward covariance of genuine box trifurcations. -/
theorem trifurcationBoxAt_map_permConfig (φ : G ≃g G) (ω : G.edgeSet → Bool)
    {U : Set V} (h : TrifurcationBoxAt G ω U) :
    TrifurcationBoxAt G (permConfig φ ω) (φ '' U) := by
  obtain ⟨hU, r₀, r₁, r₂, hi₀, hi₁, hi₂, h₀₁, h₀₂, h₁₂, hc₀₁, hc₀₂⟩ := h
  refine ⟨hU.image φ, φ r₀, φ r₁, φ r₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [incidence_image_permConfig]
    exact (infinite_avoid_permConfig_iff φ ω (incidence G U) r₀).mpr hi₀
  · rw [incidence_image_permConfig]
    exact (infinite_avoid_permConfig_iff φ ω (incidence G U) r₁).mpr hi₁
  · rw [incidence_image_permConfig]
    exact (infinite_avoid_permConfig_iff φ ω (incidence G U) r₂).mpr hi₂
  · rw [incidence_image_permConfig]
    exact fun hc => h₀₁ ((openConnected_permConfig_avoid_iff φ ω
      (incidence G U) r₀ r₁).mp hc)
  · rw [incidence_image_permConfig]
    exact fun hc => h₀₂ ((openConnected_permConfig_avoid_iff φ ω
      (incidence G U) r₀ r₂).mp hc)
  · rw [incidence_image_permConfig]
    exact fun hc => h₁₂ ((openConnected_permConfig_avoid_iff φ ω
      (incidence G U) r₁ r₂).mp hc)
  · exact (openConnected_permConfig_iff φ ω r₀ r₁).mpr hc₀₁
  · exact (openConnected_permConfig_iff φ ω r₀ r₂).mpr hc₀₂

/-- Exact automorphism covariance of the box event. -/
theorem trifurcationBoxAt_permConfig_iff (φ : G ≃g G) (ω : G.edgeSet → Bool)
    (U : Set V) :
    TrifurcationBoxAt G (permConfig φ ω) (φ '' U) ↔ TrifurcationBoxAt G ω U := by
  constructor
  · intro h
    have h' := trifurcationBoxAt_map_permConfig φ.symm (permConfig φ ω) h
    simpa [Set.image_image, Function.comp_def] using h'
  · exact trifurcationBoxAt_map_permConfig φ ω

/-- The centre-local event: `y` belongs to a genuine trifurcation box. -/
def TrifurcationBoxTouchingAt (G : SimpleGraph V) (y : V) : Set (G.edgeSet → Bool) :=
  {ω | ∃ U : Set V, y ∈ U ∧ TrifurcationBoxAt G ω U}

/-- A splitting box is nonempty. -/
lemma nonempty_of_trifurcationBoxAt {U : Set V} {ω : G.edgeSet → Bool}
    (h : TrifurcationBoxAt G ω U) : U.Nonempty := by
  obtain ⟨hU, r₀, r₁, r₂, hi₀, hi₁, hi₂, h₀₁, h₀₂, h₁₂, hc₀₁, hc₀₂⟩ := h
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty] at hn
  subst U
  apply h₀₁
  simpa [incidence] using hc₀₁

/-- The global box event is the union of its centre-local events. -/
theorem trifurcationBoxEvent_eq_iUnion_touching (G : SimpleGraph V) :
    TrifurcationBoxEvent G = ⋃ y : V, TrifurcationBoxTouchingAt G y := by
  ext ω
  constructor
  · rintro ⟨U, htri⟩
    obtain ⟨y, hy⟩ := nonempty_of_trifurcationBoxAt htri
    exact Set.mem_iUnion.mpr ⟨y, U, hy, htri⟩
  · intro h
    obtain ⟨y, U, hy, htri⟩ := Set.mem_iUnion.mp h
    exact ⟨U, htri⟩

/-- Centre-local box events are measurable. -/
lemma measurableSet_trifurcationBoxTouchingAt [Countable V] (y : V) :
    MeasurableSet (TrifurcationBoxTouchingAt G y) := by
  have heq : TrifurcationBoxTouchingAt G y =
      ⋃ U ∈ {U : Set V | U.Finite}, {ω | y ∈ U ∧ TrifurcationBoxAt G ω U} := by
    ext ω
    simp only [TrifurcationBoxTouchingAt, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨U, hy, hU, htri⟩
      exact ⟨U, hU, hy, hU, htri⟩
    · rintro ⟨U, _hU, hy, hU', htri⟩
      exact ⟨U, hy, hU', htri⟩
  rw [heq]
  exact MeasurableSet.biUnion Set.Countable.ofPred_finite fun U hU => by
    by_cases hy : y ∈ U
    · simpa [hy] using measurableSet_trifurcationBoxAt (G := G) U hU
    · simp [hy]

/-- Centre-local box events are exactly automorphism equivariant. -/
theorem trifurcationBoxTouchingAt_permConfig_iff (φ : G ≃g G)
    (ω : G.edgeSet → Bool) (y : V) :
    permConfig φ ω ∈ TrifurcationBoxTouchingAt G (φ y) ↔
      ω ∈ TrifurcationBoxTouchingAt G y := by
  constructor
  · intro h
    obtain ⟨U, hy, htri⟩ := h
    refine ⟨φ.symm '' U, ?_, ?_⟩
    · exact ⟨φ y, hy, by simp⟩
    · have hm := trifurcationBoxAt_map_permConfig φ.symm (permConfig φ ω) htri
      simpa using hm
  · rintro ⟨U, hy, htri⟩
    exact ⟨φ '' U, ⟨y, hy, rfl⟩, trifurcationBoxAt_map_permConfig φ ω htri⟩

/-- Package invariance for the existing homogeneous first-moment interface. -/
def homogeneousTrifurcationTouchingEvents [Countable V]
    {μ : Measure (G.edgeSet → Bool)}
    (hinv : ∀ φ : G ≃g G, MeasurePreserving (permConfig φ) μ μ)
    (root : V) (shift : V → G ≃g G) (hshift : ∀ v, shift v root = v) :
    Folner.HomogeneousEvents (G.edgeSet → Bool) V μ root where
  event := TrifurcationBoxTouchingAt G
  shift v := permConfig (shift v)
  measurableSet_event := measurableSet_trifurcationBoxTouchingAt
  measurePreserving_shift v := hinv (shift v)
  preimage_event v := by
    ext ω
    change permConfig (shift v) ω ∈ TrifurcationBoxTouchingAt G v ↔
      ω ∈ TrifurcationBoxTouchingAt G root
    have h := trifurcationBoxTouchingAt_permConfig_iff (shift v) ω root
    rwa [hshift v] at h

/-- Finite energy together with automorphism invariance and root transitivity
gives positive probability at every prescribed centre. -/
theorem measure_pos_trifurcationBoxTouchingAt_of_threeInfinite [Countable V]
    [G.LocallyFinite] (hG : G.Connected) (μ : Measure (G.edgeSet → Bool))
    (hins : FinitePatternInsertionTolerance μ)
    (hinv : ∀ φ : G ≃g G, MeasurePreserving (permConfig φ) μ μ)
    (root : V) (shift : V → G ≃g G) (hshift : ∀ v, shift v root = v)
    (hS : 0 < μ {ω | ThreeInfiniteClusters G ω}) :
    0 < μ (TrifurcationBoxTouchingAt G root) := by
  have hglobal := measure_pos_trifurcationBoxEvent_of_threeInfinite hG μ hins hS
  let H := homogeneousTrifurcationTouchingEvents (G := G) hinv root shift hshift
  rw [pos_iff_ne_zero] at hglobal ⊢
  intro hz
  apply hglobal
  rw [trifurcationBoxEvent_eq_iUnion_touching]
  apply measure_iUnion_null
  intro v
  change μ (H.event v) = 0
  rw [H.measure_event v]
  exact hz

/-! ## The all-open square-grid check -/

/-- Close precisely the coordinates underlying `A`; open every other edge. -/
noncomputable def closeAvoid (A : Set (Sym2 V)) : G.edgeSet → Bool := fun e =>
  if (e : Sym2 V) ∈ A then false else true

/-- Avoiding `A` in the all-open configuration is the same as ordinary open
connection after closing `A`. -/
lemma openConnected_allOpen_avoid_iff_closeAvoid (A : Set (Sym2 V)) {x y : V} :
    OpenConnected G (fun _ => true) (Set.univ \ A) x y ↔
      OpenConnected G (closeAvoid A) Set.univ x y := by
  constructor
  · intro h
    have h' : OpenConnected G (closeAvoid (G := G) A) (Set.univ \ A) x y :=
      OpenConnected.congr h (fun e he => by simp [closeAvoid, he.2])
    exact h'.mono_edges (Set.subset_univ _)
  · rintro ⟨p, hp⟩
    refine ⟨p, fun d hd => ⟨⟨Set.mem_univ _, ?_⟩, rfl⟩⟩
    intro hdA
    have hopen := (hp d hd).2
    simp [closeAvoid, hdA] at hopen

lemma infinite_allOpen_avoid_iff_closeAvoid (A : Set (Sym2 V)) (x : V) :
    {z | OpenConnected G (fun (_ : G.edgeSet) => true) (Set.univ \ A) x z}.Infinite ↔
      {z | OpenConnected G (closeAvoid A) Set.univ x z}.Infinite := by
  have heq : {z | OpenConnected G (fun (_ : G.edgeSet) => true)
      (Set.univ \ A) x z} = {z | OpenConnected G (closeAvoid A) Set.univ x z} := by
    ext z
    exact openConnected_allOpen_avoid_iff_closeAvoid A
  rw [heq]

open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridOpenCuts
open FK.InfiniteVolume
open FK.InfiniteVolume.ConventionGeometry

/-- The all-open square grid has no genuine finite trifurcation box. Closing
its finite incidence set leaves at most one infinite open cluster. -/
theorem not_trifurcationBoxAt_grid_allOpen {U : Set GridV} :
    ¬ TrifurcationBoxAt gridGraph (fun _ => true) U := by
  intro htri
  obtain ⟨hU, r₀, r₁, r₂, hi₀, hi₁, _hi₂, h₀₁, _h₀₂, _h₁₂, _hc₀₁, _hc₀₂⟩ := htri
  let A : Set (Sym2 GridV) := incidence gridGraph U
  let η : gridGraph.edgeSet → Bool := closeAvoid A
  have hclosed : {e : gridGraph.edgeSet | η e = false}.Finite := by
    have heq : {e : gridGraph.edgeSet | η e = false} =
        incidenceCoordinates gridGraph U := by
      ext e
      simp [η, closeAvoid, A, incidenceCoordinates]
    rw [heq]
    exact finite_incidenceCoordinates hU
  have hi₀' : ExteriorInfiniteCluster gridGraph η Set.univ r₀ :=
    (infinite_allOpen_avoid_iff_closeAvoid A r₀).mp hi₀
  have hi₁' : ExteriorInfiniteCluster gridGraph η Set.univ r₁ :=
    (infinite_allOpen_avoid_iff_closeAvoid A r₁).mp hi₁
  have hconn : OpenConnected gridGraph η Set.univ r₀ r₁ :=
    globalAtMostOne_of_finite_closedEdges hclosed r₀ r₁ hi₀' hi₁'
  exact h₀₁ ((openConnected_allOpen_avoid_iff_closeAvoid A).mpr hconn)

/-- In particular, the all-open grid is outside the global some-box event. -/
theorem not_trifurcationBoxEvent_grid_allOpen :
    (fun _ : gridGraph.edgeSet => true) ∉ TrifurcationBoxEvent gridGraph := by
  rintro ⟨U, htri⟩
  exact not_trifurcationBoxAt_grid_allOpen htri

end FK.BurtonKeane.BoxTrifurcation

-- 01
#print axioms FK.BurtonKeane.BoxTrifurcation.TrifurcationBoxAt
-- 02
#print axioms FK.BurtonKeane.BoxTrifurcation.TrifurcationBoxEvent
-- 03
#print axioms FK.BurtonKeane.BoxTrifurcation.boxPatch
-- 04
#print axioms FK.BurtonKeane.BoxTrifurcation.boxPatch_of_internal
-- 05
#print axioms FK.BurtonKeane.BoxTrifurcation.boxPatch_of_notMem_incidence
-- 06
#print axioms FK.BurtonKeane.BoxTrifurcation.boxPatch_of_mem_incidence
-- 07
#print axioms FK.BurtonKeane.BoxTrifurcation.openConnected_boxPatch_avoid_iff
-- 08
#print axioms FK.BurtonKeane.BoxTrifurcation.infinite_avoid_boxPatch_iff
-- 09
#print axioms FK.BurtonKeane.BoxTrifurcation.isOpenIn_boxPatch_induce
-- 10
#print axioms FK.BurtonKeane.BoxTrifurcation.openConnected_boxPatch_stems
-- 11
#print axioms FK.BurtonKeane.BoxTrifurcation.trifurcationBoxAt_boxPatch
-- 12
#print axioms FK.BurtonKeane.BoxTrifurcation.exists_boxPatch_trifurcationBoxAt_of_threeInfinite
-- 13
#print axioms FK.BurtonKeane.BoxTrifurcation.incidenceCoordinates
-- 14
#print axioms FK.BurtonKeane.BoxTrifurcation.finite_incidenceCoordinates
-- 15
#print axioms FK.BurtonKeane.BoxTrifurcation.incidenceFinset
-- 16
#print axioms FK.BurtonKeane.BoxTrifurcation.mem_incidenceFinset
-- 17
#print axioms FK.BurtonKeane.BoxTrifurcation.boxPatchValues
-- 18
#print axioms FK.BurtonKeane.BoxTrifurcation.boxPatch_eq_updateFinset
-- 19
#print axioms FK.BurtonKeane.BoxTrifurcation.exists_finitePatch_trifurcationBoxEvent_of_threeInfinite
-- 20
#print axioms FK.BurtonKeane.BoxTrifurcation.measurableSet_infinite_avoid
-- 21
#print axioms FK.BurtonKeane.BoxTrifurcation.measurableSet_trifurcationBoxAt
-- 22
#print axioms FK.BurtonKeane.BoxTrifurcation.measurableSet_trifurcationBoxEvent
-- 23
#print axioms FK.BurtonKeane.BoxTrifurcation.measure_pos_trifurcationBoxEvent_of_threeInfinite
-- 24
#print axioms FK.BurtonKeane.BoxTrifurcation.measure_pos_trifurcationBoxEvent_of_threeInfinite_bernoulli
-- 25
#print axioms FK.BurtonKeane.BoxTrifurcation.isOpenIn_map_permConfig_avoid
-- 26
#print axioms FK.BurtonKeane.BoxTrifurcation.openConnected_permConfig_avoid_iff
-- 27
#print axioms FK.BurtonKeane.BoxTrifurcation.incidence_image_permConfig
-- 28
#print axioms FK.BurtonKeane.BoxTrifurcation.infinite_avoid_permConfig_iff
-- 29
#print axioms FK.BurtonKeane.BoxTrifurcation.trifurcationBoxAt_map_permConfig
-- 30
#print axioms FK.BurtonKeane.BoxTrifurcation.trifurcationBoxAt_permConfig_iff
-- 31
#print axioms FK.BurtonKeane.BoxTrifurcation.TrifurcationBoxTouchingAt
-- 32
#print axioms FK.BurtonKeane.BoxTrifurcation.nonempty_of_trifurcationBoxAt
-- 33
#print axioms FK.BurtonKeane.BoxTrifurcation.trifurcationBoxEvent_eq_iUnion_touching
-- 34
#print axioms FK.BurtonKeane.BoxTrifurcation.measurableSet_trifurcationBoxTouchingAt
-- 35
#print axioms FK.BurtonKeane.BoxTrifurcation.trifurcationBoxTouchingAt_permConfig_iff
-- 36
#print axioms FK.BurtonKeane.BoxTrifurcation.homogeneousTrifurcationTouchingEvents
-- 37
#print axioms FK.BurtonKeane.BoxTrifurcation.measure_pos_trifurcationBoxTouchingAt_of_threeInfinite
-- 38
#print axioms FK.BurtonKeane.BoxTrifurcation.closeAvoid
-- 39
#print axioms FK.BurtonKeane.BoxTrifurcation.openConnected_allOpen_avoid_iff_closeAvoid
-- 40
#print axioms FK.BurtonKeane.BoxTrifurcation.infinite_allOpen_avoid_iff_closeAvoid
-- 41
#print axioms FK.BurtonKeane.BoxTrifurcation.not_trifurcationBoxAt_grid_allOpen
-- 42
#print axioms FK.BurtonKeane.BoxTrifurcation.not_trifurcationBoxEvent_grid_allOpen
