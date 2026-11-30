import FK.TrifurcationBoxFolner

/-!
# Open-connected cores of genuine trifurcation boxes

A finite trifurcation box need not itself be open-connected, and its three
infinite-arm roots lie outside the box.  We therefore keep two sets: an
enlarged trifurcation box and a finite open-connected core contained in it.
The core is the union of the supports of two ambient open walks joining the
original three roots.  A rooted strengthening of `TrifurcationBoxAt.mono`
supplies replacement infinite arms after enlargement and explicit open joins
from those arms back to the core.  The joins are ambient: they are allowed to
pass through any other boxes or cores.
-/

open scoped Classical
open Set
open CurvatureVariance.Infra.Percolation

namespace FK.BurtonKeane.BoxTrifurcation

open FK.BurtonKeane
open FK.BurtonKeane.Automorphism

universe u
variable {V : Type u} {G : SimpleGraph V} {ω : G.edgeSet → Bool}

/-- The fields of `TrifurcationBoxAt` with its three infinite-arm roots kept
as explicit arguments.  Finiteness of the box is supplied separately. -/
def RootedTrifurcationBoxAt (G : SimpleGraph V) (ω : G.edgeSet → Bool)
    (U : Set V) (r₀ r₁ r₂ : V) : Prop :=
  {z | OpenConnected G ω (Set.univ \ incidence G U) r₀ z}.Infinite ∧
  {z | OpenConnected G ω (Set.univ \ incidence G U) r₁ z}.Infinite ∧
  {z | OpenConnected G ω (Set.univ \ incidence G U) r₂ z}.Infinite ∧
  ¬ OpenConnected G ω (Set.univ \ incidence G U) r₀ r₁ ∧
  ¬ OpenConnected G ω (Set.univ \ incidence G U) r₀ r₂ ∧
  ¬ OpenConnected G ω (Set.univ \ incidence G U) r₁ r₂ ∧
  OpenConnected G ω Set.univ r₀ r₁ ∧ OpenConnected G ω Set.univ r₀ r₂

lemma rootedTrifurcationBoxAt_iff (U : Set V) :
    TrifurcationBoxAt G ω U ↔ U.Finite ∧
      ∃ r₀ r₁ r₂, RootedTrifurcationBoxAt G ω U r₀ r₁ r₂ := Iff.rfl

lemma RootedTrifurcationBoxAt.trifurcationBoxAt {U : Set V} {r₀ r₁ r₂ : V}
    (hU : U.Finite) (h : RootedTrifurcationBoxAt G ω U r₀ r₁ r₂) :
    TrifurcationBoxAt G ω U := ⟨hU, r₀, r₁, r₂, h⟩

lemma RootedTrifurcationBoxAt.roots_distinct {U : Set V} {r₀ r₁ r₂ : V}
    (h : RootedTrifurcationBoxAt G ω U r₀ r₁ r₂) :
    r₀ ≠ r₁ ∧ r₀ ≠ r₂ ∧ r₁ ≠ r₂ := by
  obtain ⟨-, -, -, h₀₁, h₀₂, h₁₂, -, -⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    apply h₀₁
    rw [heq]
    exact OpenConnected.refl _ _ _
  · intro heq
    apply h₀₂
    rw [heq]
    exact OpenConnected.refl _ _ _
  · intro heq
    apply h₁₂
    rw [heq]
    exact OpenConnected.refl _ _ _

lemma RootedTrifurcationBoxAt.roots_not_mem {U : Set V} {r₀ r₁ r₂ : V}
    (hU : U.Finite) (h : RootedTrifurcationBoxAt G ω U r₀ r₁ r₂) :
    r₀ ∉ U ∧ r₁ ∉ U ∧ r₂ ∉ U := by
  exact ⟨not_mem_of_infinite_clusterAvoid_incidence hU h.1,
    not_mem_of_infinite_clusterAvoid_incidence hU h.2.1,
    not_mem_of_infinite_clusterAvoid_incidence hU h.2.2.1⟩

/-- Every pair of vertices of `C` is joined by an open walk using only
edges internal to `C`; in particular, the walk cannot leave the clump. -/
def PairwiseOpenConnectedOn (G : SimpleGraph V) (ω : G.edgeSet → Bool)
    (C : Set V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, OpenConnected G ω (internal G C) x y

/-- The vertex set of a walk, as a set rather than a list membership predicate. -/
def walkVertexSet {x y : V} (p : G.Walk x y) : Set V := {z | z ∈ p.support}

lemma finite_walkVertexSet {x y : V} (p : G.Walk x y) :
    (walkVertexSet p).Finite := by
  simp [walkVertexSet]

lemma internal_mono_core {C D : Set V} (hCD : C ⊆ D) :
    internal G C ⊆ internal G D := by
  rintro e ⟨heG, heC⟩
  exact ⟨heG, fun x hx => hCD (heC x hx)⟩

/-- An open walk is open in the internal edge set of its own support. -/
lemma isOpenIn_internal_walkVertexSet {r y : V} (p : G.Walk r y)
    (hp : IsOpenIn ω Set.univ p) :
    IsOpenIn ω (internal G (walkVertexSet p)) p := by
  intro d hd
  refine ⟨⟨d.edge_mem, Sym2.forall_mem_pair.mpr ⟨?_, ?_⟩⟩, (hp d hd).2⟩
  · exact p.dart_fst_mem_support_of_mem_darts hd
  · exact p.dart_snd_mem_support_of_mem_darts hd

lemma openConnected_of_mem_walkVertexSet {r y : V} (p : G.Walk r y)
    (hp : IsOpenIn ω Set.univ p) {z : V} (hz : z ∈ walkVertexSet p) :
    OpenConnected G ω (internal G (walkVertexSet p)) r z :=
  ⟨p.takeUntil z hz, isOpenIn_takeUntil p (isOpenIn_internal_walkVertexSet p hp) hz⟩

/-- Two open walks with the same initial vertex have open-connected union of
supports.  This is a statement about actual prefix walks, not an assumed
connectedness property of their vertex sets. -/
lemma pairwiseOpenConnectedOn_union_walkVertexSet {r a b : V}
    (p : G.Walk r a) (q : G.Walk r b)
    (hp : IsOpenIn ω Set.univ p) (hq : IsOpenIn ω Set.univ q) :
    PairwiseOpenConnectedOn G ω (walkVertexSet p ∪ walkVertexSet q) := by
  intro x hx y hy
  have hxr : OpenConnected G ω (internal G (walkVertexSet p ∪ walkVertexSet q)) r x := by
    rcases hx with hx | hx
    · exact (openConnected_of_mem_walkVertexSet p hp hx).mono_edges
        (internal_mono_core Set.subset_union_left)
    · exact (openConnected_of_mem_walkVertexSet q hq hx).mono_edges
        (internal_mono_core Set.subset_union_right)
  have hyr : OpenConnected G ω (internal G (walkVertexSet p ∪ walkVertexSet q)) r y := by
    rcases hy with hy | hy
    · exact (openConnected_of_mem_walkVertexSet p hp hy).mono_edges
        (internal_mono_core Set.subset_union_left)
    · exact (openConnected_of_mem_walkVertexSet q hq hy).mono_edges
        (internal_mono_core Set.subset_union_right)
  exact (openConnected_symm hxr).trans hyr

/-- Mapping an open walk transports any prescribed allowed edge set to its
image.  This is the allowed-set form of the existing avoidance transport. -/
lemma isOpenIn_map_permConfig_allowed (φ : G ≃g G) (ω : G.edgeSet → Bool)
    (A : Set (Sym2 V)) {x y : V} (w : G.Walk x y) (hw : IsOpenIn ω A w) :
    IsOpenIn (permConfig φ ω) (Sym2.map φ '' A) (w.map φ.toHom) := by
  induction w with
  | nil => exact isOpenIn_nil
  | @cons x y z hxy w ih =>
    rw [SimpleGraph.Walk.map_cons, isOpenIn_cons]
    rw [isOpenIn_cons] at hw
    refine ⟨⟨?_, ?_⟩, ih hw.2⟩
    · exact ⟨s(x, y), hw.1.1, by simp⟩
    · have hsame : edgeOf (φ.symm.toHom.map_adj (φ.toHom.map_adj hxy)) = edgeOf hxy := by
        apply Subtype.ext
        simp
      change (permConfig φ ω) (edgeOf (φ.toHom.map_adj hxy)) = true
      rw [permConfig, edgeOf_mapEdgeSet (φ := φ.symm) (φ.toHom.map_adj hxy), hsame]
      exact hw.1.2

lemma image_internal_permConfig_subset (φ : G ≃g G) (C : Set V) :
    Sym2.map φ '' internal G C ⊆ internal G (φ '' C) := by
  rintro e ⟨f, hf, rfl⟩
  induction f using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_mk]
    refine ⟨?_, Sym2.forall_mem_pair.mpr ⟨?_, ?_⟩⟩
    · exact φ.toHom.map_adj hf.1
    · exact ⟨a, hf.2 a (by simp), rfl⟩
    · exact ⟨b, hf.2 b (by simp), rfl⟩

/-- Internally open-connected cores transport exactly under graph automorphisms. -/
theorem pairwiseOpenConnectedOn_image_permConfig (φ : G ≃g G)
    (ω : G.edgeSet → Bool) {C : Set V} (hC : PairwiseOpenConnectedOn G ω C) :
    PairwiseOpenConnectedOn G (permConfig φ ω) (φ '' C) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨w, hw⟩ := hC x hx y hy
  exact ⟨w.map φ.toHom, (isOpenIn_map_permConfig_allowed φ ω (internal G C) w hw).mono_edges
    (image_internal_permConfig_subset φ C)⟩

/-- Rooted strengthening of `TrifurcationBoxAt.mono`.  Besides preserving the
three infinite separated arms after finite enlargement, it records that each
new root is joined to its old root without using an edge incident to the old
box.  The last three conjuncts are precisely the additional joins. -/
theorem rootedTrifurcationBoxAt_mono [G.LocallyFinite] {U W : Set V}
    {r₀ r₁ r₂ : V} (hUW : U ⊆ W) (hW : W.Finite)
    (h : RootedTrifurcationBoxAt G ω U r₀ r₁ r₂) :
    ∃ z₀ z₁ z₂, RootedTrifurcationBoxAt G ω W z₀ z₁ z₂ ∧
      OpenConnected G ω (Set.univ \ incidence G U) r₀ z₀ ∧
      OpenConnected G ω (Set.univ \ incidence G U) r₁ z₁ ∧
      OpenConnected G ω (Set.univ \ incidence G U) r₂ z₂ := by
  obtain ⟨hi₀, hi₁, hi₂, h₀₁, h₀₂, h₁₂, hc₀₁, hc₀₂⟩ := h
  let A := incidence G U
  let B := incidence G W
  have hAB : A ⊆ B := incidence_mono hUW
  have hBA : (B \ A).Finite := (finite_incidence hW).subset Set.sdiff_subset
  obtain ⟨z₀, hi₀', hs₀⟩ := exists_infinite_descendant_of_subset hAB hBA hi₀
  obtain ⟨z₁, hi₁', hs₁⟩ := exists_infinite_descendant_of_subset hAB hBA hi₁
  obtain ⟨z₂, hi₂', hs₂⟩ := exists_infinite_descendant_of_subset hAB hBA hi₂
  have hz₀ : OpenConnected G ω (Set.univ \ A) r₀ z₀ :=
    hs₀ (OpenConnected.refl _ _ _)
  have hz₁ : OpenConnected G ω (Set.univ \ A) r₁ z₁ :=
    hs₁ (OpenConnected.refl _ _ _)
  have hz₂ : OpenConnected G ω (Set.univ \ A) r₂ z₂ :=
    hs₂ (OpenConnected.refl _ _ _)
  have hmono : Set.univ \ B ⊆ Set.univ \ A := by
    intro e he
    exact ⟨he.1, fun heA => he.2 (hAB heA)⟩
  refine ⟨z₀, z₁, z₂, ⟨hi₀', hi₁', hi₂', ?_, ?_, ?_, ?_, ?_⟩, hz₀, hz₁, hz₂⟩
  · intro hc
    apply h₀₁
    exact hz₀.trans ((hc.mono_edges hmono).trans (openConnected_symm hz₁))
  · intro hc
    apply h₀₂
    exact hz₀.trans ((hc.mono_edges hmono).trans (openConnected_symm hz₂))
  · intro hc
    apply h₁₂
    exact hz₁.trans ((hc.mono_edges hmono).trans (openConnected_symm hz₂))
  · exact (openConnected_symm hz₀).mono_edges (Set.subset_univ _) |>.trans <|
      hc₀₁.trans (hz₁.mono_edges (Set.subset_univ _))
  · exact (openConnected_symm hz₀).mono_edges (Set.subset_univ _) |>.trans <|
      hc₀₂.trans (hz₂.mono_edges (Set.subset_univ _))

/-- A genuine finite trifurcation box has a finite open-connected core inside a
finite enlarged trifurcation box.  The enlarged box has three explicit
separated infinite-arm roots `zᵢ`, each openly joined to a nominated core
vertex `cᵢ`.  All three joins are ambient and may pass through other clumps. -/
theorem exists_openConnectedCore_trifurcationBoxAt [G.LocallyFinite]
    {U : Set V} (h : TrifurcationBoxAt G ω U) :
    ∃ W C : Set V, ∃ z₀ z₁ z₂ c₀ c₁ c₂ : V,
      U ⊆ W ∧ W.Finite ∧ C.Finite ∧ C ⊆ W ∧
      PairwiseOpenConnectedOn G ω C ∧
      RootedTrifurcationBoxAt G ω W z₀ z₁ z₂ ∧
      c₀ ∈ C ∧ c₁ ∈ C ∧ c₂ ∈ C ∧
      OpenConnected G ω Set.univ z₀ c₀ ∧
      OpenConnected G ω Set.univ z₁ c₁ ∧
      OpenConnected G ω Set.univ z₂ c₂ ∧
      z₀ ∉ W ∧ z₁ ∉ W ∧ z₂ ∉ W ∧
      z₀ ≠ z₁ ∧ z₀ ≠ z₂ ∧ z₁ ≠ z₂ ∧
      c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ := by
  obtain ⟨hU, r₀, r₁, r₂, hi₀, hi₁, hi₂, h₀₁, h₀₂, h₁₂, hc₀₁, hc₀₂⟩ := h
  have hr : RootedTrifurcationBoxAt G ω U r₀ r₁ r₂ :=
    ⟨hi₀, hi₁, hi₂, h₀₁, h₀₂, h₁₂, hc₀₁, hc₀₂⟩
  obtain ⟨p₀₁, hp₀₁⟩ := hc₀₁
  obtain ⟨p₀₂, hp₀₂⟩ := hc₀₂
  let C : Set V := walkVertexSet p₀₁ ∪ walkVertexSet p₀₂
  let W : Set V := U ∪ C
  have hUW : U ⊆ W := Set.subset_union_left
  have hC : C.Finite := (finite_walkVertexSet p₀₁).union (finite_walkVertexSet p₀₂)
  have hW : W.Finite := hU.union hC
  obtain ⟨z₀, z₁, z₂, hz, hz₀, hz₁, hz₂⟩ :=
    rootedTrifurcationBoxAt_mono hUW hW hr
  have hr₀ : r₀ ∈ C := Or.inl p₀₁.start_mem_support
  have hr₁ : r₁ ∈ C := Or.inl p₀₁.end_mem_support
  have hr₂ : r₂ ∈ C := Or.inr p₀₂.end_mem_support
  have hzout := hz.roots_not_mem hW
  have hzne := hz.roots_distinct
  have hrne := hr.roots_distinct
  refine ⟨W, C, z₀, z₁, z₂, r₀, r₁, r₂, hUW, hW, hC,
    Set.subset_union_right, pairwiseOpenConnectedOn_union_walkVertexSet p₀₁ p₀₂ hp₀₁ hp₀₂,
    hz, hr₀, hr₁, hr₂, ?_, ?_, ?_, hzout.1, hzout.2.1, hzout.2.2,
    hzne.1, hzne.2.1, hzne.2.2, hrne.1, hrne.2.1, hrne.2.2⟩
  · exact (openConnected_symm hz₀).mono_edges (Set.subset_univ _)
  · exact (openConnected_symm hz₁).mono_edges (Set.subset_univ _)
  · exact (openConnected_symm hz₂).mono_edges (Set.subset_univ _)

/-- The unrooted projection is precisely box trifurcation at the enlarged
finer witness; no connectedness of the arbitrary original box was assumed. -/
theorem TrifurcationBoxAt.exists_connectedCore [G.LocallyFinite]
    {U : Set V} (h : TrifurcationBoxAt G ω U) :
    ∃ W C : Set V, U ⊆ W ∧ W.Finite ∧ C.Finite ∧ C ⊆ W ∧
      PairwiseOpenConnectedOn G ω C ∧ TrifurcationBoxAt G ω W := by
  obtain ⟨W, C, z₀, z₁, z₂, c₀, c₁, c₂, hUW, hW, hC, hCW, hconn, hz, _⟩ :=
    exists_openConnectedCore_trifurcationBoxAt h
  exact ⟨W, C, hUW, hW, hC, hCW, hconn, hz.trifurcationBoxAt hW⟩

end FK.BurtonKeane.BoxTrifurcation

-- Fully qualified statement audit for every declaration in this file.
#check @FK.BurtonKeane.BoxTrifurcation.RootedTrifurcationBoxAt
#check @FK.BurtonKeane.BoxTrifurcation.rootedTrifurcationBoxAt_iff
#check @FK.BurtonKeane.BoxTrifurcation.RootedTrifurcationBoxAt.trifurcationBoxAt
#check @FK.BurtonKeane.BoxTrifurcation.RootedTrifurcationBoxAt.roots_distinct
#check @FK.BurtonKeane.BoxTrifurcation.RootedTrifurcationBoxAt.roots_not_mem
#check @FK.BurtonKeane.BoxTrifurcation.PairwiseOpenConnectedOn
#check @FK.BurtonKeane.BoxTrifurcation.walkVertexSet
#check @FK.BurtonKeane.BoxTrifurcation.finite_walkVertexSet
#check @FK.BurtonKeane.BoxTrifurcation.internal_mono_core
#check @FK.BurtonKeane.BoxTrifurcation.isOpenIn_internal_walkVertexSet
#check @FK.BurtonKeane.BoxTrifurcation.openConnected_of_mem_walkVertexSet
#check @FK.BurtonKeane.BoxTrifurcation.pairwiseOpenConnectedOn_union_walkVertexSet
#check @FK.BurtonKeane.BoxTrifurcation.isOpenIn_map_permConfig_allowed
#check @FK.BurtonKeane.BoxTrifurcation.image_internal_permConfig_subset
#check @FK.BurtonKeane.BoxTrifurcation.pairwiseOpenConnectedOn_image_permConfig
#check @FK.BurtonKeane.BoxTrifurcation.rootedTrifurcationBoxAt_mono
#check @FK.BurtonKeane.BoxTrifurcation.exists_openConnectedCore_trifurcationBoxAt
#check @FK.BurtonKeane.BoxTrifurcation.TrifurcationBoxAt.exists_connectedCore

#print axioms FK.BurtonKeane.BoxTrifurcation.RootedTrifurcationBoxAt
#print axioms FK.BurtonKeane.BoxTrifurcation.rootedTrifurcationBoxAt_iff
#print axioms FK.BurtonKeane.BoxTrifurcation.RootedTrifurcationBoxAt.trifurcationBoxAt
#print axioms FK.BurtonKeane.BoxTrifurcation.RootedTrifurcationBoxAt.roots_distinct
#print axioms FK.BurtonKeane.BoxTrifurcation.RootedTrifurcationBoxAt.roots_not_mem
#print axioms FK.BurtonKeane.BoxTrifurcation.PairwiseOpenConnectedOn
#print axioms FK.BurtonKeane.BoxTrifurcation.walkVertexSet
#print axioms FK.BurtonKeane.BoxTrifurcation.finite_walkVertexSet
#print axioms FK.BurtonKeane.BoxTrifurcation.internal_mono_core
#print axioms FK.BurtonKeane.BoxTrifurcation.isOpenIn_internal_walkVertexSet
#print axioms FK.BurtonKeane.BoxTrifurcation.openConnected_of_mem_walkVertexSet
#print axioms FK.BurtonKeane.BoxTrifurcation.pairwiseOpenConnectedOn_union_walkVertexSet
#print axioms FK.BurtonKeane.BoxTrifurcation.isOpenIn_map_permConfig_allowed
#print axioms FK.BurtonKeane.BoxTrifurcation.image_internal_permConfig_subset
#print axioms FK.BurtonKeane.BoxTrifurcation.pairwiseOpenConnectedOn_image_permConfig
#print axioms FK.BurtonKeane.BoxTrifurcation.rootedTrifurcationBoxAt_mono
#print axioms FK.BurtonKeane.BoxTrifurcation.exists_openConnectedCore_trifurcationBoxAt
#print axioms FK.BurtonKeane.BoxTrifurcation.TrifurcationBoxAt.exists_connectedCore
