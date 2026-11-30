import FK.BoxTrifurcation
import FK.BernoulliShift
import FK.FolnerSquareGrid

open scoped Classical ENNReal
open Set MeasureTheory ProbabilityTheory
open CurvatureVariance.Infra.Percolation

namespace FK.BurtonKeane.BoxTrifurcation

open FK.ClusterCover
open FK.BurtonKeane.Automorphism

universe u
variable {V : Type u} {G : SimpleGraph V} {ω : G.edgeSet → Bool}

/-- Close the edges in `A`, leaving every other coordinate unchanged. -/
noncomputable def closeEdges (ω : G.edgeSet → Bool) (A : Set (Sym2 V)) : G.edgeSet → Bool :=
  fun e => if (e : Sym2 V) ∈ A then false else ω e

lemma openConnected_closeEdges_avoid_iff (A D : Set (Sym2 V)) (x y : V) :
    OpenConnected G ω (Set.univ \ (A ∪ D)) x y ↔
      OpenConnected G (closeEdges ω A) (Set.univ \ D) x y := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    intro d hd
    obtain ⟨⟨-, hnot⟩, hopen⟩ := hp d hd
    have hnotA : (d.edge : Sym2 V) ∉ A := fun h => hnot (Or.inl h)
    have hnotD : (d.edge : Sym2 V) ∉ D := fun h => hnot (Or.inr h)
    exact ⟨⟨Set.mem_univ _, hnotD⟩, by simp [closeEdges, hnotA, hopen]⟩
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    intro d hd
    obtain ⟨⟨-, hnotD⟩, hopen⟩ := hp d hd
    have hnotA : (d.edge : Sym2 V) ∉ A := by
      intro hA
      simp [closeEdges, hA] at hopen
    exact ⟨⟨Set.mem_univ _, by simp [hnotA, hnotD]⟩,
      by simpa [closeEdges, hnotA] using hopen⟩

lemma openConnected_symm {A : Set (Sym2 V)} {x y : V}
    (h : OpenConnected G ω A x y) : OpenConnected G ω A y x := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, isOpenIn_reverse p hp⟩

/-- Enlarging a finite forbidden edge set leaves an infinite descendant in
    every infinite old cluster. -/
theorem exists_infinite_descendant_of_subset {A B : Set (Sym2 V)}
    (hAB : A ⊆ B) (hBA : (B \ A).Finite) {x : V}
    (hx : (clusterAvoid G ω A x).Infinite) :
    ∃ z : V, (clusterAvoid G ω B z).Infinite ∧
      clusterAvoid G ω B z ⊆ clusterAvoid G ω A x := by
  let D := B \ A
  let η := closeEdges ω A
  have hAD : A ∪ D = B := by
    ext e
    simp only [D, Set.mem_union, Set.mem_diff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact hAB h
      · exact h
    · intro h
      by_cases he : e ∈ A
      · exact Or.inl he
      · exact Or.inr ⟨h, he⟩
  have hfull : {y | OpenConnected G η Set.univ x y}.Infinite := by
    have heq : {y | OpenConnected G η Set.univ x y} = clusterAvoid G ω A x := by
      ext y
      have h := openConnected_closeEdges_avoid_iff (G := G) (ω := ω) A ∅ x y
      simpa [η, clusterAvoid] using h.symm
    rw [heq]
    exact hx
  obtain ⟨L, hLfin, hlinks, hcover⟩ :=
    exists_finite_cover_in_cluster G η x D hBA
  have hbig : (⋃ z ∈ L, clusterAvoid G η D z).Infinite := by
    apply hfull.mono
    intro y hy
    have hy' : y ∈ clusterAvoid G η ∅ x := by
      simpa [clusterAvoid_empty_eq] using hy
    obtain ⟨z, hzL, hz⟩ := hcover y hy'
    exact Set.mem_iUnion₂.mpr ⟨z, hzL, hz⟩
  have hzExists : ∃ z ∈ L, (clusterAvoid G η D z).Infinite := by
    by_contra hn
    push_neg at hn
    exact hbig (hLfin.biUnion hn)
  obtain ⟨z, hzL, hzinf⟩ := hzExists
  have hzold : clusterAvoid G ω B z = clusterAvoid G η D z := by
    ext y
    have h := openConnected_closeEdges_avoid_iff (G := G) (ω := ω) A D z y
    rw [hAD] at h
    exact h
  refine ⟨z, hzold.symm ▸ hzinf, ?_⟩
  intro y hy
  have hyη : y ∈ clusterAvoid G η D z := hzold ▸ hy
  have hyx : OpenConnected G η Set.univ z x := hlinks z hzL
  have hyx' : OpenConnected G η Set.univ y x :=
    (openConnected_symm hyη).mono_edges (Set.subset_univ _) |>.trans hyx
  have hbase := (openConnected_closeEdges_avoid_iff (G := G) (ω := ω) A ∅ y x).mpr
    (by simpa using hyx')
  have hbase' : OpenConnected G ω (Set.univ \ A) y x := by simpa using hbase
  exact openConnected_symm hbase'

lemma incidence_mono {U W : Set V} (hUW : U ⊆ W) :
    incidence G U ⊆ incidence G W := by
  rintro e ⟨heG, x, hxU, hxe⟩
  exact ⟨heG, x, hUW hxU, hxe⟩

/-- Genuine box trifurcation persists after every finite enlargement of the
    box. Three old infinite clusters have infinite descendants after the larger
    finite incidence cut, and those descendants stay pairwise separated. -/
theorem TrifurcationBoxAt.mono [G.LocallyFinite] {U W : Set V}
    (hUW : U ⊆ W) (hW : W.Finite) (h : TrifurcationBoxAt G ω U) :
    TrifurcationBoxAt G ω W := by
  obtain ⟨hU, r₀, r₁, r₂, hi₀, hi₁, hi₂, h₀₁, h₀₂, h₁₂, hc₀₁, hc₀₂⟩ := h
  let A := incidence G U
  let B := incidence G W
  have hAB : A ⊆ B := incidence_mono hUW
  have hBA : (B \ A).Finite := (finite_incidence hW).subset (Set.diff_subset)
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
  refine ⟨hW, z₀, z₁, z₂, hi₀', hi₁', hi₂', ?_, ?_, ?_, ?_, ?_⟩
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

/-- Positive mass of some finite trifurcation box forces positive mass for one
    fixed finite box. -/
theorem exists_fixed_pos_of_measure_pos_trifurcationBoxEvent [Countable V]
    (μ : Measure (G.edgeSet → Bool))
    (hpos : 0 < μ (TrifurcationBoxEvent G)) :
    ∃ U : Set V, U.Finite ∧ 0 < μ {ω | TrifurcationBoxAt G ω U} := by
  let F := {U : Set V // U.Finite}
  letI : Countable F := Set.Countable.ofPred_finite.to_subtype
  have heq : (⋃ U : F, {ω | TrifurcationBoxAt G ω U.1}) =
      TrifurcationBoxEvent G := by
    ext ω
    constructor
    · intro h
      obtain ⟨U, hU⟩ := Set.mem_iUnion.mp h
      exact ⟨U.1, hU⟩
    · rintro ⟨U, hU⟩
      exact Set.mem_iUnion.mpr ⟨⟨U, hU.1⟩, hU⟩
  have hunion : μ (⋃ U : F, {ω | TrifurcationBoxAt G ω U.1}) ≠ 0 := by
    rw [heq]
    exact ne_of_gt hpos
  obtain ⟨U, hU⟩ := exists_measure_pos_of_not_measure_iUnion_null hunion
  exact ⟨U.1, U.2, hU⟩


/-- The mass of a fixed finite-box trifurcation event is preserved by every
    measure-preserving graph automorphism. -/
lemma measure_trifurcationBoxAt_image_eq [Countable V]
    (μ : Measure (G.edgeSet → Bool)) (φ : G ≃g G)
    (hinv : MeasurePreserving (permConfig φ) μ μ)
    (U : Set V) (hU : U.Finite) :
    μ {ω | TrifurcationBoxAt G ω (φ '' U)} = μ {ω | TrifurcationBoxAt G ω U} := by
  have hpre : permConfig φ ⁻¹' {ω | TrifurcationBoxAt G ω (φ '' U)} =
      {ω | TrifurcationBoxAt G ω U} := by
    ext ω
    exact trifurcationBoxAt_permConfig_iff φ ω U
  calc
    μ {ω | TrifurcationBoxAt G ω (φ '' U)} =
        μ (permConfig φ ⁻¹' {ω | TrifurcationBoxAt G ω (φ '' U)}) :=
      (hinv.measure_preimage
        (measurableSet_trifurcationBoxAt (φ '' U) (hU.image φ)).nullMeasurableSet).symm
    _ = μ {ω | TrifurcationBoxAt G ω U} := congrArg μ hpre

section SquareTiling

open FK.PlaneTopology.GridFrontier
open FK.BernoulliShift.SquareGrid
open FK.BurtonKeane.Folner.SquareGrid

/-- Every finite subset of the square lattice lies in a centered square window. -/
lemma exists_squareWindow_superset {U : Set GridV} (hU : U.Finite) :
    ∃ N : ℕ, U ⊆ (squareWindow N : Set GridV) := by
  let f : GridV → ℕ := fun x => x.1.natAbs + x.2.natAbs
  obtain ⟨N, hN⟩ := (hU.image f).bddAbove
  refine ⟨N, ?_⟩
  intro x hx
  have hf : f x ≤ N := hN ⟨x, hx, rfl⟩
  have hx₁ : x.1.natAbs ≤ N := (Nat.le_add_right _ _).trans hf
  have hx₂ : x.2.natAbs ≤ N := (Nat.le_add_left _ _).trans hf
  have hxcast₁ : (x.1.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hx₁
  have hxcast₂ : (x.2.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hx₂
  have hx₁' : |x.1| ≤ (N : ℤ) := by simpa only [Int.natCast_natAbs] using hxcast₁
  have hx₂' : |x.2| ≤ (N : ℤ) := by simpa only [Int.natCast_natAbs] using hxcast₂
  change x ∈ squareWindow N
  simp only [squareWindow, Finset.mem_product, coordWindow, Finset.mem_Icc]
  exact ⟨abs_le.mp hx₁', abs_le.mp hx₂'⟩

/-- A square translated to have lower-left reference point `v`. -/
def translatedSquare (N : ℕ) (v : GridV) : Set GridV :=
  (fun x => v + x) '' (squareWindow N : Set GridV)

lemma finite_translatedSquare (N : ℕ) (v : GridV) : (translatedSquare N v).Finite :=
  (squareWindow N).finite_toSet.image _

lemma translatedSquare_eq_gridTranslation_image (N : ℕ) (v : GridV) :
    translatedSquare N v = gridTranslationIso v '' (squareWindow N : Set GridV) := rfl

lemma zero_add_translatedSquare (N : ℕ) :
    translatedSquare N 0 = (squareWindow N : Set GridV) := by
  ext x
  simp [translatedSquare]

/-- Spacing for disjoint centered-square translates. -/
def tileSpacing (N : ℕ) : ℤ := 2 * (N : ℤ) + 2

/-- The sparse lattice of square-tile reference points. -/
def tileCenter (N : ℕ) (a : GridV) : GridV :=
  (tileSpacing N * a.1, tileSpacing N * a.2)

lemma tileCenter_injective (N : ℕ) : Function.Injective (tileCenter N) := by
  intro a b h
  have hk : tileSpacing N ≠ 0 := by simp [tileSpacing]; positivity
  apply Prod.ext
  · exact mul_left_cancel₀ hk (congrArg Prod.fst h)
  · exact mul_left_cancel₀ hk (congrArg Prod.snd h)

/-- Distinct sparse-lattice squares are disjoint. -/
lemma disjoint_translatedSquare_tileCenter {N : ℕ} {a b : GridV} (hab : a ≠ b) :
    Disjoint (translatedSquare N (tileCenter N a))
      (translatedSquare N (tileCenter N b)) := by
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  apply hab
  obtain ⟨u, hu, hux⟩ := hxa
  obtain ⟨v, hv, hvx⟩ := hxb
  have heq : tileCenter N a + u = tileCenter N b + v := hux.trans hvx.symm
  have hu' : |u.1| ≤ (N : ℤ) ∧ |u.2| ≤ (N : ℤ) := by
    change u ∈ squareWindow N at hu
    simp only [squareWindow, Finset.mem_product, coordWindow, Finset.mem_Icc] at hu
    exact ⟨abs_le.mpr hu.1, abs_le.mpr hu.2⟩
  have hv' : |v.1| ≤ (N : ℤ) ∧ |v.2| ≤ (N : ℤ) := by
    change v ∈ squareWindow N at hv
    simp only [squareWindow, Finset.mem_product, coordWindow, Finset.mem_Icc] at hv
    exact ⟨abs_le.mpr hv.1, abs_le.mpr hv.2⟩
  have hk : 0 < tileSpacing N := by simp [tileSpacing]; positivity
  have hkval : tileSpacing N = 2 * (N : ℤ) + 2 := rfl
  apply Prod.ext
  · have heq₁ := congrArg Prod.fst heq
    change tileSpacing N * a.1 + u.1 = tileSpacing N * b.1 + v.1 at heq₁
    by_contra hne
    have hu1 := abs_le.mp hu'.1
    have hv1 := abs_le.mp hv'.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd : a.1 + 1 ≤ b.1 := hlt
      have hm : tileSpacing N * (a.1 + 1) ≤ tileSpacing N * b.1 :=
        mul_le_mul_of_nonneg_left hd hk.le
      nlinarith
    · have hd : b.1 + 1 ≤ a.1 := hgt
      have hm : tileSpacing N * (b.1 + 1) ≤ tileSpacing N * a.1 :=
        mul_le_mul_of_nonneg_left hd hk.le
      nlinarith
  · have heq₂ := congrArg Prod.snd heq
    change tileSpacing N * a.2 + u.2 = tileSpacing N * b.2 + v.2 at heq₂
    by_contra hne
    have hu2 := abs_le.mp hu'.2
    have hv2 := abs_le.mp hv'.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd : a.2 + 1 ≤ b.2 := hlt
      have hm : tileSpacing N * (a.2 + 1) ≤ tileSpacing N * b.2 :=
        mul_le_mul_of_nonneg_left hd hk.le
      nlinarith
    · have hd : b.2 + 1 ≤ a.2 := hgt
      have hm : tileSpacing N * (b.2 + 1) ≤ tileSpacing N * a.2 :=
        mul_le_mul_of_nonneg_left hd hk.le
      nlinarith

/-- Positive mass of the some-box event selects a fixed square whose every
    sparse-lattice translate has the same positive mass, with pairwise-disjoint
    carriers. No overlapping boxes are involved in the resulting count. -/
theorem exists_positive_disjoint_square_tiles [Countable GridV]
    (μ : Measure (gridGraph.edgeSet → Bool))
    (hinv : ∀ φ : gridGraph ≃g gridGraph,
      MeasurePreserving (permConfig φ) μ μ)
    (hpos : 0 < μ (TrifurcationBoxEvent gridGraph)) :
    ∃ N : ℕ,
      0 < μ {ω | TrifurcationBoxAt gridGraph ω (squareWindow N : Set GridV)} ∧
      (∀ a : GridV,
        μ {ω | TrifurcationBoxAt gridGraph ω
          (translatedSquare N (tileCenter N a))} =
        μ {ω | TrifurcationBoxAt gridGraph ω (squareWindow N : Set GridV)}) ∧
      (∀ {a b : GridV}, a ≠ b →
        Disjoint (translatedSquare N (tileCenter N a))
          (translatedSquare N (tileCenter N b))) := by
  obtain ⟨U, hU, hUpos⟩ := exists_fixed_pos_of_measure_pos_trifurcationBoxEvent μ hpos
  obtain ⟨N, hUN⟩ := exists_squareWindow_superset hU
  have hsub : {ω | TrifurcationBoxAt gridGraph ω U} ⊆
      {ω | TrifurcationBoxAt gridGraph ω (squareWindow N : Set GridV)} := by
    intro ω hω
    exact TrifurcationBoxAt.mono hUN (squareWindow N).finite_toSet hω
  have hNpos : 0 < μ {ω | TrifurcationBoxAt gridGraph ω
      (squareWindow N : Set GridV)} := lt_of_lt_of_le hUpos (measure_mono hsub)
  refine ⟨N, hNpos, ?_, fun {_ _} h => disjoint_translatedSquare_tileCenter h⟩
  intro a
  rw [translatedSquare_eq_gridTranslation_image]
  exact measure_trifurcationBoxAt_image_eq μ (gridTranslationIso (tileCenter N a))
    (hinv _) (squareWindow N : Set GridV) (squareWindow N).finite_toSet


/-- Linear side parameter of a square containing every sparse tile indexed by
    the `n`-square. -/
def tileBound (N n : ℕ) : ℕ := (2 * N + 2) * n + N

lemma translatedSquare_tileCenter_subset_squareWindow {N n : ℕ} {a : GridV}
    (ha : a ∈ squareWindow n) :
    translatedSquare N (tileCenter N a) ⊆ (squareWindow (tileBound N n) : Set GridV) := by
  have ha' : |a.1| ≤ (n : ℤ) ∧ |a.2| ≤ (n : ℤ) := by
    change a ∈ squareWindow n at ha
    simp only [squareWindow, Finset.mem_product, coordWindow, Finset.mem_Icc] at ha
    exact ⟨abs_le.mpr ha.1, abs_le.mpr ha.2⟩
  intro x hx
  obtain ⟨u, hu, rfl⟩ := hx
  have hu' : |u.1| ≤ (N : ℤ) ∧ |u.2| ≤ (N : ℤ) := by
    change u ∈ squareWindow N at hu
    simp only [squareWindow, Finset.mem_product, coordWindow, Finset.mem_Icc] at hu
    exact ⟨abs_le.mpr hu.1, abs_le.mpr hu.2⟩
  have hk : 0 ≤ tileSpacing N := by simp [tileSpacing]; positivity
  have hb₁ : |tileSpacing N * a.1 + u.1| ≤ (tileBound N n : ℤ) := by
    calc
      |tileSpacing N * a.1 + u.1| ≤ |tileSpacing N * a.1| + |u.1| := abs_add_le _ _
      _ = tileSpacing N * |a.1| + |u.1| := by rw [abs_mul, abs_of_nonneg hk]
      _ ≤ tileSpacing N * (n : ℤ) + (N : ℤ) :=
        add_le_add (mul_le_mul_of_nonneg_left ha'.1 hk) hu'.1
      _ = (tileBound N n : ℤ) := by
        simp only [tileBound, tileSpacing, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hb₂ : |tileSpacing N * a.2 + u.2| ≤ (tileBound N n : ℤ) := by
    calc
      |tileSpacing N * a.2 + u.2| ≤ |tileSpacing N * a.2| + |u.2| := abs_add_le _ _
      _ = tileSpacing N * |a.2| + |u.2| := by rw [abs_mul, abs_of_nonneg hk]
      _ ≤ tileSpacing N * (n : ℤ) + (N : ℤ) :=
        add_le_add (mul_le_mul_of_nonneg_left ha'.2 hk) hu'.2
      _ = (tileBound N n : ℤ) := by
        simp only [tileBound, tileSpacing, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  change tileCenter N a + u ∈ squareWindow (tileBound N n)
  simp only [squareWindow, Finset.mem_product, coordWindow, Finset.mem_Icc]
  exact ⟨abs_le.mp hb₁, abs_le.mp hb₂⟩

/-- Tile centres indexed by an ordinary centred square. -/
noncomputable def tileIndexWindow (N n : ℕ) : Finset GridV :=
  (squareWindow n).image (tileCenter N)

lemma tileIndexWindow_nonempty (N n : ℕ) : (tileIndexWindow N n).Nonempty := by
  classical
  exact (squareWindow_nonempty n).image _

@[simp] lemma card_tileIndexWindow (N n : ℕ) :
    (tileIndexWindow N n).card = (squareWindow n).card := by
  classical
  exact Finset.card_image_of_injective _ (tileCenter_injective N)

/-- The event that a prescribed square translate is a genuine trifurcation box. -/
def squareTileTrifurcationEvent (N : ℕ) (v : GridV) : Set (gridGraph.edgeSet → Bool) :=
  {ω | TrifurcationBoxAt gridGraph ω (translatedSquare N v)}

lemma measurableSet_squareTileTrifurcationEvent (N : ℕ) (v : GridV) :
    MeasurableSet (squareTileTrifurcationEvent N v) :=
  measurableSet_trifurcationBoxAt _ (finite_translatedSquare N v)

lemma measure_squareTileTrifurcationEvent
    (μ : Measure (gridGraph.edgeSet → Bool))
    (hinv : ∀ φ : gridGraph ≃g gridGraph, MeasurePreserving (permConfig φ) μ μ)
    (N : ℕ) (v : GridV) :
    μ (squareTileTrifurcationEvent N v) =
      μ {ω | TrifurcationBoxAt gridGraph ω (squareWindow N : Set GridV)} := by
  change μ {ω | TrifurcationBoxAt gridGraph ω (translatedSquare N v)} = _
  rw [translatedSquare_eq_gridTranslation_image]
  exact measure_trifurcationBoxAt_image_eq μ (gridTranslationIso v) (hinv _)
    (squareWindow N : Set GridV) (squareWindow N).finite_toSet

/-- A perimeter-type configurationwise estimate for the explicit sparse tiles
    forces the fixed-square event to have zero mass. This isolates exactly the
    finite graph input still needed; no overlapping-box estimate occurs here. -/
theorem measure_squareWindow_trifurcation_eq_zero_of_tile_count
    (μ : Measure (gridGraph.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (hinv : ∀ φ : gridGraph ≃g gridGraph, MeasurePreserving (permConfig φ) μ μ)
    (N C D : ℕ)
    (hbound : ∀ n (ω : gridGraph.edgeSet → Bool),
      Folner.markedCount (squareTileTrifurcationEvent N) (tileIndexWindow N n) ω ≤
        C * tileBound N n + D) :
    μ {ω | TrifurcationBoxAt gridGraph ω (squareWindow N : Set GridV)} = 0 := by
  have hb (n : ℕ) : C * tileBound N n + D =
      (C * (2 * N + 2)) * n + (C * N + D) := by
    simp only [tileBound]
    ring
  apply Folner.eq_zero_of_folner (μ := μ) (squareTileTrifurcationEvent N)
    (measurableSet_squareTileTrifurcationEvent N) (tileIndexWindow N)
    (fun n => C * tileBound N n + D) (tileIndexWindow_nonempty N) hbound
  · have hlim := tendsto_affine_div_card_squareWindow (C * (2 * N + 2)) (C * N + D)
    simpa only [card_tileIndexWindow, hb] using hlim
  · intro n v hv
    rw [measure_squareTileTrifurcationEvent μ hinv]

/-- If the explicit disjoint-tile estimate holds at every scale, the global
    some-finite-box event is null. -/
theorem measure_trifurcationBoxEvent_eq_zero_of_tile_count
    (μ : Measure (gridGraph.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (hinv : ∀ φ : gridGraph ≃g gridGraph, MeasurePreserving (permConfig φ) μ μ)
    (hcount : ∀ N : ℕ, ∃ C D : ℕ, ∀ n (ω : gridGraph.edgeSet → Bool),
      Folner.markedCount (squareTileTrifurcationEvent N) (tileIndexWindow N n) ω ≤
        C * tileBound N n + D) :
    μ (TrifurcationBoxEvent gridGraph) = 0 := by
  by_contra hne
  have hpos : 0 < μ (TrifurcationBoxEvent gridGraph) := pos_iff_ne_zero.mpr hne
  obtain ⟨N, hNpos, -⟩ := exists_positive_disjoint_square_tiles μ hinv hpos
  obtain ⟨C, D, hbound⟩ := hcount N
  have hzero := measure_squareWindow_trifurcation_eq_zero_of_tile_count
    μ hinv N C D hbound
  exact (ne_of_gt hNpos) hzero

/-- Under finite-pattern insertion tolerance and automorphism invariance, the
    same disjoint-tile estimate excludes three separated infinite clusters. -/
theorem measure_threeInfiniteClusters_eq_zero_of_tile_count
    (hG : gridGraph.Connected) (μ : Measure (gridGraph.edgeSet → Bool))
    [IsProbabilityMeasure μ] (hins : FinitePatternInsertionTolerance μ)
    (hinv : ∀ φ : gridGraph ≃g gridGraph, MeasurePreserving (permConfig φ) μ μ)
    (hcount : ∀ N : ℕ, ∃ C D : ℕ, ∀ n (ω : gridGraph.edgeSet → Bool),
      Folner.markedCount (squareTileTrifurcationEvent N) (tileIndexWindow N n) ω ≤
        C * tileBound N n + D) :
    μ {ω | ThreeInfiniteClusters gridGraph ω} = 0 := by
  by_contra hne
  have hS : 0 < μ {ω | ThreeInfiniteClusters gridGraph ω} := pos_iff_ne_zero.mpr hne
  have hbox : 0 < μ (TrifurcationBoxEvent gridGraph) :=
    measure_pos_trifurcationBoxEvent_of_threeInfinite hG μ hins hS
  have hzero := measure_trifurcationBoxEvent_eq_zero_of_tile_count μ hinv hcount
  exact (ne_of_gt hbox) hzero

end SquareTiling

end FK.BurtonKeane.BoxTrifurcation

-- Principal statement types retained verbatim in the fresh build log.
#check @FK.BurtonKeane.BoxTrifurcation.exists_infinite_descendant_of_subset
#check @FK.BurtonKeane.BoxTrifurcation.TrifurcationBoxAt.mono
#check @FK.BurtonKeane.BoxTrifurcation.exists_fixed_pos_of_measure_pos_trifurcationBoxEvent
#check @FK.BurtonKeane.BoxTrifurcation.measure_trifurcationBoxAt_image_eq
#check @FK.BurtonKeane.BoxTrifurcation.exists_squareWindow_superset
#check @FK.BurtonKeane.BoxTrifurcation.disjoint_translatedSquare_tileCenter
#check @FK.BurtonKeane.BoxTrifurcation.exists_positive_disjoint_square_tiles
#check @FK.BurtonKeane.BoxTrifurcation.translatedSquare_tileCenter_subset_squareWindow
#check @FK.BurtonKeane.BoxTrifurcation.measure_squareWindow_trifurcation_eq_zero_of_tile_count
#check @FK.BurtonKeane.BoxTrifurcation.measure_trifurcationBoxEvent_eq_zero_of_tile_count
#check @FK.BurtonKeane.BoxTrifurcation.measure_threeInfiniteClusters_eq_zero_of_tile_count

-- 01
#print axioms FK.BurtonKeane.BoxTrifurcation.closeEdges
-- 02
#print axioms FK.BurtonKeane.BoxTrifurcation.openConnected_closeEdges_avoid_iff
-- 03
#print axioms FK.BurtonKeane.BoxTrifurcation.openConnected_symm
-- 04
#print axioms FK.BurtonKeane.BoxTrifurcation.exists_infinite_descendant_of_subset
-- 05
#print axioms FK.BurtonKeane.BoxTrifurcation.incidence_mono
-- 06
#print axioms FK.BurtonKeane.BoxTrifurcation.TrifurcationBoxAt.mono
-- 07
#print axioms FK.BurtonKeane.BoxTrifurcation.exists_fixed_pos_of_measure_pos_trifurcationBoxEvent
-- 08
#print axioms FK.BurtonKeane.BoxTrifurcation.measure_trifurcationBoxAt_image_eq
-- 09
#print axioms FK.BurtonKeane.BoxTrifurcation.exists_squareWindow_superset
-- 10
#print axioms FK.BurtonKeane.BoxTrifurcation.translatedSquare
-- 11
#print axioms FK.BurtonKeane.BoxTrifurcation.finite_translatedSquare
-- 12
#print axioms FK.BurtonKeane.BoxTrifurcation.translatedSquare_eq_gridTranslation_image
-- 13
#print axioms FK.BurtonKeane.BoxTrifurcation.zero_add_translatedSquare
-- 14
#print axioms FK.BurtonKeane.BoxTrifurcation.tileSpacing
-- 15
#print axioms FK.BurtonKeane.BoxTrifurcation.tileCenter
-- 16
#print axioms FK.BurtonKeane.BoxTrifurcation.tileCenter_injective
-- 17
#print axioms FK.BurtonKeane.BoxTrifurcation.disjoint_translatedSquare_tileCenter
-- 18
#print axioms FK.BurtonKeane.BoxTrifurcation.exists_positive_disjoint_square_tiles
-- 19
#print axioms FK.BurtonKeane.BoxTrifurcation.tileBound
-- 20
#print axioms FK.BurtonKeane.BoxTrifurcation.translatedSquare_tileCenter_subset_squareWindow
-- 21
#print axioms FK.BurtonKeane.BoxTrifurcation.tileIndexWindow
-- 22
#print axioms FK.BurtonKeane.BoxTrifurcation.tileIndexWindow_nonempty
-- 23
#print axioms FK.BurtonKeane.BoxTrifurcation.card_tileIndexWindow
-- 24
#print axioms FK.BurtonKeane.BoxTrifurcation.squareTileTrifurcationEvent
-- 25
#print axioms FK.BurtonKeane.BoxTrifurcation.measurableSet_squareTileTrifurcationEvent
-- 26
#print axioms FK.BurtonKeane.BoxTrifurcation.measure_squareTileTrifurcationEvent
-- 27
#print axioms FK.BurtonKeane.BoxTrifurcation.measure_squareWindow_trifurcation_eq_zero_of_tile_count
-- 28
#print axioms FK.BurtonKeane.BoxTrifurcation.measure_trifurcationBoxEvent_eq_zero_of_tile_count
-- 29
#print axioms FK.BurtonKeane.BoxTrifurcation.measure_threeInfiniteClusters_eq_zero_of_tile_count
