import FK.TerminalForest
import FK.TrifurcationBoxFolner
import FK.ConnectedTrifurcationCore
import FK.SourceBoundary

/-!
# Sparse-tile terminal-forest assembly

This file contains the configurationwise counting step between disjoint
open-preconnected clumps and the sparse-tile Følner interface.  All clumps are
contracted simultaneously.  A marked tile is mapped to the class of its
nominated representative; disjointness makes this map injective.
-/

open scoped Classical BigOperators ENNReal
open Set MeasureTheory ProbabilityTheory
open CurvatureVariance.Infra.Percolation

namespace FK.BurtonKeane.SparseTileAssembly

open FK.BurtonKeane.BoxTrifurcation
open FK.BurtonKeane.BoxComponentContraction
open FK.BurtonKeane.TerminalForest
open FK.BurtonKeane.Automorphism
open FK.BurtonKeane.Folner
open FK.BurtonKeane.Folner.SquareGrid
open FK.PlaneTopology.GridFrontier

universe u v w

/-- Three terminals reachable from `x` whose pairwise connections must use an
edge incident to the whole clump `U`.  The terminals themselves lie outside
`U` and in the nominated finite terminal set `B`. -/
def ThreeClumpBoundaryTerminals {V : Type u} (G : SimpleGraph V)
    (U : Set V) (B : Finset V) (x : V) : Prop :=
  ∃ a b c : V, a ∈ B ∧ b ∈ B ∧ c ∈ B ∧
    a ∉ U ∧ b ∉ U ∧ c ∉ U ∧
    G.Reachable x a ∧ G.Reachable x b ∧ G.Reachable x c ∧
    ¬ IncidenceAvoids G U a b ∧
    ¬ IncidenceAvoids G U a c ∧
    ¬ IncidenceAvoids G U b c

/-- Reindexing a marked count to the subtype of a finite index window does not
change it. -/
lemma markedCount_univ_subtype {α : Type v} {Ω : Type w} [DecidableEq α]
    (A : α → Set Ω) (F : Finset α) (ω : Ω) :
    markedCount (fun i : F => A i.1) Finset.univ ω = markedCount A F ω := by
  classical
  unfold markedCount
  rw [Finset.univ_eq_attach]
  change (F.attach.filter fun i : F => ω ∈ A i.1).card = _
  rw [Finset.filter_attach (fun v => ω ∈ A v) F, Finset.card_map,
    Finset.card_attach]


/-- Marked-only form of the reindexed terminal-forest count.  Injectivity is
required only on indices which are actually marked in `ω`. -/
theorem markedCount_le_card_of_reindexed_marked
    {V : Type u} [Fintype V] [DecidableEq V]
    {α : Type v} {Ω : Type w} [DecidableEq α]
    (f : α → V) (A : α → Set Ω) (G : SimpleGraph V)
    (F : Finset α) (B : Finset V) (ω : Ω)
    (hf : Set.InjOn f ((F.filter fun x => ω ∈ A x) : Set α))
    (harms : ∀ x ∈ F, ω ∈ A x → ThreeBoundaryTerminals G B (f x)) :
    markedCount A F ω ≤ B.card := by
  classical
  let X := F.filter fun x => ω ∈ A x
  have hfX : Set.InjOn f (X : Set α) := hf
  have hcard : (X.image f).card = X.card := Finset.card_image_of_injOn hfX
  change X.card ≤ B.card
  rw [← hcard]
  apply card_le_card_of_threeBoundaryTerminals
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact harms x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2

/-- Simultaneous finite clump contraction gives a configurationwise marked
count bound.  The index type of the clumps is the finite subtype of `F`.
There is no assumption that different clumps lie in the original tiles, nor
any bound on their sizes. -/
theorem markedCount_le_card_of_clump_terminals
    {V : Type u} [Fintype V] [DecidableEq V]
    {α : Type v} {Ω : Type w} [DecidableEq α]
    (A : α → Set Ω) (F : Finset α) (G : SimpleGraph V)
    (U : F → Set V) (r : F → V) (B : Finset V)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hconn : ∀ i, (G.induce (U i)).Preconnected) (ω : Ω)
    (hr : ∀ i : F, ω ∈ A i.1 → r i ∈ U i)
    (harms : ∀ i : F, ω ∈ A i.1 →
      ThreeClumpBoundaryTerminals G (U i) B (r i)) :
    markedCount A F ω ≤ B.card := by
  classical
  let hClass : MultiClump.ClassConnected G U hdisj :=
    MultiClump.classConnected_of_preconnected_induce hconn
  let Bc : Finset (MultiClump.Vertex U hdisj) :=
    B.image (MultiClump.collapse U hdisj)
  have hcount := markedCount_le_card_of_reindexed_marked
    (fun i : F => MultiClump.collapse U hdisj (r i))
    (fun i : F => A i.1) (MultiClump.contract G U hdisj)
    Finset.univ Bc ω (fun i hi j hj hij => by
      have hiA := (Finset.mem_filter.mp hi).2
      have hjA := (Finset.mem_filter.mp hj).2
      by_contra hne
      have hrj : r j ∉ U i := by
        intro hjmem
        exact Set.disjoint_left.mp (hdisj hne) hjmem (hr j hjA)
      exact MultiClump.ne_collapse_of_not_mem (hr i hiA) hrj hij) (by
      intro i _ hi
      obtain ⟨a, b, c, haB, hbB, hcB, haU, hbU, hcU,
        hra, hrb, hrc, hab, hac, hbc⟩ := harms i hi
      exact MultiClump.threeBoundaryTerminals_contract hClass (hr i hi)
        haU hbU hcU
        (Finset.mem_image.mpr ⟨a, haB, rfl⟩)
        (Finset.mem_image.mpr ⟨b, hbB, rfl⟩)
        (Finset.mem_image.mpr ⟨c, hcB, rfl⟩)
        hra hrb hrc hab hac hbc)
  rw [markedCount_univ_subtype] at hcount
  exact hcount.trans Finset.card_image_le



/-- A first-exit prefix, preserving both the allowed open edge set and the
fact that every prefix vertex is still in the region. -/
theorem exists_regionBoundary_prefix
    {V : Type u} {G : SimpleGraph V} {ω : G.edgeSet → Bool}
    {A : Set (Sym2 V)} {R : Finset V} {a b : V}
    (ha : a ∈ R) (p : G.Walk a b) (hp : IsOpenIn ω A p) (hb : b ∉ R) :
    ∃ w : V, FK.SourceUniqueness.IsRegionBoundary G R w ∧
      ∃ q : G.Walk a w, IsOpenIn ω A q ∧
        ∀ z ∈ q.support, z ∈ R := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons a b c hab q ih =>
      rw [isOpenIn_cons] at hp
      by_cases hbR : b ∈ R
      · obtain ⟨w, hw, r, hr, hrR⟩ := ih hbR hp.2 hb
        refine ⟨w, hw, SimpleGraph.Walk.cons hab r, isOpenIn_cons.mpr ⟨hp.1, hr⟩, ?_⟩
        intro z hz
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ha
        · exact hrR z hz
      · refine ⟨a, ⟨ha, b, hbR, hab⟩, SimpleGraph.Walk.nil, isOpenIn_nil, ?_⟩
        intro z hz
        rw [SimpleGraph.Walk.mem_support_nil_iff] at hz
        exact hz ▸ ha

/-- Choose a first-exit terminal on an infinite incidence-avoiding arm.  The
new terminal is outside the clump and retains both its avoiding connection to
the old arm root and its ambient connection to the clump representative. -/
theorem exists_regionBoundary_terminal_of_infinite_arm
    {V : Type u} {G : SimpleGraph V} {ω : G.edgeSet → Bool}
    {U : Set V} (hU : U.Finite) {R : Finset V} {a x : V}
    (haR : a ∈ R)
    (hinf : {z | OpenConnected G ω (Set.univ \ incidence G U) a z}.Infinite)
    (hxa : OpenConnected G ω Set.univ x a) :
    ∃ w : V, FK.SourceUniqueness.IsRegionBoundary G R w ∧ w ∉ U ∧
      OpenConnected G ω (Set.univ \ incidence G U) a w ∧
      OpenConnected G ω Set.univ x w := by
  classical
  have haU : a ∉ U := not_mem_of_infinite_clusterAvoid_incidence hU hinf
  obtain ⟨y, hy, hyR⟩ := hinf.exists_notMem_finset R
  obtain ⟨p, hp⟩ := hy
  obtain ⟨w, hw, q, hq, hqR⟩ := exists_regionBoundary_prefix haR p hp hyR
  have haw : OpenConnected G ω (Set.univ \ incidence G U) a w := ⟨q, hq⟩
  have hwU : w ∉ U :=
    not_mem_of_mem_support_of_avoidIncidence haU q hq w q.end_mem_support
  exact ⟨w, hw, hwU, haw,
    hxa.trans (haw.mono_edges (Set.subset_univ _))⟩

/-- On the square grid, a vertex of a centred square with a neighbour outside
that square is on the actual four-side `squareBoundary`. -/
lemma mem_squareBoundary_of_isRegionBoundary {M : ℕ} {w : GridV}
    (hw : FK.SourceUniqueness.IsRegionBoundary gridGraph (squareWindow M) w) :
    w ∈ squareBoundary M := by
  obtain ⟨hwR, x, hxR, hwx⟩ := hw
  have hwc : w.1 ∈ coordWindow M ∧ w.2 ∈ coordWindow M := by
    simpa only [squareWindow, Finset.mem_product] using hwR
  have hmem : w.1 ∈ sideCoordinates M ∨ w.2 ∈ sideCoordinates M →
      w ∈ squareBoundary M := by
    intro h
    simp only [squareBoundary, Finset.mem_union, Finset.mem_product]
    rcases h with h | h
    · exact Or.inl ⟨h, hwc.2⟩
    · exact Or.inr ⟨hwc.1, h⟩
  apply hmem
  by_contra hn
  have hw1 : w.1 ∉ sideCoordinates M := fun h => hn (Or.inl h)
  have hw2 : w.2 ∉ sideCoordinates M := fun h => hn (Or.inr h)
  simp only [sideCoordinates, Finset.mem_insert, Finset.mem_singleton,
    not_or] at hw1 hw2
  have hb1 := hwc.1
  have hb2 := hwc.2
  simp only [coordWindow, Finset.mem_Icc] at hb1 hb2
  change gridAdj w x at hwx
  apply hxR
  simp only [squareWindow, Finset.mem_product, coordWindow, Finset.mem_Icc]
  rcases hwx with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
    constructor <;> omega


/-- A rooted genuine trifurcation, with its three arm roots inside the chosen
square, yields three actual square-boundary terminals in the global open
graph.  The arms are not assumed finite: each is truncated at its first exit. -/
theorem threeClumpBoundaryTerminals_openGraph_rooted
    {ω : gridGraph.edgeSet → Bool} {U : Set GridV} (hU : U.Finite)
    {M : ℕ} {a b c x : GridV}
    (hR : RootedTrifurcationBoxAt gridGraph ω U a b c)
    (haR : a ∈ squareWindow M) (hbR : b ∈ squareWindow M)
    (hcR : c ∈ squareWindow M)
    (hxa : OpenConnected gridGraph ω Set.univ x a)
    (hxb : OpenConnected gridGraph ω Set.univ x b)
    (hxc : OpenConnected gridGraph ω Set.univ x c) :
    ThreeClumpBoundaryTerminals (openGraph gridGraph (openSet ω)) U
      (squareBoundary M) x := by
  obtain ⟨hia, hib, hic, hab, hac, hbc, -, -⟩ := hR
  obtain ⟨a', haB, haU, haa', hxa'⟩ :=
    exists_regionBoundary_terminal_of_infinite_arm hU haR hia hxa
  obtain ⟨b', hbB, hbU, hbb', hxb'⟩ :=
    exists_regionBoundary_terminal_of_infinite_arm hU hbR hib hxb
  obtain ⟨c', hcB, hcU, hcc', hxc'⟩ :=
    exists_regionBoundary_terminal_of_infinite_arm hU hcR hic hxc
  refine ⟨a', b', c',
    mem_squareBoundary_of_isRegionBoundary haB,
    mem_squareBoundary_of_isRegionBoundary hbB,
    mem_squareBoundary_of_isRegionBoundary hcB,
    haU, hbU, hcU,
    (reachable_openGraph_openSet_iff ω x a').mpr hxa',
    (reachable_openGraph_openSet_iff ω x b').mpr hxb',
    (reachable_openGraph_openSet_iff ω x c').mpr hxc', ?_, ?_, ?_⟩
  · intro h
    have h' := (incidenceAvoids_openGraph_iff (G := gridGraph) (U := U) ω).mp h
    exact hab (haa'.trans (h'.trans (openConnected_symm hbb')))
  · intro h
    have h' := (incidenceAvoids_openGraph_iff (G := gridGraph) (U := U) ω).mp h
    exact hac (haa'.trans (h'.trans (openConnected_symm hcc')))
  · intro h
    have h' := (incidenceAvoids_openGraph_iff (G := gridGraph) (U := U) ω).mp h
    exact hbc (hbb'.trans (h'.trans (openConnected_symm hcc')))

/-- Embed a smaller finite vertex set into the subtype of a larger one. -/
def embedFinset {V : Type u} [DecidableEq V] {R S : Finset V}
    (hRS : R ⊆ S) : Finset S :=
  R.attach.map ⟨fun x => ⟨x.1, hRS x.2⟩, fun a b h => by
    apply Subtype.ext
    exact congrArg (fun z : S => (z : V)) h⟩

@[simp] lemma card_embedFinset {V : Type u} [DecidableEq V] {R S : Finset V}
    (hRS : R ⊆ S) : (embedFinset hRS).card = R.card := by
  simp [embedFinset]

@[simp] lemma mem_embedFinset {V : Type u} [DecidableEq V] {R S : Finset V}
    (hRS : R ⊆ S) (x : S) : x ∈ embedFinset hRS ↔ x.1 ∈ R := by
  unfold embedFinset
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, -, hax⟩
    have hval : a.1 = x.1 := congrArg (fun z : S => (z : V)) hax
    rw [← hval]
    exact a.2
  · intro hx
    refine ⟨⟨x.1, hx⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    rfl

/-- The actual open graph restricted to a finite set of square-grid vertices. -/
def finiteOpenGraph (ω : gridGraph.edgeSet → Bool) (S : Finset GridV) :
    SimpleGraph S :=
  (openGraph gridGraph (openSet ω)).induce (S : Set GridV)

/-- Exactly the finite geometric input needed by the sparse-tile count at one
scale and in one configuration.  The counting square is one lattice step larger
than `tileBound`, so its boundary is not trapped inside an original tile.  The
ambient set may be larger than that square.  Clumps are arbitrary subsets of the
ambient set: in particular, no
bound by the original tile and no cardinality/radius bound is asserted. -/
structure SparseTileClumpCertificate (N n : ℕ)
    (ω : gridGraph.edgeSet → Bool) where
  vertices : Finset GridV
  window_subset : squareWindow (tileBound N n + 1) ⊆ vertices
  clump : ↥(tileIndexWindow N n) → Set vertices
  representative : ↥(tileIndexWindow N n) → vertices
  representative_mem : ∀ i, ω ∈ squareTileTrifurcationEvent N i.1 →
    representative i ∈ clump i
  disjoint : Pairwise (fun i j => Disjoint (clump i) (clump j))
  preconnected : ∀ i,
    ((finiteOpenGraph ω vertices).induce (clump i)).Preconnected
  arms : ∀ i, ω ∈ squareTileTrifurcationEvent N i.1 →
    ThreeClumpBoundaryTerminals (finiteOpenGraph ω vertices) (clump i)
      (embedFinset (fun _ hx =>
        window_subset (squareBoundary_subset_squareWindow (tileBound N n + 1) hx)))
      (representative i)

/-- The actual sparse-tile count is bounded by the explicitly nominated square
boundary whenever the disjoint-clump certificate is present. -/
theorem markedCount_le_squareBoundary_of_certificate {N n : ℕ}
    {ω : gridGraph.edgeSet → Bool} (c : SparseTileClumpCertificate N n ω) :
    markedCount (squareTileTrifurcationEvent N) (tileIndexWindow N n) ω ≤
      (squareBoundary (tileBound N n + 1)).card := by
  let hB : squareBoundary (tileBound N n + 1) ⊆ c.vertices := fun _ hx =>
    c.window_subset (squareBoundary_subset_squareWindow (tileBound N n + 1) hx)
  have h := markedCount_le_card_of_clump_terminals
    (squareTileTrifurcationEvent N) (tileIndexWindow N n)
    (finiteOpenGraph ω c.vertices) c.clump c.representative (embedFinset hB)
    c.disjoint c.preconnected ω c.representative_mem (fun i hi => c.arms i hi)
  simpa only [card_embedFinset] using h

/-- The geometric boundary estimate in the affine form consumed directly by
`measure_squareWindow_trifurcation_eq_zero_of_tile_count`. -/
theorem markedCount_le_affine_of_certificate {N n : ℕ}
    {ω : gridGraph.edgeSet → Bool} (c : SparseTileClumpCertificate N n ω) :
    markedCount (squareTileTrifurcationEvent N) (tileIndexWindow N n) ω ≤
      8 * tileBound N n + 12 := by
  calc
    markedCount (squareTileTrifurcationEvent N) (tileIndexWindow N n) ω ≤
        (squareBoundary (tileBound N n + 1)).card :=
      markedCount_le_squareBoundary_of_certificate c
    _ ≤ 8 * (tileBound N n + 1) + 4 := card_squareBoundary_le _
    _ = 8 * tileBound N n + 12 := by ring

/-- At each fixed tile size, the sparse tile certificates are the sole finite
geometric input to the established Følner positive-mass argument. -/
theorem measure_squareWindow_trifurcation_eq_zero_of_certificates
    (μ : Measure (gridGraph.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (hinv : ∀ φ : gridGraph ≃g gridGraph,
      MeasurePreserving (permConfig φ) μ μ)
    (N : ℕ)
    (hcert : ∀ n (ω : gridGraph.edgeSet → Bool),
      Nonempty (SparseTileClumpCertificate N n ω)) :
    μ {ω | TrifurcationBoxAt gridGraph ω (squareWindow N : Set GridV)} = 0 := by
  apply measure_squareWindow_trifurcation_eq_zero_of_tile_count μ hinv N 8 12
  intro n ω
  exact markedCount_le_affine_of_certificate (hcert n ω).some

/-- Configurationwise sparse-tile certificates at every scale exclude the
some-finite-box event under the exact existing translation-invariance scope. -/
theorem measure_trifurcationBoxEvent_eq_zero_of_certificates
    (μ : Measure (gridGraph.edgeSet → Bool)) [IsProbabilityMeasure μ]
    (hinv : ∀ φ : gridGraph ≃g gridGraph,
      MeasurePreserving (permConfig φ) μ μ)
    (hcert : ∀ N n (ω : gridGraph.edgeSet → Bool),
      Nonempty (SparseTileClumpCertificate N n ω)) :
    μ (TrifurcationBoxEvent gridGraph) = 0 := by
  apply measure_trifurcationBoxEvent_eq_zero_of_tile_count μ hinv
  intro N
  refine ⟨8, 12, ?_⟩
  intro n ω
  exact markedCount_le_affine_of_certificate (hcert N n ω).some


/-- Under the same explicit certificate input, insertion tolerance and
automorphism invariance exclude three separated infinite open clusters.  This
is the exact existing finite-pattern/positive-tile scope, not an unconditional
uniqueness theorem. -/
theorem measure_threeInfiniteClusters_eq_zero_of_certificates
    (hG : gridGraph.Connected) (μ : Measure (gridGraph.edgeSet → Bool))
    [IsProbabilityMeasure μ] (hins : FinitePatternInsertionTolerance μ)
    (hinv : ∀ φ : gridGraph ≃g gridGraph,
      MeasurePreserving (permConfig φ) μ μ)
    (hcert : ∀ N n (ω : gridGraph.edgeSet → Bool),
      Nonempty (SparseTileClumpCertificate N n ω)) :
    μ {ω | ThreeInfiniteClusters gridGraph ω} = 0 := by
  apply measure_threeInfiniteClusters_eq_zero_of_tile_count hG μ hins hinv
  intro N
  refine ⟨8, 12, ?_⟩
  intro n ω
  exact markedCount_le_affine_of_certificate (hcert N n ω).some

end FK.BurtonKeane.SparseTileAssembly

#check @FK.BurtonKeane.SparseTileAssembly.ThreeClumpBoundaryTerminals
#check @FK.BurtonKeane.SparseTileAssembly.markedCount_univ_subtype
#check @FK.BurtonKeane.SparseTileAssembly.markedCount_le_card_of_reindexed_marked
#check @FK.BurtonKeane.SparseTileAssembly.markedCount_le_card_of_clump_terminals
#check @FK.BurtonKeane.SparseTileAssembly.exists_regionBoundary_prefix
#check @FK.BurtonKeane.SparseTileAssembly.exists_regionBoundary_terminal_of_infinite_arm
#check @FK.BurtonKeane.SparseTileAssembly.mem_squareBoundary_of_isRegionBoundary
#check @FK.BurtonKeane.SparseTileAssembly.threeClumpBoundaryTerminals_openGraph_rooted
#check @FK.BurtonKeane.SparseTileAssembly.embedFinset
#check @FK.BurtonKeane.SparseTileAssembly.finiteOpenGraph
#check @FK.BurtonKeane.SparseTileAssembly.SparseTileClumpCertificate
#check @FK.BurtonKeane.SparseTileAssembly.markedCount_le_squareBoundary_of_certificate
#check @FK.BurtonKeane.SparseTileAssembly.markedCount_le_affine_of_certificate
#check @FK.BurtonKeane.SparseTileAssembly.measure_squareWindow_trifurcation_eq_zero_of_certificates
#check @FK.BurtonKeane.SparseTileAssembly.measure_trifurcationBoxEvent_eq_zero_of_certificates
#check @FK.BurtonKeane.SparseTileAssembly.measure_threeInfiniteClusters_eq_zero_of_certificates

#print axioms FK.BurtonKeane.SparseTileAssembly.ThreeClumpBoundaryTerminals
#print axioms FK.BurtonKeane.SparseTileAssembly.markedCount_univ_subtype
#print axioms FK.BurtonKeane.SparseTileAssembly.markedCount_le_card_of_reindexed_marked
#print axioms FK.BurtonKeane.SparseTileAssembly.markedCount_le_card_of_clump_terminals
#print axioms FK.BurtonKeane.SparseTileAssembly.exists_regionBoundary_prefix
#print axioms FK.BurtonKeane.SparseTileAssembly.exists_regionBoundary_terminal_of_infinite_arm
#print axioms FK.BurtonKeane.SparseTileAssembly.mem_squareBoundary_of_isRegionBoundary
#print axioms FK.BurtonKeane.SparseTileAssembly.threeClumpBoundaryTerminals_openGraph_rooted
#print axioms FK.BurtonKeane.SparseTileAssembly.embedFinset
#print axioms FK.BurtonKeane.SparseTileAssembly.card_embedFinset
#print axioms FK.BurtonKeane.SparseTileAssembly.mem_embedFinset
#print axioms FK.BurtonKeane.SparseTileAssembly.finiteOpenGraph
#print axioms FK.BurtonKeane.SparseTileAssembly.SparseTileClumpCertificate
#print axioms FK.BurtonKeane.SparseTileAssembly.markedCount_le_squareBoundary_of_certificate
#print axioms FK.BurtonKeane.SparseTileAssembly.markedCount_le_affine_of_certificate
#print axioms FK.BurtonKeane.SparseTileAssembly.measure_squareWindow_trifurcation_eq_zero_of_certificates
#print axioms FK.BurtonKeane.SparseTileAssembly.measure_trifurcationBoxEvent_eq_zero_of_certificates
#print axioms FK.BurtonKeane.SparseTileAssembly.measure_threeInfiniteClusters_eq_zero_of_certificates
