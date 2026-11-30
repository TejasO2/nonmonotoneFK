import FK.CriticalSelfDuality
import FK.GridDualConfigBridge
import FK.DisjointTrifurcationClumps
import FK.SquarePatchedEncounterObstruction

/-!
# Finite alternating-contact collision on the square lattice

This module supplies the finite geometric step of Zhang's alternating-arm
argument with actual open-graph walks.  A primal left arm, a primal connector,
and a primal right arm give a genuine left-right box crossing.  Likewise for
the complementary dual in the vertical direction.  Exterior dual rows are
allowed to contain horizontal steps: those steps disappear under the collapse
to the two exterior vertices of `closedGraph`.

The main results are the exact finite collision in origin and translated
boxes, and a global obstruction using actual exact-one primal/dual
coexistence, infinite contacts, and four robust directional arms.  A single
explicit mixed configuration proves all four arm predicates nonvacuous.

No critical positive-probability arm estimate, nonpercolation theorem, RSW
statement, or Harris critical bound is asserted here.
-/

open Set
open scoped Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.PlaneTopology.HarrisContactCollision

open FK.Configuration
open FK.InfiniteClusterErgodicity
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.PlaneTopology.PrimalClosedDuality
open FK.PlaneTopology.GridBoxCrossing
open FK.PlaneTopology.GridCofinalCrossing
open FK.PlaneTopology.GridDualConfigBridge
open FK.PlaneTopology.BoxSeamBridge

variable {ω : gridGraph.edgeSet → Bool} {k n : ℕ}

/-- Forget the membership proof in an induced open-graph walk and retain the
open primal edge used by each step. -/
noncomputable def inducedPrimalHom (ω : gridGraph.edgeSet → Bool) (k n : ℕ) :
    ((OpenGraph gridGraph ω).induce (inBox k n)) →g primalGraph ω k n where
  toFun := id
  map_rel' := by
    intro u v huv
    change bondOpen ω u.1 v.1
    have h : (OpenGraph gridGraph ω).Adj u.1 v.1 := huv
    obtain ⟨hadj, hopen⟩ := (openGraph_adj_iff gridGraph ω u.1 v.1).mp h
    exact ⟨hadj, hopen⟩

/-- An actual open primal walk contained in the vertex box is a walk of the
public finite-box primal graph. -/
theorem primalReachable_of_openWalk {x y : GridV}
    (p : (OpenGraph gridGraph ω).Walk x y)
    (hp : ∀ z ∈ p.support, inBox k n z) :
    (primalGraph ω k n).Reachable
      ⟨x, hp x p.start_mem_support⟩ ⟨y, hp y p.end_mem_support⟩ := by
  exact ⟨(p.induce (inBox k n) hp).map (inducedPrimalHom ω k n)⟩

/-- An open dual adjacency in the genuine complementary configuration is a
closed-cell adjacency. -/
lemma cellClosedAdj_of_openDualAdj {f g : GridV}
    (h : (OpenGraph gridDual (dualConfig gridCrossEquiv ω)).Adj f g) :
    CellClosedAdj ω f g := by
  obtain ⟨hadj, hopen⟩ :=
    (openGraph_adj_iff gridDual (dualConfig gridCrossEquiv ω) f g).mp h
  exact (cellClosedAdj_iff_dualConfig (ω := ω) hadj).mpr hopen

/-- If two closed-cell steps have different collapsed endpoints, their step is
in fact a `DCellStep`.  In the only remaining case, a horizontal step in an
exterior row, the two collapsed endpoints are equal. -/
lemma dCellStep_of_cellClosedAdj_of_toD_ne (hn : 0 < n)
    {f g : GridV} (hf : inCellBox k n f) (hg : inCellBox k n g)
    (h : CellClosedAdj ω f g)
    (hne : toD hn ⟨f, hf⟩ ≠ toD hn ⟨g, hg⟩) :
    DCellStep ω k n ⟨f, hf⟩ ⟨g, hg⟩ := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · by_cases hbot : f.2 = -1
    · have gbot : g.2 = -1 := h1.trans hbot
      exact False.elim (hne (by
        rw [toD_bot hn ⟨f, hf⟩ hbot, toD_bot hn ⟨g, hg⟩ gbot]))
    by_cases htop : f.2 = (n : ℤ)
    · have gtop : g.2 = (n : ℤ) := h1.trans htop
      exact False.elim (hne (by
        rw [toD_top hn ⟨f, hf⟩ htop, toD_top hn ⟨g, hg⟩ gtop]))
    refine Or.inl ⟨h1, h2, ?_, ?_, h3⟩
    · change (0 : ℤ) ≤ f.2
      simp only [inCellBox] at hf
      omega
    · change f.2 + 1 ≤ (n : ℤ)
      simp only [inCellBox] at hf
      omega
  · refine Or.inr ⟨h1, h2, ?_, ?_, h3⟩
    · change (0 : ℤ) ≤ min f.2 g.2 + 1
      simp only [inCellBox] at hf hg
      omega
    · change min f.2 g.2 + 1 ≤ (n : ℤ)
      simp only [inCellBox] at hf hg
      omega

/-- Collapse a closed-cell walk contained in the cell box.  Horizontal steps
along the two exterior rows are erased, while every surviving step maps to the
public closed-bond box graph. -/
theorem closedReachable_of_cellClosedWalk (hn : 0 < n) {f g : GridV}
    (p : (cellClosedGraph ω).Walk f g)
    (hp : ∀ z ∈ p.support, inCellBox k n z) :
    (closedGraph ω k n).Reachable
      (toD hn ⟨f, hp f p.start_mem_support⟩)
      (toD hn ⟨g, hp g p.end_mem_support⟩) := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab w ih =>
      have ha : inCellBox k n a := hp a (by simp)
      have hb : inCellBox k n b := hp b (by simp)
      have hw : ∀ z ∈ w.support, inCellBox k n z := by
        intro z hz
        exact hp z (by simp [hz])
      have htail := ih hw
      by_cases heq : toD hn ⟨a, ha⟩ = toD hn ⟨b, hb⟩
      · rw [heq]
        exact htail
      · have hstep : DCellStep ω k n ⟨a, ha⟩ ⟨b, hb⟩ :=
          dCellStep_of_cellClosedAdj_of_toD_ne hn ha hb hab heq
        have hadj : (closedGraph ω k n).Adj
            (toD hn ⟨a, ha⟩) (toD hn ⟨b, hb⟩) := DCellStep_toD hn hstep
        exact hadj.reachable.trans htail

/-- The graph homomorphism from actual open dual edges to closed-cell edges. -/
noncomputable def openDualCellHom (ω : gridGraph.edgeSet → Bool) :
    OpenGraph gridDual (dualConfig gridCrossEquiv ω) →g cellClosedGraph ω where
  toFun := id
  map_rel' := fun h => cellClosedAdj_of_openDualAdj h

/-- Collapse an actual open dual walk contained in the cell box. -/
theorem closedReachable_of_openDualWalk (hn : 0 < n) {f g : GridV}
    (p : (OpenGraph gridDual (dualConfig gridCrossEquiv ω)).Walk f g)
    (hp : ∀ z ∈ p.support, inCellBox k n z) :
    (closedGraph ω k n).Reachable
      (toD hn ⟨f, hp f p.start_mem_support⟩)
      (toD hn ⟨g, hp g p.end_mem_support⟩) := by
  apply closedReachable_of_cellClosedWalk hn (p.map (openDualCellHom ω))
  intro z hz
  rw [SimpleGraph.Walk.support_map] at hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact hp y hy

/-- Three actual open primal walks implement a left arm, its connector to the
right contact, and the right arm.  Every vertex of every walk is required to
lie in the box. -/
def PrimalAlternatingContact (ω : gridGraph.edgeSet → Bool) (k n : ℕ)
    (xl u v xr : GridV) : Prop :=
  ∃ (pl : (OpenGraph gridGraph ω).Walk xl u)
    (pc : (OpenGraph gridGraph ω).Walk u v)
    (pr : (OpenGraph gridGraph ω).Walk v xr),
    xl.1 = 0 ∧ xr.1 = (k : ℤ) + 1 ∧
    (∀ z ∈ pl.support, inBox k n z) ∧
    (∀ z ∈ pc.support, inBox k n z) ∧
    (∀ z ∈ pr.support, inBox k n z)

/-- The complementary vertical package: bottom arm, dual connector, and top
arm, all using actual open edges of `dualConfig gridCrossEquiv ω`. -/
def DualAlternatingContact (ω : gridGraph.edgeSet → Bool) (k n : ℕ)
    (fb u v ft : GridV) : Prop :=
  ∃ (pb : (OpenGraph gridDual (dualConfig gridCrossEquiv ω)).Walk fb u)
    (pc : (OpenGraph gridDual (dualConfig gridCrossEquiv ω)).Walk u v)
    (pt : (OpenGraph gridDual (dualConfig gridCrossEquiv ω)).Walk v ft),
    fb.2 = -1 ∧ ft.2 = (n : ℤ) ∧
    (∀ z ∈ pb.support, inCellBox k n z) ∧
    (∀ z ∈ pc.support, inCellBox k n z) ∧
    (∀ z ∈ pt.support, inCellBox k n z)

/-- A primal alternating-contact package gives the public primal crossing. -/
theorem primalOpenCrossing_of_alternatingContact
    {xl u v xr : GridV} (h : PrimalAlternatingContact ω k n xl u v xr) :
    PrimalOpenCrossing ω k n := by
  obtain ⟨pl, pc, pr, hxl, hxr, hpl, hpc, hpr⟩ := h
  have hl := primalReachable_of_openWalk pl hpl
  have hc := primalReachable_of_openWalk pc hpc
  have hr := primalReachable_of_openWalk pr hpr
  refine ⟨⟨xl, hpl xl pl.start_mem_support⟩,
    ⟨xr, hpr xr pr.end_mem_support⟩, hxl, hxr, ?_⟩
  exact hl.trans (hc.trans hr)

/-- A dual alternating-contact package gives a bottom-to-top path in the
collapsed public closed-bond graph. -/
theorem closedReachable_of_alternatingContact (hn : 0 < n)
    {fb u v ft : GridV} (h : DualAlternatingContact ω k n fb u v ft) :
    (closedGraph ω k n).Reachable (Sum.inr 0) (Sum.inr 1) := by
  obtain ⟨pb, pc, pt, hfb, hft, hpb, hpc, hpt⟩ := h
  have hb := closedReachable_of_openDualWalk hn pb hpb
  have hc := closedReachable_of_openDualWalk hn pc hpc
  have ht := closedReachable_of_openDualWalk hn pt hpt
  have hbot : toD hn ⟨fb, hpb fb pb.start_mem_support⟩ = Sum.inr 0 :=
    toD_bot hn _ hfb
  have htop : toD hn ⟨ft, hpt ft pt.end_mem_support⟩ = Sum.inr 1 :=
    toD_top hn _ hft
  rw [hbot] at hb
  rw [htop] at ht
  exact hb.trans (hc.trans ht)

/-- **Exact finite alternating-contact collision.**  Two infinite-cluster
uniqueness connectors, inserted between alternating primal and dual
one-contact arms, cannot both be contained in the same positive-height box.
This is the finite geometric obstruction used in Zhang's argument. -/
theorem not_primal_and_dual_alternatingContact (hn : 0 < n)
    {xl u v xr fb wd wt ft : GridV}
    (hp : PrimalAlternatingContact ω k n xl u v xr)
    (hd : DualAlternatingContact ω k n fb wd wt ft) : False := by
  exact no_primal_crossing_of_closed_reachable hn
    (closedReachable_of_alternatingContact hn hd)
    (primalOpenCrossing_of_alternatingContact hp)

/-! ## Arbitrary integer translates of the box -/

open FK.BernoulliShift.SquareGrid

/-- Pull a primal configuration back along translation by `a`.  A vertex `a+x`
in the original lattice therefore corresponds to `x` in the origin box. -/
def backPrimal (a : GridV) (ω : gridGraph.edgeSet → Bool) :
    gridGraph.edgeSet → Bool := fun e => ω (edgeTranslation a e)

/-- Vertices of the primal box with lower-left corner `a`, pulled back to the
public origin box. -/
def ShiftedBox (a : GridV) (k n : ℕ) (z : GridV) : Prop := inBox k n (z - a)

/-- Cells of the corresponding dual box, also pulled back to the origin. -/
def ShiftedCellBox (a : GridV) (k n : ℕ) (z : GridV) : Prop :=
  inCellBox k n (z - a)

lemma gridAdj_sub (a : GridV) {p q : GridV} (h : gridAdj p q) :
    gridAdj (p - a) (q - a) := by
  rcases a with ⟨a, b⟩
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [gridAdj, Prod.sub_def] at *
  omega

/-- Translation of an open primal bond into the pulled-back configuration. -/
lemma bondOpen_backPrimal (a : GridV) {p q : GridV} (h : bondOpen ω p q) :
    bondOpen (backPrimal a ω) (p - a) (q - a) := by
  obtain ⟨hadj, hopen⟩ := h
  have hback : gridAdj (p - a) (q - a) := gridAdj_sub a hadj
  refine ⟨hback, ?_⟩
  have he : edgeTranslation a ⟨s(p - a, q - a), hback⟩ =
      (⟨s(p, q), hadj⟩ : gridGraph.edgeSet) := by
    apply Subtype.ext
    simp [edgeTranslation_val]
  change ω (edgeTranslation a ⟨s(p - a, q - a), hback⟩) = true
  rw [he]
  exact hopen

/-- The induced-open-graph homomorphism for a translated primal box. -/
noncomputable def shiftedPrimalHom (a : GridV) (ω : gridGraph.edgeSet → Bool)
    (k n : ℕ) : ((OpenGraph gridGraph ω).induce (ShiftedBox a k n)) →g
      primalGraph (backPrimal a ω) k n where
  toFun u := ⟨u.1 - a, u.property⟩
  map_rel' := by
    intro u v huv
    change bondOpen (backPrimal a ω) (u.1 - a) (v.1 - a)
    have h : (OpenGraph gridGraph ω).Adj u.1 v.1 := huv
    obtain ⟨hadj, hopen⟩ := (openGraph_adj_iff gridGraph ω u.1 v.1).mp h
    exact bondOpen_backPrimal a ⟨hadj, hopen⟩

/-- An actual open primal walk in any translated box localizes to the origin
box, with the same pulled-back configuration on every edge. -/
theorem primalReachable_of_openWalk_shifted (a : GridV) {x y : GridV}
    (p : (OpenGraph gridGraph ω).Walk x y)
    (hp : ∀ z ∈ p.support, ShiftedBox a k n z) :
    (primalGraph (backPrimal a ω) k n).Reachable
      ⟨x - a, hp x p.start_mem_support⟩ ⟨y - a, hp y p.end_mem_support⟩ := by
  exact ⟨(p.induce (ShiftedBox a k n) hp).map (shiftedPrimalHom a ω k n)⟩

/-- Closed bonds transform by the same exact edge translation. -/
lemma bondClosed_backPrimal (a : GridV) {p q : GridV} (h : gridAdj p q) :
    bondClosed (backPrimal a ω) (p - a) (q - a) ↔ bondClosed ω p q := by
  have hback := gridAdj_sub a h
  have he : edgeTranslation a ⟨s(p - a, q - a), hback⟩ =
      (⟨s(p, q), h⟩ : gridGraph.edgeSet) := by
    apply Subtype.ext
    simp [edgeTranslation_val]
  rw [bondClosed_iff hback, bondClosed_iff h]
  change (ω (edgeTranslation a ⟨s(p - a, q - a), hback⟩) = false ↔ _)
  rw [he]

/-- Closed-cell adjacency is covariant under integer translation. -/
lemma cellClosedAdj_backPrimal (a : GridV) {f g : GridV}
    (h : CellClosedAdj ω f g) :
    CellClosedAdj (backPrimal a ω) (f - a) (g - a) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine Or.inl ⟨?_, ?_, ?_⟩
    · change g.2 - a.2 = f.2 - a.2
      omega
    · change g.1 - a.1 = f.1 - a.1 + 1 ∨ f.1 - a.1 = g.1 - a.1 + 1
      omega
    · let P : GridV := (min f.1 g.1 + 1, f.2)
      let Q : GridV := (min f.1 g.1 + 1, f.2 + 1)
      have hPQ : gridAdj P Q := Or.inl ⟨rfl, Or.inr rfl⟩
      have hb : bondClosed (backPrimal a ω) (P - a) (Q - a) :=
        (bondClosed_backPrimal a hPQ).mpr (by simpa [P, Q] using h3)
      convert hb using 1 <;> apply Prod.ext <;> dsimp [P, Q] <;> omega
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · change g.1 - a.1 = f.1 - a.1
      omega
    · change g.2 - a.2 = f.2 - a.2 + 1 ∨ f.2 - a.2 = g.2 - a.2 + 1
      omega
    · let P : GridV := (f.1, min f.2 g.2 + 1)
      let Q : GridV := (f.1 + 1, min f.2 g.2 + 1)
      have hPQ : gridAdj P Q := Or.inr ⟨rfl, Or.inr rfl⟩
      have hb : bondClosed (backPrimal a ω) (P - a) (Q - a) :=
        (bondClosed_backPrimal a hPQ).mpr (by simpa [P, Q] using h3)
      convert hb using 1 <;> apply Prod.ext <;> dsimp [P, Q] <;> omega

/-- Translate a genuine open dual walk directly into a closed-cell walk of the
pulled-back primal configuration. -/
noncomputable def shiftedDualCellHom (a : GridV) (ω : gridGraph.edgeSet → Bool) :
    OpenGraph gridDual (dualConfig gridCrossEquiv ω) →g
      cellClosedGraph (backPrimal a ω) where
  toFun f := f - a
  map_rel' := fun h => cellClosedAdj_backPrimal a (cellClosedAdj_of_openDualAdj h)

/-- An open dual walk in a translated cell box collapses to the origin closed
box graph. -/
theorem closedReachable_of_openDualWalk_shifted (a : GridV) (hn : 0 < n)
    {f g : GridV} (p : (OpenGraph gridDual (dualConfig gridCrossEquiv ω)).Walk f g)
    (hp : ∀ z ∈ p.support, ShiftedCellBox a k n z) :
    (closedGraph (backPrimal a ω) k n).Reachable
      (toD hn ⟨f - a, hp f p.start_mem_support⟩)
      (toD hn ⟨g - a, hp g p.end_mem_support⟩) := by
  apply closedReachable_of_cellClosedWalk hn (p.map (shiftedDualCellHom a ω))
  intro z hz
  rw [SimpleGraph.Walk.support_map] at hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact hp y hy

/-- The primal arm/connector package in a box with arbitrary lower-left corner. -/
def ShiftedPrimalAlternatingContact (a : GridV) (ω : gridGraph.edgeSet → Bool)
    (k n : ℕ) (xl u v xr : GridV) : Prop :=
  ∃ (pl : (OpenGraph gridGraph ω).Walk xl u)
    (pc : (OpenGraph gridGraph ω).Walk u v)
    (pr : (OpenGraph gridGraph ω).Walk v xr),
    xl.1 = a.1 ∧ xr.1 = a.1 + (k : ℤ) + 1 ∧
    (∀ z ∈ pl.support, ShiftedBox a k n z) ∧
    (∀ z ∈ pc.support, ShiftedBox a k n z) ∧
    (∀ z ∈ pr.support, ShiftedBox a k n z)

/-- The dual arm/connector package in the same translated box. -/
def ShiftedDualAlternatingContact (a : GridV) (ω : gridGraph.edgeSet → Bool)
    (k n : ℕ) (fb u v ft : GridV) : Prop :=
  ∃ (pb : (OpenGraph gridDual (dualConfig gridCrossEquiv ω)).Walk fb u)
    (pc : (OpenGraph gridDual (dualConfig gridCrossEquiv ω)).Walk u v)
    (pt : (OpenGraph gridDual (dualConfig gridCrossEquiv ω)).Walk v ft),
    fb.2 = a.2 - 1 ∧ ft.2 = a.2 + (n : ℤ) ∧
    (∀ z ∈ pb.support, ShiftedCellBox a k n z) ∧
    (∀ z ∈ pc.support, ShiftedCellBox a k n z) ∧
    (∀ z ∈ pt.support, ShiftedCellBox a k n z)

/-- A translated primal alternating-contact package gives a primal crossing of
the origin box after pulling back the configuration. -/
theorem primalOpenCrossing_of_shiftedAlternatingContact (a : GridV)
    {xl u v xr : GridV} (h : ShiftedPrimalAlternatingContact a ω k n xl u v xr) :
    PrimalOpenCrossing (backPrimal a ω) k n := by
  obtain ⟨pl, pc, pr, hxl, hxr, hpl, hpc, hpr⟩ := h
  have hl := primalReachable_of_openWalk_shifted a pl hpl
  have hc := primalReachable_of_openWalk_shifted a pc hpc
  have hr := primalReachable_of_openWalk_shifted a pr hpr
  refine ⟨⟨xl - a, hpl xl pl.start_mem_support⟩,
    ⟨xr - a, hpr xr pr.end_mem_support⟩, ?_, ?_, hl.trans (hc.trans hr)⟩
  · change xl.1 - a.1 = 0
    omega
  · change xr.1 - a.1 = (k : ℤ) + 1
    omega

/-- A translated dual alternating-contact package gives a bottom-to-top path
in the pulled-back closed-bond graph. -/
theorem closedReachable_of_shiftedAlternatingContact (a : GridV) (hn : 0 < n)
    {fb u v ft : GridV} (h : ShiftedDualAlternatingContact a ω k n fb u v ft) :
    (closedGraph (backPrimal a ω) k n).Reachable (Sum.inr 0) (Sum.inr 1) := by
  obtain ⟨pb, pc, pt, hfb, hft, hpb, hpc, hpt⟩ := h
  have hb := closedReachable_of_openDualWalk_shifted a hn pb hpb
  have hc := closedReachable_of_openDualWalk_shifted a hn pc hpc
  have ht := closedReachable_of_openDualWalk_shifted a hn pt hpt
  have hbot : toD hn ⟨fb - a, hpb fb pb.start_mem_support⟩ = Sum.inr 0 := by
    apply toD_bot
    change fb.2 - a.2 = -1
    omega
  have htop : toD hn ⟨ft - a, hpt ft pt.end_mem_support⟩ = Sum.inr 1 := by
    apply toD_top
    change ft.2 - a.2 = (n : ℤ)
    omega
  rw [hbot] at hb
  rw [htop] at ht
  exact hb.trans (hc.trans ht)

/-- **Translated finite collision.**  Alternating primal and dual arms with
both uniqueness connectors cannot coexist in any positive-height integer
rectangle. -/
theorem not_primal_and_dual_shiftedAlternatingContact (a : GridV) (hn : 0 < n)
    {xl u v xr fb wd wt ft : GridV}
    (hp : ShiftedPrimalAlternatingContact a ω k n xl u v xr)
    (hd : ShiftedDualAlternatingContact a ω k n fb wd wt ft) : False := by
  exact no_primal_crossing_of_closed_reachable hn
    (closedReachable_of_shiftedAlternatingContact a hn hd)
    (primalOpenCrossing_of_shiftedAlternatingContact a hp)

/-! ## Robust arms and the global uniqueness collision -/

open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.ConventionGeometry
open FK.CriticalSelfDuality

/-- A robust left arm: from its contact to the left wall of every integer
rectangle containing the contact, with the whole walk supported in that
rectangle. -/
def RobustLeftArm (ω : gridGraph.edgeSet → Bool) (u : GridV) : Prop :=
  ∀ (a : GridV) (k n : ℕ), ShiftedBox a k n u →
    ∃ x : GridV, x.1 = a.1 ∧ ∃ p : (OpenGraph gridGraph ω).Walk u x,
      ∀ z ∈ p.support, ShiftedBox a k n z

/-- The analogous robust right arm. -/
def RobustRightArm (ω : gridGraph.edgeSet → Bool) (u : GridV) : Prop :=
  ∀ (a : GridV) (k n : ℕ), ShiftedBox a k n u →
    ∃ x : GridV, x.1 = a.1 + (k : ℤ) + 1 ∧
      ∃ p : (OpenGraph gridGraph ω).Walk u x,
        ∀ z ∈ p.support, ShiftedBox a k n z

/-- A robust dual arm from its contact to the bottom exterior cell row. -/
def RobustBottomArm (ω : gridGraph.edgeSet → Bool) (f : GridV) : Prop :=
  ∀ (a : GridV) (k n : ℕ), ShiftedCellBox a k n f →
    ∃ x : GridV, x.2 = a.2 - 1 ∧
      ∃ p : (OpenGraph gridDual (dualConfig gridCrossEquiv ω)).Walk f x,
        ∀ z ∈ p.support, ShiftedCellBox a k n z

/-- A robust dual arm from its contact to the top exterior cell row. -/
def RobustTopArm (ω : gridGraph.edgeSet → Bool) (f : GridV) : Prop :=
  ∀ (a : GridV) (k n : ℕ), ShiftedCellBox a k n f →
    ∃ x : GridV, x.2 = a.2 + (n : ℤ) ∧
      ∃ p : (OpenGraph gridDual (dualConfig gridCrossEquiv ω)).Walk f x,
        ∀ z ∈ p.support, ShiftedCellBox a k n z

/-- One more than the largest absolute coordinate on two finite walk supports. -/
noncomputable def jointSupportBound (p q : List GridV) : ℕ :=
  1 + (p.toFinset ∪ q.toFinset).sup (fun z => max z.1.natAbs z.2.natAbs)

lemma jointSupportBound_pos (p q : List GridV) : 0 < jointSupportBound p q := by
  simp [jointSupportBound]

lemma max_natAbs_le_jointSupportBound {p q : List GridV} {z : GridV}
    (hz : z ∈ p ∨ z ∈ q) :
    max z.1.natAbs z.2.natAbs ≤ jointSupportBound p q := by
  unfold jointSupportBound
  have hzfin : z ∈ p.toFinset ∪ q.toFinset := by
    simp only [List.mem_toFinset, Finset.mem_union]
    exact hz
  have hle := Finset.le_sup (f := fun z : GridV => max z.1.natAbs z.2.natAbs) hzfin
  omega

lemma neg_natAbs_cast_le (z : ℤ) : -((z.natAbs : ℕ) : ℤ) ≤ z := by
  have h := Int.le_natAbs (a := -z)
  have h' := neg_le_neg h
  simpa only [Int.natAbs_neg, neg_neg] using h'

/-- The symmetric square of radius `M` is a primal vertex box (with one extra
column on the right, as in `inBox`). -/
lemma mem_shiftedBox_square {M : ℕ} (_hM : 0 < M) {z : GridV}
    (hx : z.1.natAbs ≤ M) (hy : z.2.natAbs ≤ M) :
    ShiftedBox (-(M : ℤ), -(M : ℤ)) (2 * M) (2 * M) z := by
  have hx' : (z.1.natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast hx
  have hy' : (z.2.natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast hy
  have hxu := (Int.le_natAbs (a := z.1)).trans hx'
  have hyu := (Int.le_natAbs (a := z.2)).trans hy'
  have hxl := (neg_le_neg hx').trans (neg_natAbs_cast_le z.1)
  have hyl := (neg_le_neg hy').trans (neg_natAbs_cast_le z.2)
  simp only [ShiftedBox, inBox, Prod.sub_def]
  push_cast
  omega

/-- The same symmetric square is also a cell box. -/
lemma mem_shiftedCellBox_square {M : ℕ} (_hM : 0 < M) {z : GridV}
    (hx : z.1.natAbs ≤ M) (hy : z.2.natAbs ≤ M) :
    ShiftedCellBox (-(M : ℤ), -(M : ℤ)) (2 * M) (2 * M) z := by
  have hx' : (z.1.natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast hx
  have hy' : (z.2.natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast hy
  have hxu := (Int.le_natAbs (a := z.1)).trans hx'
  have hyu := (Int.le_natAbs (a := z.2)).trans hy'
  have hxl := (neg_le_neg hx').trans (neg_natAbs_cast_le z.1)
  have hyl := (neg_le_neg hy').trans (neg_natAbs_cast_le z.2)
  simp only [ShiftedCellBox, inCellBox, Prod.sub_def]
  push_cast
  omega

/-- **Global alternating-robust-arm obstruction.**  Exact-one primal and dual
coexistence, infinite contacts, and four robust directional arms cannot occur
on one configuration.  The two cluster connectors are obtained from the
actual `GlobalAtMostOne` hypotheses; their finite supports determine the
translated box in which the finite collision applies.  No claim about positive
probability of the arm event is made. -/
theorem not_criticalCoexistence_of_robustAlternatingArms
    (hcoex : CriticalCoexistence ω) {u v f g : GridV}
    (hu : ExteriorInfiniteCluster gridGraph ω Set.univ u)
    (hv : ExteriorInfiniteCluster gridGraph ω Set.univ v)
    (hf : ExteriorInfiniteCluster gridDual (dualConfig gridCrossEquiv ω) Set.univ f)
    (hg : ExteriorInfiniteCluster gridDual (dualConfig gridCrossEquiv ω) Set.univ g)
    (hl : RobustLeftArm ω u) (hr : RobustRightArm ω v)
    (hb : RobustBottomArm ω f) (ht : RobustTopArm ω g) : False := by
  obtain ⟨p₀, hp₀⟩ := hcoex.1.2 u v hu hv
  obtain ⟨q₀, hq₀⟩ := hcoex.2.2 f g hf hg
  obtain ⟨p, _hp⟩ :=
    FK.BurtonKeane.DisjointTrifurcationClumps.exists_openGraph_walk_of_isOpenIn p₀ hp₀
  obtain ⟨q, _hq⟩ :=
    FK.BurtonKeane.DisjointTrifurcationClumps.exists_openGraph_walk_of_isOpenIn q₀ hq₀
  let M := jointSupportBound p.support q.support
  let a : GridV := (-(M : ℤ), -(M : ℤ))
  have hM : 0 < M := jointSupportBound_pos _ _
  have hcoord {z : GridV} (hz : z ∈ p.support ∨ z ∈ q.support) :
      z.1.natAbs ≤ M ∧ z.2.natAbs ≤ M := by
    have h := max_natAbs_le_jointSupportBound hz
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  have hbox {z : GridV} (hz : z ∈ p.support) : ShiftedBox a (2 * M) (2 * M) z :=
    mem_shiftedBox_square hM (hcoord (Or.inl hz)).1 (hcoord (Or.inl hz)).2
  have hcell {z : GridV} (hz : z ∈ q.support) : ShiftedCellBox a (2 * M) (2 * M) z :=
    mem_shiftedCellBox_square hM (hcoord (Or.inr hz)).1 (hcoord (Or.inr hz)).2
  obtain ⟨xl, hxl, pl, hpl⟩ := hl a (2 * M) (2 * M) (hbox p.start_mem_support)
  obtain ⟨xr, hxr, pr, hpr⟩ := hr a (2 * M) (2 * M) (hbox p.end_mem_support)
  obtain ⟨fb, hfb, pb, hpb⟩ := hb a (2 * M) (2 * M) (hcell q.start_mem_support)
  obtain ⟨ft, hft, pt, hpt⟩ := ht a (2 * M) (2 * M) (hcell q.end_mem_support)
  apply not_primal_and_dual_shiftedAlternatingContact a (k := 2 * M) (n := 2 * M)
    (by omega : 0 < 2 * M)
    (xl := xl) (u := u) (v := v) (xr := xr) (fb := fb) (wd := f) (wt := g) (ft := ft)
  · refine ⟨pl.reverse, p, pr, hxl, hxr, ?_, ?_, hpr⟩
    · simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hpl
    · exact fun z hz => hbox hz
  · refine ⟨pb.reverse, q, pt, hfb, hft, ?_, ?_, hpt⟩
    · simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hpb
    · exact fun z hz => hcell hz

/-! ## Nonvacuous robust arms from coordinate rays -/

open FK.BurtonKeane.SquareEncounterObstruction

/-- An everywhere open west ray gives a robust left arm. -/
theorem robustLeftArm_of_openWestRay (u : GridV)
    (h : ∀ N : ℕ, IsOpenIn ω Set.univ (rayWalk .west u N)) : RobustLeftArm ω u := by
  intro a k n hu
  have hu0 : 0 ≤ u.1 - a.1 := by
    simp only [ShiftedBox, inBox, Prod.sub_def] at hu
    omega
  let N := (u.1 - a.1).toNat
  have hN : (N : ℤ) = u.1 - a.1 := Int.toNat_of_nonneg hu0
  let x := rayPoint .west u N
  have hx : x.1 = a.1 := by
    simp only [x, rayPoint_eq, displacement]
    omega
  obtain ⟨p, hp⟩ :=
    FK.BurtonKeane.DisjointTrifurcationClumps.exists_openGraph_walk_of_isOpenIn
      (rayWalk .west u N) (h N)
  refine ⟨x, hx, p, ?_⟩
  intro z hz
  rw [hp] at hz
  obtain ⟨i, hi, rfl⟩ := mem_support_rayWalk.mp hz
  simp only [ShiftedBox, inBox, Prod.sub_def] at hu ⊢
  simp only [rayPoint_eq, displacement] at *
  omega

/-- An everywhere open east ray gives a robust right arm. -/
theorem robustRightArm_of_openEastRay (u : GridV)
    (h : ∀ N : ℕ, IsOpenIn ω Set.univ (rayWalk .east u N)) : RobustRightArm ω u := by
  intro a k n hu
  have hu0 : 0 ≤ a.1 + (k : ℤ) + 1 - u.1 := by
    simp only [ShiftedBox, inBox, Prod.sub_def] at hu
    omega
  let N := (a.1 + (k : ℤ) + 1 - u.1).toNat
  have hN : (N : ℤ) = a.1 + (k : ℤ) + 1 - u.1 := Int.toNat_of_nonneg hu0
  let x := rayPoint .east u N
  have hx : x.1 = a.1 + (k : ℤ) + 1 := by
    simp only [x, rayPoint_eq, displacement]
    omega
  obtain ⟨p, hp⟩ :=
    FK.BurtonKeane.DisjointTrifurcationClumps.exists_openGraph_walk_of_isOpenIn
      (rayWalk .east u N) (h N)
  refine ⟨x, hx, p, ?_⟩
  intro z hz
  rw [hp] at hz
  obtain ⟨i, hi, rfl⟩ := mem_support_rayWalk.mp hz
  simp only [ShiftedBox, inBox, Prod.sub_def] at hu ⊢
  simp only [rayPoint_eq, displacement] at *
  omega

/-- An everywhere open dual north ray gives a robust top arm. -/
theorem robustTopArm_of_openNorthRay (f : GridV)
    (h : ∀ N : ℕ, IsOpenIn (dualConfig gridCrossEquiv ω) Set.univ
      (rayWalk .north f N)) : RobustTopArm ω f := by
  intro a k n hf
  have hf0 : 0 ≤ a.2 + (n : ℤ) - f.2 := by
    simp only [ShiftedCellBox, inCellBox, Prod.sub_def] at hf
    omega
  let N := (a.2 + (n : ℤ) - f.2).toNat
  have hN : (N : ℤ) = a.2 + (n : ℤ) - f.2 := Int.toNat_of_nonneg hf0
  let x := rayPoint .north f N
  have hx : x.2 = a.2 + (n : ℤ) := by
    simp only [x, rayPoint_eq, displacement]
    omega
  obtain ⟨p, hp⟩ :=
    FK.BurtonKeane.DisjointTrifurcationClumps.exists_openGraph_walk_of_isOpenIn
      (rayWalk .north f N) (h N)
  refine ⟨x, hx, p, ?_⟩
  intro z hz
  rw [hp] at hz
  obtain ⟨i, hi, rfl⟩ := mem_support_rayWalk.mp hz
  simp only [ShiftedCellBox, inCellBox, Prod.sub_def] at hf ⊢
  simp only [rayPoint_eq, displacement] at *
  omega

/-- Open north prefixes from every lower point of the same column up to `f`
give a robust dual bottom arm after reversal. -/
theorem robustBottomArm_of_openNorthPrefixes (f : GridV)
    (h : ∀ N : ℕ, IsOpenIn (dualConfig gridCrossEquiv ω) Set.univ
      (rayWalk .north (f.1, f.2 - (N : ℤ)) N)) : RobustBottomArm ω f := by
  intro a k n hf
  have hf0 : 0 ≤ f.2 - (a.2 - 1) := by
    simp only [ShiftedCellBox, inCellBox, Prod.sub_def] at hf
    omega
  let N := (f.2 - (a.2 - 1)).toNat
  have hN : (N : ℤ) = f.2 - (a.2 - 1) := Int.toNat_of_nonneg hf0
  let b : GridV := (f.1, f.2 - (N : ℤ))
  have hb : b.2 = a.2 - 1 := by
    dsimp [b]
    omega
  have hend : rayPoint .north b N = f := by
    simp only [rayPoint_eq, displacement, b, Prod.ext_iff]
    omega
  obtain ⟨p, hp⟩ :=
    FK.BurtonKeane.DisjointTrifurcationClumps.exists_openGraph_walk_of_isOpenIn
      (rayWalk .north b N) (h N)
  let q := (p.copy rfl hend).reverse
  refine ⟨b, hb, q, ?_⟩
  intro z hz
  have hz' : z ∈ p.support := by
    simpa only [q, SimpleGraph.Walk.support_reverse, List.mem_reverse,
      SimpleGraph.Walk.support_copy] using hz
  rw [hp] at hz'
  obtain ⟨i, hi, rfl⟩ := mem_support_rayWalk.mp hz'
  simp only [ShiftedCellBox, inCellBox, Prod.sub_def] at hf ⊢
  simp only [rayPoint_eq, displacement, b] at *
  omega

/-! ## A single configuration with all four robust arms -/

/-- Bond condition for two disjoint primal rays: height zero and both endpoints
on either `(-∞,0]` or `[2,∞)`. -/
def splitRayCondition (p q : GridV) : Prop :=
  p.2 = 0 ∧ q.2 = 0 ∧
    ((p.1 ≤ 0 ∧ q.1 ≤ 0) ∨ (2 ≤ p.1 ∧ 2 ≤ q.1))

/-- The symmetric bond predicate underlying the ray configuration. -/
noncomputable def splitRayPair : Sym2 GridV → Bool :=
  Sym2.lift ⟨fun p q => decide (splitRayCondition p q), by
    intro p q
    have h : splitRayCondition p q ↔ splitRayCondition q p := by
      unfold splitRayCondition
      aesop
    simp only [h]
  ⟩

/-- Only the west and east horizontal rays are primal-open. -/
noncomputable def splitRayConfig (e : gridGraph.edgeSet) : Bool := splitRayPair e.1

lemma splitRayCondition_west (i j : ℕ) :
    splitRayCondition (rayPoint .west (0, 0) i) (rayPoint .west (0, 0) j) := by
  simp [splitRayCondition, rayPoint_eq, displacement]

lemma splitRayCondition_east (i j : ℕ) :
    splitRayCondition (rayPoint .east (2, 0) i) (rayPoint .east (2, 0) j) := by
  simp [splitRayCondition, rayPoint_eq, displacement]

/-- The west primal ray is open in the shared configuration. -/
lemma isOpenIn_splitRayConfig_west (N : ℕ) :
    IsOpenIn splitRayConfig Set.univ (rayWalk .west (0, 0) N) := by
  intro d hd
  refine ⟨Set.mem_univ _, ?_⟩
  have hfi := (rayWalk .west (0, 0) N).dart_fst_mem_support_of_mem_darts hd
  have hsj := (rayWalk .west (0, 0) N).dart_snd_mem_support_of_mem_darts hd
  obtain ⟨i, hi, hfi⟩ := mem_support_rayWalk.mp hfi
  obtain ⟨j, hj, hsj⟩ := mem_support_rayWalk.mp hsj
  have hc : splitRayCondition d.fst d.snd := by
    rw [hfi, hsj]
    exact splitRayCondition_west i j
  change splitRayPair d.edge = true
  change splitRayPair s(d.fst, d.snd) = true
  simp only [splitRayPair, Sym2.lift_mk]
  exact decide_eq_true hc

/-- The east primal ray is open in the same configuration. -/
lemma isOpenIn_splitRayConfig_east (N : ℕ) :
    IsOpenIn splitRayConfig Set.univ (rayWalk .east (2, 0) N) := by
  intro d hd
  refine ⟨Set.mem_univ _, ?_⟩
  have hfi := (rayWalk .east (2, 0) N).dart_fst_mem_support_of_mem_darts hd
  have hsj := (rayWalk .east (2, 0) N).dart_snd_mem_support_of_mem_darts hd
  obtain ⟨i, hi, hfi⟩ := mem_support_rayWalk.mp hfi
  obtain ⟨j, hj, hsj⟩ := mem_support_rayWalk.mp hsj
  have hc : splitRayCondition d.fst d.snd := by
    rw [hfi, hsj]
    exact splitRayCondition_east i j
  change splitRayPair d.edge = true
  change splitRayPair s(d.fst, d.snd) = true
  simp only [splitRayPair, Sym2.lift_mk]
  exact decide_eq_true hc

/-- At column one, every vertical closed-cell step is present in the shared
configuration: its crossed primal bond runs from `x = 1` to `x = 2`. -/
lemma cellClosedAdj_splitRay_north {p q : GridV} (hp : p.1 = 1) (hq : q.1 = 1)
    (hy : q.2 = p.2 + 1 ∨ p.2 = q.2 + 1) :
    CellClosedAdj splitRayConfig p q := by
  refine Or.inr ⟨?_, hy, ?_⟩
  · exact hq.trans hp.symm
  · let P : GridV := (p.1, min p.2 q.2 + 1)
    let Q : GridV := (p.1 + 1, min p.2 q.2 + 1)
    have hbond : gridAdj P Q := Or.inr ⟨rfl, Or.inr rfl⟩
    rw [bondClosed_iff hbond]
    change splitRayPair s(P, Q) = false
    have hc : ¬ splitRayCondition P Q := by
      intro hc
      have hP : P.1 = 1 := hp
      rcases hc.2.2 with hleft | hright
      · have h := hleft.1
        rw [hP] at h
        norm_num at h
      · have h := hright.1
        rw [hP] at h
        norm_num at h
    exact decide_eq_false hc

/-- Every north dual ray on column one is open in the complementary
configuration of the same primal ray configuration. -/
lemma isOpenIn_splitRayConfig_dualNorth (b : GridV) (hb : b.1 = 1) (N : ℕ) :
    IsOpenIn (dualConfig gridCrossEquiv splitRayConfig) Set.univ
      (rayWalk .north b N) := by
  intro d hd
  refine ⟨Set.mem_univ _, ?_⟩
  have hfi := (rayWalk .north b N).dart_fst_mem_support_of_mem_darts hd
  have hsj := (rayWalk .north b N).dart_snd_mem_support_of_mem_darts hd
  obtain ⟨i, hi, hfi⟩ := mem_support_rayWalk.mp hfi
  obtain ⟨j, hj, hsj⟩ := mem_support_rayWalk.mp hsj
  have hp : d.fst.1 = 1 := by
    rw [hfi]
    simp [rayPoint_eq, displacement, hb]
  have hq : d.snd.1 = 1 := by
    rw [hsj]
    simp [rayPoint_eq, displacement, hb]
  have hy : d.snd.2 = d.fst.2 + 1 ∨ d.fst.2 = d.snd.2 + 1 := by
    have hadj := d.adj
    change gridAdj d.fst d.snd at hadj
    rw [hfi, hsj] at hadj ⊢
    simp only [rayPoint_eq, displacement] at hadj ⊢
    rcases hadj with ⟨hcol, hrow | hrow⟩ | ⟨hrow, hcol | hcol⟩ <;>
      omega
  exact (cellClosedAdj_iff_dualConfig (ω := splitRayConfig) d.adj).mp
    (cellClosedAdj_splitRay_north hp hq hy)

/-- **Nonvacuity of the alternating robust-arm interface.**  On one and the
same primal configuration there are west and east primal robust arms at
$(0,0)$ and $(2,0)$, and bottom and top complementary-dual robust arms at
$(1,0)$.  This is a deterministic geometric witness, not a Bernoulli-positive
probability assertion or a coexistence witness. -/
theorem robustAlternatingArms_splitRayConfig :
    RobustLeftArm splitRayConfig (0, 0) ∧
    RobustRightArm splitRayConfig (2, 0) ∧
    RobustBottomArm splitRayConfig (1, 0) ∧
    RobustTopArm splitRayConfig (1, 0) := by
  refine ⟨robustLeftArm_of_openWestRay (0, 0) isOpenIn_splitRayConfig_west,
    robustRightArm_of_openEastRay (2, 0) isOpenIn_splitRayConfig_east, ?_, ?_⟩
  · apply robustBottomArm_of_openNorthPrefixes (1, 0)
    intro N
    exact isOpenIn_splitRayConfig_dualNorth (1, 0 - (N : ℤ)) rfl N
  · apply robustTopArm_of_openNorthRay (1, 0)
    intro N
    exact isOpenIn_splitRayConfig_dualNorth (1, 0) rfl N

end FK.PlaneTopology.HarrisContactCollision

#print axioms FK.PlaneTopology.HarrisContactCollision.primalReachable_of_openWalk
#print axioms FK.PlaneTopology.HarrisContactCollision.closedReachable_of_openDualWalk
#print axioms FK.PlaneTopology.HarrisContactCollision.primalOpenCrossing_of_alternatingContact
#print axioms FK.PlaneTopology.HarrisContactCollision.closedReachable_of_alternatingContact
#print axioms FK.PlaneTopology.HarrisContactCollision.not_primal_and_dual_alternatingContact
#print axioms FK.PlaneTopology.HarrisContactCollision.not_primal_and_dual_shiftedAlternatingContact
#print axioms FK.PlaneTopology.HarrisContactCollision.not_criticalCoexistence_of_robustAlternatingArms
#print axioms FK.PlaneTopology.HarrisContactCollision.robustLeftArm_of_openWestRay
#print axioms FK.PlaneTopology.HarrisContactCollision.robustRightArm_of_openEastRay
#print axioms FK.PlaneTopology.HarrisContactCollision.robustBottomArm_of_openNorthPrefixes
#print axioms FK.PlaneTopology.HarrisContactCollision.robustTopArm_of_openNorthRay
#print axioms FK.PlaneTopology.HarrisContactCollision.isOpenIn_splitRayConfig_dualNorth
#print axioms FK.PlaneTopology.HarrisContactCollision.robustAlternatingArms_splitRayConfig
