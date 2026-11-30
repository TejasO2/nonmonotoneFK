import FK.FirstCrossingHeight

/-!
# Attached primal/dual contours at the first crossing height

This module strengthens the predecessor dual of `FK.FirstCrossingHeight` by an
honest geometric attachment.  A dual path is allowed to start on either
exterior row.  Thus its two cases are a genuine bottom-to-top dual crossing and
a top-to-top dual arc; the collapsed exterior vertices are never identified in
the resulting cell path.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical Sym2
open CurvatureVariance.Infra.Percolation

namespace FK.OrdinaryFirstCrossingContour

open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.CutCrossing
open FK.PlaneTopology.PrimalClosedDuality
open FK.PlaneTopology.BoxSeamBridge
open FK.PlaneTopology.GridBoxCrossing
open FK.OrdinaryFirstCrossingHeight
open FK.BurtonKeane.Automorphism

noncomputable section

variable {k n : ℕ} {ω : gridGraph.edgeSet → Bool}

/-- Reachability in the genuine closed-cell graph from one of the two exterior
cell rows.  Unlike `HonestReach`, this also records top-to-top dual arcs. -/
def DualExteriorReach (ω : gridGraph.edgeSet → Bool) (k n : ℕ)
    (g : DCell k n) : Prop :=
  ∃ f : DCell k n, (f.1.2 = -1 ∨ f.1.2 = (n : ℤ)) ∧
    (dCellGraph ω k n).Reachable f g

lemma dualExteriorReach_step {f g : DCell k n}
    (hf : DualExteriorReach ω k n f) (h : DCellStep ω k n f g) :
    DualExteriorReach ω k n g := by
  obtain ⟨a, ha, ⟨w⟩⟩ := hf
  exact ⟨a, ha, ⟨w.append (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)⟩⟩

/-- The top-cell version of `cellOf_eq_zeroCell`. -/
lemma cellOf_eq_lastCell (hn : 0 < n) {c : Fin (k + 1) × Fin n}
    (hc : ((c.2 : ℕ) : ℤ) = (n : ℤ) - 1) :
    cellOf c = lastCell hn c.1 := by
  have h2 : c.2 = (⟨n - 1, by omega⟩ : Fin n) := by
    apply Fin.ext
    have hc' : (c.2 : ℕ) = n - 1 := by omega
    exact hc'
  have hceq : c = (c.1, (⟨n - 1, by omega⟩ : Fin n)) := Prod.ext rfl h2
  rw [hceq]
  rfl

/-- The part of the collapsed-walk invariant needed for an interior endpoint.
At a top-exterior visit the construction restarts at the prescribed new cell;
this is exactly what prevents confusing a top-to-top arc with a bottom-to-top
crossing. -/
def AnchoredInv (ω : gridGraph.edgeSet → Bool) (k n : ℕ) (v : DVert k n) : Prop :=
  ∀ c : Fin (k + 1) × Fin n, v = Sum.inl c →
    DualExteriorReach ω k n (cellOf c)

lemma anchoredInv_below : AnchoredInv ω k n (Sum.inr 0) := by
  intro c h
  simp at h

lemma anchoredInv_step {a b : DVert k n} (hn : 0 < n)
    (h : DClosed ω k n a b) (ha : AnchoredInv ω k n a) : AnchoredInv ω k n b := by
  obtain (c | s) := a
  · obtain (d | t) := b
    · intro e he
      have hed : e = d := by simpa using he.symm
      subst e
      have hc : DualExteriorReach ω k n (cellOf c) := ha c rfl
      obtain ⟨g, hg, hstep⟩ := exists_step_of_DClosed hn (toD_cellOf hn c) h
      have hg' := dualExteriorReach_step hc hstep
      rwa [← eq_cellOf_of_toD_eq_inl hn hg]
    · intro e he
      simp at he
  · obtain (d | t) := b
    · intro e he
      have hed : e = d := by simpa using he.symm
      subst e
      rcases h with ⟨hs, hc0, hbond⟩ | ⟨hs, hc0, hbond⟩
      · subst s
        have hce : ((d.2 : ℕ) : ℤ) = 0 := hc0
        rw [cellOf_eq_zeroCell hn hce]
        exact ⟨botCell d.1, Or.inl (botCell_snd d.1),
          ⟨SimpleGraph.Walk.cons (DCellStep_enter hn d.1 hbond) SimpleGraph.Walk.nil⟩⟩
      · subst s
        have hce : ((d.2 : ℕ) : ℤ) = (n : ℤ) - 1 := hc0
        rw [cellOf_eq_lastCell hn hce]
        exact ⟨topCell d.1, Or.inr (topCell_snd d.1),
          ⟨SimpleGraph.Walk.cons (DCellStep_comm (DCellStep_exit hn d.1 hbond))
            SimpleGraph.Walk.nil⟩⟩
    · intro e he
      simp at he

lemma anchoredInv_of_walk (hn : 0 < n) {a b : DVert k n}
    (p : (closedGraph ω k n).Walk a b) (ha : AnchoredInv ω k n a) :
    AnchoredInv ω k n b := by
  induction p with
  | nil => exact ha
  | cons h q ih => exact ih (anchoredInv_step hn h ha)

lemma dualExteriorReach_cellOf_of_walk (hn : 0 < n) {c : Fin (k + 1) × Fin n}
    (p : (closedGraph ω k n).Walk (Sum.inr 0) (Sum.inl c)) :
    DualExteriorReach ω k n (cellOf c) :=
  anchoredInv_of_walk hn p anchoredInv_below c rfl

/-- Every top cut on a reachable collapsed dual component determines an honest
closed-cell path from an exterior row to the corresponding top exterior cell.
The start row is remembered, so this makes no bottom-to-top assertion when the
selected cut belongs to a top-to-top component. -/
theorem dualExteriorReach_topCell_of_reachable (hn : 0 < n)
    (hc : (closedGraph ω k n).Reachable (Sum.inr 0) (Sum.inr 1))
    (c : Fin (k + 1) × Fin n) (hcrow : ((c.2 : ℕ) : ℤ) = (n : ℤ) - 1)
    (hb : bondClosed ω (((c.1 : ℕ) : ℤ), (n : ℤ))
      (((c.1 : ℕ) : ℤ) + 1, (n : ℤ))) :
    DualExteriorReach ω k n (topCell (k := k) (n := n) c.1) := by
  obtain ⟨p⟩ := hc
  have hstep : DClosed ω k n (Sum.inr 1) (Sum.inl c) :=
    DClosed_symm (DClosed_inl_inr_one hcrow hb)
  have hstep' : (closedGraph ω k n).Adj (Sum.inr (1 : Fin 2)) (Sum.inl c) := hstep
  let qlast : (closedGraph ω k n).Walk (Sum.inr (1 : Fin 2)) (Sum.inl c) :=
    SimpleGraph.Walk.cons hstep' SimpleGraph.Walk.nil
  let q : (closedGraph ω k n).Walk (Sum.inr 0) (Sum.inl c) := p.append qlast
  have hlast : DualExteriorReach ω k n (lastCell hn c.1) := by
    rw [← cellOf_eq_lastCell hn hcrow]
    exact dualExteriorReach_cellOf_of_walk hn q
  exact dualExteriorReach_step hlast (DCellStep_exit hn c.1 hb)

/-! ## Projection of a first-height crossing onto its predecessor -/

variable {r : ℕ}

/-- Clamp the second coordinate to the predecessor height. -/
def projectVertex (v : BVert k (r + 1)) : BVert k r where
  val := (v.1.1, min v.1.2 (r : ℤ))
  property := by
    have hv := v.2
    simp only [inBox] at hv ⊢
    exact ⟨hv.1, hv.2.1, le_min hv.2.2.1 (by omega),
      le_trans (min_le_right _ _) (by omega)⟩

/-- Left-reachability of the projected vertex, in its Boolean `boxMem` form. -/
def ProjectedMem (v : BVert k (r + 1)) : Bool :=
  boxMem ω k r (projectVertex v).1.1 (projectVertex v).1.2

/-- A top dart whose bond immediately below is a cut of predecessor
left-reachability. -/
def IsTopCutDart (d : (primalGraph ω k (r + 1)).Dart) : Prop :=
  d.fst.1.2 = (r : ℤ) + 1 ∧ d.snd.1.2 = (r : ℤ) + 1 ∧
    hCut (boxMem ω k r) (min d.fst.1.1 d.snd.1.1) (r : ℤ) = true

lemma projectedMem_top {v : BVert k (r + 1)} (hv : v.1.2 = (r : ℤ) + 1) :
    ProjectedMem (ω := ω) v = boxMem ω k r v.1.1 (r : ℤ) := by
  simp [ProjectedMem, projectVertex, hv]

lemma boxMem_project (v : BVert k (r + 1)) :
    ProjectedMem (ω := ω) v =
      (if projectVertex v ∈ leftReach ω k r then true else false) := by
  unfold ProjectedMem projectVertex
  dsimp only
  rw [boxMem_of_inBox (ω := ω) (k := k) (n := r) (projectVertex v).2]

lemma projectedMem_eq_of_adj {u v : BVert k (r + 1)}
    (h : (primalGraph ω k (r + 1)).Adj u v)
    (hn : ¬ IsTopCutDart (ω := ω) (r := r) ⟨(u, v), h⟩) :
    ProjectedMem (ω := ω) u = ProjectedMem (ω := ω) v := by
  have hadj : gridAdj u.1 v.1 := h.1
  have hubox := u.2
  have hvbox := v.2
  simp only [inBox] at hubox hvbox
  by_cases hu : u.1.2 ≤ (r : ℤ)
  · by_cases hv : v.1.2 ≤ (r : ℤ)
    · have huc : (projectVertex u).1 = u.1 := by
        apply Prod.ext <;> simp [projectVertex, hu]
      have hvc : (projectVertex v).1 = v.1 := by
        apply Prod.ext <;> simp [projectVertex, hv]
      have h' : (primalGraph ω k r).Adj (projectVertex u) (projectVertex v) := by
        change bondOpen ω (projectVertex u).1 (projectVertex v).1
        rw [huc, hvc]
        exact h
      have hiff := leftReach_transfer h'
      rw [boxMem_project, boxMem_project]
      by_cases hL : projectVertex u ∈ leftReach ω k r
      · simp [hL, hiff.mp hL]
      · have hvL : projectVertex v ∉ leftReach ω k r := fun hmem => hL (hiff.mpr hmem)
        simp [hL, hvL]
    · have hvTop : v.1.2 = (r : ℤ) + 1 := by omega
      have hx : u.1.1 = v.1.1 := by
        rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega
      have hy : u.1.2 = (r : ℤ) := by
        rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega
      simp [ProjectedMem, projectVertex, hvTop, hx, hy]
  · by_cases hv : v.1.2 ≤ (r : ℤ)
    · have huTop : u.1.2 = (r : ℤ) + 1 := by omega
      have hx : u.1.1 = v.1.1 := by
        rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega
      have hy : v.1.2 = (r : ℤ) := by
        rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega
      simp [ProjectedMem, projectVertex, huTop, hx, hy]
    · have huTop : u.1.2 = (r : ℤ) + 1 := by omega
      have hvTop : v.1.2 = (r : ℤ) + 1 := by omega
      have hfalse : hCut (boxMem ω k r) (min u.1.1 v.1.1) (r : ℤ) = false := by
        apply Bool.eq_false_iff.mpr
        intro htrue
        exact hn ⟨huTop, hvTop, htrue⟩
      rw [projectedMem_top huTop, projectedMem_top hvTop]
      rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · omega
      · omega
      · have hmin : min u.1.1 v.1.1 = v.1.1 := by omega
        rw [hmin] at hfalse
        simp only [hCut, bne_eq_false_iff_eq] at hfalse
        rw [h2]
        exact hfalse.symm
      · have hmin : min u.1.1 v.1.1 = u.1.1 := by omega
        rw [hmin] at hfalse
        simp only [hCut, bne_eq_false_iff_eq] at hfalse
        rw [h2]
        exact hfalse

/-- Whether a specified top cut occurs among the darts of a walk. -/
def HasTopCut {u v : BVert k (r + 1)}
    (p : (primalGraph ω k (r + 1)).Walk u v) : Prop :=
  ∃ d ∈ p.darts, IsTopCutDart (ω := ω) (r := r) d

/-- The projection dichotomy.  Either a top cut is already present, or
left-reachability survives at every projected vertex. -/
lemma hasTopCut_or_projectedMem {u v : BVert k (r + 1)}
    (p : (primalGraph ω k (r + 1)).Walk u v) (hu : ProjectedMem (ω := ω) u = true) :
    HasTopCut (ω := ω) (r := r) p ∨
      ∀ z ∈ p.support, ProjectedMem (ω := ω) z = true := by
  induction p with
  | nil => exact Or.inr (by simpa using hu)
  | @cons a b c hadj rest ih =>
      by_cases htop : IsTopCutDart (ω := ω) (r := r) ⟨(a, b), hadj⟩
      · apply Or.inl
        exact ⟨⟨(a, b), hadj⟩, by simp, htop⟩
      · have hab : ProjectedMem (ω := ω) a = ProjectedMem (ω := ω) b :=
          projectedMem_eq_of_adj hadj htop
        have hb : ProjectedMem (ω := ω) b = true := hab.symm.trans hu
        rcases ih hb with hcut | hrest
        · apply Or.inl
          obtain ⟨d, hd, hD⟩ := hcut
          exact ⟨d, by simp only [SimpleGraph.Walk.darts_cons, List.mem_cons]; exact Or.inr hd, hD⟩
        · apply Or.inr
          intro z hz
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hu
          · exact hrest z hz

/-- Every open crossing at a positive first successor height contains a top
horizontal dart aligned with a closed cut bond of the predecessor. -/
theorem exists_topCutDart_of_firstCrossingHeight {u v : BVert k (r + 1)}
    (_hr : 0 < r) (hfirst : FirstCrossingHeight ω k (r + 1))
    (hu : u ∈ leftWall k (r + 1)) (hv : v ∈ rightWall k (r + 1))
    (p : (primalGraph ω k (r + 1)).Walk u v) :
    ∃ d ∈ p.darts, IsTopCutDart (ω := ω) (r := r) d := by
  have huL : ProjectedMem (ω := ω) u = true := by
    rw [boxMem_project, ite_eq_left]
    apply leftReach_of_leftWall
    change (projectVertex u).1.1 = 0
    exact hu
  rcases hasTopCut_or_projectedMem p huL with hcut | hproj
  · exact hcut
  · exfalso
    have hvtrue := hproj v p.end_mem_support
    have hvL : projectVertex v ∈ leftReach ω k r := by
      rw [boxMem_project] at hvtrue
      by_cases hL : projectVertex v ∈ leftReach ω k r
      · exact hL
      · simp [hL] at hvtrue
    have hvR : projectVertex v ∈ rightWall k r := by
      change (projectVertex v).1.1 = (k : ℤ) + 1
      exact hv
    obtain ⟨a, ha, hav⟩ := hvL
    exact hfirst.2 r (Nat.lt_succ_self r) ⟨a, projectVertex v, ha, hvR, hav⟩

/-! ## The attached contour package -/

open FK.PlaneTopology.GridDualIncidence

/-- A self-avoiding primal crossing, one of its top darts, and an honest
closed-cell dual path ending at the lower face of that dart.  The graph and
membership parameters are explicit so coordinate-congruence can rewrite the
whole package. -/
structure FirstHeightAttachmentData (G : SimpleGraph (BVert k (r + 1)))
    (D : SimpleGraph (DCell k r)) (M : ℤ → ℤ → Bool) : Type where
  primalLeft : BVert k (r + 1)
  primalRight : BVert k (r + 1)
  start_mem : primalLeft ∈ leftWall k (r + 1)
  finish_mem : primalRight ∈ rightWall k (r + 1)
  crossing : G.Walk primalLeft primalRight
  simple : crossing.IsPath
  topDart : G.Dart
  topDart_mem : topDart ∈ crossing.darts
  topDart_cut : topDart.fst.1.2 = (r : ℤ) + 1 ∧
    topDart.snd.1.2 = (r : ℤ) + 1 ∧
    hCut M (min topDart.fst.1.1 topDart.snd.1.1) (r : ℤ) = true
  dualStart : DCell k r
  dualEnd : DCell k r
  dualStart_exterior : dualStart.1.2 = -1 ∨ dualStart.1.2 = (r : ℤ)
  dualWalk : D.Walk dualStart dualEnd
  dualEnd_eq : dualEnd.1 =
    (min topDart.fst.1.1 topDart.snd.1.1, (r : ℤ))

/-- The actual grid specialization. -/
abbrev FirstHeightAttachment (ω : gridGraph.edgeSet → Bool) (k r : ℕ) :=
  FirstHeightAttachmentData (primalGraph ω k (r + 1))
    (dCellGraph ω k r) (boxMem ω k r)

namespace FirstHeightAttachment

variable (A : FirstHeightAttachment ω k r)

/-- The underlying primal walk is an actual public crossing. -/
theorem crossing_primalOpenCrossing (A : FirstHeightAttachment ω k r) :
    PrimalOpenCrossing ω k (r + 1) :=
  ⟨FirstHeightAttachmentData.primalLeft A, FirstHeightAttachmentData.primalRight A,
    FirstHeightAttachmentData.start_mem A, FirstHeightAttachmentData.finish_mem A,
    ⟨FirstHeightAttachmentData.crossing A⟩⟩

/-- The attached dual endpoint is literally the lower face assigned to the
primal dart by square-grid incidence. -/
theorem dualEnd_eq_dualLo : A.dualEnd.1 = dualLo A.topDart.fst.1 A.topDart.snd.1 := by
  rcases A.topDart_cut with ⟨hf, hg, hcut⟩
  have hadj : gridAdj A.topDart.fst.1 A.topDart.snd.1 := A.topDart.adj.1
  have hrow : A.topDart.fst.1.2 = A.topDart.snd.1.2 := by omega
  have hcol : A.topDart.fst.1.1 = A.topDart.snd.1.1 + 1 ∨
      A.topDart.snd.1.1 = A.topDart.fst.1.1 + 1 := by
    rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · omega
    · omega
    · exact Or.inl h2
    · exact Or.inr h2
  rw [A.dualEnd_eq, dualLo_horiz hrow hcol, hf]
  simp

/-- Hence the two dual paths supplied by the package terminate on the top
exterior row, at the column immediately below the primal top dart. -/
theorem dualEnd_top : A.dualEnd.1.2 = (r : ℤ) := by
  rw [A.dualEnd_eq]

end FirstHeightAttachment

/-- At positive first successor height there is a self-avoiding crossing with
an attached honest dual contour, as well as the independently supplied full
predecessor dual crossing.  The attached contour may instead be a top-to-top
arc; its start row is part of the package and is not concealed. -/
theorem exists_firstHeightAttachment (hr : 0 < r)
    (hfirst : FirstCrossingHeight ω k (r + 1)) :
    Nonempty (FirstHeightAttachment ω k r) ∧ DualBoxCrossing ω k r := by
  obtain ⟨u, v, hu, hv, p, hp, -⟩ := exists_simple_topTouching_crossing hfirst
  obtain ⟨d, hd, hD⟩ := exists_topCutDart_of_firstCrossingHeight hr hfirst hu hv p
  have hfTop : d.fst.1.2 = (r : ℤ) + 1 := hD.1
  have hgTop : d.snd.1.2 = (r : ℤ) + 1 := hD.2.1
  have hnonneg : 0 ≤ min d.fst.1.1 d.snd.1.1 := by
    have hf := d.fst.2
    have hg := d.snd.2
    simp only [inBox] at hf hg
    exact le_min hf.1 hg.1
  have hle : min d.fst.1.1 d.snd.1.1 ≤ (k : ℤ) := by
    have hf := d.fst.2
    have hg := d.snd.2
    simp only [inBox] at hf hg
    have hadj : gridAdj d.fst.1 d.snd.1 := d.adj.1
    rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega
  have hnat : min d.fst.1.1 d.snd.1.1 < ((k + 1 : ℕ) : ℤ) := by omega
  let i : Fin (k + 1) := ⟨min d.fst.1.1 d.snd.1.1 |>.toNat, by
    exact Int.toNat_lt hnonneg |>.mpr hnat⟩
  let c : Fin (k + 1) × Fin r := (i, ⟨r - 1, by omega⟩)
  have hi : ((i : ℕ) : ℤ) = min d.fst.1.1 d.snd.1.1 :=
    Int.toNat_of_nonneg hnonneg
  have hb : bondClosed ω (min d.fst.1.1 d.snd.1.1, (r : ℤ))
      (min d.fst.1.1 d.snd.1.1 + 1, (r : ℤ)) :=
    hCut_boxMem_closed hnonneg hle (by omega) (by omega) hD.2.2
  have hb' : bondClosed ω (((c.1 : ℕ) : ℤ), (r : ℤ))
      (((c.1 : ℕ) : ℤ) + 1, (r : ℤ)) := by
    change bondClosed ω (((i : ℕ) : ℤ), (r : ℤ)) (((i : ℕ) : ℤ) + 1, (r : ℤ))
    rw [hi]
    exact hb
  have hclosed : (closedGraph ω k r).Reachable (Sum.inr 0) (Sum.inr 1) :=
    closedReachable_of_dualBoxCrossing hr (dualBoxCrossing_predecessor hr hfirst)
  have hcrow : ((c.2 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    change (((r - 1 : ℕ) : ℤ)) = (r : ℤ) - 1
    push_cast [Nat.cast_sub (by omega : 1 ≤ r)]
    ring
  obtain ⟨f, hf, ⟨q⟩⟩ := dualExteriorReach_topCell_of_reachable hr hclosed c hcrow hb'
  let g : DCell k r := topCell i
  have hg : g.1 = (min d.fst.1.1 d.snd.1.1, (r : ℤ)) := by
    apply Prod.ext
    · change ((i : ℕ) : ℤ) = min d.fst.1.1 d.snd.1.1
      exact hi
    · exact topCell_snd i
  exact ⟨⟨{
    primalLeft := u
    primalRight := v
    start_mem := hu
    finish_mem := hv
    crossing := p
    simple := hp
    topDart := d
    topDart_mem := hd
    topDart_cut := hD
    dualStart := f
    dualEnd := g
    dualStart_exterior := hf
    dualWalk := q
    dualEnd_eq := hg }⟩, dualBoxCrossing_predecessor hr hfirst⟩

/-! ## Finite-coordinate dependence and measurability -/

open FK.OrdinarySelfDualCrossing

lemma bondClosed_congr_of_mem {p q : GridV} (hp : inBox k n p) (hq : inBox k n q)
    (hadj : gridAdj p q) {ω η : gridGraph.edgeSet → Bool}
    (h : ∀ e ∈ boxEdges k n, ω e = η e) :
    bondClosed ω p q ↔ bondClosed η p q := by
  rw [bondClosed_iff hadj, bondClosed_iff hadj,
    h (⟨s(p, q), hadj⟩ : gridGraph.edgeSet) (mk_mem_boxEdges hp hq hadj)]

lemma dCellStep_congr_of_agree {ω η : gridGraph.edgeSet → Bool} {f g : DCell k n}
    (h : ∀ e ∈ boxEdges k n, ω e = η e) :
    DCellStep ω k n f g ↔ DCellStep η k n f g := by
  have hv (a b : GridV) (ha : inBox k n a) (hb : inBox k n b)
      (hab : gridAdj a b) : bondClosed ω a b ↔ bondClosed η a b :=
    bondClosed_congr_of_mem ha hb hab h
  constructor
  · rintro (⟨h1, h2, h3, h4, hb⟩ | ⟨h1, h2, h3, h4, hb⟩)
    · apply Or.inl
      refine ⟨h1, h2, h3, h4, (hv _ _ ?_ ?_ ?_).mp hb⟩
      · have hfbox := f.2
        have hgbox := g.2
        simp only [inBox, inCellBox] at hfbox hgbox ⊢
        omega
      · have hfbox := f.2
        have hgbox := g.2
        simp only [inBox, inCellBox] at hfbox hgbox ⊢
        omega
      · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · apply Or.inr
      refine ⟨h1, h2, h3, h4, (hv _ _ ?_ ?_ ?_).mp hb⟩
      · have hfbox := f.2
        simp only [inBox, inCellBox] at hfbox ⊢
        omega
      · have hfbox := f.2
        simp only [inBox, inCellBox] at hfbox ⊢
        omega
      · exact Or.inr ⟨rfl, Or.inr rfl⟩
  · rintro (⟨h1, h2, h3, h4, hb⟩ | ⟨h1, h2, h3, h4, hb⟩)
    · apply Or.inl
      refine ⟨h1, h2, h3, h4, (hv _ _ ?_ ?_ ?_).mpr hb⟩
      · have hfbox := f.2
        have hgbox := g.2
        simp only [inBox, inCellBox] at hfbox hgbox ⊢
        omega
      · have hfbox := f.2
        have hgbox := g.2
        simp only [inBox, inCellBox] at hfbox hgbox ⊢
        omega
      · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · apply Or.inr
      refine ⟨h1, h2, h3, h4, (hv _ _ ?_ ?_ ?_).mpr hb⟩
      · have hfbox := f.2
        simp only [inBox, inCellBox] at hfbox ⊢
        omega
      · have hfbox := f.2
        simp only [inBox, inCellBox] at hfbox ⊢
        omega
      · exact Or.inr ⟨rfl, Or.inr rfl⟩

lemma dCellGraph_congr_of_agree {ω η : gridGraph.edgeSet → Bool}
    (h : ∀ e ∈ boxEdges k n, ω e = η e) :
    dCellGraph ω k n = dCellGraph η k n := by
  ext f g
  exact dCellStep_congr_of_agree h

lemma leftReach_congr_of_agree {ω η : gridGraph.edgeSet → Bool}
    (h : ∀ e ∈ boxEdges k n, ω e = η e) :
    leftReach ω k n = leftReach η k n := by
  unfold leftReach
  rw [primalGraph_congr_of_agree h]

lemma boxMem_congr_of_agree {ω η : gridGraph.edgeSet → Bool}
    (h : ∀ e ∈ boxEdges k n, ω e = η e) :
    boxMem ω k n = boxMem η k n := by
  funext i j
  simp only [boxMem, leftReach_congr_of_agree h]

/-- Attachments at a prescribed column, as an actual configuration event. -/
def HasFirstHeightAttachmentAt (i : Fin (k + 1))
    (ω : gridGraph.edgeSet → Bool) : Prop :=
  ∃ A : FirstHeightAttachment ω k r, A.dualEnd.1.1 = (i : ℤ)

lemma hasFirstHeightAttachmentAt_congr_of_agree (i : Fin (k + 1))
    {ω η : gridGraph.edgeSet → Bool}
    (h : ∀ e ∈ boxEdges k (r + 1), ω e = η e) :
    HasFirstHeightAttachmentAt (r := r) i ω ↔
      HasFirstHeightAttachmentAt (r := r) i η := by
  have hp : ∀ e ∈ boxEdges k r, ω e = η e := fun e he =>
    h e (boxEdges_mono_height (Nat.le_succ r) he)
  have hG : primalGraph ω k (r + 1) = primalGraph η k (r + 1) :=
    primalGraph_congr_of_agree h
  have hD : dCellGraph ω k r = dCellGraph η k r := dCellGraph_congr_of_agree hp
  have hM : boxMem ω k r = boxMem η k r := boxMem_congr_of_agree hp
  let P : SimpleGraph (BVert k (r + 1)) → SimpleGraph (DCell k r) →
      (ℤ → ℤ → Bool) → Prop := fun G D M =>
    ∃ A : FirstHeightAttachmentData G D M, A.dualEnd.1.1 = (i : ℤ)
  change P (primalGraph ω k (r + 1)) (dCellGraph ω k r) (boxMem ω k r) ↔
    P (primalGraph η k (r + 1)) (dCellGraph η k r) (boxMem η k r)
  have hP : P (primalGraph ω k (r + 1)) (dCellGraph ω k r) (boxMem ω k r) =
      P (primalGraph η k (r + 1)) (dCellGraph η k r) (boxMem η k r) := by
    rw [hG, hD, hM]
  exact Iff.of_eq hP

lemma dependsOnCoordinates_hasFirstHeightAttachmentAt (i : Fin (k + 1)) :
    FKLimit.DependsOnCoordinates {ω | HasFirstHeightAttachmentAt (r := r) i ω}
      (boxEdges k (r + 1)) := by
  intro ω η h
  exact hasFirstHeightAttachmentAt_congr_of_agree i h

/-- Every fixed-column attached stratum is finite-cylinder measurable. -/
theorem measurableSet_hasFirstHeightAttachmentAt (i : Fin (k + 1)) :
    MeasurableSet {ω | HasFirstHeightAttachmentAt (r := r) i ω} :=
  (dependsOnCoordinates_hasFirstHeightAttachmentAt i).measurableSet

/-! ## The rightmost attached column and exact first-height strata -/

/-- The finite column index of an attachment. -/
def attachmentColumn (A : FirstHeightAttachment ω k r) : Fin (k + 1) :=
  ⟨A.dualEnd.1.1.toNat, by
    have h0 := A.dualEnd.fst_nonneg
    have h1 := A.dualEnd.fst_le
    exact Int.toNat_lt h0 |>.mpr (by omega)⟩

lemma attachmentColumn_cast (A : FirstHeightAttachment ω k r) :
    ((attachmentColumn A : ℕ) : ℤ) = A.dualEnd.1.1 :=
  Int.toNat_of_nonneg A.dualEnd.fst_nonneg

lemma hasAttachmentAt_attachmentColumn (A : FirstHeightAttachment ω k r) :
    HasFirstHeightAttachmentAt (r := r) (attachmentColumn A) ω :=
  ⟨A, (attachmentColumn_cast A).symm⟩

/-- The maximal column carrying an attached contour. -/
noncomputable def rightmostAttachmentColumn (h : Nonempty (FirstHeightAttachment ω k r)) :
    Fin (k + 1) :=
  (Finset.univ.filter fun i => HasFirstHeightAttachmentAt (r := r) i ω).max' (by
    obtain ⟨A⟩ := h
    exact ⟨attachmentColumn A, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hasAttachmentAt_attachmentColumn A⟩⟩)

lemma hasAttachmentAt_rightmostAttachmentColumn
    (h : Nonempty (FirstHeightAttachment ω k r)) :
    HasFirstHeightAttachmentAt (r := r) (rightmostAttachmentColumn h) ω := by
  have hm := (Finset.univ.filter fun i => HasFirstHeightAttachmentAt (r := r) i ω).max'_mem
    (show (Finset.univ.filter fun i => HasFirstHeightAttachmentAt (r := r) i ω).Nonempty from by
      obtain ⟨A⟩ := h
      exact ⟨attachmentColumn A, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hasAttachmentAt_attachmentColumn A⟩⟩)
  exact (Finset.mem_filter.mp hm).2

lemma attachmentColumn_le_rightmost (h : Nonempty (FirstHeightAttachment ω k r))
    (A : FirstHeightAttachment ω k r) :
    attachmentColumn A ≤ rightmostAttachmentColumn h := by
  apply Finset.le_max'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hasAttachmentAt_attachmentColumn A⟩

lemma hasAttachmentAt_le_rightmost (h : Nonempty (FirstHeightAttachment ω k r))
    {i : Fin (k + 1)} (hi : HasFirstHeightAttachmentAt (r := r) i ω) :
    i ≤ rightmostAttachmentColumn h := by
  apply Finset.le_max'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩

/-- A selected actual contour attaining the rightmost column. -/
noncomputable def rightmostAttachment (h : Nonempty (FirstHeightAttachment ω k r)) :
    FirstHeightAttachment ω k r :=
  Classical.choose (hasAttachmentAt_rightmostAttachmentColumn h)

lemma rightmostAttachment_spec (h : Nonempty (FirstHeightAttachment ω k r)) :
    (rightmostAttachment h).dualEnd.1.1 = (rightmostAttachmentColumn h : ℤ) :=
  Classical.choose_spec (hasAttachmentAt_rightmostAttachmentColumn h)

/-- Firstness together with the rightmost attachment column.  The maximality
clause is essential: mere existence strata need not be disjoint. -/
def AttachedStratum (i : Fin (k + 1)) (ω : gridGraph.edgeSet → Bool) : Prop :=
  FirstCrossingHeight ω k (r + 1) ∧ HasFirstHeightAttachmentAt (r := r) i ω ∧
    ∀ j : Fin (k + 1), HasFirstHeightAttachmentAt (r := r) j ω → j ≤ i

lemma attachedStratum_congr_of_agree (i : Fin (k + 1))
    {ω η : gridGraph.edgeSet → Bool}
    (h : ∀ e ∈ boxEdges k (r + 1), ω e = η e) :
    AttachedStratum (r := r) i ω ↔ AttachedStratum (r := r) i η := by
  have hF : FirstCrossingHeight ω k (r + 1) ↔ FirstCrossingHeight η k (r + 1) :=
    (dependsOnCoordinates_firstCrossingHeight_boxEdges (k := k) (m := r + 1)) ω η h
  constructor
  · rintro ⟨hf, hi, hmax⟩
    exact ⟨hF.mp hf, (hasFirstHeightAttachmentAt_congr_of_agree i h).mp hi,
      fun j hj => hmax j ((hasFirstHeightAttachmentAt_congr_of_agree j h).mpr hj)⟩
  · rintro ⟨hf, hi, hmax⟩
    exact ⟨hF.mpr hf, (hasFirstHeightAttachmentAt_congr_of_agree i h).mpr hi,
      fun j hj => hmax j ((hasFirstHeightAttachmentAt_congr_of_agree j h).mp hj)⟩

lemma dependsOnCoordinates_attachedStratum (i : Fin (k + 1)) :
    FKLimit.DependsOnCoordinates {ω | AttachedStratum (r := r) i ω}
      (boxEdges k (r + 1)) := by
  intro ω η h
  exact attachedStratum_congr_of_agree i h

lemma measurableSet_attachedStratum (i : Fin (k + 1)) :
    MeasurableSet {ω | AttachedStratum (r := r) i ω} :=
  (dependsOnCoordinates_attachedStratum i).measurableSet

/-- First crossing height is exactly covered by its attached column strata. -/
theorem firstHeight_event_eq_biUnion_attachedStratum (hr : 0 < r) :
    {ω | FirstCrossingHeight ω k (r + 1)} =
      ⋃ i ∈ (Finset.univ : Finset (Fin (k + 1))),
        {ω | AttachedStratum (r := r) i ω} := by
  ext ω
  constructor
  · intro hfirst
    let hA : Nonempty (FirstHeightAttachment ω k r) :=
      (exists_firstHeightAttachment hr hfirst).1
    exact Set.mem_iUnion.mpr ⟨rightmostAttachmentColumn hA, Set.mem_iUnion.mpr
      ⟨Finset.mem_univ _, hfirst, hasAttachmentAt_rightmostAttachmentColumn hA,
        fun _ hj => hasAttachmentAt_le_rightmost hA hj⟩⟩
  · intro hω
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hω
    obtain ⟨-, hω⟩ := Set.mem_iUnion.mp hi
    exact hω.1

lemma attachedStratum_unique {i j : Fin (k + 1)} {ω : gridGraph.edgeSet → Bool}
    (hi : AttachedStratum (r := r) i ω) (hj : AttachedStratum (r := r) j ω) : i = j :=
  le_antisymm (hj.2.2 i hi.2.1) (hi.2.2 j hj.2.1)

lemma rightmostAttachmentColumn_eq_of_attachedStratum
    (h : Nonempty (FirstHeightAttachment ω k r)) {i : Fin (k + 1)}
    (hi : AttachedStratum (r := r) i ω) : rightmostAttachmentColumn h = i :=
  le_antisymm (hi.2.2 _ (hasAttachmentAt_rightmostAttachmentColumn h))
    (hasAttachmentAt_le_rightmost h hi.2.1)

lemma pairwiseDisjoint_attachedStratum :
    ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint
      (fun i => {ω | AttachedStratum (r := r) i ω}) := by
  intro i _ j _ hij
  apply Set.disjoint_left.mpr
  intro ω hi hj
  apply hij
  exact le_antisymm (hj.2.2 i hi.2.1) (hi.2.2 j hj.2.1)

/-- Exact total mass over all attached columns, for any configuration measure. -/
theorem measure_firstHeight_eq_sum_attachedStratum (hr : 0 < r)
    (μ : Measure (gridGraph.edgeSet → Bool)) :
    μ {ω | FirstCrossingHeight ω k (r + 1)} =
      ∑ i : Fin (k + 1), μ {ω | AttachedStratum (r := r) i ω} := by
  rw [firstHeight_event_eq_biUnion_attachedStratum hr]
  exact measure_biUnion_finset pairwiseDisjoint_attachedStratum
    (fun i _ => measurableSet_attachedStratum i)

/-- Ordinary off-support resampling applies to each attached first-height
stratum, not merely to the coarse height event. -/
theorem percolation_attachedStratum_inter_eq_mul_of_disjoint
    (p : unitInterval) (i : Fin (k + 1))
    {B : Set (gridGraph.edgeSet → Bool)} {T : Finset gridGraph.edgeSet}
    (hB : MeasurableSet B) (hBdep : FKLimit.DependsOnCoordinates B T)
    (hdisj : Disjoint (boxEdges k (r + 1) : Set gridGraph.edgeSet)
      (T : Set gridGraph.edgeSet)) :
    (percolation gridGraph p)
      ({ω | AttachedStratum (r := r) i ω} ∩ B) =
      (percolation gridGraph p) {ω | AttachedStratum (r := r) i ω} *
        (percolation gridGraph p) B := by
  have hAdep : DependsOn (fun ω => ω ∈ {ω | AttachedStratum (r := r) i ω})
      (boxEdges k (r + 1) : Set gridGraph.edgeSet) := by
    intro ω η h
    exact propext (attachedStratum_congr_of_agree i h)
  have hBdep' : DependsOn (fun ω => ω ∈ B) (T : Set gridGraph.edgeSet) := by
    intro ω η h
    exact propext (hBdep ω η h)
  exact measure_inter_eq_mul_of_dependsOn
    (measurableSet_attachedStratum i) hB hAdep hBdep' hdisj p

/-- The honest attached interface is reconstructed in the horizontally
reflected configuration.  This theorem deliberately makes no pathwise
transport claim. -/
theorem exists_firstHeightAttachment_reflectPrimal (hr : 0 < r)
    (hfirst : FirstCrossingHeight ω k (r + 1)) :
    Nonempty (FirstHeightAttachment (reflectPrimal ((k : ℤ) + 1) ω) k r) ∧
      DualBoxCrossing (reflectPrimal ((k : ℤ) + 1) ω) k r :=
  exists_firstHeightAttachment hr ((firstCrossingHeight_reflectPrimal_iff k (r + 1)).mpr hfirst)

/-! ## The public one-edge instance -/

/-- Nonempty attachment data for the previously verified one-edge
`topTwoOnly` configuration. -/
theorem topTwoAttachmentNonempty :
    Nonempty (FirstHeightAttachment FK.OrdinaryFirstCrossingHeight.topTwoOnly 0 1) :=
  (exists_firstHeightAttachment
    (ω := FK.OrdinaryFirstCrossingHeight.topTwoOnly) (k := 0) (r := 1)
    Nat.one_pos FK.OrdinaryFirstCrossingHeight.firstCrossingHeight_topTwoOnly).1

lemma rightmostAttachmentColumn_topTwoOnly :
    rightmostAttachmentColumn topTwoAttachmentNonempty = 0 :=
  Fin.eq_zero _

lemma rightmostAttachment_topTwoOnly_simple :
    (rightmostAttachment topTwoAttachmentNonempty).crossing.IsPath :=
  (rightmostAttachment topTwoAttachmentNonempty).simple

lemma rightmostAttachment_topTwoOnly_face :
    (rightmostAttachment topTwoAttachmentNonempty).dualEnd.1 =
      dualLo (rightmostAttachment topTwoAttachmentNonempty).topDart.fst.1
        (rightmostAttachment topTwoAttachmentNonempty).topDart.snd.1 :=
  FirstHeightAttachment.dualEnd_eq_dualLo (rightmostAttachment topTwoAttachmentNonempty)

end

end FK.OrdinaryFirstCrossingContour

#print axioms FK.OrdinaryFirstCrossingContour.dualExteriorReach_topCell_of_reachable
#print axioms FK.OrdinaryFirstCrossingContour.exists_topCutDart_of_firstCrossingHeight
#print axioms FK.OrdinaryFirstCrossingContour.FirstHeightAttachment.dualEnd_eq_dualLo
#print axioms FK.OrdinaryFirstCrossingContour.exists_firstHeightAttachment
#print axioms FK.OrdinaryFirstCrossingContour.measurableSet_hasFirstHeightAttachmentAt
#print axioms FK.OrdinaryFirstCrossingContour.attachmentColumn_le_rightmost
#print axioms FK.OrdinaryFirstCrossingContour.rightmostAttachment_spec
#print axioms FK.OrdinaryFirstCrossingContour.pairwiseDisjoint_attachedStratum
#print axioms FK.OrdinaryFirstCrossingContour.measure_firstHeight_eq_sum_attachedStratum
#print axioms FK.OrdinaryFirstCrossingContour.percolation_attachedStratum_inter_eq_mul_of_disjoint
#print axioms FK.OrdinaryFirstCrossingContour.exists_firstHeightAttachment_reflectPrimal
#print axioms FK.OrdinaryFirstCrossingContour.attachedStratum_unique
#print axioms FK.OrdinaryFirstCrossingContour.rightmostAttachmentColumn_eq_of_attachedStratum
#print axioms FK.OrdinaryFirstCrossingContour.rightmostAttachmentColumn_topTwoOnly
#print axioms FK.OrdinaryFirstCrossingContour.rightmostAttachment_topTwoOnly_face
