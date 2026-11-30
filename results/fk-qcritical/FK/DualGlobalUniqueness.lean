import FK.SignedGridGlobalUniqueness
import FK.SourceAutomorphismInvariance
import FK.BernoulliShift
import FK.SquareLatticeStar

/-!
# Opposite-direction global planar uniqueness on the square lattice

The public signed-rectangle development proves that dual nonpercolation forces
at most one infinite primal cluster.  This module proves the complementary
configurationwise implication: if the primal has no infinite open cluster,
then the complementary face-dual has at most one infinite open cluster.

The bridge is an exact geometric calculation.  Applying `gridCrossEquiv`
twice translates an edge by `(-1,-1)`.  Double complementation therefore
returns the original configuration up to a lattice automorphism, and generic
automorphism transport of open clusters applies the signed-grid theorem to
the complementary configuration.  No probability measure, stationarity,
translation-invariant law, or Burton--Keane input is assumed.

The all-closed primal is a nonvacuity check: its dual is all-open and genuinely
percolates.  These results do not prove primal existence, an exact-one theorem,
FK strong uniqueness, Harris--Kesten, or Theorem 1.11.
-/

namespace FK.PlaneTopology.DualGlobalUniqueness

open FK.Configuration
open FK.PlaneTopology.GridFrontier
open FK.PlaneTopology.GridDualIncidence
open FK.BernoulliShift.SquareGrid
open FK.BurtonKeane.Automorphism
open CurvatureVariance.Infra.Percolation
open FK.InfiniteVolume.ConventionTransport
open scoped Sym2
/-- Crossing a square-lattice edge twice translates it by `(-1,-1)`. -/
theorem crossPair_crossPair {p q : GridV} (hpq : gridAdj p q) :
    crossPair (dualLo p q) (dualHi p q) =
      (s(p, q)).map (fun z => ((-1, -1) : GridV) + z) := by
  rcases hpq with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · have hm1 : min p.1 q.1 = q.1 := by omega
    have hm2 : min p.2 q.2 = q.2 := by omega
    have hl : dualLo p q = (q.1 - 1, q.2) := by
      rw [dualLo_vert h1 (Or.inl h2), hm1, hm2]
    have hh : dualHi p q = (q.1, q.2) := by
      rw [dualHi_vert h1 (Or.inl h2), hm1, hm2]
    have hmin' : min (q.1 - 1) q.1 = q.1 - 1 := by omega
    simp only [crossPair, hl, hh,
      dualLo_horiz (p := (q.1 - 1, q.2)) (q := (q.1, q.2)) rfl (Or.inr (by omega)),
      dualHi_horiz (p := (q.1 - 1, q.2)) (q := (q.1, q.2)) rfl (Or.inr (by omega)),
      hmin', Sym2.map_mk]
    rw [Sym2.eq_iff]
    right
    simp only [Prod.ext_iff, Prod.add_def]
    omega
  · have hm1 : min p.1 q.1 = q.1 := by omega
    have hm2 : min p.2 q.2 = p.2 := by omega
    have hl : dualLo p q = (q.1 - 1, p.2) := by
      rw [dualLo_vert h1 (Or.inr h2), hm1, hm2]
    have hh : dualHi p q = (q.1, p.2) := by
      rw [dualHi_vert h1 (Or.inr h2), hm1, hm2]
    have hmin' : min (q.1 - 1) q.1 = q.1 - 1 := by omega
    simp only [crossPair, hl, hh,
      dualLo_horiz (p := (q.1 - 1, p.2)) (q := (q.1, p.2)) rfl (Or.inr (by omega)),
      dualHi_horiz (p := (q.1 - 1, p.2)) (q := (q.1, p.2)) rfl (Or.inr (by omega)),
      hmin', Sym2.map_mk]
    rw [Sym2.eq_iff]
    left
    simp only [Prod.ext_iff, Prod.add_def]
    omega
  · have hm1 : min p.1 q.1 = q.1 := by omega
    have hl : dualLo p q = (q.1, p.2 - 1) := by
      rw [dualLo_horiz h1 (Or.inl h2), hm1]
    have hh : dualHi p q = (q.1, p.2) := by
      rw [dualHi_horiz h1 (Or.inl h2), hm1]
    have hmin' : min (p.2 - 1) p.2 = p.2 - 1 := by omega
    simp only [crossPair, hl, hh,
      dualLo_vert (p := (q.1, p.2 - 1)) (q := (q.1, p.2)) rfl (Or.inr (by omega)),
      dualHi_vert (p := (q.1, p.2 - 1)) (q := (q.1, p.2)) rfl (Or.inr (by omega)),
      hmin', min_self, Sym2.map_mk]
    rw [Sym2.eq_iff]
    right
    simp only [Prod.ext_iff, Prod.add_def]
    omega
  · have hm1 : min p.1 q.1 = p.1 := by omega
    have hl : dualLo p q = (p.1, p.2 - 1) := by
      rw [dualLo_horiz h1 (Or.inr h2), hm1]
    have hh : dualHi p q = (p.1, p.2) := by
      rw [dualHi_horiz h1 (Or.inr h2), hm1]
    have hmin' : min (p.2 - 1) p.2 = p.2 - 1 := by omega
    simp only [crossPair, hl, hh,
      dualLo_vert (p := (p.1, p.2 - 1)) (q := (p.1, p.2)) rfl (Or.inr (by omega)),
      dualHi_vert (p := (p.1, p.2 - 1)) (q := (p.1, p.2)) rfl (Or.inr (by omega)),
      hmin', min_self, Sym2.map_mk]
    rw [Sym2.eq_iff]
    left
    simp only [Prod.ext_iff, Prod.add_def]
    omega

/-- The square of the exact face-crossing equivalence is a lattice translation. -/
theorem gridCrossEquiv_sq (e : gridGraph.edgeSet) :
    gridCrossEquiv (gridCrossEquiv e) = edgeTranslation (-1, -1) e := by
  obtain ⟨p, q, hpq, rfl⟩ : ∃ (p q : GridV) (h : gridAdj p q),
      e = ⟨s(p, q), h⟩ :=
    ⟨GridOpenCuts.edgeFst e, GridOpenCuts.edgeSnd e,
      GridOpenCuts.edgeFst_adj_edgeSnd e, GridOpenCuts.edge_eq_mk e⟩
  apply Subtype.ext
  rw [edgeTranslation_val]
  change crossPair (dualLo p q) (dualHi p q) = _
  exact crossPair_crossPair hpq





/-- The inverse crossing map squared is the opposite lattice translation. -/
theorem gridCrossEquiv_symm_sq (e : gridGraph.edgeSet) :
    gridCrossEquiv.symm (gridCrossEquiv.symm e) = edgeTranslation (1, 1) e := by
  have h := gridCrossEquiv_sq (gridCrossEquiv.symm (gridCrossEquiv.symm e))
  simp only [Equiv.apply_symm_apply] at h
  apply (edgeTranslation (-1, -1)).injective
  calc
    edgeTranslation (-1, -1) (gridCrossEquiv.symm (gridCrossEquiv.symm e)) = e := h.symm
    _ = edgeTranslation (-1, -1) (edgeTranslation (1, 1) e) := by
      rw [← edgeTranslation_add_apply]
      have hz : ((-1, -1) : GridV) + (1, 1) = 0 := by decide
      rw [hz, edgeTranslation_zero_apply]

/-- Two face complementations return the original configuration, moved by one
lattice translation. -/
theorem dualConfig_dualConfig_gridCross (ω : gridGraph.edgeSet → Bool) :
    dualConfig gridCrossEquiv (dualConfig gridCrossEquiv ω) =
      permConfig (gridTranslationIso (-1, -1)) ω := by
  funext e
  simp only [dualConfig, Bool.not_not]
  change ω (gridCrossEquiv.symm (gridCrossEquiv.symm e)) =
    ω ((gridTranslationIso (-1, -1)).symm.mapEdgeSet e)
  rw [gridCrossEquiv_symm_sq]
  rfl

/-- Finite-cluster nonpercolation pulls back through an automorphism. -/
theorem noInfiniteOpenCluster_of_permConfig {V : Type*} {G : SimpleGraph V}
    (φ : G ≃g G) (ω : G.edgeSet → Bool)
    (h : FK.Planar.NoInfiniteOpenCluster G (permConfig φ ω)) :
    FK.Planar.NoInfiniteOpenCluster G ω := by
  intro x
  by_contra hx
  have hinf : {z | OpenConnected G (permConfig φ ω) Set.univ (φ x) z}.Infinite :=
    (infiniteClusterAt_permConfig_iff φ ω x).2 hx
  exact hinf (h (φ x))

/-- Nonpercolation is invariant under every graph automorphism. -/
theorem noInfiniteOpenCluster_permConfig_iff {V : Type*} {G : SimpleGraph V}
    (φ : G ≃g G) (ω : G.edgeSet → Bool) :
    FK.Planar.NoInfiniteOpenCluster G (permConfig φ ω) ↔
      FK.Planar.NoInfiniteOpenCluster G ω := by
  constructor
  · exact noInfiniteOpenCluster_of_permConfig φ ω
  · intro h
    apply noInfiniteOpenCluster_of_permConfig φ.symm (permConfig φ ω)
    simpa using h

/-- At most one infinite cluster pulls back through an automorphism. -/
theorem globalAtMostOne_of_permConfig {V : Type*} {G : SimpleGraph V}
    (φ : G ≃g G) (ω : G.edgeSet → Bool)
    (h : GlobalAtMostOne G (permConfig φ ω)) : GlobalAtMostOne G ω := by
  intro x y hx hy
  apply (openConnected_permConfig_iff φ ω x y).mp
  exact h (φ x) (φ y) ((infiniteClusterAt_permConfig_iff φ ω x).2 hx)
    ((infiniteClusterAt_permConfig_iff φ ω y).2 hy)

/-- At most one infinite cluster is invariant under every graph automorphism. -/
theorem globalAtMostOne_permConfig_iff {V : Type*} {G : SimpleGraph V}
    (φ : G ≃g G) (ω : G.edgeSet → Bool) :
    GlobalAtMostOne G (permConfig φ ω) ↔ GlobalAtMostOne G ω := by
  constructor
  · exact globalAtMostOne_of_permConfig φ ω
  · intro h
    apply globalAtMostOne_of_permConfig φ.symm (permConfig φ ω)
    simpa using h

/-- **Opposite planar implication.** If the primal square-lattice configuration
has no infinite open cluster, its complementary face-dual configuration has at
most one infinite open cluster. This is configurationwise and needs no measure,
stationarity, or Burton--Keane hypothesis. -/
theorem globalAtMostOne_dual_of_noInfiniteOpenCluster
    {ω : gridGraph.edgeSet → Bool}
    (hprimal : FK.Planar.NoInfiniteOpenCluster gridGraph ω) :
    GlobalAtMostOne gridDual (dualConfig gridCrossEquiv ω) := by
  apply SignedGridGlobalUniqueness.globalAtMostOne_of_dualNonpercolation
    (ω := dualConfig gridCrossEquiv ω) (c := (0, 0))
  rw [dualConfig_dualConfig_gridCross]
  exact (noInfiniteOpenCluster_permConfig_iff
    (gridTranslationIso (-1, -1)) ω).2 hprimal





/-- The repository's exact plane-cluster geometry interface is therefore
also discharged for the reversed face-crossing equivalence. -/
theorem dualNonpercolationForcesPrimalAtMostOne_crossSymm :
    FK.Planar.DualNonpercolationForcesPrimalAtMostOne
      gridDual gridGraph gridCrossEquiv.symm := by
  intro η hdual
  have h := globalAtMostOne_dual_of_noInfiniteOpenCluster
    (ω := dualConfig gridCrossEquiv.symm η) hdual
  have hid := dualConfig_dualConfig gridCrossEquiv.symm η
  rw [Equiv.symm_symm] at hid
  rw [hid] at h
  exact h

/-- The all-closed primal test configuration. -/
def primalAllClosed : gridGraph.edgeSet → Bool := fun _ => false

/-- Every primal open component of `primalAllClosed` is a singleton. -/
theorem noInfiniteOpenCluster_primalAllClosed :
    FK.Planar.NoInfiniteOpenCluster gridGraph primalAllClosed := by
  intro x
  refine Set.Finite.subset (Set.finite_singleton x) ?_
  intro y hy
  simp only [Set.mem_singleton_iff]
  obtain ⟨w, hw⟩ := hy
  cases w with
  | nil => rfl
  | @cons a b c hab w =>
    rw [isOpenIn_cons] at hw
    have hopen := hw.1.2
    simp [primalAllClosed] at hopen

/-- Complementing the all-closed primal gives the all-open dual. -/
theorem dualConfig_primalAllClosed :
    dualConfig gridCrossEquiv primalAllClosed = fun _ => true := by
  funext e
  simp [dualConfig, primalAllClosed]

/-- Any two vertices are openly connected in the all-open square lattice. -/
theorem openConnected_allOpen (x y : GridV) :
    OpenConnected gridGraph (fun _ => true) Set.univ x y := by
  obtain ⟨w⟩ := FK.SquareLatticeStar.grid_connected.preconnected x y
  induction w with
  | nil => exact OpenConnected.refl _ _ _
  | @cons a b c hab w ih =>
    exact (OpenConnected.of_adj hab (Set.mem_univ _) rfl).trans ih

/-- The all-open configuration has an infinite open cluster. -/
theorem hasInfiniteCluster_allOpen :
    FK.ClusterCover.HasInfiniteCluster gridGraph (fun _ => true) := by
  refine ⟨FK.SquareLatticeStar.origin, ?_⟩
  rw [FK.ClusterCover.clusterAvoid_empty_eq]
  exact Set.infinite_univ.mono fun y _ => openConnected_allOpen _ _

/-- Nonvacuity instance: the theorem applies to a nonpercolating primal whose
all-open dual genuinely percolates. -/
theorem dual_uniqueness_primalAllClosed :
    GlobalAtMostOne gridDual (dualConfig gridCrossEquiv primalAllClosed) :=
  globalAtMostOne_dual_of_noInfiniteOpenCluster noInfiniteOpenCluster_primalAllClosed



end FK.PlaneTopology.DualGlobalUniqueness

#print axioms FK.PlaneTopology.DualGlobalUniqueness.crossPair_crossPair
#print axioms FK.PlaneTopology.DualGlobalUniqueness.gridCrossEquiv_sq
#print axioms FK.PlaneTopology.DualGlobalUniqueness.gridCrossEquiv_symm_sq
#print axioms FK.PlaneTopology.DualGlobalUniqueness.dualConfig_dualConfig_gridCross
#print axioms FK.PlaneTopology.DualGlobalUniqueness.noInfiniteOpenCluster_permConfig_iff
#print axioms FK.PlaneTopology.DualGlobalUniqueness.globalAtMostOne_permConfig_iff
#print axioms FK.PlaneTopology.DualGlobalUniqueness.globalAtMostOne_dual_of_noInfiniteOpenCluster
#print axioms FK.PlaneTopology.DualGlobalUniqueness.dualNonpercolationForcesPrimalAtMostOne_crossSymm
#print axioms FK.PlaneTopology.DualGlobalUniqueness.hasInfiniteCluster_allOpen
#print axioms FK.PlaneTopology.DualGlobalUniqueness.dual_uniqueness_primalAllClosed
