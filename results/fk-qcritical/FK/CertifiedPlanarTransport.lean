import FK.DualParameterDuality
import FK.RotationSystemDuality
import FK.NestedFiniteDLR
import FK.FiniteExteriorDetermination
import FK.BlockResampling
import FK.FreeNestedGeometry
import FK.HighParameterSourceDLR

/-!
# Certified planar exterior transport

Finite equation (12) is derived from an actual graphic-dual certificate, rather
than from a separate configurationwise Euler premise.  The ambient certified
edge type is split into interior and exterior labels and the certificate is
transported across the corresponding primal/dual relabellings.  This is the
finite step used below for nested exterior configurations.
-/

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators Classical

namespace FK.Planar.CertifiedTransport

open FK.Configuration
open FK.FinitePlane
open FK.Finite
open FK.Finite.LabelledMultigraph
open FK.InfiniteVolume
open FK.Finite.PlaneMatroid

noncomputable section

universe u v w

section Split

variable (P : LabelledDualPair.{w, w, w})
variable {I O OD : Type w} [Fintype I] [Fintype O] [Fintype OD]

/-- The certified primal endpoints after splitting the ambient edge labels. -/
def primalSource (e : I ⊕ O ≃ P.Edge) : I ⊕ O → P.Vertex :=
  fun a => P.source (e a)

/-- The certified primal target after splitting the ambient edge labels. -/
def primalTarget (e : I ⊕ O ≃ P.Edge) : I ⊕ O → P.Vertex :=
  fun a => P.target (e a)

/-- The interior/exterior equivalence used by the finite plane-box API. -/
def interiorDualEquiv (eO : O ≃ OD) :
    I ⊕ O ≃ ↥(sumEdges I O) ⊕ OD :=
  (sumEdgesEquiv I O).sumCongr eO

/-- Identify the dual split edge labels with the certified common edge type. -/
def splitDualEquiv (e : I ⊕ O ≃ P.Edge) (eO : O ≃ OD) :
    ↥(sumEdges I O) ⊕ OD ≃ P.Edge :=
  (interiorDualEquiv (I := I) eO).symm.trans e

/-- The certified dual source on the dual split edge labels. -/
def dualSource (e : I ⊕ O ≃ P.Edge) (eO : O ≃ OD) :
    ↥(sumEdges I O) ⊕ OD → P.Face :=
  fun a => P.dualSource (splitDualEquiv P e eO a)

/-- The certified dual target on the dual split edge labels. -/
def dualTarget (e : I ⊕ O ≃ P.Edge) (eO : O ≃ OD) :
    ↥(sumEdges I O) ⊕ OD → P.Face :=
  fun a => P.dualTarget (splitDualEquiv P e eO a)

lemma ambientPrimal_eq_reindex (e : I ⊕ O ≃ P.Edge) :
    ambientOfSum (primalSource P e) (primalTarget P e) =
      P.primal.reindex e.symm := rfl

omit [Fintype O] in
lemma ambientDual_eq_reindex (e : I ⊕ O ≃ P.Edge) (eO : O ≃ OD) :
    ambientOfSum (dualSource P e eO) (dualTarget P e eO) =
      P.faceDual.reindex (splitDualEquiv P e eO).symm := rfl

/-- **Configurationwise Euler duality after an arbitrary interior/exterior
split.**  No Euler formula is assumed: it is transported from the actual
`GraphicDualCertificate`. -/
theorem euler_split (hP : P.GraphicDualCertificate)
    (e : I ⊕ O ≃ P.Edge) (eO : O ≃ OD) (ρ : I ⊕ O → Bool) :
    (ambientOfSum (dualSource P e eO) (dualTarget P e eO)).componentCount
        (ambientOfSum (dualSource P e eO) (dualTarget P e eO)).freeBoundary
        (dualConfig (interiorDualEquiv (I := I) eO) ρ) +
      Fintype.card P.Vertex =
    (ambientOfSum (primalSource P e) (primalTarget P e)).componentCount
        (ambientOfSum (primalSource P e) (primalTarget P e)).freeBoundary ρ +
      1 + openCard ρ := by
  let eD : I ⊕ O ≃ ↥(sumEdges I O) ⊕ OD := interiorDualEquiv eO
  let τ : P.Edge → Bool := fun a => ρ (e.symm a)
  have hdual : (fun a : P.Edge =>
      dualConfig eD ρ ((splitDualEquiv P e eO).symm a)) =
      dualConfig (Equiv.refl P.Edge) τ := by
    funext a
    simp [eD, splitDualEquiv, interiorDualEquiv, τ, dualConfig]
  have hD :
      (ambientOfSum (dualSource P e eO) (dualTarget P e eO)).componentCount
          (ambientOfSum (dualSource P e eO) (dualTarget P e eO)).freeBoundary
          (dualConfig eD ρ) =
        P.faceDual.componentCount P.faceDual.freeBoundary
          (fun a => dualConfig eD ρ ((splitDualEquiv P e eO).symm a)) := by
    change (P.faceDual.reindex (splitDualEquiv P e eO).symm).componentCount
      P.faceDual.freeBoundary (dualConfig eD ρ) = _
    exact FK.Finite.LabelledMultigraph.componentCount_reindex
      P.faceDual (splitDualEquiv P e eO).symm (dualConfig eD ρ)
  have hPcount :
      (ambientOfSum (primalSource P e) (primalTarget P e)).componentCount
          (ambientOfSum (primalSource P e) (primalTarget P e)).freeBoundary ρ =
        P.primal.componentCount P.primal.freeBoundary τ := by
    change (P.primal.reindex e.symm).componentCount P.primal.freeBoundary ρ = _
    exact FK.Finite.LabelledMultigraph.componentCount_reindex P.primal e.symm ρ
  have hO : openCard ρ = openCard τ := by
    exact FK.Finite.LabelledMultigraph.openCard_reindex P.primal e.symm ρ
  rw [hD, hPcount, hO]
  have h := P.componentCount_dual_add_card_vertices hP τ
  exact (congrArg (fun ζ : P.Edge → Bool =>
    P.faceDual.componentCount P.faceDual.freeBoundary ζ + Fintype.card P.Vertex)
    hdual).trans h

/-- **Finite equation (12) from graphic duality.**  Both boundary partitions
are computed from matching exterior configurations. -/
theorem planeBox_pmf_dualParameter_of_graphicDual
    (hP : P.GraphicDualCertificate) (e : I ⊕ O ≃ P.Edge) (eO : O ≃ OD)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∀ (η : (planeBox (V := P.Vertex)
        (primalSource P e) (primalTarget P e)).Exterior)
      (ω : (planeBox (V := P.Vertex)
        (primalSource P e) (primalTarget P e)).Interior),
      (planeBox (V := P.Vertex)
        (primalSource P e) (primalTarget P e)).graph.fkPMF hq hp₁.le
          (primalConvention (V := P.Vertex)
            (primalSource P e) (primalTarget P e)
            (extDual (planeBox (V := P.Vertex)
              (primalSource P e) (primalTarget P e)) η)) ω =
        (dualBox (planeBox (V := P.Vertex)
            (primalSource P e) (primalTarget P e)) P.Face
            (fun a => dualSource P e eO (Sum.inl a))
            (fun a => dualTarget P e eO (Sum.inl a))).graph.fkPMF hq
          (dualParameter_le_one hq hp₁.le)
          (dualConvention (V := P.Vertex)
            (primalSource P e) (primalTarget P e)
            (dualSource P e eO) (dualTarget P e eO) eO η)
          (intDual (planeBox (V := P.Vertex)
            (primalSource P e) (primalTarget P e)) ω) := by
  exact planeBox_pmf_dualParameter
    (primalSource P e) (primalTarget P e)
    (dualSource P e eO) (dualTarget P e eO) eO hq hp₀ hp₁
    (fun ρ => euler_split P hP e eO ρ)

/-- Euler duality with its cellular geometric input exposed. -/
theorem euler_split_of_cellularSphere
    (hS : Cellular.CellularSphere P) (e : I ⊕ O ≃ P.Edge) (eO : O ≃ OD)
    (ρ : I ⊕ O → Bool) :
    (ambientOfSum (dualSource P e eO) (dualTarget P e eO)).componentCount
        (ambientOfSum (dualSource P e eO) (dualTarget P e eO)).freeBoundary
        (dualConfig (interiorDualEquiv (I := I) eO) ρ) +
      Fintype.card P.Vertex =
    (ambientOfSum (primalSource P e) (primalTarget P e)).componentCount
        (ambientOfSum (primalSource P e) (primalTarget P e)).freeBoundary ρ +
      1 + openCard ρ :=
  euler_split P
    (Cellular.LabelledDualPair.graphicDualCertificate_of_cellularSphere P hS)
    e eO ρ

end Split

section ConditionalSubBox

open FK.Finite.SpecificationNesting
open FK.NestedMixture

variable (P : LabelledDualPair.{u, v, w})
variable {dom : Set P.Vertex} {domD : Set P.Face} {I : Set P.Edge}
variable {hdom : ∀ e : ↥I, P.source (e : P.Edge) ∈ dom ∧
  P.target (e : P.Edge) ∈ dom}
variable {hdomD : ∀ e : ↥I, P.dualSource (e : P.Edge) ∈ domD ∧
  P.dualTarget (e : P.Edge) ∈ domD}

/-- Complementation respects the interior/exterior decomposition of an
ambient configuration. -/
lemma dualConfig_combine (ζ : ↥I → Bool) (ξ : {e : P.Edge // e ∉ I} → Bool) :
    dualConfig (Equiv.refl P.Edge) (combine (G := P.primal) I ζ ξ) =
      combine (G := P.primal) I (fun e => !ζ e) (fun e => !ξ e) := by
  funext e
  simp only [dualConfig, Equiv.refl_symm, Equiv.refl_apply]
  unfold combine
  split_ifs <;> rfl

/-- Pointwise ambient FK duality supplied by graphic matroid duality. -/
theorem fkPMF_graphicDual_apply (hP : P.GraphicDualCertificate)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (ω : P.Edge → Bool) :
    P.primal.fkPMF hq hp₁.le P.primal.freeBoundary ω =
      P.faceDual.fkPMF hq (dualParameter_le_one hq hp₁.le)
        P.faceDual.freeBoundary (dualConfig (Equiv.refl P.Edge) ω) := by
  have h := congrArg (fun L : PMF (P.Edge → Bool) =>
    L (dualConfig (Equiv.refl P.Edge) ω))
    (P.actual_fkPMF_graphicDual_duality hP q p hq hp₀ hp₁)
  calc
    P.primal.fkPMF hq hp₁.le P.primal.freeBoundary ω =
        P.primal.fkPMF hq hp₁.le P.primal.freeBoundary
          ((dualEquiv (Equiv.refl P.Edge)).symm
            (dualConfig (Equiv.refl P.Edge) ω)) := by
      rw [show (dualEquiv (Equiv.refl P.Edge)).symm
        (dualConfig (Equiv.refl P.Edge) ω) = ω from
        (dualEquiv (Equiv.refl P.Edge)).symm_apply_apply ω]
    _ = (PMF.map (dualEquiv (Equiv.refl P.Edge))
        (P.primal.fkPMF hq hp₁.le P.primal.freeBoundary))
        (dualConfig (Equiv.refl P.Edge) ω) :=
      (pmf_map_equiv_apply _ _ _).symm
    _ = _ := h

/-- The exterior-fibre mass of the sub-box region is strictly positive and
finite at interior parameters. -/
lemma fibreWeight_pos_ne_top {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p)
    (hp₁ : p < 1) (α : P.primal.BoundaryPartition)
    (ζ : ↥I → Bool) (ξ : {e : P.Edge // e ∉ I} → Bool) :
    0 < fibreWeight (G := P.primal) (I := I) hq hp₁.le α ξ ∧
      fibreWeight (G := P.primal) (I := I) hq hp₁.le α ξ ≠ ∞ := by
  have hmass : 0 < P.primal.fkPMF hq hp₁.le α (combine I ζ ξ) :=
    pos_iff_ne_zero.mpr (BlockResampling.fkPMF_ne_zero P.primal hq hp₀ hp₁ α _)
  have hpos : 0 < fibreWeight (G := P.primal) (I := I) hq hp₁.le α ξ := by
    apply lt_of_lt_of_le hmass
    unfold fibreWeight
    exact Finset.single_le_sum
      (f := fun ζ' : ↥I → Bool =>
        P.primal.fkPMF hq hp₁.le α (combine I ζ' ξ))
      (fun ζ' _ => by positivity) (Finset.mem_univ ζ)
  have hle : fibreWeight (G := P.primal) (I := I) hq hp₁.le α ξ ≤ 1 := by
    calc
      _ ≤ ∑ ξ' : ({e : P.Edge // e ∉ I} → Bool),
          fibreWeight (G := P.primal) (I := I) hq hp₁.le α ξ' := by
        exact Finset.single_le_sum
          (f := fun ξ' : ({e : P.Edge // e ∉ I} → Bool) =>
            fibreWeight (G := P.primal) (I := I) hq hp₁.le α ξ')
          (fun ξ' _ => by positivity) (Finset.mem_univ ξ)
      _ = 1 := sum_fibreWeight (G := P.primal) (I := I) hq hp₁.le
  exact ⟨hpos, ne_top_of_le_ne_top ENNReal.one_ne_top hle⟩

/-- **Conditional equation (12) on an arbitrary sub-box.**  The proof really
performs the source's exterior summation: ambient duality identifies the
primal and dual annulus-fibre masses, and their positivity permits cancellation
of those masses in the two nested-mixture factorizations.  There is no separate
Euler or conditional-law premise. -/
theorem subBox_fkPMF_graphicDual_duality
    (hP : P.GraphicDualCertificate) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (ζ : ↥I → Bool) (ξ : {e : P.Edge // e ∉ I} → Bool) :
    (subBox (G := P.primal) dom I hdom).fkPMF hq hp₁.le
        (exteriorPartition dom I P.primal.freeBoundary ξ) ζ =
      (subBox (G := P.faceDual) domD I hdomD).fkPMF hq (dualParameter_le_one hq hp₁.le)
        (exteriorPartition domD I P.faceDual.freeBoundary
          (fun e : {e : P.Edge // e ∉ I} => !ξ e))
        (fun e : ↥I => !ζ e) := by
  have hjoint (η : ↥I → Bool) :
      P.primal.fkPMF hq hp₁.le P.primal.freeBoundary (combine I η ξ) =
        P.faceDual.fkPMF hq (dualParameter_le_one hq hp₁.le)
          P.faceDual.freeBoundary
          (combine I (fun e => !η e) (fun e => !ξ e)) := by
    have h := fkPMF_graphicDual_apply P hP hq hp₀ hp₁
      (combine (G := P.primal) I η ξ)
    exact h.trans (congrArg (fun ρ : P.Edge → Bool =>
      P.faceDual.fkPMF hq (dualParameter_le_one hq hp₁.le)
        P.faceDual.freeBoundary ρ) (dualConfig_combine (P := P) (I := I) η ξ))
  have hfibre : fibreWeight (G := P.primal) (I := I) hq hp₁.le
        P.primal.freeBoundary ξ =
      fibreWeight (G := P.faceDual) (I := I) hq (dualParameter_le_one hq hp₁.le)
        P.faceDual.freeBoundary (fun e => !ξ e) := by
    unfold fibreWeight
    calc
      (∑ η : ↥I → Bool,
          P.primal.fkPMF hq hp₁.le P.primal.freeBoundary (combine I η ξ)) =
        ∑ η : ↥I → Bool,
          P.faceDual.fkPMF hq (dualParameter_le_one hq hp₁.le)
            P.faceDual.freeBoundary
            (combine I (fun e => !η e) (fun e => !ξ e)) := by
          exact Finset.sum_congr rfl (fun η _ => hjoint η)
      _ = ∑ ηD : ↥I → Bool,
          P.faceDual.fkPMF hq (dualParameter_le_one hq hp₁.le)
            P.faceDual.freeBoundary (combine I ηD (fun e => !ξ e)) := by
          apply Fintype.sum_equiv (dualEquiv (Equiv.refl ↥I))
          intro η
          rfl
  have hprod := hjoint ζ
  rw [FK.NestedMixture.fkPMF_combine_eq_fibreWeight_mul
      (G := P.primal) (I := I) (dom := dom) (hdom := hdom) hq hp₀ hp₁ ζ ξ,
    FK.NestedMixture.fkPMF_combine_eq_fibreWeight_mul
      (G := P.faceDual) (I := I) (dom := domD) (hdom := hdomD)
      hq (dualParameter_pos hq hp₀ hp₁)
      (dualParameter_lt_one hq hp₀ hp₁.le)
      (fun e => !ζ e) (fun e => !ξ e)] at hprod
  rw [← hfibre] at hprod
  have hane := fibreWeight_pos_ne_top P (I := I) hq hp₀ hp₁
    P.primal.freeBoundary ζ ξ
  have hinv := congrArg (fun x : ℝ≥0∞ =>
    (fibreWeight (G := P.primal) (I := I) hq hp₁.le
      P.primal.freeBoundary ξ)⁻¹ * x) hprod
  simp only [← mul_assoc, ENNReal.inv_mul_cancel hane.1.ne' hane.2,
    one_mul] at hinv
  exact hinv

/-- Cellular specialization of the arbitrary-sub-box conditional identity. -/
theorem subBox_fkPMF_cellularSphere_duality
    (hS : Cellular.CellularSphere P) {q p : NNReal}
    (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (ζ : ↥I → Bool) (ξ : {e : P.Edge // e ∉ I} → Bool) :
    (subBox (G := P.primal) dom I hdom).fkPMF hq hp₁.le
        (exteriorPartition dom I P.primal.freeBoundary ξ) ζ =
      (subBox (G := P.faceDual) domD I hdomD).fkPMF hq (dualParameter_le_one hq hp₁.le)
        (exteriorPartition domD I P.faceDual.freeBoundary
          (fun e : {e : P.Edge // e ∉ I} => !ξ e))
        (fun e : ↥I => !ζ e) :=
  subBox_fkPMF_graphicDual_duality P
    (Cellular.LabelledDualPair.graphicDualCertificate_of_cellularSphere P hS)
    hq hp₀ hp₁ ζ ξ

end ConditionalSubBox

section FiniteBoxes

open FK.Finite.SpecificationNesting
open FK.NestedMixture
open FK.NestedFinDLR

variable {E : Type u}
variable {B C : FiniteBox.{u, v} E} {FD : Type w} [Fintype FD]
variable (sC tC : C.edges → FD) (sB tB : B.edges → FD)

/-- The actual labelled dual pair carried by a finite global box and its dual
endpoint data. -/
def boxDualPair (C : FiniteBox.{u, v} E) (s t : C.edges → FD) :
    LabelledDualPair.{v, w, u} where
  Vertex := C.Vertex
  Face := FD
  Edge := C.edges
  source := C.source
  target := C.target
  dualSource := s
  dualTarget := t

/-- Primal and dual nested boxes have the same edge region: both are precisely
the small-box labels inside the ambient box. -/
lemma dual_nested_ide (N : NestedBox B C)
    (ND : NestedBox (dualBox B FD sB tB) (dualBox C FD sC tC)) :
    N.ide = ND.ide := rfl

/-- The annulus induced by a dual exterior configuration is the uncomplemented
form of the annulus induced by its primal complement. -/
lemma annulusOfExterior_dual (N : NestedBox B C)
    (ND : NestedBox (dualBox B FD sB tB) (dualBox C FD sC tC))
    (η : B.Exterior) :
    (fun e : {e : C.graph.Edge // e ∉ N.ide} =>
      !annulusOfExterior N (extDual B η) e) = annulusOfExterior ND η := by
  funext e
  simp [annulusOfExterior, extDual_apply]

/-- **Finite equation (12) for actual global boxes.**  This is the conditional
sub-box identity after transporting the region laws to the original small-box
coordinates.  The ambient Euler requirement is discharged by the actual
certificate of `boxDualPair`. -/
theorem nestedBox_fkPMF_graphicDual_duality [Countable E]
    (N : NestedBox B C)
    (ND : NestedBox (dualBox B FD sB tB) (dualBox C FD sC tC))
    (hP : (boxDualPair C sC tC).GraphicDualCertificate)
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (η : B.Exterior) (ω : B.Interior) :
    B.graph.fkPMF hq hp₁.le
        (inducedBoundary N C.graph.freeBoundary (extDual B η)) ω =
      (dualBox B FD sB tB).graph.fkPMF hq (dualParameter_le_one hq hp₁.le)
        (inducedBoundary ND (dualBox C FD sC tC).graph.freeBoundary η)
        (intDual B ω) := by
  let TP : (N.ide → Bool) ≃ B.Interior :=
    B.graph.transportConfig N.vertEquiv N.edgeEquiv
  let TD : (ND.ide → Bool) ≃ B.Interior :=
    (dualBox B FD sB tB).graph.transportConfig ND.vertEquiv ND.edgeEquiv
  have hPmap := NestedFinDLR.map_transportConfig_subBox (N := N) hq hp₁
    C.graph.freeBoundary (extDual B η)
  have hDmap := NestedFinDLR.map_transportConfig_subBox (N := ND) hq
    (dualParameter_lt_one hq hp₀ hp₁.le)
    (dualBox C FD sC tC).graph.freeBoundary η
  have hPpoint := congrArg (fun L : PMF B.Interior => L ω) hPmap
  have hDpoint := congrArg (fun L : PMF B.Interior => L (intDual B ω)) hDmap
  have hPpoint' := (pmf_map_equiv_apply
    (B.graph.transportConfig N.vertEquiv N.edgeEquiv)
    ((subBox (G := C.graph) N.dom N.ide N.hdom).fkPMF hq hp₁.le
      (exteriorPartition N.dom N.ide C.graph.freeBoundary
        (annulusOfExterior N (extDual B η)))) ω).symm.trans hPpoint
  have hDpoint' := (pmf_map_equiv_apply
    ((dualBox B FD sB tB).graph.transportConfig ND.vertEquiv ND.edgeEquiv)
    ((subBox (G := (dualBox C FD sC tC).graph) ND.dom ND.ide ND.hdom).fkPMF
      hq (dualParameter_le_one hq hp₁.le)
      (exteriorPartition ND.dom ND.ide (dualBox C FD sC tC).graph.freeBoundary
        (annulusOfExterior ND η))) (intDual B ω)).symm.trans hDpoint
  have hregion := subBox_fkPMF_graphicDual_duality
    (P := boxDualPair C sC tC) (dom := N.dom) (domD := ND.dom) (I := N.ide)
    (hdom := N.hdom) (hdomD := ND.hdom) hP hq hp₀ hp₁
    (TP.symm ω) (annulusOfExterior N (extDual B η))
  have hboundary := congrArg
    (fun ξ : {e : C.graph.Edge // e ∉ N.ide} → Bool =>
      exteriorPartition (G := (dualBox C FD sC tC).graph) ND.dom N.ide
        (dualBox C FD sC tC).graph.freeBoundary ξ)
    (annulusOfExterior_dual sC tC sB tB N ND η)
  have hregion' := hregion.trans (congrArg
    (fun α : Setoid ND.dom =>
      (subBox (G := (dualBox C FD sC tC).graph) ND.dom N.ide ND.hdom).fkPMF
        hq (dualParameter_le_one hq hp₁.le) α (fun e : ↥N.ide => !(TP.symm ω e)))
    hboundary)
  calc
    B.graph.fkPMF hq hp₁.le
        (inducedBoundary N C.graph.freeBoundary (extDual B η)) ω =
      (subBox (G := C.graph) N.dom N.ide N.hdom).fkPMF hq hp₁.le
        (exteriorPartition N.dom N.ide C.graph.freeBoundary
          (annulusOfExterior N (extDual B η))) (TP.symm ω) := hPpoint'.symm
    _ = (subBox (G := (dualBox C FD sC tC).graph) ND.dom ND.ide ND.hdom).fkPMF
        hq (dualParameter_le_one hq hp₁.le)
        (exteriorPartition ND.dom ND.ide (dualBox C FD sC tC).graph.freeBoundary
          (annulusOfExterior ND η)) (fun e => !(TP.symm ω e)) := hregion'
    _ = (subBox (G := (dualBox C FD sC tC).graph) ND.dom ND.ide ND.hdom).fkPMF
        hq (dualParameter_le_one hq hp₁.le)
        (exteriorPartition ND.dom ND.ide (dualBox C FD sC tC).graph.freeBoundary
          (annulusOfExterior ND η)) (TD.symm (intDual B ω)) := by
      congr 1
    _ = _ := hDpoint'

/-- Cellular-sphere form of the actual finite-box equation. -/
theorem nestedBox_fkPMF_cellularSphere_duality [Countable E]
    (N : NestedBox B C)
    (ND : NestedBox (dualBox B FD sB tB) (dualBox C FD sC tC))
    (hS : Cellular.CellularSphere (boxDualPair C sC tC))
    {q p : NNReal} (hq : 0 < q) (hp₀ : 0 < p) (hp₁ : p < 1)
    (η : B.Exterior) (ω : B.Interior) :
    B.graph.fkPMF hq hp₁.le
        (inducedBoundary N C.graph.freeBoundary (extDual B η)) ω =
      (dualBox B FD sB tB).graph.fkPMF hq (dualParameter_le_one hq hp₁.le)
        (inducedBoundary ND (dualBox C FD sC tC).graph.freeBoundary η)
        (intDual B ω) :=
  nestedBox_fkPMF_graphicDual_duality sC tC sB tB N ND
    (Cellular.LabelledDualPair.graphicDualCertificate_of_cellularSphere _ hS)
    hq hp₀ hp₁ η ω

end FiniteBoxes

section GlobalBoundaries

open FK.Finite.SpecificationNesting
open FK.NestedMixture
open FK.NestedFinDLR
open FK.InfiniteVolume.ConventionTransport
open FK.InfiniteVolume.ConventionGeometry
open FK.InfiniteVolume.FiniteExteriorDetermination
open CurvatureVariance.Infra.Percolation

variable {V : Type u} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
variable {B C : FiniteBox.{u, v} G.edgeSet}

/-- **Finite determination identifies the nested free boundary.**  The larger
box is modified only outside its edges, so its finite FK condition is unchanged;
the explicit determining support controls the small-box source convention. -/
theorem inducedBoundary_free_of_determiningSupport
    (N : NestedBox B C)
    (dataB : SimpleGraphBoxData G (fun _ : ℕ => B))
    (dataC : SimpleGraphBoxData G (fun _ : ℕ => C))
    (hvert : ∀ x : B.Vertex, dataC.vertex 0 (N.vert x) = dataB.vertex 0 x)
    (hinj : Function.Injective (dataC.vertex 0)) (η : B.Exterior)
    (hunique : AtMostOneInfiniteCluster
      (openPathSetoid G (closeInside B η) Set.univ (dataB.vertex 0))
      (fun x => ExteriorInfiniteCluster G (closeInside B η) Set.univ (dataB.vertex 0 x)))
    (hsupport : determiningSupport (dataB.vertex 0) (closeInside B η) ⊆
      (C.edges : Set G.edgeSet)) :
    inducedBoundary N C.graph.freeBoundary η = dataB.free.partition 0 η := by
  let ω : Configuration G.edgeSet := closeInside B η
  let ζ : Configuration G.edgeSet :=
    C.glue (C.closedExterior, fun e : C.edges => ω e.1)
  let ηζ : B.Exterior := FKLimit.exteriorRestriction B.edges ζ
  have hout : ∀ (e : G.edgeSet) (he : e ∉ C.edges),
      ζ e = C.closedExterior ⟨e, he⟩ := by
    intro e he
    simp [ζ, FiniteBox.glue, he]
  have hn := NestedFinDLR.inducedBoundary_free_exteriorRestriction
    N dataB dataC hvert hinj C.closedExterior ζ hout
  rw [HighParameterSourceDLR.free_partition_closedExterior dataC hinj] at hn
  have hclose : closeInside B ηζ = ζ := by
    funext e
    by_cases he : e ∈ B.edges
    · have heC : e ∈ C.edges := N.edge_sub e he
      simp [closeInside, FiniteBox.glue, ζ, ω, he, heC]
    · simp [closeInside, FiniteBox.glue, ηζ, FKLimit.exteriorRestriction, he]
  have hann : annulusOfExterior N η = annulusOfExterior N ηζ := by
    funext e
    change η ⟨(e.1 : G.edgeSet), e.2⟩ = ζ (e.1 : G.edgeSet)
    have heB : (e.1 : G.edgeSet) ∉ B.edges := e.2
    simp [ζ, ω, FiniteBox.glue, closeInside, (e.1).2, heB]
  have hind : inducedBoundary N C.graph.freeBoundary η =
      inducedBoundary N C.graph.freeBoundary ηζ := by
    unfold inducedBoundary
    rw [hann]
  have hagree : ∀ e ∈ determiningSupport (dataB.vertex 0) ω, ω e = ζ e := by
    intro e he
    have heC : e ∈ C.edges := hsupport he
    simp [ζ, FiniteBox.glue, heC]
  have huniqueω : AtMostOneInfiniteCluster
      (openPathSetoid G ω Set.univ (dataB.vertex 0))
      (fun x => ExteriorInfiniteCluster G ω Set.univ (dataB.vertex 0 x)) := by
    simpa [ω] using hunique
  have hset := openPathSetoid_eq_of_agree_determiningSupport
    (dataB.vertex 0) hagree huniqueω
  have hopen : dataB.free.partition 0 η = dataB.free.partition 0 ηζ := by
    change openPathSetoid G (closeInside B η) Set.univ (dataB.vertex 0) =
      openPathSetoid G (closeInside B ηζ) Set.univ (dataB.vertex 0)
    rw [show closeInside B η = ω from rfl, hclose]
    exact hset
  exact hind.trans (hn.trans hopen.symm)

/-- Cofinal form: for every at-most-one exterior configuration there is a
whole larger exhaustion stage which induces its free source boundary. -/
theorem exists_nested_inducedBoundary_free_of_atMostOne
    (exh : BoxExhaustion.{u, v} G.edgeSet)
    (dataB : SimpleGraphBoxData G (fun _ : ℕ => B))
    (dataC : SimpleGraphBoxData G exh.box)
    (N : ∀ n, NestedBox B (exh.box n))
    (hvert : ∀ n (x : B.Vertex),
      dataC.vertex n ((N n).vert x) = dataB.vertex 0 x)
    (hinj : ∀ n, Function.Injective (dataC.vertex n)) (η : B.Exterior)
    (hunique : AtMostOneInfiniteCluster
      (openPathSetoid G (closeInside B η) Set.univ (dataB.vertex 0))
      (fun x => ExteriorInfiniteCluster G (closeInside B η) Set.univ (dataB.vertex 0 x))) :
    ∃ n, inducedBoundary (N n) (exh.box n).graph.freeBoundary η =
      dataB.free.partition 0 η := by
  obtain ⟨n, hn⟩ := (exh.eventually_subset
    (finite_determiningSupport (dataB.vertex 0) (closeInside B η)).toFinset).exists
  let dataCn : SimpleGraphBoxData G (fun _ : ℕ => exh.box n) :=
    { vertex := fun _ => dataC.vertex n
      endpoint := fun _ => dataC.endpoint n }
  refine ⟨n, inducedBoundary_free_of_determiningSupport (N n) dataB dataCn
    (hvert n) (hinj n) η hunique ?_⟩
  intro e he
  exact hn ((finite_determiningSupport (dataB.vertex 0) (closeInside B η)).mem_toFinset.mpr he)

end GlobalBoundaries

end

end FK.Planar.CertifiedTransport

#print axioms FK.Planar.CertifiedTransport.euler_split
#print axioms FK.Planar.CertifiedTransport.planeBox_pmf_dualParameter_of_graphicDual
#print axioms FK.Planar.CertifiedTransport.euler_split_of_cellularSphere
#print axioms FK.Planar.CertifiedTransport.fkPMF_graphicDual_apply
#print axioms FK.Planar.CertifiedTransport.fibreWeight_pos_ne_top
#print axioms FK.Planar.CertifiedTransport.subBox_fkPMF_graphicDual_duality
#print axioms FK.Planar.CertifiedTransport.subBox_fkPMF_cellularSphere_duality
#print axioms FK.Planar.CertifiedTransport.nestedBox_fkPMF_graphicDual_duality
#print axioms FK.Planar.CertifiedTransport.inducedBoundary_free_of_determiningSupport
#print axioms FK.Planar.CertifiedTransport.nestedBox_fkPMF_cellularSphere_duality
#print axioms FK.Planar.CertifiedTransport.exists_nested_inducedBoundary_free_of_atMostOne

/-! ## Full raw-signature and primitive-definition audit -/
#print FK.Planar.CertifiedTransport.boxDualPair
#print FK.InfiniteVolume.FiniteExteriorDetermination.determiningSupport
#print FK.NestedMixture.exteriorPartition
#print FK.NestedMixture.fibreWeight

#check @FK.Planar.CertifiedTransport.euler_split
#check @FK.Planar.CertifiedTransport.planeBox_pmf_dualParameter_of_graphicDual
#check @FK.Planar.CertifiedTransport.euler_split_of_cellularSphere
#check @FK.Planar.CertifiedTransport.subBox_fkPMF_graphicDual_duality
#check @FK.Planar.CertifiedTransport.subBox_fkPMF_cellularSphere_duality
#check @FK.Planar.CertifiedTransport.nestedBox_fkPMF_graphicDual_duality
#check @FK.Planar.CertifiedTransport.nestedBox_fkPMF_cellularSphere_duality
#check @FK.Planar.CertifiedTransport.inducedBoundary_free_of_determiningSupport
#check @FK.Planar.CertifiedTransport.exists_nested_inducedBoundary_free_of_atMostOne
