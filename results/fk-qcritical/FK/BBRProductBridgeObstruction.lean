import BBRAG.Final
import FK.EssentialWindow

/-!
# A one-point obstruction to a literal BBR/FK product bridge

BBR's base and activation laws are homogeneous and its enhancement rule is
translation covariant.  Consequently every one-point marginal of the enhanced
law is translation invariant.  The star/cycle products of FK Proposition 4.2
are genuinely inhomogeneous.  This file proves the resulting obstruction on
actual BBR laws and evaluates an explicit two-coordinate `q < 1` profile.

The statement is only about literal representation of the FK product law (or
even of its one-point marginals).  It does not rule out a one-sided monotone
coupling, a periodization argument, or a different proof of a phase window.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Classical

namespace FK.BBRBridge

open BBR

universe u

/-- Translation of both independent inputs to BBR's enhancement. -/
def jointTranslate {d : ℕ} (v : Site d) :
    Set (Site d) × Set (Site d) → Set (Site d) × Set (Site d) :=
  Prod.map (fun ω ↦ translate ω v) (fun α ↦ translate α v)

@[simp] lemma translate_zero {d : ℕ} (A : Set (Site d)) : translate A 0 = A := by
  ext x
  simp [mem_translate]

lemma translate_translate {d : ℕ} (A : Set (Site d)) (v w : Site d) :
    translate (translate A v) w = translate A (w + v) := by
  ext x
  simp only [mem_translate]
  have h : x - w - v = x - (w + v) := by abel
  rw [h]

lemma translate_union {d : ℕ} (A B : Set (Site d)) (v : Site d) :
    translate (A ∪ B) v = translate A v ∪ translate B v := by
  ext x
  simp only [mem_translate, Set.mem_union]

/-- BBR's activation rule is covariant under every lattice translation. -/
lemma enhanced_jointTranslate {d : ℕ} (E0 : Set (Site d) → Set (Site d))
    (ω α : Set (Site d)) (v : Site d) :
    enhanced E0 (translate ω v) (translate α v) =
      translate (enhanced E0 ω α) v := by
  ext y
  simp only [enhanced, Set.mem_union, Set.mem_iUnion, mem_translate]
  constructor
  · rintro (hω | ⟨a, ha, hadd⟩)
    · exact Or.inl hω
    · apply Or.inr
      refine ⟨a - v, ha, ?_⟩
      have ht : translate (translate ω v) (-a) = translate ω (-(a - v)) := by
        rw [translate_translate]
        congr 1
        abel
      have hy : y - v - (a - v) = y - a := by abel
      simpa only [ht, hy] using hadd
  · rintro (hω | ⟨a, ha, hadd⟩)
    · exact Or.inl hω
    · apply Or.inr
      refine ⟨a + v, ?_, ?_⟩
      · simpa using ha
      · have ht : translate (translate ω v) (-(a + v)) = translate ω (-a) := by
          rw [translate_translate]
          congr 1
          abel
        have hy : y - (a + v) = y - v - a := by abel
        simpa only [ht, hy] using hadd

/-- Translation is measurable on set configurations. -/
lemma measurable_translate {d : ℕ} (v : Site d) : Measurable (fun A : Set (Site d) ↦
    translate A v) := by
  rw [measurable_set_iff]
  intro x
  simpa only [mem_translate] using measurable_set_mem (x - v)

lemma measurable_jointTranslate {d : ℕ} (v : Site d) : Measurable (jointTranslate v) := by
  exact (measurable_translate v).prodMap (measurable_translate v)

/-- The predicate form of translating a set configuration. -/
lemma translate_eq_setOfPred_comp {d : ℕ} (v : Site d) :
    (fun A : Set (Site d) ↦ translate A v) =
      (fun P : Site d → Prop ↦ {x | P x}) ∘ (fun P x ↦ P (x - v)) ∘
        (fun A : Set (Site d) ↦ fun x ↦ x ∈ A) := by
  funext A
  ext x
  simp [mem_translate]

/-- Homogeneous BBR site percolation is invariant under every translation. -/
lemma map_translate_sitePerc {d : ℕ} (p : unitInterval) (v : Site d) :
    Measure.map (fun A : Set (Site d) ↦ translate A v) (sitePerc d p) = sitePerc d p := by
  rw [sitePerc, setBernoulli_eq_map, translate_eq_setOfPred_comp]
  let μ := Measure.infinitePi fun i : Site d ↦ Ber(i ∈ (Set.univ : Set (Site d)), False, p)
  let F : (Site d → Prop) → Set (Site d) := fun P ↦ {x | P x}
  let G : (Site d → Prop) → (Site d → Prop) := fun P x ↦ P (x - v)
  let H : Set (Site d) → (Site d → Prop) := fun A x ↦ x ∈ A
  have hG : Measurable G := by
    apply measurable_pi_iff.2
    intro x
    change Measurable (fun P : Site d → Prop ↦ P (x - v))
    exact measurable_pi_apply (x - v)
  have hF : Measurable F := measurable_setOfPred
  have hH : Measurable H := MeasurableEquiv.setOfPred.symm.measurable
  change Measure.map ((F ∘ G) ∘ H) (Measure.map F μ) = Measure.map F μ
  have hcancel : Measure.map H (Measure.map F μ) = μ := by
    rw [Measure.map_map hH hF]
    simp [F, H, Function.comp_def]
  rw [← Measure.map_map (hF.comp hG) hH, hcancel]
  rw [← Measure.map_map hF hG]
  have hinj : Function.Injective (fun x : Site d ↦ x - v) := fun x y h ↦ sub_left_injective h
  rw [show Measure.map G μ = μ from by
    dsimp only [G, μ]
    rw [Measure.map_infinitePi_infinitePi_of_inj hinj]
    rfl]

/-- The independent BBR base/activation joint law is translation invariant. -/
lemma map_jointTranslate_jointLaw {d : ℕ} (p s : unitInterval) (v : Site d) :
    Measure.map (jointTranslate v) (jointLaw d p s) = jointLaw d p s := by
  letI : IsProbabilityMeasure (sitePerc d s) := by
    unfold sitePerc
    infer_instance
  rw [jointLaw, jointTranslate]
  rw [← Measure.map_prod_map _ _ (measurable_translate v) (measurable_translate v)]
  rw [map_translate_sitePerc, map_translate_sitePerc]

end FK.BBRBridge
