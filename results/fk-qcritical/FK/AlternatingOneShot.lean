import FK.AGTree.TwoRateCorner
import FK.AGInfiniteLimit

/-!
# One-shot enhancement on the class-alternating subtree

Independent-product model on a genuine edge restriction of `Ultra.G`, not an FK
statement. A child edge is retained when its letter class differs from the
parent class; at the root only class-zero children are retained. The root
component is an infinite connected tree whose forward paths alternate between
three class-zero children and two class-one children; the full restriction can
also contain other components, and `AltPerc` is global percolation in it.

The main theorem is the exact criterion `0 < pr r AltPerc ↔ 1 < 6 r0 r1`,
including critical nonpercolation. `oneShotRate p δ` puts mandatory unenhanced
rate `p` on class zero and the independent OR rate `p + (1-p)δ` on class one.
Its actual independent joint product is constructed and identified below. At
`p=1/3`, zero activation does not percolate but activation `1/2` does. No claim
about the original two-rate criterion, normalized FK measures, or general AG is
made.
-/

namespace Ultra

open V MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

/-- A letter continues the alternating subtree: class zero at the root and the
opposite class to the parent letter elsewhere. -/
def KeepLetter (u : V) (a : A) : Prop :=
  match u.w.getLast? with
  | none => acls a = 0
  | some b => acls a ≠ acls b

instance (u : V) (a : A) : Decidable (KeepLetter u a) := by
  unfold KeepLetter
  split <;> infer_instance

lemma keepLetter_root (a : A) : KeepLetter V.root a ↔ acls a = 0 := Iff.rfl

lemma valid_of_keepLetter {u : V} {a : A} (h : KeepLetter u a) : u.Valid a := by
  by_cases hu : u.w = []
  · exact Or.inl hu
  · refine Or.inr ?_
    rw [List.getLast?_eq_some_getLast hu]
    intro ha
    have hk : acls a ≠ acls (u.w.getLast hu) := by
      simpa [KeepLetter, List.getLast?_eq_some_getLast hu] using h
    apply hk
    rw [Option.some.inj ha]

lemma keepLetter_of_vclass {u : V} {c : Fin 2} (hu : VClass u c) (a : A) :
    KeepLetter u a ↔ acls a ≠ c := by
  have hne := vclass_ne_nil hu
  have hlast := vclass_last hu hne
  simp only [KeepLetter, List.getLast?_eq_some_getLast hne, hlast]

lemma keepLetter_snoc {u : V} {a : A} (h : u.Valid a) (b : A) :
    KeepLetter (u.snoc a h) b ↔ acls b ≠ acls a := by
  unfold KeepLetter
  rw [V.getLast?_snoc]

/-- The edge condition in the ambient edge coordinates. -/
noncomputable def KeepEdge (e : G.edgeSet) : Prop :=
  let x := Ultra.edgeEquiv.symm e
  KeepLetter x.1.1 x.1.2

noncomputable instance (e : G.edgeSet) : Decidable (KeepEdge e) := by
  unfold KeepEdge
  dsimp
  infer_instance

lemma keepEdge_childE (u : V) (a : A) (h : u.Valid a) :
    KeepEdge (childE (⟨(u, a), h⟩ : Echild)) ↔ KeepLetter u a := by
  unfold KeepEdge
  rw [edgeEquiv_symm_childE]

/-- The configuration restricted to the class-alternating subtree. -/
noncomputable def altConfig (ω : G.edgeSet → Bool) : G.edgeSet → Bool :=
  fun e => if KeepEdge e then ω e else false

lemma altConfig_childE (ω : G.edgeSet → Bool) (u : V) (a : A) (h : u.Valid a) :
    altConfig ω (childE (⟨(u, a), h⟩ : Echild)) =
      if KeepLetter u a then ω (childE (⟨(u, a), h⟩ : Echild)) else false := by
  unfold altConfig
  rw [if_congr (keepEdge_childE u a h) rfl rfl]

/-- Open paths constrained to lie in the alternating subtree. -/
def AltChainOpen (ω : G.edgeSet → Bool) (u : V) : List A → Prop
  | [] => True
  | a :: rest => ∃ (h : u.Valid a), KeepLetter u a ∧
      ω (childE (⟨(u, a), h⟩ : Echild)) = true ∧
      AltChainOpen ω (u.snoc a h) rest

lemma altChainOpen_iff_chainOpen_altConfig (ω : G.edgeSet → Bool) (u : V) (l : List A) :
    AltChainOpen ω u l ↔ ChainOpen (altConfig ω) u l := by
  induction l generalizing u with
  | nil => rfl
  | cons a rest ih =>
      simp only [AltChainOpen, ChainOpen]
      constructor
      · rintro ⟨h, hk, ho, hr⟩
        refine ⟨h, ?_, (ih (u.snoc a h)).1 hr⟩
        rw [altConfig_childE, if_pos hk]
        exact ho
      · rintro ⟨h, ho, hr⟩
        rw [altConfig_childE] at ho
        by_cases hk : KeepLetter u a
        · rw [if_pos hk] at ho
          exact ⟨h, hk, ho, (ih (u.snoc a h)).2 hr⟩
        · rw [if_neg hk] at ho
          contradiction

/-- The alternating forward cluster reaches depth `n`. -/
def AltFwd (ω : G.edgeSet → Bool) (u : V) (n : ℕ) : Prop :=
  ∃ l : List A, l.length = n ∧ AltChainOpen ω u l

lemma altFwd_zero (ω : G.edgeSet → Bool) (u : V) : AltFwd ω u 0 :=
  ⟨[], rfl, trivial⟩

lemma altFwd_succ (ω : G.edgeSet → Bool) (u : V) (n : ℕ) :
    AltFwd ω u (n + 1) ↔ ∃ (a : A) (h : u.Valid a), KeepLetter u a ∧
      ω (childE (⟨(u, a), h⟩ : Echild)) = true ∧ AltFwd ω (u.snoc a h) n := by
  constructor
  · rintro ⟨l, hl, hc⟩
    cases l with
    | nil => simp at hl
    | cons a rest =>
        obtain ⟨h, hk, ho, hr⟩ := hc
        exact ⟨a, h, hk, ho, rest, by simpa using hl, hr⟩
  · rintro ⟨a, h, hk, ho, l, hl, hc⟩
    exact ⟨a :: l, by simp [hl], h, hk, ho, hc⟩

lemma altFwd_iff_fwd_altConfig (ω : G.edgeSet → Bool) (u : V) (n : ℕ) :
    AltFwd ω u n ↔ Fwd (altConfig ω) u n := by
  constructor
  · rintro ⟨l, hl, hc⟩
    exact ⟨l, hl, (altChainOpen_iff_chainOpen_altConfig ω u l).1 hc⟩
  · rintro ⟨l, hl, hc⟩
    exact ⟨l, hl, (altChainOpen_iff_chainOpen_altConfig ω u l).2 hc⟩

/-- Every depth is reached in the alternating subtree. -/
def AltCluster (ω : G.edgeSet → Bool) (u : V) : Prop := ∀ n, AltFwd ω u n

lemma altCluster_iff_cluster_altConfig (ω : G.edgeSet → Bool) (u : V) :
    AltCluster ω u ↔ Cluster (altConfig ω) u := by
  simp only [AltCluster, Cluster, altFwd_iff_fwd_altConfig]

lemma altCluster_anti (u : V) : Antitone (fun n => {ω | AltFwd ω u n}) := by
  intro m n hmn ω hω
  exact (altFwd_iff_fwd_altConfig ω u m).2
    (Fwd.mono hmn ((altFwd_iff_fwd_altConfig ω u n).1 hω))

lemma altCluster_eq_iInter (u : V) :
    {ω : G.edgeSet → Bool | AltCluster ω u} = ⋂ n, {ω | AltFwd ω u n} := by
  ext ω
  simp only [AltCluster, Set.mem_setOf_eq, Set.mem_iInter]

lemma altChainOpen_dependsOn (u : V) (l : List A) :
    DependsOn {ω : G.edgeSet → Bool | AltChainOpen ω u l} (subE u) := by
  induction l generalizing u with
  | nil => intro ω η _; simp [AltChainOpen]
  | cons a rest ih =>
      intro ω η hagree
      simp only [Set.mem_setOf_eq, AltChainOpen]
      constructor
      · rintro ⟨h, hk, ho, hr⟩
        refine ⟨h, hk, ?_, ?_⟩
        · have he : childE (⟨(u, a), h⟩ : Echild) ∈ subE u :=
            childE_mem_subE (Pref.refl _) h
          rw [← hagree _ he]
          exact ho
        · exact (ih (u.snoc a h)) ω η
            (fun i hi => hagree i (subE_mono (Pref.snoc u a h) hi)) |>.1 hr
      · rintro ⟨h, hk, ho, hr⟩
        refine ⟨h, hk, ?_, ?_⟩
        · have he : childE (⟨(u, a), h⟩ : Echild) ∈ subE u :=
            childE_mem_subE (Pref.refl _) h
          rw [hagree _ he]
          exact ho
        · exact (ih (u.snoc a h)) η ω
            (fun i hi => (hagree i (subE_mono (Pref.snoc u a h) hi)).symm) |>.1 hr

lemma altFwd_dependsOn (u : V) (n : ℕ) :
    DependsOn {ω : G.edgeSet → Bool | AltFwd ω u n} (subE u) := by
  have hset : {ω : G.edgeSet → Bool | AltFwd ω u n} =
      ⋃ (l : {l : List A // l.length = n}), {ω | AltChainOpen ω u l.1} := by
    ext ω
    constructor
    · rintro ⟨l, hl, hc⟩
      exact Set.mem_iUnion.2 ⟨⟨l, hl⟩, hc⟩
    · intro h
      obtain ⟨l, hc⟩ := Set.mem_iUnion.1 h
      exact ⟨l.1, l.2, hc⟩
  rw [hset]
  exact DependsOn.iUnion (D := subE u) (fun l => altChainOpen_dependsOn u l.1)

lemma measurableSet_altChainOpen (u : V) (l : List A) :
    MeasurableSet {ω : G.edgeSet → Bool | AltChainOpen ω u l} := by
  induction l generalizing u with
  | nil => simp [AltChainOpen]
  | cons a rest ih =>
      by_cases hv : u.Valid a
      · by_cases hk : KeepLetter u a
        · have hset : {ω : G.edgeSet → Bool | AltChainOpen ω u (a :: rest)} =
              ({ω | ω (childE (⟨(u, a), hv⟩ : Echild)) = true} ∩
                {ω | AltChainOpen ω (u.snoc a hv) rest}) := by
            ext ω
            simp only [Set.mem_setOf_eq, Set.mem_inter_iff, AltChainOpen]
            constructor
            · rintro ⟨h, hk', h1, h2⟩
              refine ⟨?_, ?_⟩
              · rwa [show (⟨(u, a), h⟩ : Echild) = ⟨(u, a), hv⟩ from Subtype.ext rfl] at h1
              · rwa [show u.snoc a h = u.snoc a hv from V.ext rfl] at h2
            · rintro ⟨h1, h2⟩
              exact ⟨hv, hk, h1, h2⟩
          rw [hset]
          exact (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter
            (ih (u.snoc a hv))
        · have hset : {ω : G.edgeSet → Bool | AltChainOpen ω u (a :: rest)} = ∅ := by
            ext ω
            simp only [Set.mem_setOf_eq, AltChainOpen, Set.mem_empty_iff_false, iff_false]
            rintro ⟨h, hk', _⟩
            exact hk hk'
          rw [hset]
          exact MeasurableSet.empty
      · have hset : {ω : G.edgeSet → Bool | AltChainOpen ω u (a :: rest)} = ∅ := by
          ext ω
          simp only [Set.mem_setOf_eq, AltChainOpen, Set.mem_empty_iff_false, iff_false]
          exact fun h => absurd h.1 hv
        rw [hset]
        exact MeasurableSet.empty

lemma measurableSet_altFwd (u : V) (n : ℕ) :
    MeasurableSet {ω : G.edgeSet → Bool | AltFwd ω u n} := by
  have hset : {ω : G.edgeSet → Bool | AltFwd ω u n} =
      ⋃ (l : {l : List A // l.length = n}), {ω | AltChainOpen ω u l.1} := by
    ext ω
    constructor
    · rintro ⟨l, hl, hc⟩
      exact Set.mem_iUnion.2 ⟨⟨l, hl⟩, hc⟩
    · intro h
      obtain ⟨l, hc⟩ := Set.mem_iUnion.1 h
      exact ⟨l.1, l.2, hc⟩
  rw [hset]
  exact MeasurableSet.iUnion (fun l => measurableSet_altChainOpen u l.1)

lemma pr_altFwd_zero (r : Fin 2 → unitInterval) (u : V) :
    pr r {ω | AltFwd ω u 0} = 1 := by
  have h : {ω : G.edgeSet → Bool | AltFwd ω u 0} = Set.univ := by
    ext ω
    simp [altFwd_zero]
  rw [h, pr_univ]

lemma pr_altCluster_tendsto (r : Fin 2 → unitInterval) (u : V) :
    Tendsto (fun n => pr r {ω : G.edgeSet → Bool | AltFwd ω u n}) atTop
      (𝓝 (pr r {ω | AltCluster ω u})) := by
  have h1 := tendsto_measure_iInter_atTop (μ := law r)
    (s := fun n => {ω : G.edgeSet → Bool | AltFwd ω u n})
    (fun n => (measurableSet_altFwd u n).nullMeasurableSet) (altCluster_anti u)
    ⟨0, by simp⟩
  have h2 : Tendsto (fun n => ((law r) {ω : G.edgeSet → Bool | AltFwd ω u n}).toReal) atTop
      (𝓝 (((law r) (⋂ n, {ω : G.edgeSet → Bool | AltFwd ω u n})).toReal)) :=
    ENNReal.tendsto_toReal (by simp) |>.comp h1
  have h3 : pr r {ω : G.edgeSet → Bool | AltCluster ω u} =
      ((law r) (⋂ n, {ω : G.edgeSet → Bool | AltFwd ω u n})).toReal := by
    rw [← altCluster_eq_iInter]
    rfl
  rw [h3]
  exact h2

end Ultra

namespace Ultra

open V MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

/-- Failure of the alternating forward event through one specified child. -/
def AltEv (u : V) (n : ℕ) (a : A) : Set (G.edgeSet → Bool) :=
  {ω | ∀ (h : u.Valid a), ¬ KeepLetter u a ∨
    ω (childE (⟨(u, a), h⟩ : Echild)) = false ∨ ¬ AltFwd ω (u.snoc a h) n}

lemma altEv_valid_keep_eq (u : V) (a : A) (n : ℕ) (h : u.Valid a)
    (hk : KeepLetter u a) :
    AltEv u n a = ({ω | ω (childE (⟨(u, a), h⟩ : Echild)) = false} ∪
      {ω | ¬ AltFwd ω (u.snoc a h) n}) := by
  ext ω
  simp only [AltEv, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · intro hω
    simpa [hk] using hω h
  · intro hω h'
    rw [show (⟨(u, a), h'⟩ : Echild) = ⟨(u, a), h⟩ from Subtype.ext rfl,
      show u.snoc a h' = u.snoc a h from V.ext rfl]
    exact Or.inr hω

lemma altEv_not_valid (u : V) (n : ℕ) {a : A} (h : ¬ u.Valid a) :
    AltEv u n a = Set.univ := by
  ext ω
  simp only [AltEv, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  exact fun hh => absurd hh h

lemma altEv_not_keep (u : V) (n : ℕ) {a : A} (hk : ¬ KeepLetter u a) :
    AltEv u n a = Set.univ := by
  ext ω
  simp only [AltEv, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  exact fun _ => Or.inl hk

lemma altEv_compl_eq (u : V) (a : A) (n : ℕ) (h : u.Valid a)
    (hk : KeepLetter u a) :
    (AltEv u n a)ᶜ = ({ω : G.edgeSet → Bool |
      ω (childE (⟨(u, a), h⟩ : Echild)) = true} ∩
      {ω | AltFwd ω (u.snoc a h) n}) := by
  rw [altEv_valid_keep_eq u a n h hk]
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, Set.mem_inter_iff,
    not_or]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · cases hb : ω (childE (⟨(u, a), h⟩ : Echild)) <;> simp_all
    · exact Classical.not_not.1 h2
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1]; simp, fun hh => hh h2⟩

lemma measurableSet_altEv (u : V) (a : A) (n : ℕ) : MeasurableSet (AltEv u n a) := by
  by_cases hv : u.Valid a
  · by_cases hk : KeepLetter u a
    · rw [altEv_valid_keep_eq u a n hv hk]
      have h1 : MeasurableSet {ω : G.edgeSet → Bool |
          ω (childE (⟨(u, a), hv⟩ : Echild)) = false} :=
        measurableSet_eq_fun (measurable_pi_apply _) measurable_const
      exact h1.union (measurableSet_altFwd _ _).compl
    · rw [altEv_not_keep u n hk]
      exact MeasurableSet.univ
  · rw [altEv_not_valid u n hv]
    exact MeasurableSet.univ

lemma dependsOn_altEv (u : V) (a : A) (n : ℕ) : DependsOn (AltEv u n a) (Dblk u a) := by
  by_cases hv : u.Valid a
  · by_cases hk : KeepLetter u a
    · rw [altEv_valid_keep_eq u a n hv hk, Dblk, dif_pos hv]
      refine DependsOn.union ?_ ?_
      · have h1 : {ω : G.edgeSet → Bool |
            ω (childE (⟨(u, a), hv⟩ : Echild)) = false} =
            ({ω | ω (childE (⟨(u, a), hv⟩ : Echild)) = true})ᶜ := by
          ext ω
          cases hb : ω (childE (⟨(u, a), hv⟩ : Echild)) <;> simp_all
        rw [h1]
        refine DependsOn.mono (DependsOn.compl
          (dependsOn_coord (childE (⟨(u, a), hv⟩ : Echild)))) ?_
        intro e he
        rw [Set.mem_singleton_iff] at he
        subst he
        exact Set.mem_union_left _ (Set.mem_singleton _)
      · exact (altFwd_dependsOn _ _).compl.mono (Set.subset_union_right)
    · rw [altEv_not_keep u n hk]
      exact DependsOn.univ _
  · rw [altEv_not_valid u n hv, Dblk, dif_neg hv]
    exact DependsOn.univ _

/-- Alternating one-step failure recursion, with the discarded children
contributing the trivial factor one. -/
theorem measure_notAltFwd_succ (r : Fin 2 → unitInterval) (u : V) (n : ℕ) :
    pr r {ω | ¬ AltFwd ω u (n + 1)} =
      ∏ a : A, if h : u.Valid a ∧ KeepLetter u a then
        (1 - (r (acls a) : ℝ) * pr r {ω | AltFwd ω (u.snoc a h.1) n}) else 1 := by
  classical
  have hset : {ω : G.edgeSet → Bool | ¬ AltFwd ω u (n + 1)} = ⋂ a, AltEv u n a := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter, AltEv]
    rw [altFwd_succ]
    constructor
    · intro h a h'
      by_cases hk : KeepLetter u a
      · by_cases hb : ω (childE (⟨(u, a), h'⟩ : Echild)) = true
        · exact Or.inr (Or.inr fun hf => h ⟨a, h', hk, hb, hf⟩)
        · exact Or.inr (Or.inl (by cases hc : ω (childE (⟨(u, a), h'⟩ : Echild)) <;>
            simp_all))
      · exact Or.inl hk
    · rintro h ⟨a, h', hk, hb, hf⟩
      rcases h a h' with hc | hc | hc
      · exact hc hk
      · rw [hb] at hc
        exact Bool.noConfusion hc
      · exact hc hf
  have hprod := measure_iInter_eq_prod
    (m := fun e : G.edgeSet => bernoulliMeasure true false (r (acls (letterOf e))))
    (fun a => AltEv u n a) (fun a => Dblk u a) (disjoint_Dblk u)
    (fun a => measurableSet_altEv u a n) (fun a => dependsOn_altEv u a n)
  rw [hset]
  show (law r).real (⋂ a, AltEv u n a) = _
  rw [measureReal_def, hprod, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl (fun a _ => ?_)
  show ((law r) (AltEv u n a)).toReal = _
  rw [← measureReal_def]
  by_cases hv : u.Valid a
  · by_cases hk : KeepLetter u a
    · rw [dif_pos ⟨hv, hk⟩]
      have hdis : Disjoint ({childE (⟨(u, a), hv⟩ : Echild)} : Set G.edgeSet)
          (subE (u.snoc a hv)) := by
        rw [Set.disjoint_left]
        intro e he1 he2
        simp only [Set.mem_singleton_iff] at he1
        subst he1
        exact childE_notMem_subE_snoc hv he2
      have h1 : pr r ({ω : G.edgeSet → Bool |
          ω (childE (⟨(u, a), hv⟩ : Echild)) = true} ∩
          {ω | AltFwd ω (u.snoc a hv) n}) =
          pr r {ω : G.edgeSet → Bool | ω (childE (⟨(u, a), hv⟩ : Echild)) = true} *
            pr r {ω | AltFwd ω (u.snoc a hv) n} :=
        pr_inter r (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
          (measurableSet_altFwd _ _) (dependsOn_coord _) (altFwd_dependsOn _ _) hdis
      have hinter : (law r).real ({ω : G.edgeSet → Bool |
          ω (childE (⟨(u, a), hv⟩ : Echild)) = true} ∩
          {ω | AltFwd ω (u.snoc a hv) n}) =
          (r (acls a) : ℝ) * pr r {ω | AltFwd ω (u.snoc a hv) n} := by
        refine h1.trans ?_
        rw [pr_coord, letterOf_childE]
      have hadd : (law r).real (AltEv u n a) + (r (acls a) : ℝ) *
          pr r {ω | AltFwd ω (u.snoc a hv) n} = 1 := by
        have h1 := measureReal_add_measureReal_compl (μ := law r) (s := AltEv u n a)
          (measurableSet_altEv u a n)
        rw [altEv_compl_eq u a n hv hk, hinter] at h1
        simpa using h1
      linarith
    · rw [dif_neg (fun h => hk h.2), altEv_not_keep u n hk, measureReal_def,
        measure_univ, ENNReal.toReal_one]
  · rw [dif_neg (fun h => hv h.1), altEv_not_valid u n hv, measureReal_def,
      measure_univ, ENNReal.toReal_one]

end Ultra

namespace Ultra

open V MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

/-- Products of class-constant factors over the retained children. -/
lemma prod_alt_const (u : V) (h : Fin 2 → ℝ) :
    ∏ a : A, (if _ : u.Valid a ∧ KeepLetter u a then h (acls a) else 1) =
      h 0 ^ (Finset.univ.filter (fun a : A =>
        (u.Valid a ∧ KeepLetter u a) ∧ acls a = 0)).card *
      h 1 ^ (Finset.univ.filter (fun a : A =>
        (u.Valid a ∧ KeepLetter u a) ∧ acls a = 1)).card := by
  rw [show (∏ a : A, (if _ : u.Valid a ∧ KeepLetter u a then h (acls a) else 1)) =
      ∏ a : A, (if u.Valid a ∧ KeepLetter u a then h (acls a) else 1) from
    Finset.prod_congr rfl (fun a _ => by by_cases hv : u.Valid a ∧ KeepLetter u a <;>
      simp [hv])]
  rw [← Finset.prod_filter, prod_class_const]
  rw [Finset.filter_filter, Finset.filter_filter]

lemma prod_alt_child (r : Fin 2 → unitInterval) (n : ℕ) (v : V) (q : Fin 2 → ℝ)
    (hq : ∀ (a : A) (h : v.Valid a ∧ KeepLetter v a),
      pr r {ω | AltFwd ω (v.snoc a h.1) n} = q (acls a)) :
    ∏ a : A, (if h : v.Valid a ∧ KeepLetter v a then
        1 - (r (acls a) : ℝ) * pr r {ω | AltFwd ω (v.snoc a h.1) n} else 1) =
      (1 - (r 0 : ℝ) * q 0) ^ (Finset.univ.filter (fun a : A =>
        (v.Valid a ∧ KeepLetter v a) ∧ acls a = 0)).card *
      (1 - (r 1 : ℝ) * q 1) ^ (Finset.univ.filter (fun a : A =>
        (v.Valid a ∧ KeepLetter v a) ∧ acls a = 1)).card := by
  have hcongr : ∏ a : A, (if h : v.Valid a ∧ KeepLetter v a then
      1 - (r (acls a) : ℝ) * pr r {ω | AltFwd ω (v.snoc a h.1) n} else 1) =
      ∏ a : A, (if _ : v.Valid a ∧ KeepLetter v a then
        1 - (r (acls a) : ℝ) * q (acls a) else 1) := by
    refine Finset.prod_congr rfl (fun a _ => ?_)
    by_cases hv : v.Valid a ∧ KeepLetter v a
    · rw [dif_pos hv, dif_pos hv, hq a hv]
    · rw [dif_neg hv, dif_neg hv]
  rw [hcongr]
  exact prod_alt_const v (fun j : Fin 2 => 1 - (r j : ℝ) * q j)

lemma alt_filter_root (j : Fin 2) :
    (Finset.univ.filter (fun a : A =>
      (V.root.Valid a ∧ KeepLetter V.root a) ∧ acls a = j)) =
      (Finset.univ.filter (fun a : A => acls a = j ∧ acls a = 0)) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, keepLetter_root]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Or.inl rfl, h.2⟩, h.1⟩⟩

lemma alt_filter_vclass {u : V} {c : Fin 2} (hu : VClass u c) (j : Fin 2) :
    (Finset.univ.filter (fun a : A =>
      (u.Valid a ∧ KeepLetter u a) ∧ acls a = j)) =
      (Finset.univ.filter (fun a : A => acls a ≠ c ∧ acls a = j)) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, keepLetter_of_vclass hu]
  constructor
  · exact fun h => ⟨h.1.2, h.2⟩
  · rintro ⟨hk, hj⟩
    exact ⟨⟨valid_of_keepLetter ((keepLetter_of_vclass hu a).2 hk), hk⟩, hj⟩

lemma alt_card_root_zero :
    (Finset.univ.filter (fun a : A =>
      (V.root.Valid a ∧ KeepLetter V.root a) ∧ acls a = 0)).card = 3 := by
  rw [alt_filter_root]
  have hset : (Finset.univ.filter (fun a : A => acls a = 0 ∧ acls a = 0)) =
      (Finset.univ.filter (fun a : A => acls a = 0)) := by simp
  rw [hset, card_class, dcount_zero]

lemma alt_card_root_one :
    (Finset.univ.filter (fun a : A =>
      (V.root.Valid a ∧ KeepLetter V.root a) ∧ acls a = 1)).card = 0 := by
  rw [alt_filter_root]
  have hset : (Finset.univ.filter (fun a : A => acls a = 1 ∧ acls a = 0)) = ∅ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    rintro ⟨h1, h0⟩
    rw [h1] at h0
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    exact h10 h0
  rw [hset, Finset.card_empty]

lemma alt_card_vclass {u : V} {c : Fin 2} (hu : VClass u c) (j : Fin 2) :
    (Finset.univ.filter (fun a : A =>
      (u.Valid a ∧ KeepLetter u a) ∧ acls a = j)).card =
      (Finset.univ.filter (fun a : A => acls a ≠ c ∧ acls a = j)).card := by
  rw [alt_filter_vclass hu]

lemma alt_card_zero_zero {u : V} (hu : VClass u 0) :
    (Finset.univ.filter (fun a : A =>
      (u.Valid a ∧ KeepLetter u a) ∧ acls a = 0)).card = 0 := by
  rw [alt_card_vclass hu]
  have hset : (Finset.univ.filter (fun a : A => acls a ≠ 0 ∧ acls a = 0)) = ∅ := by
    ext a
    simp
  rw [hset, Finset.card_empty]

lemma alt_card_zero_one {u : V} (hu : VClass u 0) :
    (Finset.univ.filter (fun a : A =>
      (u.Valid a ∧ KeepLetter u a) ∧ acls a = 1)).card = 2 := by
  rw [alt_card_vclass hu]
  have hset : (Finset.univ.filter (fun a : A => acls a ≠ 0 ∧ acls a = 1)) =
      (Finset.univ.filter (fun a : A => acls a = 1)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro h
    rw [h]
    exact (by decide)
  rw [hset, card_class, dcount_one]

lemma alt_card_one_zero {u : V} (hu : VClass u 1) :
    (Finset.univ.filter (fun a : A =>
      (u.Valid a ∧ KeepLetter u a) ∧ acls a = 0)).card = 3 := by
  rw [alt_card_vclass hu]
  have hset : (Finset.univ.filter (fun a : A => acls a ≠ 1 ∧ acls a = 0)) =
      (Finset.univ.filter (fun a : A => acls a = 0)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro h
    rw [h]
    exact Fin.zero_ne_one
  rw [hset, card_class, dcount_zero]

lemma alt_card_one_one {u : V} (hu : VClass u 1) :
    (Finset.univ.filter (fun a : A =>
      (u.Valid a ∧ KeepLetter u a) ∧ acls a = 1)).card = 0 := by
  rw [alt_card_vclass hu]
  have hset : (Finset.univ.filter (fun a : A => acls a ≠ 1 ∧ acls a = 1)) = ∅ := by
    ext a
    simp
  rw [hset, Finset.card_empty]

lemma alt_card_eq {v v' : V} {c : Fin 2} (hv : VClass v c) (hv' : VClass v' c)
    (j : Fin 2) :
    (Finset.univ.filter (fun a : A =>
      (v.Valid a ∧ KeepLetter v a) ∧ acls a = j)).card =
    (Finset.univ.filter (fun a : A =>
      (v'.Valid a ∧ KeepLetter v' a) ∧ acls a = j)).card := by
  rw [alt_card_vclass hv, alt_card_vclass hv']

/-- Forward probabilities in the alternating model depend only on the parent
class. -/
theorem pr_altFwd_class (r : Fin 2 → unitInterval) :
    ∀ (n : ℕ) (v v' : V) (c : Fin 2), VClass v c → VClass v' c →
      pr r {ω | AltFwd ω v n} = pr r {ω | AltFwd ω v' n} := by
  intro n
  induction n with
  | zero => intro v v' c _ _; rw [pr_altFwd_zero, pr_altFwd_zero]
  | succ n ih =>
    intro v v' c hv hv'
    have hcompl : ∀ u : V, pr r {ω | AltFwd ω u (n + 1)} =
        1 - pr r {ω | ¬ AltFwd ω u (n + 1)} := by
      intro u
      have h := pr_compl_eq r {ω : G.edgeSet → Bool | AltFwd ω u (n + 1)}
        (measurableSet_altFwd u (n + 1))
      have hset : ({ω : G.edgeSet → Bool | AltFwd ω u (n + 1)})ᶜ =
          {ω | ¬ AltFwd ω u (n + 1)} := rfl
      rw [hset] at h
      linarith
    have hqv : ∀ (a : A) (h : v.Valid a ∧ KeepLetter v a),
        pr r {ω | AltFwd ω (v.snoc a h.1) n} =
          (fun j : Fin 2 => pr r {ω | AltFwd ω (rep j) n}) (acls a) := by
      intro a h
      exact ih (v.snoc a h.1) (rep (acls a)) (acls a)
        (vclass_snoc v a h.1) (vclass_rep (acls a))
    have hqv' : ∀ (a : A) (h : v'.Valid a ∧ KeepLetter v' a),
        pr r {ω | AltFwd ω (v'.snoc a h.1) n} =
          (fun j : Fin 2 => pr r {ω | AltFwd ω (rep j) n}) (acls a) := by
      intro a h
      exact ih (v'.snoc a h.1) (rep (acls a)) (acls a)
        (vclass_snoc v' a h.1) (vclass_rep (acls a))
    rw [hcompl v, hcompl v', measure_notAltFwd_succ, measure_notAltFwd_succ,
      prod_alt_child r n v (fun j : Fin 2 => pr r {ω | AltFwd ω (rep j) n}) hqv,
      prod_alt_child r n v' (fun j : Fin 2 => pr r {ω | AltFwd ω (rep j) n}) hqv']
    rw [alt_card_eq hv hv' (0 : Fin 2), alt_card_eq hv hv' (1 : Fin 2)]

/-- Infinite forward-cluster probabilities also depend only on parent class. -/
theorem pr_altCluster_class (r : Fin 2 → unitInterval) (v v' : V) (c : Fin 2)
    (h : VClass v c) (h' : VClass v' c) :
    pr r {ω | AltCluster ω v} = pr r {ω | AltCluster ω v'} := by
  have h1 := pr_altCluster_tendsto r v
  have h2 := pr_altCluster_tendsto r v'
  have hfun : (fun n => pr r {ω | AltFwd ω v n}) =
      (fun n => pr r {ω | AltFwd ω v' n}) := by
    funext n
    exact pr_altFwd_class r n v v' c h h'
  rw [hfun] at h1
  exact tendsto_nhds_unique h1 h2

/-- The one-step recursion passes to the infinite alternating cluster. -/
theorem altCluster_fixed_of_vclass (r : Fin 2 → unitInterval) (u : V) {c : Fin 2}
    (hu : VClass u c) :
    pr r {ω | AltCluster ω u} =
      1 - (1 - (r 0 : ℝ) * pr r {ω | AltCluster ω (rep 0)}) ^
          (Finset.univ.filter (fun a : A =>
            (u.Valid a ∧ KeepLetter u a) ∧ acls a = 0)).card *
        (1 - (r 1 : ℝ) * pr r {ω | AltCluster ω (rep 1)}) ^
          (Finset.univ.filter (fun a : A =>
            (u.Valid a ∧ KeepLetter u a) ∧ acls a = 1)).card := by
  classical
  have hshift : Tendsto (fun n => pr r {ω | AltFwd ω u (n + 1)}) atTop
      (𝓝 (pr r {ω | AltCluster ω u})) :=
    (pr_altCluster_tendsto r u).comp (tendsto_add_atTop_nat 1)
  have hstep : (fun n => pr r {ω | AltFwd ω u (n + 1)}) =
      fun n => 1 -
        (1 - (r 0 : ℝ) * pr r {ω | AltFwd ω (rep 0) n}) ^
          (Finset.univ.filter (fun a : A =>
            (u.Valid a ∧ KeepLetter u a) ∧ acls a = 0)).card *
        (1 - (r 1 : ℝ) * pr r {ω | AltFwd ω (rep 1) n}) ^
          (Finset.univ.filter (fun a : A =>
            (u.Valid a ∧ KeepLetter u a) ∧ acls a = 1)).card := by
    funext n
    have hcompl : pr r {ω | AltFwd ω u (n + 1)} =
        1 - pr r {ω | ¬ AltFwd ω u (n + 1)} := by
      have h := pr_compl_eq r {ω : G.edgeSet → Bool | AltFwd ω u (n + 1)}
        (measurableSet_altFwd u (n + 1))
      have hset : ({ω : G.edgeSet → Bool | AltFwd ω u (n + 1)})ᶜ =
          {ω | ¬ AltFwd ω u (n + 1)} := rfl
      rw [hset] at h
      linarith
    rw [hcompl, measure_notAltFwd_succ]
    congr 1
    refine prod_alt_child r n u (fun j : Fin 2 => pr r {ω | AltFwd ω (rep j) n}) ?_
    intro a h
    exact pr_altFwd_class r n (u.snoc a h.1) (rep (acls a)) (acls a)
      (vclass_snoc u a h.1) (vclass_rep (acls a))
  rw [hstep] at hshift
  have h0 := (pr_altCluster_tendsto r (rep 0)).const_mul (r 0 : ℝ)
  have h1 := (pr_altCluster_tendsto r (rep 1)).const_mul (r 1 : ℝ)
  have hlim : Tendsto (fun n => 1 -
      (1 - (r 0 : ℝ) * pr r {ω | AltFwd ω (rep 0) n}) ^
        (Finset.univ.filter (fun a : A =>
          (u.Valid a ∧ KeepLetter u a) ∧ acls a = 0)).card *
      (1 - (r 1 : ℝ) * pr r {ω | AltFwd ω (rep 1) n}) ^
        (Finset.univ.filter (fun a : A =>
          (u.Valid a ∧ KeepLetter u a) ∧ acls a = 1)).card) atTop
      (𝓝 (1 -
        (1 - (r 0 : ℝ) * pr r {ω | AltCluster ω (rep 0)}) ^
          (Finset.univ.filter (fun a : A =>
            (u.Valid a ∧ KeepLetter u a) ∧ acls a = 0)).card *
        (1 - (r 1 : ℝ) * pr r {ω | AltCluster ω (rep 1)}) ^
          (Finset.univ.filter (fun a : A =>
            (u.Valid a ∧ KeepLetter u a) ∧ acls a = 1)).card)) :=
    tendsto_const_nhds.sub (((h0.const_sub 1).pow _).mul ((h1.const_sub 1).pow _))
  exact tendsto_nhds_unique hshift hlim

/-- Survival equation at a class-zero parent: two class-one children. -/
theorem altCluster_fixed_zero (r : Fin 2 → unitInterval) :
    pr r {ω | AltCluster ω (rep 0)} =
      1 - (1 - (r 1 : ℝ) * pr r {ω | AltCluster ω (rep 1)}) ^ 2 := by
  have h := altCluster_fixed_of_vclass r (rep 0) (vclass_rep 0)
  rw [alt_card_zero_zero (vclass_rep 0), alt_card_zero_one (vclass_rep 0)] at h
  simpa using h

/-- Survival equation at a class-one parent: three class-zero children. -/
theorem altCluster_fixed_one (r : Fin 2 → unitInterval) :
    pr r {ω | AltCluster ω (rep 1)} =
      1 - (1 - (r 0 : ℝ) * pr r {ω | AltCluster ω (rep 0)}) ^ 3 := by
  have h := altCluster_fixed_of_vclass r (rep 1) (vclass_rep 1)
  rw [alt_card_one_zero (vclass_rep 1), alt_card_one_one (vclass_rep 1)] at h
  simpa using h

/-- The root has the same three class-zero children as a class-one parent. -/
theorem pr_altFwd_root (r : Fin 2 → unitInterval) (n : ℕ) :
    pr r {ω | AltFwd ω V.root n} = pr r {ω | AltFwd ω (rep 1) n} := by
  induction n with
  | zero => rw [pr_altFwd_zero, pr_altFwd_zero]
  | succ n ih =>
      have hcompl : ∀ u : V, pr r {ω | AltFwd ω u (n + 1)} =
          1 - pr r {ω | ¬ AltFwd ω u (n + 1)} := by
        intro u
        have h := pr_compl_eq r {ω : G.edgeSet → Bool | AltFwd ω u (n + 1)}
          (measurableSet_altFwd u (n + 1))
        have hset : ({ω : G.edgeSet → Bool | AltFwd ω u (n + 1)})ᶜ =
            {ω | ¬ AltFwd ω u (n + 1)} := rfl
        rw [hset] at h
        linarith
      have hroot : ∏ a : A, (if h : V.root.Valid a ∧ KeepLetter V.root a then
          1 - (r (acls a) : ℝ) * pr r {ω | AltFwd ω (V.root.snoc a h.1) n} else 1) =
          (1 - (r 0 : ℝ) * pr r {ω | AltFwd ω (rep 0) n}) ^ 3 := by
        rw [prod_alt_child r n V.root (fun j : Fin 2 => pr r {ω | AltFwd ω (rep j) n})]
        · rw [alt_card_root_zero, alt_card_root_one]
          simp
        · intro a h
          exact pr_altFwd_class r n (V.root.snoc a h.1) (rep (acls a)) (acls a)
            (vclass_snoc V.root a h.1) (vclass_rep (acls a))
      have hone : ∏ a : A, (if h : (rep 1).Valid a ∧ KeepLetter (rep 1) a then
          1 - (r (acls a) : ℝ) * pr r {ω | AltFwd ω ((rep 1).snoc a h.1) n} else 1) =
          (1 - (r 0 : ℝ) * pr r {ω | AltFwd ω (rep 0) n}) ^ 3 := by
        rw [prod_alt_child r n (rep 1) (fun j : Fin 2 => pr r {ω | AltFwd ω (rep j) n})]
        · rw [alt_card_one_zero (vclass_rep 1), alt_card_one_one (vclass_rep 1)]
          simp
        · intro a h
          exact pr_altFwd_class r n ((rep 1).snoc a h.1) (rep (acls a)) (acls a)
            (vclass_snoc (rep 1) a h.1) (vclass_rep (acls a))
      rw [hcompl V.root, hcompl (rep 1), measure_notAltFwd_succ,
        measure_notAltFwd_succ, hroot, hone]

theorem pr_altCluster_root (r : Fin 2 → unitInterval) :
    pr r {ω | AltCluster ω V.root} = pr r {ω | AltCluster ω (rep 1)} := by
  have h1 := pr_altCluster_tendsto r V.root
  have h2 := pr_altCluster_tendsto r (rep 1)
  have hfun : (fun n => pr r {ω | AltFwd ω V.root n}) =
      (fun n => pr r {ω | AltFwd ω (rep 1) n}) := by
    funext n
    exact pr_altFwd_root r n
  rw [hfun] at h1
  exact tendsto_nhds_unique h1 h2

end Ultra

namespace Ultra

open V MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

/-- The alternating two-period survival equations have no nonzero solution in
the subcritical or critical range `6ps ≤ 1`. -/
lemma alt_survival_eq_zero_of_six_mul_le_one {p s x y : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (heq0 : x = 1 - (1 - s * y) ^ 2)
    (heq1 : y = 1 - (1 - p * x) ^ 3)
    (hcrit : 6 * p * s ≤ 1) : x = 0 ∧ y = 0 := by
  have hpx0 : 0 ≤ p * x := mul_nonneg hp0 hx0
  have hpx1 : p * x ≤ 1 := by
    nlinarith [mul_le_mul hp1 hx1 hx0 (by norm_num : (0 : ℝ) ≤ 1)]
  have hlin0 : x ≤ 2 * s * y := by
    nlinarith [sq_nonneg (s * y)]
  have hlin1 : y ≤ 3 * p * x := by
    have hr : 0 ≤ (p * x) ^ 2 * (3 - p * x) :=
      mul_nonneg (sq_nonneg (p * x)) (by nlinarith)
    nlinarith
  have hmul : 2 * s * y ≤ 2 * s * (3 * p * x) :=
    mul_le_mul_of_nonneg_left hlin1 (by positivity)
  have hchain : x ≤ 6 * p * s * x := by
    calc
      x ≤ 2 * s * y := hlin0
      _ ≤ 2 * s * (3 * p * x) := hmul
      _ = 6 * p * s * x := by ring
  have hxzero : x = 0 := by
    by_contra hxne
    have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxne)
    have hc : 6 * p * s = 1 := by
      by_contra hne
      have hlt : 6 * p * s < 1 := lt_of_le_of_ne hcrit hne
      have hxx : x < x := by
        calc
          x ≤ 6 * p * s * x := hchain
          _ < 1 * x := (mul_lt_mul_of_pos_right hlt hxpos)
          _ = x := one_mul x
      exact (lt_irrefl x hxx)
    have hEq0 : x = 2 * s * y := by
      rw [hc] at hchain
      simp only [one_mul] at hchain
      nlinarith
    have hsquare : (s * y) ^ 2 = 0 := by
      nlinarith
    have hsy : s * y = 0 := (sq_eq_zero_iff).1 hsquare
    have hx0' : x = 0 := by nlinarith [hEq0, hsy]
    exact hxne hx0'
  refine ⟨hxzero, ?_⟩
  rw [hxzero] at heq1
  simpa using heq1

/-- The actual percolation event of the class-alternating subtree. -/
def AltPerc (ω : G.edgeSet → Bool) : Prop := Perc (altConfig ω)

lemma altPerc_eq_iUnion_altCluster :
    {ω : G.edgeSet → Bool | AltPerc ω} = ⋃ u : V, {ω | AltCluster ω u} := by
  ext ω
  simp only [AltPerc, Perc, Set.mem_setOf_eq, Set.mem_iUnion]
  rw [infinite_iff_exists_cluster]
  exact exists_congr (fun u => (altCluster_iff_cluster_altConfig ω u).symm)

lemma altCluster_prob_eq_zero_of_six_mul_le_one (r : Fin 2 → unitInterval)
    (hcrit : 6 * (r 0 : ℝ) * (r 1 : ℝ) ≤ 1) (u : V) :
    pr r {ω | AltCluster ω u} = 0 := by
  have hz : pr r {ω | AltCluster ω (rep 0)} = 0 ∧
      pr r {ω | AltCluster ω (rep 1)} = 0 := by
    apply alt_survival_eq_zero_of_six_mul_le_one (p := (r 0 : ℝ)) (s := (r 1 : ℝ))
    · exact unitInterval.nonneg _
    · exact unitInterval.le_one _
    · exact unitInterval.nonneg _
    · exact unitInterval.le_one _
    · exact pr_nonneg _ _
    · exact pr_le_one _ _
    · exact pr_nonneg _ _
    · exact pr_le_one _ _
    · exact altCluster_fixed_zero r
    · exact altCluster_fixed_one r
    · exact hcrit
  by_cases hu : u.w = []
  · have hur : u = V.root := V.ext hu
    subst u
    rw [pr_altCluster_root]
    exact hz.2
  · let c : Fin 2 := acls (u.w.getLast hu)
    have hclass : VClass u c :=
      ⟨u.w.getLast hu, List.getLast?_eq_some_getLast hu, rfl⟩
    rw [pr_altCluster_class r u (rep c) c hclass (vclass_rep c)]
    have hc : c = 0 ∨ c = 1 := by omega
    rcases hc with hc | hc
    · rw [hc]
      exact hz.1
    · rw [hc]
      exact hz.2

/-- Positive root survival implies genuine percolation in the alternating
subtree. -/
lemma altPercolation_pos_of_root {r : Fin 2 → unitInterval}
    (hroot : 0 < pr r {ω | AltCluster ω V.root}) :
    0 < pr r {ω | AltPerc ω} := by
  have hmono : pr r {ω | AltCluster ω V.root} ≤ pr r {ω | AltPerc ω} := by
    apply pr_mono
    intro ω hω
    refine ⟨V.root, cluster_infinite ((altCluster_iff_cluster_altConfig ω V.root).1 hω)⟩
  linarith

/-- Complete nonpercolation half, including the critical hypersurface, for the
class-alternating two-period tree. -/
theorem altPercolation_zero_of_six_mul_le_one (r : Fin 2 → unitInterval)
    (hcrit : 6 * (r 0 : ℝ) * (r 1 : ℝ) ≤ 1) :
    pr r {ω : G.edgeSet → Bool | AltPerc ω} = 0 := by
  classical
  rw [altPerc_eq_iUnion_altCluster]
  have hmu : law r (⋃ m : V, {ω : G.edgeSet → Bool | AltCluster ω m}) = 0 := by
    refine le_antisymm ?_ zero_le
    refine le_trans (measure_iUnion_le (fun m : V => {ω : G.edgeSet → Bool | AltCluster ω m})) ?_
    have hz : ∀ m : V, law r {ω : G.edgeSet → Bool | AltCluster ω m} = 0 := by
      intro m
      exact measure_eq_zero_of_pr_eq_zero
        (altCluster_prob_eq_zero_of_six_mul_le_one r hcrit m)
    simp only [hz]
    simp
  rw [pr, measureReal_def, hmu, ENNReal.toReal_zero]

end Ultra

namespace Ultra

open V MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

lemma pr_altFwd_succ_zero (r : Fin 2 → unitInterval) (n : ℕ) :
    pr r {ω | AltFwd ω (rep 0) (n + 1)} =
      1 - (1 - (r 1 : ℝ) * pr r {ω | AltFwd ω (rep 1) n}) ^ 2 := by
  have hcompl : pr r {ω | AltFwd ω (rep 0) (n + 1)} =
      1 - pr r {ω | ¬ AltFwd ω (rep 0) (n + 1)} := by
    have h := pr_compl_eq r {ω : G.edgeSet → Bool | AltFwd ω (rep 0) (n + 1)}
      (measurableSet_altFwd (rep 0) (n + 1))
    have hset : ({ω : G.edgeSet → Bool | AltFwd ω (rep 0) (n + 1)})ᶜ =
        {ω | ¬ AltFwd ω (rep 0) (n + 1)} := rfl
    rw [hset] at h
    linarith
  rw [hcompl, measure_notAltFwd_succ]
  congr 1
  rw [prod_alt_child r n (rep 0) (fun j : Fin 2 => pr r {ω | AltFwd ω (rep j) n}),
    alt_card_zero_zero (vclass_rep 0), alt_card_zero_one (vclass_rep 0)]
  · simp
  · intro a h
    exact pr_altFwd_class r n ((rep 0).snoc a h.1) (rep (acls a)) (acls a)
      (vclass_snoc (rep 0) a h.1) (vclass_rep (acls a))

lemma pr_altFwd_succ_one (r : Fin 2 → unitInterval) (n : ℕ) :
    pr r {ω | AltFwd ω (rep 1) (n + 1)} =
      1 - (1 - (r 0 : ℝ) * pr r {ω | AltFwd ω (rep 0) n}) ^ 3 := by
  have hcompl : pr r {ω | AltFwd ω (rep 1) (n + 1)} =
      1 - pr r {ω | ¬ AltFwd ω (rep 1) (n + 1)} := by
    have h := pr_compl_eq r {ω : G.edgeSet → Bool | AltFwd ω (rep 1) (n + 1)}
      (measurableSet_altFwd (rep 1) (n + 1))
    have hset : ({ω : G.edgeSet → Bool | AltFwd ω (rep 1) (n + 1)})ᶜ =
        {ω | ¬ AltFwd ω (rep 1) (n + 1)} := rfl
    rw [hset] at h
    linarith
  rw [hcompl, measure_notAltFwd_succ]
  congr 1
  rw [prod_alt_child r n (rep 1) (fun j : Fin 2 => pr r {ω | AltFwd ω (rep j) n}),
    alt_card_one_zero (vclass_rep 1), alt_card_one_one (vclass_rep 1)]
  · simp
  · intro a h
    exact pr_altFwd_class r n ((rep 1).snoc a h.1) (rep (acls a)) (acls a)
      (vclass_snoc (rep 1) a h.1) (vclass_rep (acls a))

lemma pr_altFwd_succ_root (r : Fin 2 → unitInterval) (n : ℕ) :
    pr r {ω | AltFwd ω V.root (n + 1)} =
      1 - (1 - (r 0 : ℝ) * pr r {ω | AltFwd ω (rep 0) n}) ^ 3 := by
  rw [pr_altFwd_root]
  exact pr_altFwd_succ_one r n

/-- A positive sub-fixed point gives a uniform lower bound at every finite
horizon, both at a class and at the root. -/
lemma altFwd_ge_of_sub_fixed (r : Fin 2 → unitInterval) (e0 e1 : ℝ)
    (he00 : 0 ≤ e0) (he10 : 0 ≤ e1)
    (hbe : (r 0 : ℝ) * e0 ≤ 1) (hse : (r 1 : ℝ) * e1 ≤ 1)
    (h0 : e0 ≤ 1 - (1 - (r 1 : ℝ) * e1) ^ 2)
    (h1 : e1 ≤ 1 - (1 - (r 0 : ℝ) * e0) ^ 3) :
    ((∀ n u, VClass u 0 → e0 ≤ pr r {ω | AltFwd ω u n}) ∧
      (∀ n u, VClass u 1 → e1 ≤ pr r {ω | AltFwd ω u n}) ∧
      (∀ n, e1 ≤ pr r {ω | AltFwd ω V.root n})) := by
  have he01 : e0 ≤ 1 := by
    have hb : 0 ≤ (1 - (r 1 : ℝ) * e1) ^ 2 := sq_nonneg _
    linarith
  have he11 : e1 ≤ 1 := by
    have hb : 0 ≤ (1 - (r 0 : ℝ) * e0) ^ 3 :=
      pow_nonneg (by linarith) 3
    linarith
  have key : ∀ n : ℕ,
      ((∀ u, VClass u 0 → e0 ≤ pr r {ω | AltFwd ω u n}) ∧
        (∀ u, VClass u 1 → e1 ≤ pr r {ω | AltFwd ω u n}) ∧
        (e1 ≤ pr r {ω | AltFwd ω V.root n})) := by
    intro n
    induction n with
    | zero =>
        refine ⟨fun u _ => ?_, fun u _ => ?_, ?_⟩ <;> rw [pr_altFwd_zero]
        · exact he01
        · exact he11
        · exact he11
    | succ n ih =>
        obtain ⟨ih0, ih1, _⟩ := ih
        have hz0 : 0 ≤ pr r {ω | AltFwd ω (rep 0) n} := pr_nonneg _ _
        have hz1 : 0 ≤ pr r {ω | AltFwd ω (rep 1) n} := pr_nonneg _ _
        have hp0 : 0 ≤ (r 0 : ℝ) := unitInterval.nonneg _
        have hp1 : 0 ≤ (r 1 : ℝ) := unitInterval.nonneg _
        have hpr0le : pr r {ω | AltFwd ω (rep 0) n} ≤ 1 := pr_le_one _ _
        have hpr1le : pr r {ω | AltFwd ω (rep 1) n} ≤ 1 := pr_le_one _ _
        have hlo0 : 0 ≤ 1 - (r 0 : ℝ) * pr r {ω | AltFwd ω (rep 0) n} := by
          nlinarith [mul_le_mul (unitInterval.le_one (r 0)) hpr0le hz0 (by norm_num : (0:ℝ) ≤ 1)]
        have hlo1 : 0 ≤ 1 - (r 1 : ℝ) * pr r {ω | AltFwd ω (rep 1) n} := by
          nlinarith [mul_le_mul (unitInterval.le_one (r 1)) hpr1le hz1 (by norm_num : (0:ℝ) ≤ 1)]
        have hstep0 : 1 - (1 - (r 1 : ℝ) * pr r {ω | AltFwd ω (rep 1) n}) ^ 2 ≥
            1 - (1 - (r 1 : ℝ) * e1) ^ 2 := by
          have hm : (r 1 : ℝ) * e1 ≤ (r 1 : ℝ) * pr r {ω | AltFwd ω (rep 1) n} :=
            mul_le_mul_of_nonneg_left (ih1 (rep 1) (vclass_rep 1)) hp1
          have hpow := pow_le_pow_left₀ hlo1 (show
            1 - (r 1 : ℝ) * pr r {ω | AltFwd ω (rep 1) n} ≤
              1 - (r 1 : ℝ) * e1 by linarith) 2
          linarith
        have hstep1 : 1 - (1 - (r 0 : ℝ) * pr r {ω | AltFwd ω (rep 0) n}) ^ 3 ≥
            1 - (1 - (r 0 : ℝ) * e0) ^ 3 := by
          have hm : (r 0 : ℝ) * e0 ≤ (r 0 : ℝ) * pr r {ω | AltFwd ω (rep 0) n} :=
            mul_le_mul_of_nonneg_left (ih0 (rep 0) (vclass_rep 0)) hp0
          have hpow := pow_le_pow_left₀ hlo0 (show
            1 - (r 0 : ℝ) * pr r {ω | AltFwd ω (rep 0) n} ≤
              1 - (r 0 : ℝ) * e0 by linarith) 3
          linarith
        refine ⟨fun u hu => ?_, fun u hu => ?_, ?_⟩
        · rw [pr_altFwd_class r (n + 1) u (rep 0) 0 hu (vclass_rep 0), pr_altFwd_succ_zero]
          exact h0.trans hstep0
        · rw [pr_altFwd_class r (n + 1) u (rep 1) 1 hu (vclass_rep 1), pr_altFwd_succ_one]
          exact h1.trans hstep1
        · rw [pr_altFwd_succ_root]
          exact h1.trans hstep1
  exact ⟨fun n u hu => (key n).1 u hu, fun n u hu => (key n).2.1 u hu, fun n => (key n).2.2⟩

theorem altCluster_ge_of_sub_fixed (r : Fin 2 → unitInterval) (e0 e1 : ℝ)
    (he00 : 0 ≤ e0) (he10 : 0 ≤ e1)
    (hbe : (r 0 : ℝ) * e0 ≤ 1) (hse : (r 1 : ℝ) * e1 ≤ 1)
    (h0 : e0 ≤ 1 - (1 - (r 1 : ℝ) * e1) ^ 2)
    (h1 : e1 ≤ 1 - (1 - (r 0 : ℝ) * e0) ^ 3) :
    0 < e1 → 0 < pr r {ω | AltCluster ω V.root} := by
  intro he1
  have h := (altFwd_ge_of_sub_fixed r e0 e1 he00 he10 hbe hse h0 h1).2.2
  exact lt_of_lt_of_le he1 (ge_of_tendsto (pr_altCluster_tendsto r V.root)
    (Filter.Eventually.of_forall h))

end Ultra

namespace Ultra

open V MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

/-- An explicit positive sub-fixed point in the supercritical range. -/
lemma exists_alt_sub_fixed {p s : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsuper : 1 < 6 * p * s) :
    ∃ e0 e1 : ℝ, 0 < e0 ∧ 0 < e1 ∧ p * e0 ≤ 1 ∧ s * e1 ≤ 1 ∧
      e0 ≤ 1 - (1 - s * e1) ^ 2 ∧ e1 ≤ 1 - (1 - p * e0) ^ 3 := by
  have hp : 0 < p := by
    by_contra hn
    have hpz : p = 0 := by linarith
    rw [hpz] at hsuper
    norm_num at hsuper
  have hs : 0 < s := by
    by_contra hn
    have hsz : s = 0 := by linarith
    rw [hsz] at hsuper
    norm_num at hsuper
  set D : ℝ := 6 * p * s - 1 with hDdef
  have hD0 : 0 < D := by rw [hDdef]; linarith
  set t : ℝ := min s (D / (6 * p)) with htdef
  have ht0 : 0 < t := by
    rw [htdef]
    exact lt_min hs (div_pos hD0 (by positivity))
  have hts : t ≤ s := by rw [htdef]; exact min_le_left _ _
  have htD : t ≤ D / (6 * p) := by rw [htdef]; exact min_le_right _ _
  have htD' : 3 * p * t ≤ D / 2 := by
    calc
      3 * p * t ≤ 3 * p * (D / (6 * p)) :=
        mul_le_mul_of_nonneg_left htD (by positivity)
      _ = D / 2 := by
        field_simp [ne_of_gt hp]
        <;> ring
  set R : ℝ := D - 3 * p * t with hRdef
  have hR0 : 0 < R := by rw [hRdef]; linarith
  set w : ℝ := 2 * s - t with hwdef
  have hw0 : 0 < w := by rw [hwdef]; linarith
  have hw2s : w ≤ 2 * s := by rw [hwdef]; linarith
  have hw2 : w ≤ 2 := by nlinarith
  set k : ℝ := min (1 / 2) (min (t / (1 + s ^ 2)) (R / (1 + 12 * p ^ 2))) with hkdef
  have hk0 : 0 < k := by
    rw [hkdef]
    exact lt_min (by norm_num) (lt_min
      (div_pos ht0 (by positivity)) (div_pos hR0 (by positivity)))
  have hkhalf : k ≤ 1 / 2 := by rw [hkdef]; exact min_le_left _ _
  have hkt : k ≤ t / (1 + s ^ 2) := by
    rw [hkdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hkR : k ≤ R / (1 + 12 * p ^ 2) := by
    rw [hkdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hkw0 : 0 < k * w := mul_pos hk0 hw0
  have hkw1 : k * w ≤ 1 := by
    have h := mul_le_mul hkhalf hw2 hw0.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    norm_num at h ⊢
    exact h
  have hbe : p * (k * w) ≤ 1 := by
    have h := mul_le_mul hp1 hkw1 (mul_nonneg hk0.le hw0.le) (by norm_num : (0:ℝ) ≤ 1)
    simpa using h
  have hse : s * k ≤ 1 := by
    have h := mul_le_mul hs1 (hkhalf.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) hk0.le
      (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  have hsub0 : k * w ≤ 1 - (1 - s * k) ^ 2 := by
    have hden : 0 < 1 + s ^ 2 := by positivity
    have hkt' : k * (1 + s ^ 2) ≤ t := (le_div_iff₀ hden).1 hkt
    have hskt : s ^ 2 * k * k ≤ t * k :=
      mul_le_mul_of_nonneg_right (by nlinarith : s ^ 2 * k ≤ t) hk0.le
    nlinarith
  have hw_sq : w ^ 2 ≤ 4 := by
    have h := pow_le_pow_left₀ hw0.le hw2 2
    norm_num at h ⊢
    exact h
  have hkR' : k * (1 + 12 * p ^ 2) ≤ R := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 1 + 12 * p ^ 2)).1
    exact hkR
  have hquad : 3 * p ^ 2 * k ^ 2 * w ^ 2 ≤ k * R := by
    have h1 : 3 * p ^ 2 * k ^ 2 * w ^ 2 ≤ 3 * p ^ 2 * k ^ 2 * 4 := by
      exact mul_le_mul_of_nonneg_left hw_sq (by positivity)
    have h2 : 12 * p ^ 2 * k * k ≤ R * k := by
      apply mul_le_mul_of_nonneg_right _ hk0.le
      nlinarith
    nlinarith
  have hcubic : 0 ≤ p ^ 3 * k ^ 3 * w ^ 3 := by positivity
  have hsub1 : k ≤ 1 - (1 - p * (k * w)) ^ 3 := by
    have hid : 3 * p * w - 1 = R := by
      rw [hwdef, hRdef, hDdef]
      ring
    nlinarith
  exact ⟨k * w, k, hkw0, hk0, hbe, hse, hsub0, hsub1⟩

end Ultra

namespace Ultra

open V MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

/-- Supercriticality of the alternating tree from an explicit positive
sub-fixed point and the finite-horizon induction. -/
theorem altPercolation_pos_of_one_lt_six_mul (r : Fin 2 → unitInterval)
    (hsuper : 1 < 6 * (r 0 : ℝ) * (r 1 : ℝ)) :
    0 < pr r {ω : G.edgeSet → Bool | AltPerc ω} := by
  obtain ⟨e0, e1, he00, he10, hbe, hse, h0, h1⟩ :=
    exists_alt_sub_fixed (p := (r 0 : ℝ)) (s := (r 1 : ℝ))
      (unitInterval.nonneg _) (unitInterval.le_one _)
      (unitInterval.nonneg _) (unitInterval.le_one _) hsuper
  apply altPercolation_pos_of_root
  exact altCluster_ge_of_sub_fixed r e0 e1 he00.le he10.le hbe hse h0 h1 he10

/-- The complete exact phase criterion of the class-alternating two-period
independent-product tree, including critical nonpercolation. -/
theorem altPercolation_criterion (r : Fin 2 → unitInterval) :
    (6 * (r 0 : ℝ) * (r 1 : ℝ) ≤ 1 →
        pr r {ω : G.edgeSet → Bool | AltPerc ω} = 0) ∧
      (1 < 6 * (r 0 : ℝ) * (r 1 : ℝ) →
        0 < pr r {ω : G.edgeSet → Bool | AltPerc ω}) :=
  ⟨altPercolation_zero_of_six_mul_le_one r, altPercolation_pos_of_one_lt_six_mul r⟩

/-- Positivity has the single exact condition `1 < 6ps`, with no unresolved
critical case. -/
theorem altPercolation_pos_iff (r : Fin 2 → unitInterval) :
    0 < pr r {ω : G.edgeSet → Bool | AltPerc ω} ↔
      1 < 6 * (r 0 : ℝ) * (r 1 : ℝ) := by
  constructor
  · intro hpos
    by_contra hn
    have hle : 6 * (r 0 : ℝ) * (r 1 : ℝ) ≤ 1 := le_of_not_gt hn
    rw [altPercolation_zero_of_six_mul_le_one r hle] at hpos
    exact (lt_irrefl 0 hpos)
  · exact altPercolation_pos_of_one_lt_six_mul r

end Ultra

namespace Ultra

open V MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

/-- Independent one-shot OR enhancement of class-one edges.  Class-zero edges
remain mandatory unenhanced bonds at exactly `p`. -/
noncomputable def oneShotRate (p δ : unitInterval) : Fin 2 → unitInterval :=
  enhRate p (FK.AGGadget.orUnit p δ)

@[simp] lemma oneShotRate_zero (p δ : unitInterval) :
    ((oneShotRate p δ) 0 : ℝ) = (p : ℝ) := by
  simp [oneShotRate, enhRate]

@[simp] lemma oneShotRate_one (p δ : unitInterval) :
    ((oneShotRate p δ) 1 : ℝ) = (p : ℝ) + (1 - (p : ℝ)) * (δ : ℝ) := by
  simp [oneShotRate, enhRate, FK.AGGadget.orRate]

/-- Two-period mean after one-shot OR enhancement. -/
lemma oneShotDiscriminant (p δ : unitInterval) :
    6 * ((oneShotRate p δ) 0 : ℝ) * ((oneShotRate p δ) 1 : ℝ) =
      6 * (p : ℝ) * ((p : ℝ) + (1 - (p : ℝ)) * (δ : ℝ)) := by
  rw [oneShotRate_zero, oneShotRate_one]

/-- Exact independent-product phase criterion for the one-shot enhancement. -/
theorem oneShot_criterion (p δ : unitInterval) :
    (6 * (p : ℝ) * ((p : ℝ) + (1 - (p : ℝ)) * (δ : ℝ)) ≤ 1 →
        pr (oneShotRate p δ) {ω : G.edgeSet → Bool | AltPerc ω} = 0) ∧
      (1 < 6 * (p : ℝ) * ((p : ℝ) + (1 - (p : ℝ)) * (δ : ℝ)) →
        0 < pr (oneShotRate p δ) {ω : G.edgeSet → Bool | AltPerc ω}) := by
  rw [← oneShotDiscriminant]
  exact altPercolation_criterion (oneShotRate p δ)

theorem oneShot_pos_iff (p δ : unitInterval) :
    0 < pr (oneShotRate p δ) {ω : G.edgeSet → Bool | AltPerc ω} ↔
      1 < 6 * (p : ℝ) * ((p : ℝ) + (1 - (p : ℝ)) * (δ : ℝ)) := by
  rw [← oneShotDiscriminant]
  exact altPercolation_pos_iff (oneShotRate p δ)

/-- The unenhanced (`δ = 0`) comparison has exactly the ordinary independent
rate `p` on both retained classes. -/
lemma oneShot_zero_activation_rate (p : unitInterval) :
    oneShotRate p 0 = enhRate p p := by
  funext j
  fin_cases j
  · rfl
  · apply Subtype.ext
    simp [oneShotRate, enhRate, FK.AGGadget.orRate]

/-- Exact ordinary-phase criterion on precisely the same alternating tree. -/
theorem oneShot_base_criterion (p : unitInterval) :
    (6 * (p : ℝ) ^ 2 ≤ 1 →
        pr (oneShotRate p 0) {ω : G.edgeSet → Bool | AltPerc ω} = 0) ∧
      (1 < 6 * (p : ℝ) ^ 2 →
        0 < pr (oneShotRate p 0) {ω : G.edgeSet → Bool | AltPerc ω}) := by
  have h := oneShot_criterion p 0
  have hzero : ((0 : unitInterval) : ℝ) = 0 := rfl
  rw [hzero] at h
  convert h using 1 <;> ring

/-- A strict enhancement point on one and the same infinite connected
alternating tree, with no parallel/shared-edge bank and no FK claim. -/
theorem oneShot_strict_comparison_at_third_half :
    pr (oneShotRate ⟨1 / 3, by norm_num⟩ 0)
        {ω : G.edgeSet → Bool | AltPerc ω} = 0 ∧
      0 < pr (oneShotRate ⟨1 / 3, by norm_num⟩ ⟨1 / 2, by norm_num⟩)
        {ω : G.edgeSet → Bool | AltPerc ω} := by
  constructor
  · apply (oneShot_base_criterion _).1
    norm_num
  · apply (oneShot_criterion _ _).2
    norm_num

end Ultra

namespace Ultra

open V MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

lemma exists_keepLetter (u : V) : ∃ a : A, KeepLetter u a := by
  unfold KeepLetter
  cases h : u.w.getLast? with
  | none => exact ⟨Sum.inl 0, rfl⟩
  | some b =>
      have hc : acls b = 0 ∨ acls b = 1 := by omega
      rcases hc with hc | hc
      · refine ⟨Sum.inr 0, ?_⟩
        change acls (Sum.inr 0) ≠ acls b
        rw [hc]
        decide
      · refine ⟨Sum.inl 0, ?_⟩
        change acls (Sum.inl 0) ≠ acls b
        rw [hc]
        decide

/-- The all-open configuration witnesses arbitrarily deep paths in the
class-alternating component of every vertex. -/
lemma allOpen_altFwd (u : V) (n : ℕ) : AltFwd (fun _ => true) u n := by
  induction n generalizing u with
  | zero => exact altFwd_zero _ _
  | succ n ih =>
      obtain ⟨a, hk⟩ := exists_keepLetter u
      have hv := valid_of_keepLetter hk
      exact (altFwd_succ (fun _ => true) u n).2
        ⟨a, hv, hk, rfl, ih (u.snoc a hv)⟩

lemma allOpen_altCluster (u : V) : AltCluster (fun _ => true) u :=
  fun n => allOpen_altFwd u n

theorem allOpen_infinite_alt_component (u : V) :
    InfiniteClusterAt (altConfig (fun _ => true)) u :=
  cluster_infinite ((altCluster_iff_cluster_altConfig _ _).1 (allOpen_altCluster u))

lemma measurableSet_altCluster (u : V) :
    MeasurableSet {ω : G.edgeSet → Bool | AltCluster ω u} := by
  rw [altCluster_eq_iInter]
  exact MeasurableSet.iInter (fun n => measurableSet_altFwd u n)

lemma measurableSet_altPerc : MeasurableSet {ω : G.edgeSet → Bool | AltPerc ω} := by
  rw [altPerc_eq_iUnion_altCluster]
  exact MeasurableSet.iUnion (fun u => measurableSet_altCluster u)

/-- Activation is zero on every mandatory class-zero edge and has rate `δ` on
class-one edges. -/
noncomputable def oneShotActivationRate (δ : unitInterval) (e : G.edgeSet) : unitInterval :=
  if acls (letterOf e) = 0 then 0 else δ

/-- The actual independent bond/activation joint product on the alternating
tree's ambient edge coordinates. -/
noncomputable def oneShotJointLaw (p δ : unitInterval) :
    Measure (G.edgeSet → Bool × Bool) :=
  Measure.infinitePi fun e =>
    (bernoulliMeasure true false p).prod
      (bernoulliMeasure true false (oneShotActivationRate δ e))

instance (p δ : unitInterval) : IsProbabilityMeasure (oneShotJointLaw p δ) := by
  unfold oneShotJointLaw
  infer_instance

/-- Apply each independent activation only to its own edge. -/
def oneShotOr (χ : G.edgeSet → Bool × Bool) : G.edgeSet → Bool :=
  fun e => (χ e).1 || (χ e).2

lemma measurable_oneShotOr : Measurable oneShotOr := by
  apply measurable_pi_iff.2
  intro e
  change Measurable (fun χ : G.edgeSet → Bool × Bool => (χ e).1 || (χ e).2)
  fun_prop

lemma orUnit_zero (p : unitInterval) : FK.AGGadget.orUnit p 0 = p := by
  apply Subtype.ext
  simp [FK.AGGadget.orRate]

/-- The actual one-shot joint product has exactly the class-dependent bond law
used in the phase criterion. -/
theorem oneShotJointLaw_map_or (p δ : unitInterval) :
    (oneShotJointLaw p δ).map oneShotOr = law (oneShotRate p δ) := by
  unfold oneShotJointLaw law
  change (Measure.infinitePi (fun e : G.edgeSet =>
    (bernoulliMeasure true false p).prod
      (bernoulliMeasure true false (oneShotActivationRate δ e)))).map
    (fun (χ : G.edgeSet → Bool × Bool) e => (χ e).1 || (χ e).2) = _
  rw [Measure.infinitePi_map_pi
    (μ := fun e : G.edgeSet => (bernoulliMeasure true false p).prod
      (bernoulliMeasure true false (oneShotActivationRate δ e)))
    (f := fun _ (x : Bool × Bool) => x.1 || x.2) (fun _ => by fun_prop)]
  congr 1
  funext e
  by_cases hc : acls (letterOf e) = 0
  · have hc' : acls (letterOf e) ≠ 1 := by rw [hc]; decide
    simp only [oneShotActivationRate, if_pos hc, oneShotRate, enhRate,
      if_pos hc, if_neg hc']
    simpa [orUnit_zero] using FK.AGGadget.prod_bernoulliMeasure_map_or p (0 : unitInterval)
  · have hc1 : acls (letterOf e) = 1 := by omega
    simp only [oneShotActivationRate, if_neg hc, oneShotRate, enhRate,
      if_neg hc, if_pos hc1]
    exact FK.AGGadget.prod_bernoulliMeasure_map_or p δ

/-- Probability of genuine alternating percolation under the independent
bond/activation joint law agrees with its effective bond marginal. -/
theorem oneShotJointLaw_altPerc (p δ : unitInterval) :
    (oneShotJointLaw p δ) {χ | AltPerc (oneShotOr χ)} =
      (law (oneShotRate p δ)) {ω | AltPerc ω} := by
  have hm : MeasurableSet {χ : G.edgeSet → Bool × Bool | AltPerc (oneShotOr χ)} :=
    measurable_oneShotOr measurableSet_altPerc
  rw [← oneShotJointLaw_map_or p δ]
  exact (Measure.map_apply measurable_oneShotOr measurableSet_altPerc).symm

end Ultra

#print axioms Ultra.measure_notAltFwd_succ
#print axioms Ultra.altCluster_fixed_zero
#print axioms Ultra.altCluster_fixed_one
#print axioms Ultra.alt_survival_eq_zero_of_six_mul_le_one
#print axioms Ultra.exists_alt_sub_fixed
#print axioms Ultra.altPercolation_zero_of_six_mul_le_one
#print axioms Ultra.altPercolation_pos_of_one_lt_six_mul
#print axioms Ultra.altPercolation_criterion
#print axioms Ultra.altPercolation_pos_iff
#print axioms Ultra.allOpen_infinite_alt_component
#print axioms Ultra.oneShotJointLaw_map_or
#print axioms Ultra.oneShotJointLaw_altPerc
#print axioms Ultra.oneShot_criterion
#print axioms Ultra.oneShot_pos_iff
#print axioms Ultra.oneShot_base_criterion
#print axioms Ultra.oneShot_strict_comparison_at_third_half
