import BBR.Basic
import BBR.Setting

/-!
# §2.5: locality (Lemma 2.4) and the deletion step (Lemma 2.5)

Lemma 2.4 is stated for a general region `Ω` and Lemma 2.5 for a general ball `Ω = B_{K'}(w)`, in
which no activated enhancement reads or writes (the paper uses `Ω = B_K(v)`, and
`Ω' = B_{K+30}(w)` in Case 3 of Theorem 2.13).
-/

namespace BBR

variable {d : ℕ}

/-- **Lemma 2.4 (locality).** If every activation site `a ∈ α` is at distance more than `rE` from
`Ω`, there is a set `Y` disjoint from `Ω` such that `E(ω̃, α) = ω̃ ∪ Y` for every `ω̃` that agrees
with `ω` outside `Ω`; moreover, for such `ω̃` and every `c ∈ Ω`, `c ∉ α` and
`E(ω̃, α ∪ {c}) = ω̃ ∪ Y ∪ (E0(ω̃ - c) + c)`. -/
theorem locality (E0 : Set (Site d) → Set (Site d)) (rE : ℕ) (hE : HasRange E0 rE)
    (ω α Ω : Set (Site d)) (hα : ∀ a ∈ α, ∀ x ∈ Ω, (rE : ℤ) < dist1 x a) :
    ∃ Y : Set (Site d), Disjoint Y Ω ∧ ∀ ω₁ : Set (Site d), (∀ x, x ∉ Ω → (x ∈ ω₁ ↔ x ∈ ω)) →
      enhanced E0 ω₁ α = ω₁ ∪ Y ∧
      ∀ c ∈ Ω, c ∉ α ∧
        enhanced E0 ω₁ (insert c α) = ω₁ ∪ Y ∪ translate (E0 (translate ω₁ (-c))) c := by
  -- the ball `B_{rE}(a)` around an activation site `a` misses `Ω`
  have hout : ∀ a ∈ α, ∀ z : Site d, norm1 z ≤ rE → z + a ∉ Ω := by
    intro a ha z hz hzΩ
    have h1 := hα a ha (z + a) hzΩ
    have h2 := dist1_add_right z 0 a
    rw [zero_add, dist1_zero_right] at h2
    omega
  refine ⟨⋃ a ∈ α, translate (E0 (translate ω (-a))) a, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro y hy hyΩ
    simp only [Set.mem_iUnion] at hy
    obtain ⟨a, ha, hya⟩ := hy
    rw [mem_translate] at hya
    have h1 := hE.2 _ hya
    rw [mem_ball, dist1_zero_right] at h1
    apply hout a ha (y - a) h1
    rw [sub_add_cancel]
    exact hyΩ
  · intro ω₁ hω₁
    -- the enhancement at `a ∈ α` reads only `B_{rE}(a)`, where `ω₁` agrees with `ω`
    have key : ∀ a ∈ α, E0 (translate ω₁ (-a)) = E0 (translate ω (-a)) := by
      intro a ha
      apply hE.1
      ext z
      simp only [Set.mem_inter_iff, mem_translate, sub_neg_eq_add, mem_ball, dist1_zero_right]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(hω₁ _ (hout a ha z h2)).1 h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(hω₁ _ (hout a ha z h2)).2 h1, h2⟩
    have hU : (⋃ a ∈ α, translate (E0 (translate ω₁ (-a))) a) =
        ⋃ a ∈ α, translate (E0 (translate ω (-a))) a :=
      Set.iUnion₂_congr fun a ha => by rw [key a ha]
    refine ⟨?_, fun c hc => ⟨?_, ?_⟩⟩
    · unfold enhanced
      rw [hU]
    · intro hcα
      have h1 := hα c hcα c hc
      rw [dist1_self] at h1
      omega
    · unfold enhanced
      rw [Set.biUnion_insert, hU, Set.union_comm (translate _ c), ← Set.union_assoc]

/-- Crossing is monotone in the configuration. -/
private lemma crosses_mono {L : ℕ} {A B : Set (Site d)} (h : Crosses L A) (hAB : A ⊆ B) :
    Crosses L B := by
  obtain ⟨y, hy, hP⟩ := h
  exact ⟨y, hy, hP.mono hAB⟩

/-- A nonempty initial segment of a path is a path with the same first site. -/
private lemma isPath_prefix {P l₁ l₂ : List (Site d)} (h : IsPath P) (hP : P = l₁ ++ l₂)
    (hne : l₁ ≠ []) : IsPath l₁ ∧ l₁.head? = P.head? ∧ ∀ z ∈ l₁, z ∈ P := by
  subst hP
  refine ⟨⟨⟨hne, h.1.2.left_of_append⟩, h.2.sublist (List.sublist_append_left _ _)⟩, ?_,
    fun z hz => List.mem_append_left _ hz⟩
  rw [List.head?_append_of_ne_nil _ hne]

/-- If `A` contains a path from `0` to `S_L`, then it contains an induced path from `0` to `S_L`
all of whose sites other than the last have norm less than `L` (a shortest such path). -/
private lemma exists_shortest_crossing {L : ℕ} {A : Set (Site d)} (h : Crosses L A) :
    ∃ P : List (Site d), IsInducedPath P ∧ P.head? = some 0 ∧
      (∃ z, P.getLast? = some z ∧ z ∈ sphere (0 : Site d) L) ∧
      (∀ x ∈ P, P.getLast? ≠ some x → norm1 x < L) ∧ ∀ x ∈ P, x ∈ A := by
  classical
  have hex : ∃ n, ∃ Q : List (Site d), IsPath Q ∧ Q.head? = some 0 ∧
      (∃ z, Q.getLast? = some z ∧ z ∈ sphere (0 : Site d) L) ∧ (∀ x ∈ Q, x ∈ A) ∧
      Q.length = n := by
    obtain ⟨y, hy, Q, hQ, hh, hl, hA⟩ := h
    exact ⟨_, Q, hQ, hh, ⟨y, hl, hy⟩, hA, rfl⟩
  obtain ⟨Q₀, hQ₀, hh₀, ⟨y, hl₀, hy⟩, hA₀, hlen₀⟩ := Nat.find_spec hex
  have hmin : ∀ Q : List (Site d), IsPath Q → Q.head? = some 0 →
      (∃ z, Q.getLast? = some z ∧ z ∈ sphere (0 : Site d) L) → (∀ x ∈ Q, x ∈ A) →
      Nat.find hex ≤ Q.length :=
    fun Q hQ hh hl hA => Nat.find_min' hex ⟨Q, hQ, hh, hl, hA, rfl⟩
  -- an induced path from `0` to `y` with all its sites in `Q₀`
  have hc : ContainsPath {x | x ∈ Q₀} 0 y := ⟨Q₀, hQ₀, hh₀, hl₀, fun z hz => hz⟩
  obtain ⟨P, hP, hh, hl, hPQ⟩ := hc.exists_induced
  have hlen : P.length ≤ Nat.find hex := by
    rw [← hlen₀]
    exact (hP.1.2.subperm (by intro z hz; exact hPQ z hz)).length_le
  refine ⟨P, hP, hh, ⟨y, hl, hy⟩, ?_, fun z hz => hA₀ z (hPQ z hz)⟩
  intro x hx hxl
  by_contra hxL
  rw [not_lt] at hxL
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  have ht : t ≠ [] := by
    rintro rfl
    exact hxl List.getLast?_concat
  -- the initial segment of `P` up to `x` is a walk from `0` to `x`, so it meets `S_L`
  obtain ⟨hW, hWh, -⟩ := isPath_prefix (l₁ := s ++ [x]) (l₂ := t) hP.1 (List.append_cons s x t)
    (List.concat_ne_nil x s)
  obtain ⟨z, hz, hz0⟩ := hW.1.exists_layer (x := 0) (y := x) (hWh.trans hh)
    List.getLast?_concat 0 (s := L) (by
      rw [dist1_self, dist1_zero_right]
      exact ⟨(min_le_left _ _).trans (Int.natCast_nonneg L), le_max_of_le_right hxL⟩)
  obtain ⟨s', t', hst⟩ := List.append_of_mem hz
  -- the initial segment of `P` up to `z` is a shorter crossing path
  obtain ⟨hQ, hQh, hQP⟩ := isPath_prefix (l₁ := s' ++ [z]) (l₂ := t' ++ t) hP.1
    (by rw [List.append_cons s x t, hst, List.append_cons s' z t', List.append_assoc (s' ++ [z])])
    (List.concat_ne_nil z s')
  have h1 := hmin (s' ++ [z]) hQ (hQh.trans hh) ⟨z, List.getLast?_concat, hz0⟩
    (fun u hu => hA₀ u (hPQ u (hQP u hu)))
  have h2 := congrArg List.length hst
  have h3 := List.length_pos_iff.2 ht
  simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2 hlen
  omega

-- The hypothesis `h0` (the paper's `0 ∉ Ω`) is kept to match the paper; the proof does not need it.
set_option linter.unusedVariables false in
/-- **Lemma 2.5 (the deletion step; [BBR, p. 9]).** Let `Ω = B_{K'}(w)` contain `v`, with
`0 ∉ Ω` and every activation site at distance more than `rE` from `Ω`. If `v` is p-pivotal for
`R_L` in `(ω, α)`, there are `ω'` and `P` satisfying the conclusions `DeletionOutput` of
Lemma 2.5. -/
theorem deletion (E0 : Set (Site d) → Set (Site d)) (rE : ℕ) (hE : HasRange E0 rE) (L : ℕ)
    (ω α : Set (Site d)) (v w : Site d) (K' : ℤ) (hv : v ∈ ball w K')
    (h0 : (0 : Site d) ∉ ball w K')
    (hα : ∀ a ∈ α, ∀ x ∈ ball w K', (rE : ℤ) < dist1 x a) (hpiv : PPivotal E0 L ω α v) :
    ∃ (ω' : Set (Site d)) (P : List (Site d)), DeletionOutput E0 L ω α (ball w K') v ω' P := by
  classical
  obtain ⟨Y, hYΩ, hY⟩ := locality E0 rE hE ω α (ball w K') hα
  have hΩfin : (ball w K').Finite := ball_finite w K'
  -- deleting sites of `Ω` keeps the agreement with `ω` outside `Ω`
  have hagree_diff : ∀ (ω₁ : Set (Site d)) (x : Site d), x ∈ ball w K' →
      (∀ z, z ∉ ball w K' → (z ∈ ω₁ ↔ z ∈ ω)) →
      ∀ z, z ∉ ball w K' → (z ∈ ω₁ \ {x} ↔ z ∈ ω) := by
    intro ω₁ x hx h z hz
    have hzx : z ≠ x := fun h' => hz (h' ▸ hx)
    exact ⟨fun h' => (h z hz).1 h'.1, fun h' => ⟨(h z hz).2 h', hzx⟩⟩
  -- the initial configuration `ω ∪ {v}`
  have hC0 : insert v ω ⊆ insert v ω ∧ (∀ x, x ∉ ball w K' → (x ∈ insert v ω ↔ x ∈ ω)) ∧
      Crosses L (enhanced E0 (insert v ω) α) := by
    refine ⟨subset_rfl, fun x hx => ?_, hpiv.1⟩
    have hxv : x ≠ v := fun h => hx (h ▸ hv)
    exact ⟨fun h => (Set.mem_insert_iff.1 h).resolve_left hxv, Set.mem_insert_of_mem v⟩
  -- a configuration with a crossing obtained by deleting as many sites of `Ω` as possible
  obtain ⟨ω', ⟨hω'sub, hω'agree, hω'cross⟩, hmin⟩ :=
    (InvImage.wf (fun ω₁ : Set (Site d) => (ω₁ ∩ ball w K').ncard) wellFounded_lt).has_min
      {ω₁ | ω₁ ⊆ insert v ω ∧ (∀ x, x ∉ ball w K' → (x ∈ ω₁ ↔ x ∈ ω)) ∧
        Crosses L (enhanced E0 ω₁ α)} ⟨_, hC0⟩
  have hEω' : enhanced E0 ω' α = ω' ∪ Y := (hY ω' hω'agree).1
  -- deleting a site of `Ω` from `ω'` deletes it from the enhanced configuration
  have hdel : ∀ x ∈ ball w K', enhanced E0 (ω' \ {x}) α = enhanced E0 ω' α \ {x} := by
    intro x hx
    have hxY : x ∉ Y := fun h => Set.disjoint_left.1 hYΩ h hx
    rw [(hY _ (hagree_diff ω' x hx hω'agree)).1, hEω']
    ext z
    constructor
    · rintro (⟨h1, h2⟩ | h1)
      · exact ⟨Or.inl h1, h2⟩
      · exact ⟨Or.inr h1, fun h => hxY (Set.mem_singleton_iff.1 h ▸ h1)⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr h1
  -- by minimality, no further site of `ω' ∩ Ω` can be deleted
  have hnc : ∀ x ∈ ω', x ∈ ball w K' → ¬ Crosses L (enhanced E0 (ω' \ {x}) α) := by
    intro x hxω hxΩ hcr
    have hmem : ω' \ {x} ⊆ insert v ω ∧ (∀ z, z ∉ ball w K' → (z ∈ ω' \ {x} ↔ z ∈ ω)) ∧
        Crosses L (enhanced E0 (ω' \ {x}) α) :=
      ⟨fun z hz => hω'sub hz.1, hagree_diff ω' x hxΩ hω'agree, hcr⟩
    apply hmin (ω' \ {x}) hmem
    show ((ω' \ {x}) ∩ ball w K').ncard < (ω' ∩ ball w K').ncard
    apply Set.ncard_lt_ncard _ (hΩfin.subset Set.inter_subset_right)
    have hsub : (ω' \ {x}) ∩ ball w K' ⊆ ω' ∩ ball w K' := fun z hz => ⟨hz.1.1, hz.2⟩
    rw [Set.ssubset_iff_of_subset hsub]
    exact ⟨x, ⟨hxω, hxΩ⟩, fun h => h.1.2 rfl⟩
  -- hence every crossing path passes through every site of `ω' ∩ Ω`
  have hpass : ∀ x ∈ ω', x ∈ ball w K' → ∀ (y : Site d) (Q : List (Site d)),
      y ∈ sphere (0 : Site d) L → IsPath Q → Q.head? = some 0 → Q.getLast? = some y →
      (∀ z ∈ Q, z ∈ enhanced E0 ω' α) → x ∈ Q := by
    intro x hxω hxΩ y Q hy hQ hh hl hA
    by_contra hxQ
    apply hnc x hxω hxΩ
    rw [hdel x hxΩ]
    exact ⟨y, hy, Q, hQ, hh, hl, fun z hz => ⟨hA z hz, fun h => hxQ (h ▸ hz)⟩⟩
  -- the site `v` is never deleted
  have hvω' : v ∈ ω' := by
    by_contra hvn
    apply hpiv.2
    apply crosses_mono hω'cross
    rw [hEω', (hY _ (hagree_diff ω v hv fun _ _ => Iff.rfl)).1]
    apply Set.union_subset_union_left
    intro z hz
    have hzv : z ≠ v := fun h => hvn (h ▸ hz)
    rcases Set.mem_insert_iff.1 (hω'sub hz) with h | h
    · exact absurd h hzv
    · exact ⟨h, hzv⟩
  -- a shortest crossing path in `E(ω', α)`
  obtain ⟨P, hPind, hPhead, ⟨z, hzl, hzS⟩, hPlt, hPsub⟩ := exists_shortest_crossing hω'cross
  have hPω : ∀ x ∈ ball w K', x ∈ ω' → x ∈ P :=
    fun x hxΩ hxω => hpass x hxω hxΩ z P hzS hPind.1 hPhead hzl hPsub
  have hEΩ : ∀ x ∈ ball w K', x ∈ enhanced E0 ω' α → x ∈ ω' := by
    intro x hxΩ hx
    rw [hEω'] at hx
    rcases hx with h | h
    · exact h
    · exact absurd hxΩ (Set.disjoint_left.1 hYΩ h)
  refine ⟨ω', P, ⟨hω'agree, hPind, hPhead, ⟨z, hzl, hzS⟩, hPlt, hPsub, hPω v hv hvω', ?_, ?_, ?_⟩⟩
  · exact fun x hxΩ => ⟨fun hx => hPω x hxΩ (hEΩ x hxΩ hx), fun hx => hPsub x hx⟩
  · exact fun x hxΩ => ⟨hPω x hxΩ, fun hx => hEΩ x hxΩ (hPsub x hx)⟩
  · exact fun x hxP hxΩ => hpass x (hEΩ x hxΩ (hPsub x hxP)) hxΩ

end BBR
