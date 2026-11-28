import BBR.Deletion

/-!
# §2.5–2.6: the class property (Lemma 2.6), automatic outside conditions (Proposition 2.8),
and Theorem 2.10 (a design makes its centre s-pivotal)

Components are handled through reachability. Write `O = E(ω', α) \ D` for the configuration
outside the admissible ball `D`. The class property and the automatic outside conditions are
used in the following form (`ports_class_property`): `O ∪ {a}` joins `0` to the first port `a`,
`O ∪ {g}` joins the last port `g` to the end of `P`, and `O ∪ {a, g}` contains no path from `0`
to `S_L`, because such a path would avoid a third site of `P ∩ D`. Step 3 of the proof of
Theorem 2.10 is a closure argument (`not_crosses_of_closed`) for the set of sites reachable from
`a` in `O ∪ {a}`, together with the red set and the component of its terminal in `ω_g + c`.
-/

namespace BBR

variable {d : ℕ}

/-! ### Segments of chains and a closure criterion -/

/-- A segment of a chain of adjacent sites whose sites lie in `A` joins its ends inside `A`. -/
private lemma chain_containsPath {A : Set (Site d)} {P : List (Site d)} (hP : P.IsChain Adj)
    {i j : ℕ} (hij : i ≤ j) (hj : j < P.length)
    (hA : ∀ (k : ℕ) (hk : k < P.length), i ≤ k → k ≤ j → P[k] ∈ A) :
    ContainsPath A (P[i]'(by omega)) (P[j]'hj) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction n with
  | zero => exact containsPath_refl (hA i hj le_rfl (by omega))
  | succ n ih =>
    have h1 : ContainsPath A (P[i]'(by omega)) (P[i + n]'(by omega)) :=
      ih (by omega) (by omega) (fun k hk h1 h2 => hA k hk h1 (by omega))
    have hadj : Adj (P[i + n]'(by omega)) (P[i + n + 1]'(by omega)) :=
      hP.getElem (i + n) (by omega)
    exact h1.trans (containsPath_of_adj (hA _ _ (by omega) (by omega))
      (hA _ _ (by omega) (by omega)) hadj)

/-- If `Γ` contains `0`, misses `S_L`, and contains every site of `A` adjacent to a site of `Γ`,
then `A` contains no path from `0` to `S_L`. -/
private lemma not_crosses_of_closed {L : ℕ} {A Γ : Set (Site d)} (h0 : (0 : Site d) ∈ Γ)
    (hL : ∀ x ∈ Γ, x ∉ sphere (0 : Site d) L)
    (hcl : ∀ x ∈ Γ, ∀ y ∈ A, Adj x y → y ∈ Γ) : ¬ Crosses L A := by
  rintro ⟨y, hy, Q, hQ, hhead, hlast, hQA⟩
  have key : ∀ (k : ℕ) (hk : k < Q.length), Q[k] ∈ Γ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [List.head?_eq_getElem?] at hhead
      obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp hhead
      rw [h]
      exact h0
    | succ k ih =>
      intro hk
      exact hcl _ (ih (by omega)) _ (hQA _ (List.getElem_mem _)) (hQ.1.2.getElem k hk)
  rw [List.getLast?_eq_getElem?] at hlast
  obtain ⟨hlen, h⟩ := List.getElem?_eq_some_iff.mp hlast
  exact hL _ (key _ hlen) (h ▸ hy)

/-! ### The class property and the outside conditions at the ports -/

/-- A set meeting `P` in at least three sites contains a site of `P` other than `a` and `g`. -/
private lemma exists_third_site {P : List (Site d)} {D : Set (Site d)} (h3 : 3 ≤ countIn P D)
    (a g : Site d) : ∃ b ∈ P, b ∈ D ∧ b ≠ a ∧ b ≠ g := by
  by_contra hcon
  have hsub : {x | x ∈ P ∧ x ∈ D} ⊆ ({a, g} : Set (Site d)) := by
    rintro x ⟨hxP, hxD⟩
    by_contra hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    exact hcon ⟨x, hxP, hxD, hx.1, hx.2⟩
  have h1 := Set.ncard_le_ncard hsub
  have h2 : ({a, g} : Set (Site d)).ncard ≤ 2 := by
    calc ({a, g} : Set (Site d)).ncard ≤ ({g} : Set (Site d)).ncard + 1 :=
          Set.ncard_insert_le a {g}
      _ = 2 := by rw [Set.ncard_singleton]
  unfold countIn at h3
  omega

/-- **Lemma 2.6 and Proposition 2.8**, in the form used for Theorem 2.10. Let `D ⊆ Ω` with
`|P ∩ D| ≥ 3`, with ports `a` (first site of `P` in `D`) and `g` (last site), and put
`O = E(ω', α) \ D`. Then `O ∪ {a}` contains a path from `0` to `a`, `O ∪ {g}` contains a path
from `g` to the end `z ∈ S_L` of `P`, and `O ∪ {a, g}` contains no path from `0` to `S_L`. -/
private lemma ports_class_property {E0 : Set (Site d) → Set (Site d)} {L : ℕ}
    {ω α Ω : Set (Site d)} {v : Site d} {ω' : Set (Site d)} {P : List (Site d)}
    (hdel : DeletionOutput E0 L ω α Ω v ω' P) {D : Set (Site d)} (hDΩ : D ⊆ Ω)
    (h3 : 3 ≤ countIn P D) {a g : Site d} (ha : IsFirstIn P D a) (hg : IsLastIn P D g) :
    ∃ z ∈ sphere (0 : Site d) L, ContainsPath ((enhanced E0 ω' α \ D) ∪ {a}) 0 a ∧
      ContainsPath ((enhanced E0 ω' α \ D) ∪ {g}) g z ∧
      ¬ Crosses L ((enhanced E0 ω' α \ D) ∪ {a, g}) := by
  obtain ⟨i, hi, hPi, haD, hbefore⟩ := ha
  obtain ⟨j, hj, hPj, hgD, hafter⟩ := hg
  obtain ⟨z, hzlast, hzL⟩ := hdel.last
  have hchain : P.IsChain Adj := hdel.induced.1.1.2
  have hP0 : P[0]'(by omega) = 0 := by
    have h := hdel.head
    rw [List.head?_eq_getElem?] at h
    obtain ⟨_, h'⟩ := List.getElem?_eq_some_iff.mp h
    exact h'
  have hPz : P[P.length - 1]'(by omega) = z := by
    rw [List.getLast?_eq_getElem?] at hzlast
    obtain ⟨_, h'⟩ := List.getElem?_eq_some_iff.mp hzlast
    exact h'
  refine ⟨z, hzL, ?_, ?_, ?_⟩
  · -- the sites of `P` before `a` lie outside `D`
    have h := chain_containsPath (A := (enhanced E0 ω' α \ D) ∪ {a}) hchain (Nat.zero_le i) hi
      (by
        intro k hk _ hki
        rcases Nat.lt_or_ge k i with hlt | hge
        · exact Or.inl ⟨hdel.sub _ (List.getElem_mem _), hbefore k hlt⟩
        · have hk' : k = i := by omega
          subst hk'
          exact Or.inr hPi)
    rwa [hP0, hPi] at h
  · -- the sites of `P` after `g` lie outside `D`
    have h := chain_containsPath (A := (enhanced E0 ω' α \ D) ∪ {g}) hchain
      (i := j) (j := P.length - 1) (by omega) (by omega)
      (by
        intro k hk hjk _
        rcases Nat.lt_or_ge j k with hlt | hge
        · exact Or.inl ⟨hdel.sub _ (List.getElem_mem _), hafter k hk hlt⟩
        · have hk' : k = j := by omega
          subst hk'
          exact Or.inr hPj)
    rwa [hPj, hPz] at h
  · -- a crossing inside `O ∪ {a, g}` would avoid a third site of `P ∩ D`
    obtain ⟨b, hbP, hbD, hba, hbg⟩ := exists_third_site h3 a g
    have haP : a ∈ P := hPi ▸ List.getElem_mem _
    have hgP : g ∈ P := hPj ▸ List.getElem_mem _
    rintro ⟨y, hy, Q, hQ, hQh, hQl, hQA⟩
    have hsub : ∀ x ∈ Q, x ∈ enhanced E0 ω' α := by
      intro x hx
      rcases hQA x hx with ⟨hx', -⟩ | hx'
      · exact hx'
      · rcases hx' with rfl | hx'
        · exact hdel.sub _ haP
        · rw [Set.mem_singleton_iff.mp hx']
          exact hdel.sub _ hgP
    have hbQ := hdel.pivotal b hbP (hDΩ hbD) y Q hy hQ hQh hQl hsub
    rcases hQA b hbQ with ⟨-, h⟩ | h
    · exact h hbD
    · rcases h with h | h
      · exact hba h
      · exact hbg (Set.mem_singleton_iff.mp h)

/-! ### Steps 3 and 4 of the proof of Theorem 2.10 -/

/-- **Step 3** of Theorem 2.10 (no crossing without activation), in abstract form. Here `A` is
the enhanced configuration, `O` its part outside `D = B_ρ(c)`, `R` and `G` the red and green
sets with terminals `tR` and `tG`, and `W` the translated gadget `ω_g + c`. -/
private lemma design_not_crosses {L : ℕ} {A O R G W : Set (Site d)} {c a g tR tG : Site d}
    {ρ m : ℤ} (hmρ : m ≤ ρ - 1)
    (hA : ∀ y ∈ A, y ∈ O ∨ y ∈ R ∨ y ∈ G ∨ y ∈ W)
    (hO : ∀ y ∈ O, y ∉ ball c ρ) (hW : W ⊆ ball c m)
    (haR : a ∈ R) (hR2 : ∀ x ∈ R, x ≠ a → x ∈ ball c (ρ - 1))
    (hG2 : ∀ x ∈ G, x ≠ g → x ∈ ball c (ρ - 1))
    (htR : tR ∈ R) (htG : tG ∈ G) (htRW : tR ∈ W) (htGW : tG ∈ W)
    (hR3 : ∀ x ∈ R, x ∈ ball c m → x = tR) (hG3 : ∀ x ∈ G, x ∈ ball c m → x = tG)
    (hWS : ∀ y ∈ W, dist1 y c = m → y = tR ∨ y = tG)
    (hW2 : ¬ ContainsPath W tR tG)
    (hD4 : ∀ x ∈ R, ∀ y ∈ G, x ≠ y ∧ ¬ Adj x y)
    (hkey : ¬ ContainsPath (O ∪ {a, g}) a g)
    (hcr : ∀ y ∈ sphere (0 : Site d) L, ¬ ContainsPath (O ∪ {a}) a y)
    (h0 : ContainsPath (O ∪ {a}) a 0)
    (hRL : ∀ x ∈ R, x ∉ sphere (0 : Site d) L) (hWL : ∀ x ∈ W, x ∉ sphere (0 : Site d) L) :
    ¬ Crosses L A := by
  -- adjacent sites lie in consecutive layers
  have hlayer : ∀ x y : Site d, Adj x y → dist1 y c ≤ m → m < dist1 x c → dist1 y c = m := by
    intro x y hxy hy hx
    rcases adj_layer hxy c with h | h <;> omega
  -- the neighbours of a site of `B_{ρ-1}(c)` lie in `D`
  have hint : ∀ x y : Site d, x ∈ ball c (ρ - 1) → Adj x y → y ∈ ball c ρ := by
    intro x y hx hxy
    have h := adj_mem_ball_succ hx hxy
    rwa [sub_add_cancel] at h
  have hWint : ∀ x ∈ W, x ∈ ball c (ρ - 1) := fun x hx => ball_mono hmρ (hW hx)
  have hRG : ∀ x ∈ R, ∀ y ∈ G, ¬ Adj x y := fun x hx y hy => (hD4 x hx y hy).2
  -- a site of `ω_g + c` adjacent to `R` is in the component of `tR`
  have hRW : ∀ x ∈ R, ∀ y ∈ W, Adj x y → ContainsPath W tR y := by
    intro x hx y hy hxy
    by_cases hxt : x = tR
    · subst hxt
      exact containsPath_of_adj htRW hy hxy
    · have hxm : m < dist1 x c := by
        have h : x ∉ ball c m := fun h => hxt (hR3 x hx h)
        simp only [mem_ball, not_le] at h
        exact h
      rcases hWS y hy (hlayer x y hxy (hW hy) hxm) with rfl | rfl
      · exact containsPath_refl htRW
      · exact absurd hxy (hRG x hx _ htG)
  -- a site of `ω_g + c` adjacent to `G` is in the component of `tG`
  have hWG : ∀ x ∈ W, ∀ y ∈ G, Adj x y → ContainsPath W x tG := by
    intro x hx y hy hxy
    by_cases hyt : y = tG
    · subst hyt
      exact containsPath_of_adj hx htGW hxy
    · have hym : m < dist1 y c := by
        have h : y ∉ ball c m := fun h => hyt (hG3 y hy h)
        simp only [mem_ball, not_le] at h
        exact h
      rcases hWS x hx (hlayer y x (adj_comm.mp hxy) (hW hx) hym) with rfl | rfl
      · exact absurd hxy (hRG _ htR y hy)
      · exact containsPath_refl htGW
  have haO : a ∈ O ∪ {a} := Set.mem_union_right _ (Set.mem_singleton a)
  have hsub : O ∪ {a} ⊆ O ∪ {a, g} :=
    Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr (Set.mem_insert a {g}))
  apply not_crosses_of_closed
    (Γ := {y | ContainsPath (O ∪ {a}) a y} ∪ R ∪ {y | ContainsPath W tR y})
  · exact Or.inl (Or.inl h0)
  · rintro x ((hx | hx) | hx)
    · exact fun hxL => hcr x hxL hx
    · exact hRL x hx
    · exact hWL x (ContainsPath.mem_right hx)
  · rintro x ((hx | hx) | hx) y hyA hxy
    · -- `x` is reachable from `a` in `O ∪ {a}`
      rcases ContainsPath.mem_right hx with hxO | hxa
      · rcases hA y hyA with hy | hy | hy | hy
        · exact Or.inl (Or.inl (ContainsPath.trans hx
            (containsPath_of_adj (Or.inl hxO) (Or.inl hy) hxy)))
        · exact Or.inl (Or.inr hy)
        · exfalso
          by_cases hyg : y = g
          · subst hyg
            exact hkey (ContainsPath.trans (ContainsPath.mono hsub hx)
              (containsPath_of_adj (Or.inl hxO) (Or.inr (Set.mem_insert_of_mem _ rfl)) hxy))
          · exact hO x hxO (hint y x (hG2 y hy hyg) (adj_comm.mp hxy))
        · exact absurd (hint y x (hWint y hy) (adj_comm.mp hxy)) (hO x hxO)
      · rw [Set.mem_singleton_iff] at hxa
        subst hxa
        rcases hA y hyA with hy | hy | hy | hy
        · exact Or.inl (Or.inl (containsPath_of_adj haO (Or.inl hy) hxy))
        · exact Or.inl (Or.inr hy)
        · exact absurd hxy (hRG _ haR y hy)
        · exact Or.inr (hRW _ haR y hy hxy)
    · -- `x ∈ R`
      rcases hA y hyA with hy | hy | hy | hy
      · by_cases hxa : x = a
        · subst hxa
          exact Or.inl (Or.inl (containsPath_of_adj haO (Or.inl hy) hxy))
        · exact absurd (hint x y (hR2 x hx hxa) hxy) (hO y hy)
      · exact Or.inl (Or.inr hy)
      · exact absurd hxy (hRG x hx y hy)
      · exact Or.inr (hRW x hx y hy hxy)
    · -- `x` is in the component of `tR` in `ω_g + c`
      have hxW : x ∈ W := ContainsPath.mem_right hx
      rcases hA y hyA with hy | hy | hy | hy
      · exact absurd (hint x y (hWint x hxW) hxy) (hO y hy)
      · exact Or.inl (Or.inr hy)
      · exact absurd (ContainsPath.trans hx (hWG x hxW y hy hxy)) hW2
      · exact Or.inr (ContainsPath.trans hx (containsPath_of_adj hxW hy hxy))

/-- **Step 4** of Theorem 2.10 (a crossing with activation), in abstract form: follow `P` to `a`,
the red set to its terminal, the activated gadget `W` to the green terminal, the green set to `g`,
and `P` to its end. -/
private lemma design_crosses {L : ℕ} {A O R G W : Set (Site d)} {a g tR tG z : Site d}
    (hz : z ∈ sphere (0 : Site d) L)
    (hpre : ContainsPath (O ∪ {a}) 0 a) (hsuf : ContainsPath (O ∪ {g}) g z)
    (hR : SiteConnected R) (haR : a ∈ R) (htR : tR ∈ R)
    (hG : SiteConnected G) (hgG : g ∈ G) (htG : tG ∈ G)
    (hW : ContainsPath W tR tG)
    (hOA : O ⊆ A) (hRA : R ⊆ A) (hGA : G ⊆ A) (hWA : W ⊆ A) : Crosses L A := by
  refine ⟨z, hz, ?_⟩
  have h1 : ContainsPath A 0 a :=
    hpre.mono (Set.union_subset hOA (Set.singleton_subset_iff.mpr (hRA haR)))
  have h2 : ContainsPath A a tR := (hR a haR tR htR).mono hRA
  have h3 : ContainsPath A tR tG := hW.mono hWA
  have h4 : ContainsPath A tG g := (hG tG htG g hgG).mono hGA
  have h5 : ContainsPath A g z :=
    hsuf.mono (Set.union_subset hOA (Set.singleton_subset_iff.mpr (hGA hgG)))
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

-- The hypothesis `0 ∉ Ω` belongs to the common setting; this proof does not need it.
set_option linter.unusedVariables false in
/-- **Theorem 2.10.** In the setting of Lemma 2.5 (with output `ω'`, `P` for the region `Ω`), let
`D = B_ρ(c)` be an admissible ball (`B_{ρ+1}(c) ⊆ Ω`, `|P ∩ D| ≥ 3`) with `ρ ≥ m + 1`, with ports
`a` (first site of `P` in `D`) and `g` (last site), and let `R, G` satisfy (D1)–(D4). Put
`ω'' = (ω' \ D) ∪ (R ∪ G ∪ (ω_g + c))`. Then `c` is s-pivotal for `R_L` in `(ω'', α)`; moreover `ω''`
agrees with `ω` outside `Ω`, and `c ∈ Ω`. -/
theorem design_spivotal (E0 : Set (Site d) → Set (Site d)) (rE : ℕ) (hE : HasRange E0 rE)
    (m : ℕ) (ωg : Set (Site d)) (hg : IsGadget E0 rE m ωg)
    (L : ℕ) (ω α Ω : Set (Site d)) (v : Site d) (hΩ0 : (0 : Site d) ∉ Ω)
    (hΩL : ∀ x ∈ Ω, norm1 x < L) (hα : ∀ a ∈ α, ∀ x ∈ Ω, (rE : ℤ) < dist1 x a)
    (ω' : Set (Site d)) (P : List (Site d)) (hdel : DeletionOutput E0 L ω α Ω v ω' P)
    (c : Site d) (ρ : ℤ) (hρ : (m : ℤ) + 1 ≤ ρ) (hadm : ball c (ρ + 1) ⊆ Ω)
    (h3 : 3 ≤ countIn P (ball c ρ)) (a g : Site d) (ha : IsFirstIn P (ball c ρ) a)
    (hg' : IsLastIn P (ball c ρ) g) (R G : Set (Site d)) (hRG : IsDesignRG c ρ m a g R G) :
    SPivotal E0 L ((ω' \ ball c ρ) ∪ (R ∪ G ∪ translate ωg c)) α c ∧
      (∀ x, x ∉ Ω → (x ∈ (ω' \ ball c ρ) ∪ (R ∪ G ∪ translate ωg c) ↔ x ∈ ω)) ∧ c ∈ Ω := by
  obtain ⟨hRD, hGD, haR, hgG, hRc, hGc, hR2, hG2, hD3, hD4⟩ := hRG
  obtain ⟨hmE, hgB, hgS, hgno, hgyes⟩ := hg
  -- geometry of `D = B_ρ(c)` and of the translated gadget `W = ω_g + c`
  have hDΩ : ball c ρ ⊆ Ω := fun x hx => hadm (ball_mono (by omega) hx)
  have hcΩ : c ∈ Ω := hadm (by simp only [mem_ball, dist1_self]; omega)
  have hDL : ∀ x ∈ ball c ρ, x ∉ sphere (0 : Site d) L := by
    intro x hx hxL
    have h1 := hΩL x (hDΩ hx)
    simp only [mem_sphere, dist1_zero_right] at hxL
    omega
  have hme1 : (m : ℤ) • (e1 : Site d) ∈ ωg ∩ sphere 0 m := by
    rw [hgS]
    exact Or.inl rfl
  have hme1' : -((m : ℤ) • (e1 : Site d)) ∈ ωg ∩ sphere 0 m := by
    rw [hgS]
    exact Or.inr rfl
  have hnorm : norm1 ((m : ℤ) • (e1 : Site d)) = m := by
    have h := hme1.2
    simp only [mem_sphere, dist1_zero_right] at h
    exact h
  have hdp : dist1 (c + (m : ℤ) • e1) c = m := by
    unfold dist1
    rw [add_sub_cancel_left]
    exact hnorm
  have hdm : dist1 (c - (m : ℤ) • e1) c = m := by
    unfold dist1
    rw [sub_sub_cancel_left, norm1_neg]
    exact hnorm
  have hWm : translate ωg c ⊆ ball c m := by
    intro x hx
    rw [mem_translate] at hx
    have h := hgB hx
    simp only [mem_ball, dist1_zero_right] at h
    exact h
  have hWD : translate ωg c ⊆ ball c ρ := hWm.trans (ball_mono (by omega))
  have htpW : c + (m : ℤ) • e1 ∈ translate ωg c := by
    rw [mem_translate, add_sub_cancel_left]
    exact hme1.1
  have htmW : c - (m : ℤ) • e1 ∈ translate ωg c := by
    rw [mem_translate, sub_sub_cancel_left]
    exact hme1'.1
  have hWS : ∀ y ∈ translate ωg c, dist1 y c = m →
      y = c + (m : ℤ) • e1 ∨ y = c - (m : ℤ) • e1 := by
    intro y hy hym
    rw [mem_translate] at hy
    have h : y - c ∈ ωg ∩ sphere 0 m := ⟨hy, by
      simp only [mem_sphere, dist1_zero_right]
      exact hym⟩
    rw [hgS] at h
    rcases h with h | h
    · exact Or.inl (eq_add_of_sub_eq' h)
    · right
      rw [Set.mem_singleton_iff] at h
      rw [eq_add_of_sub_eq' h, sub_eq_add_neg]
  have hgno' : ¬ ContainsPath (translate ωg c) (c - (m : ℤ) • e1) (c + (m : ℤ) • e1) := by
    have h := containsPath_translate (A := ωg) (x := -((m : ℤ) • e1)) (y := (m : ℤ) • e1) c
    rw [show -((m : ℤ) • (e1 : Site d)) + c = c - (m : ℤ) • e1 by abel,
      show (m : ℤ) • (e1 : Site d) + c = c + (m : ℤ) • e1 by abel] at h
    rw [h]
    exact hgno
  have hgyes' : ContainsPath (translate ωg c ∪ translate (E0 ωg) c) (c - (m : ℤ) • e1)
      (c + (m : ℤ) • e1) := by
    have h := containsPath_translate (A := ωg ∪ E0 ωg) (x := -((m : ℤ) • e1))
      (y := (m : ℤ) • e1) c
    rw [show -((m : ℤ) • (e1 : Site d)) + c = c - (m : ℤ) • e1 by abel,
      show (m : ℤ) • (e1 : Site d) + c = c + (m : ℤ) • e1 by abel] at h
    have htu : translate (ωg ∪ E0 ωg) c = translate ωg c ∪ translate (E0 ωg) c :=
      Set.image_union _ _ _
    rw [← htu, h]
    exact hgyes
  -- the red and green sets meet `B_m(c)` only on `S_m(c)`
  have hRm : ∀ x ∈ R, x ∈ ball c m → dist1 x c = m := by
    intro x hx hxm
    have hx' : x ∈ R ∩ ball c m := ⟨hx, hxm⟩
    rcases hD3 with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1, Set.mem_singleton_iff] at hx'
      rw [hx']
      exact hdp
    · rw [h1, Set.mem_singleton_iff] at hx'
      rw [hx']
      exact hdm
  have hGm : ∀ x ∈ G, x ∈ ball c m → dist1 x c = m := by
    intro x hx hxm
    have hx' : x ∈ G ∩ ball c m := ⟨hx, hxm⟩
    rcases hD3 with ⟨-, h1⟩ | ⟨-, h1⟩
    · rw [h1, Set.mem_singleton_iff] at hx'
      rw [hx']
      exact hdm
    · rw [h1, Set.mem_singleton_iff] at hx'
      rw [hx']
      exact hdp
  -- `ω''` agrees with `ω` outside `Ω`
  have hagree : ∀ x, x ∉ Ω →
      (x ∈ (ω' \ ball c ρ) ∪ (R ∪ G ∪ translate ωg c) ↔ x ∈ ω) := by
    intro x hx
    have hxD : x ∉ ball c ρ := fun h => hx (hDΩ h)
    rw [← hdel.agree x hx]
    constructor
    · rintro (⟨h, -⟩ | ((h | h) | h))
      · exact h
      · exact absurd (hRD h) hxD
      · exact absurd (hGD h) hxD
      · exact absurd (hWD h) hxD
    · intro h
      exact Or.inl ⟨h, hxD⟩
  refine ⟨?_, hagree, hcΩ⟩
  -- Step 1: the enhanced configurations
  obtain ⟨Y, hYΩ, hloc⟩ := locality E0 rE hE ω α Ω hα
  have hE' : enhanced E0 ω' α = ω' ∪ Y := (hloc ω' hdel.agree).1
  obtain ⟨hA, hA'⟩ := hloc _ hagree
  obtain ⟨hcα, hA'eq⟩ := hA' c hcΩ
  have hYD : ∀ y ∈ Y, y ∉ ball c ρ := fun y hy hyD => Set.disjoint_left.mp hYΩ hy (hDΩ hyD)
  -- the enhancement at `c` sees only the gadget
  have hE0 : E0 (translate ((ω' \ ball c ρ) ∪ (R ∪ G ∪ translate ωg c)) (-c)) = E0 ωg := by
    have key : ∀ y ∈ ball (0 : Site d) rE,
        (y + c ∈ (ω' \ ball c ρ) ∪ (R ∪ G ∪ translate ωg c) ↔ y ∈ ωg) := by
      intro y hyB
      have hyc : dist1 (y + c) c = dist1 y 0 := by
        have h := dist1_add_right y 0 c
        rwa [zero_add] at h
      have hyD : dist1 (y + c) c ≤ rE := by
        rw [hyc]
        exact hyB
      constructor
      · rintro (⟨-, h⟩ | ((h | h) | h))
        · exact absurd (by simp only [mem_ball]; omega) h
        · have h' := hRm _ h (by simp only [mem_ball]; omega)
          omega
        · have h' := hGm _ h (by simp only [mem_ball]; omega)
          omega
        · rw [mem_translate, add_sub_cancel_right] at h
          exact h
      · intro h
        right
        right
        rw [mem_translate, add_sub_cancel_right]
        exact h
    apply hE.1
    ext y
    rw [Set.mem_inter_iff, Set.mem_inter_iff, mem_translate, sub_neg_eq_add]
    constructor
    · rintro ⟨hy, hyB⟩
      exact ⟨(key y hyB).mp hy, hyB⟩
    · rintro ⟨hy, hyB⟩
      exact ⟨(key y hyB).mpr hy, hyB⟩
  -- the configuration outside `D`
  obtain ⟨z, hzL, hpre, hsuf, hFstar⟩ := ports_class_property hdel hDΩ h3 ha hg'
  have hsubag : (enhanced E0 ω' α \ ball c ρ) ∪ {a} ⊆ (enhanced E0 ω' α \ ball c ρ) ∪ {a, g} :=
    Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr (Set.mem_insert a {g}))
  have hsubgg : (enhanced E0 ω' α \ ball c ρ) ∪ {g} ⊆ (enhanced E0 ω' α \ ball c ρ) ∪ {a, g} :=
    Set.union_subset_union_right _
      (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem a (Set.mem_singleton g)))
  have hkey : ¬ ContainsPath ((enhanced E0 ω' α \ ball c ρ) ∪ {a, g}) a g := fun h =>
    hFstar ⟨z, hzL, ((hpre.mono hsubag).trans h).trans (hsuf.mono hsubgg)⟩
  have hcr : ∀ y ∈ sphere (0 : Site d) L,
      ¬ ContainsPath ((enhanced E0 ω' α \ ball c ρ) ∪ {a}) a y := fun y hy h =>
    hFstar ⟨y, hy, (hpre.trans h).mono hsubag⟩
  -- membership in the enhanced configurations
  have hAmem : ∀ y ∈ enhanced E0 ((ω' \ ball c ρ) ∪ (R ∪ G ∪ translate ωg c)) α,
      y ∈ enhanced E0 ω' α \ ball c ρ ∨ y ∈ R ∨ y ∈ G ∨ y ∈ translate ωg c := by
    intro y hy
    rw [hA] at hy
    rcases hy with ((⟨hy1, hy2⟩ | ((hy | hy) | hy)) | hy)
    · left
      exact ⟨by rw [hE']; exact Or.inl hy1, hy2⟩
    · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr (Or.inl hy))
    · exact Or.inr (Or.inr (Or.inr hy))
    · left
      exact ⟨by rw [hE']; exact Or.inr hy, hYD y hy⟩
  have hOA' : enhanced E0 ω' α \ ball c ρ ⊆
      enhanced E0 ((ω' \ ball c ρ) ∪ (R ∪ G ∪ translate ωg c)) (insert c α) := by
    rintro y ⟨hy, hyD⟩
    rw [hE'] at hy
    rw [hA'eq]
    rcases hy with hy | hy
    · exact Or.inl (Or.inl (Or.inl ⟨hy, hyD⟩))
    · exact Or.inl (Or.inr hy)
  have hω''A' : (ω' \ ball c ρ) ∪ (R ∪ G ∪ translate ωg c) ⊆
      enhanced E0 ((ω' \ ball c ρ) ∪ (R ∪ G ∪ translate ωg c)) (insert c α) := by
    intro y hy
    rw [hA'eq]
    exact Or.inl (Or.inl hy)
  have hXA' : translate (E0 ωg) c ⊆
      enhanced E0 ((ω' \ ball c ρ) ∪ (R ∪ G ∪ translate ωg c)) (insert c α) := by
    intro y hy
    rw [hA'eq, hE0]
    exact Or.inr hy
  have hRA' : R ⊆ enhanced E0 ((ω' \ ball c ρ) ∪ (R ∪ G ∪ translate ωg c)) (insert c α) :=
    fun y hy => hω''A' (Or.inr (Or.inl (Or.inl hy)))
  have hGA' : G ⊆ enhanced E0 ((ω' \ ball c ρ) ∪ (R ∪ G ∪ translate ωg c)) (insert c α) :=
    fun y hy => hω''A' (Or.inr (Or.inl (Or.inr hy)))
  have hWA' : translate ωg c ∪ translate (E0 ωg) c ⊆
      enhanced E0 ((ω' \ ball c ρ) ∪ (R ∪ G ∪ translate ωg c)) (insert c α) :=
    Set.union_subset (fun y hy => hω''A' (Or.inr (Or.inr hy))) hXA'
  -- Steps 3 and 4, for either orientation of the gadget terminals
  have hmain : ∀ tR tG : Site d, R ∩ ball c m = {tR} → G ∩ ball c m = {tG} →
      tR ∈ translate ωg c → tG ∈ translate ωg c →
      (∀ y ∈ translate ωg c, dist1 y c = m → y = tR ∨ y = tG) →
      ¬ ContainsPath (translate ωg c) tR tG →
      ContainsPath (translate ωg c ∪ translate (E0 ωg) c) tR tG →
      SPivotal E0 L ((ω' \ ball c ρ) ∪ (R ∪ G ∪ translate ωg c)) α c := by
    intro tR tG hR3 hG3 htRW htGW hWS' hW2 hWX
    have htR : tR ∈ R := by
      have h : tR ∈ R ∩ ball c m := by rw [hR3]; exact Set.mem_singleton tR
      exact h.1
    have htG : tG ∈ G := by
      have h : tG ∈ G ∩ ball c m := by rw [hG3]; exact Set.mem_singleton tG
      exact h.1
    have hR3' : ∀ x ∈ R, x ∈ ball c m → x = tR := by
      intro x hx hxm
      have h : x ∈ R ∩ ball c m := ⟨hx, hxm⟩
      rw [hR3] at h
      exact h
    have hG3' : ∀ x ∈ G, x ∈ ball c m → x = tG := by
      intro x hx hxm
      have h : x ∈ G ∩ ball c m := ⟨hx, hxm⟩
      rw [hG3] at h
      exact h
    refine ⟨?_, ?_⟩
    · exact design_crosses hzL hpre hsuf hRc haR htR hGc hgG htG hWX hOA' hRA' hGA' hWA'
    · rw [Set.sdiff_singleton_eq_self hcα]
      exact design_not_crosses (c := c) (ρ := ρ) (m := m) (by omega) hAmem
        (fun y hy => hy.2) hWm haR hR2 hG2 htR htG htRW htGW hR3' hG3' hWS' hW2 hD4 hkey hcr
        hpre.symm (fun x hx => hDL x (hRD hx)) (fun x hx => hDL x (hWD hx))
  rcases hD3 with ⟨hR3, hG3⟩ | ⟨hR3, hG3⟩
  · exact hmain _ _ hR3 hG3 htpW htmW hWS (fun h => hgno' h.symm) hgyes'.symm
  · exact hmain _ _ hR3 hG3 htmW htpW (fun y hy hym => (hWS y hy hym).symm) hgno' hgyes'

end BBR
