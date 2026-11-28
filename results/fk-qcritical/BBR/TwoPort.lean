import BBR.Lemma31
import BBR.Escape

/-!
# Corollary 3.3 (two-port theorem)

For centre `0`, Theorem 3.2 moves the two ports inward by `k ≤ 3` layers to a separated pair
`a', g'` of `S_{r-k}`, and Lemma 3.1 joins `a'` and `g'` to the two terminals `±m e_1`. The red set
consists of the sites of the escape walk from `a` and of the walk of Lemma 3.1 from `a'`, the green
set likewise. A general centre is reduced to centre `0` by translation.
-/

namespace BBR

variable {d : ℕ}

/-- **Corollary 3.3** for centre `0`. -/
private theorem two_port_zero (hd : 2 ≤ d) (m r : ℤ) (hm : 1 ≤ m) (hr1 : 2 * (d : ℤ) + 1 ≤ r)
    (hr2 : m + 13 ≤ r) (hr3 : 20 ≤ r) (a g : Site d) (ha : norm1 a = r) (hg : norm1 g = r)
    (hag : a ≠ g) (hnc : ¬ IsCornerPair 0 r a g) :
    ∃ R G : Set (Site d), IsDesignRG 0 r m a g R G := by
  obtain ⟨k, γa, γg, a', g', hk0, hk3, hwa, hwg, hha, hla, hhg, hlg, ha', hg', hEa, hEg, hLa, hLg,
    hE2, hE3⟩ := escape hd r hr1 hr3 a g ha hg hag hnc
  obtain ⟨Pa, Pg, hwPa, hwPg, hhPa, hhPg, hends, hBa, hBg, hma, hmg, hD⟩ :=
    lemma_3_1 hd m (r - k) hm (by omega) a' g' ha' hg' hE3
  have haγ : a ∈ γa := List.mem_of_head? hha
  have hgγ : g ∈ γg := List.mem_of_head? hhg
  have ha'γ : a' ∈ γa := List.mem_of_getLast? hla
  have hg'γ : g' ∈ γg := List.mem_of_getLast? hlg
  have ha'P : a' ∈ Pa := List.mem_of_head? hhPa
  have hg'P : g' ∈ Pg := List.mem_of_head? hhPg
  -- The escape walks lie in the layers `r - k, …, r`.
  have hγa : ∀ x ∈ γa, r - k ≤ norm1 x ∧ norm1 x ≤ r := by
    intro x hx
    by_cases hxa : x = a
    · rw [hxa]; omega
    · have := hEa x hx hxa; omega
  have hγg : ∀ x ∈ γg, r - k ≤ norm1 x ∧ norm1 x ≤ r := by
    intro x hx
    by_cases hxg : x = g
    · rw [hxg]; omega
    · have := hEg x hx hxg; omega
  -- Their sites other than `a'`, `g'` lie in the layers `r - k + 1, …, r`.
  have hγa' : ∀ x ∈ γa, x ≠ a' → r - k + 1 ≤ norm1 x := by
    intro x hx hxa'
    have h1 := (hγa x hx).1
    have h2 : norm1 x ≠ r - k := fun h => hxa' (hLa x hx h)
    omega
  have hγg' : ∀ x ∈ γg, x ≠ g' → r - k + 1 ≤ norm1 x := by
    intro x hx hxg'
    have h1 := (hγg x hx).1
    have h2 : norm1 x ≠ r - k := fun h => hxg' (hLg x hx h)
    omega
  -- The walks of Lemma 3.1 lie in `B_{r-k}`.
  have hPa : ∀ x ∈ Pa, norm1 x ≤ r - k := by
    intro x hx
    by_cases hxa : x = a'
    · rw [hxa]; omega
    · have := hBa x hx hxa; omega
  have hPg : ∀ x ∈ Pg, norm1 x ≤ r - k := by
    intro x hx
    by_cases hxg : x = g'
    · rw [hxg]; omega
    · have := hBg x hx hxg; omega
  -- Sites in layers differing by at least `2` are neither equal nor adjacent.
  have hfar : ∀ x y : Site d, norm1 y + 2 ≤ norm1 x → x ≠ y ∧ ¬ Adj x y := by
    intro x y hxy
    refine ⟨fun h => by rw [h] at hxy; omega, fun h => ?_⟩
    have := adj_layer h 0
    rw [dist1_zero_right, dist1_zero_right] at this
    omega
  -- A mixed contact: a site of `γa` and a site of the other walk of Lemma 3.1.
  have hmix : ∀ (γ P γ' P' : List (Site d)) (b b' : Site d),
      b ∈ P → b' ∈ γ' → (∀ x ∈ γ, x ≠ b → r - k + 1 ≤ norm1 x) →
      (∀ y ∈ P', y ≠ b' → norm1 y ≤ r - k - 1) →
      (∀ x ∈ γ, ∀ y ∈ γ', x ≠ y ∧ ¬ Adj x y) → (∀ x ∈ P, ∀ y ∈ P', x ≠ y ∧ ¬ Adj x y) →
      ∀ x ∈ γ, ∀ y ∈ P', x ≠ y ∧ ¬ Adj x y := by
    intro γ P γ' P' b b' hbP hb'γ' hγ hP' hγγ hPP x hx y hy
    by_cases hxb : x = b
    · rw [hxb]; exact hPP b hbP y hy
    by_cases hyb : y = b'
    · rw [hyb]; exact hγγ x hx b' hb'γ'
    exact hfar x y (by have := hγ x hx hxb; have := hP' y hy hyb; omega)
  have hme : norm1 (m • (e1 : Site d)) = m := by
    rw [norm1_smul_e1 (by omega)]; exact abs_of_pos (by omega)
  -- Inside `B_m`, the red and green sets meet only the end sites of the walks of Lemma 3.1.
  have hRm : ∀ x, x ∈ γa ∨ x ∈ Pa → norm1 x ≤ m → Pa.getLast? = some x := by
    rintro x (hx | hx) hxm
    · have := hγa x hx; omega
    · exact hma x hx hxm
  have hGm : ∀ x, x ∈ γg ∨ x ∈ Pg → norm1 x ≤ m → Pg.getLast? = some x := by
    rintro x (hx | hx) hxm
    · have := hγg x hx; omega
    · exact hmg x hx hxm
  have hset : ∀ (γ P : List (Site d)) (e : Site d), norm1 e = m →
      (∀ x, x ∈ γ ∨ x ∈ P → norm1 x ≤ m → P.getLast? = some x) → P.getLast? = some e →
      ({x | x ∈ γ} ∪ {x | x ∈ P} : Set (Site d)) ∩ ball 0 m = {e} := by
    intro γ P e he hγP hPe
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, mem_ball, dist1_zero_right,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hxm⟩
      have := hγP x hx hxm
      rw [hPe] at this
      exact (Option.some.inj this).symm
    · rintro rfl
      exact ⟨Or.inr (List.mem_of_getLast? hPe), he.le⟩
  refine ⟨{x | x ∈ γa} ∪ {x | x ∈ Pa}, {x | x ∈ γg} ∪ {x | x ∈ Pg}, ?_, ?_, Or.inl haγ,
    Or.inl hgγ, (hwa.siteConnected).union hwPa.siteConnected ⟨a', ha'γ, ha'P⟩,
    (hwg.siteConnected).union hwPg.siteConnected ⟨g', hg'γ, hg'P⟩, ?_, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · simp only [mem_ball, dist1_zero_right]; exact (hγa x hx).2
    · simp only [mem_ball, dist1_zero_right]; have := hPa x hx; omega
  · rintro x (hx | hx)
    · simp only [mem_ball, dist1_zero_right]; exact (hγg x hx).2
    · simp only [mem_ball, dist1_zero_right]; have := hPg x hx; omega
  · rintro x (hx | hx) hxa
    · simp only [mem_ball, dist1_zero_right]; exact (hEa x hx hxa).2
    · simp only [mem_ball, dist1_zero_right]
      by_cases hxa' : x = a'
      · rw [hxa'] at hxa ⊢; exact (hEa a' ha'γ hxa).2
      · have := hBa x hx hxa'; omega
  · rintro x (hx | hx) hxg
    · simp only [mem_ball, dist1_zero_right]; exact (hEg x hx hxg).2
    · simp only [mem_ball, dist1_zero_right]
      by_cases hxg' : x = g'
      · rw [hxg'] at hxg ⊢; exact (hEg g' hg'γ hxg).2
      · have := hBg x hx hxg'; omega
  · have hme' : norm1 (-(m • (e1 : Site d))) = m := by rw [norm1_neg, hme]
    rw [zero_add, zero_sub]
    rcases hends with ⟨hea, heg⟩ | ⟨hea, heg⟩
    · exact Or.inl ⟨hset γa Pa _ hme hRm hea, hset γg Pg _ hme' hGm heg⟩
    · exact Or.inr ⟨hset γa Pa _ hme' hRm hea, hset γg Pg _ hme hGm heg⟩
  · rintro x (hx | hx) y (hy | hy)
    · exact hE2 x hx y hy
    · exact hmix γa Pa γg Pg a' g' ha'P hg'γ hγa' (fun y hy hyg => hBg y hy hyg) hE2 hD x hx y hy
    · have := hmix γg Pg γa Pa g' a' hg'P ha'γ hγg' (fun y hy hya => hBa y hy hya)
        (fun x hx y hy => ⟨(hE2 y hy x hx).1.symm, fun h => (hE2 y hy x hx).2 (adj_comm.mp h)⟩)
        (fun x hx y hy => ⟨(hD y hy x hx).1.symm, fun h => (hD y hy x hx).2 (adj_comm.mp h)⟩)
        y hy x hx
      exact ⟨this.1.symm, fun h => this.2 (adj_comm.mp h)⟩
    · exact hD x hx y hy

/-- Translating by `c` turns a corner pair of `S_r(0)` into a corner pair of `S_r(c)`. -/
private theorem isCornerPair_of_sub {c : Site d} {r : ℤ} {a g : Site d}
    (h : IsCornerPair 0 r (a - c) (g - c)) : IsCornerPair c r a g := by
  obtain ⟨π, δ, hπ, hδ, horth, h⟩ := h
  refine ⟨π, δ, hπ, hδ, horth, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [zero_add, sub_eq_iff_eq_add] at h1 h2
    exact ⟨by rw [h1, add_comm], by rw [h2]; abel⟩
  · right
    rw [zero_add, sub_eq_iff_eq_add] at h1 h2
    exact ⟨by rw [h1, add_comm], by rw [h2]; abel⟩

/-- A design for centre `0` and the ports `a - c`, `g - c`, translated by `c`, is a design for
centre `c` and the ports `a`, `g`. -/
private theorem isDesignRG_translate {c : Site d} {r m : ℤ} {a g : Site d} {R G : Set (Site d)}
    (h : IsDesignRG 0 r m (a - c) (g - c) R G) :
    IsDesignRG c r m a g (translate R c) (translate G c) := by
  obtain ⟨hR, hG, haR, hgG, hRc, hGc, hR1, hG1, hD3, hD4⟩ := h
  have hball : ∀ (x : Site d) (ρ : ℤ), x - c ∈ ball 0 ρ ↔ x ∈ ball c ρ := by
    intro x ρ
    simp only [mem_ball, dist1_zero_right]
    rfl
  have hconn : ∀ A : Set (Site d), SiteConnected A → SiteConnected (translate A c) := by
    intro A hA x hx y hy
    rw [mem_translate] at hx hy
    have := (containsPath_translate c).mpr (hA _ hx _ hy)
    rwa [sub_add_cancel, sub_add_cancel] at this
  have hinter : ∀ (A : Set (Site d)) (e : Site d), A ∩ ball 0 m = {e} →
      translate A c ∩ ball c m = {c + e} := by
    intro A e hA
    ext x
    have := congrArg (x - c ∈ ·) hA
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, eq_iff_iff] at this
    rw [Set.mem_inter_iff, mem_translate, ← hball, this, Set.mem_singleton_iff,
      sub_eq_iff_eq_add, add_comm]
  refine ⟨fun x hx => (hball x r).mp (hR (mem_translate.mp hx)),
    fun x hx => (hball x r).mp (hG (mem_translate.mp hx)),
    mem_translate.mpr haR, mem_translate.mpr hgG, hconn R hRc, hconn G hGc, ?_, ?_, ?_, ?_⟩
  · intro x hx hxa
    rw [mem_translate] at hx
    exact (hball x (r - 1)).mp (hR1 _ hx fun h => hxa (sub_left_injective h))
  · intro x hx hxg
    rw [mem_translate] at hx
    exact (hball x (r - 1)).mp (hG1 _ hx fun h => hxg (sub_left_injective h))
  · have hp : c + (0 + m • e1) = c + m • e1 := by rw [zero_add]
    have hs : c + (0 - m • e1) = c - m • e1 := by rw [zero_sub, sub_eq_add_neg]
    rcases hD3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [← hp]; exact hinter R _ h1, by rw [← hs]; exact hinter G _ h2⟩
    · exact Or.inr ⟨by rw [← hs]; exact hinter R _ h1, by rw [← hp]; exact hinter G _ h2⟩
  · intro x hx y hy
    rw [mem_translate] at hx hy
    obtain ⟨hne, hadj⟩ := hD4 _ hx _ hy
    refine ⟨fun h => hne (by rw [h]), fun h => hadj ?_⟩
    rwa [← adj_add_right (x - c) (y - c) c, sub_add_cancel, sub_add_cancel]

/-- **Corollary 3.3 (two-port theorem).** Let `d ≥ 2`, `m ≥ 1`, `r ≥ max(2d+1, m+13, 20)` and
`c ∈ ℤ^d`, and let `a ≠ g` be sites of `S_r(c)` that do not form a corner pair. Then there are sets
`R, G ⊆ B_r(c)` satisfying (D1)–(D4) of Definition 2.9 for `D = B_r(c)`. -/
theorem two_port (hd : 2 ≤ d) (m r : ℤ) (hm : 1 ≤ m) (hr1 : 2 * (d : ℤ) + 1 ≤ r)
    (hr2 : m + 13 ≤ r) (hr3 : 20 ≤ r) (c a g : Site d) (ha : a ∈ sphere c r) (hg : g ∈ sphere c r)
    (hag : a ≠ g) (hnc : ¬ IsCornerPair c r a g) :
    ∃ R G : Set (Site d), IsDesignRG c r m a g R G := by
  obtain ⟨R, G, h⟩ := two_port_zero hd m r hm hr1 hr2 hr3 (a - c) (g - c) ha hg
    (fun h => hag (sub_left_injective h)) (fun h => hnc (isCornerPair_of_sub h))
  exact ⟨translate R c, translate G c, isDesignRG_translate h⟩

end BBR
