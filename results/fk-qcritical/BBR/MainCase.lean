import BBR.TwoPort
import BBR.Design

/-!
# Proposition 2.12 (the main case)

Deletion step, Corner Lemma, two-port theorem and Theorem 2.10 combined for a site far from `0` and `S_L`.
-/

namespace BBR

variable {d : ℕ}

/-- Sites of `B_r(c)` have norm at most `|c| + r`. -/
private lemma mainCase_norm1_le_of_mem_ball {x c : Site d} {r : ℤ} (hx : x ∈ ball c r) :
    norm1 x ≤ norm1 c + r := by
  have h1 := abs_norm1_sub_le_dist1 x c
  have h2 : dist1 x c ≤ r := hx
  rw [abs_le] at h1
  linarith [h1.2]

/-- The first site of a walk in a ball lies on the sphere, if the walk starts outside the ball. -/
private lemma mainCase_first_mem_sphere {P : List (Site d)} (hP : IsWalk P) {c : Site d} {r : ℤ}
    {a : Site d} (ha : IsFirstIn P (ball c r) a) (h0 : ∀ x ∈ P.head?, x ∉ ball c r) :
    a ∈ sphere c r := by
  obtain ⟨i, hi, hPi, haD, hbefore⟩ := ha
  cases i with
  | zero =>
    exfalso
    refine h0 a ?_ haD
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi, hPi]
    rfl
  | succ j =>
    have hadj : Adj P[j] P[j + 1] := hP.2.getElem j hi
    have hj : P[j] ∉ ball c r := hbefore j (Nat.lt_succ_self j)
    have hl := adj_layer hadj c
    rw [hPi] at hl
    simp only [mem_ball, not_le] at hj haD
    simp only [mem_sphere]
    rcases hl with h | h <;> omega

/-- The last site of a walk in a ball lies on the sphere, if the walk ends outside the ball. -/
private lemma mainCase_last_mem_sphere {P : List (Site d)} (hP : IsWalk P) {c : Site d} {r : ℤ}
    {g : Site d} (hg : IsLastIn P (ball c r) g) (h0 : ∀ x ∈ P.getLast?, x ∉ ball c r) :
    g ∈ sphere c r := by
  obtain ⟨i, hi, hPi, hgD, hafter⟩ := hg
  by_cases hlast : i + 1 < P.length
  · have hadj : Adj P[i] P[i + 1] := hP.2.getElem i hlast
    have hj : P[i + 1] ∉ ball c r := hafter (i + 1) hlast (Nat.lt_succ_self i)
    have hl := adj_layer hadj c
    rw [hPi] at hl
    simp only [mem_ball, not_le] at hj hgD
    simp only [mem_sphere]
    rcases hl with h | h <;> omega
  · exfalso
    have hi' : i = P.length - 1 := by omega
    refine h0 g ?_ hgD
    rw [List.getLast?_eq_getElem?, ← hi', List.getElem?_eq_getElem hi, hPi]
    rfl

/-- The first and the last site of a path in a set meeting the path in at least three sites
are distinct. -/
private lemma mainCase_first_ne_last {P : List (Site d)} (hP : P.Nodup) {D : Set (Site d)}
    {a g : Site d} (ha : IsFirstIn P D a) (hg : IsLastIn P D g) (h3 : 3 ≤ countIn P D) :
    a ≠ g := by
  rintro rfl
  obtain ⟨i, hi, hPi, -, hbefore⟩ := ha
  obtain ⟨k, hk, hPk, -, hafter⟩ := hg
  have hik : i = k := (hP.getElem_inj_iff).mp (hPi.trans hPk.symm)
  subst hik
  have hsub : {x | x ∈ P ∧ x ∈ D} ⊆ {a} := by
    rintro x ⟨hxP, hxD⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxP
    rcases lt_trichotomy j i with h | h | h
    · exact absurd hxD (hbefore j h)
    · subst h
      exact hPi
    · exact absurd hxD (hafter j hj h)
  have hcard := Set.ncard_le_ncard hsub (Set.finite_singleton a)
  rw [Set.ncard_singleton] at hcard
  unfold countIn at h3
  omega

/-- **Proposition 2.12.** Assume `K` has the property of CL(d) for `ρ₀ = max(2d+1, m+13, 20)`
(and `K ≥ ρ₀ + 1`). Let `v` be p-pivotal for `R_L` in `(ω, α)` with `K + 10 < |v| < L - K - 10` and
`α ∩ B_{K + rE}(v) = ∅`. Then there are `ω''` agreeing with `ω` outside `B_K(v)` and `c ∈ B_K(v)`
that is s-pivotal for `R_L` in `(ω'', α)`. -/
theorem main_case (hd : 2 ≤ d) (E0 : Set (Site d) → Set (Site d)) (rE : ℕ) (hE : HasRange E0 rE)
    (m : ℕ) (ωg : Set (Site d)) (hg : IsGadget E0 rE m ωg) (K : ℕ)
    (hK : CLProperty d (max (2 * d + 1) (max (m + 13) 20)) K)
    (hKρ : max (2 * d + 1) (max (m + 13) 20) + 1 ≤ K)
    (L : ℕ) (ω α : Set (Site d)) (v : Site d) (hpiv : PPivotal E0 L ω α v)
    (hv1 : (K : ℤ) + 10 < norm1 v) (hv2 : norm1 v < (L : ℤ) - K - 10)
    (hα : α ∩ ball v ((K : ℤ) + rE) = ∅) :
    ∃ (ω'' : Set (Site d)) (c : Site d), (∀ x, x ∉ ball v K → (x ∈ ω'' ↔ x ∈ ω)) ∧
      c ∈ ball v K ∧ SPivotal E0 L ω'' α c := by
  -- (`K ≥ ρ₀ + 1` follows from the Corner Lemma property and is not needed here)
  have _hKρ := hKρ
  have hm : rE < m := hg.1
  -- the hypotheses of the deletion step for `Ω = B_K(v)`
  have hv0 : (0 : Site d) ∉ ball v (K : ℤ) := by
    intro h
    rw [mem_ball, dist1_comm, dist1_zero_right] at h
    omega
  have hL : ∀ x ∈ ball v (K : ℤ), norm1 x < L := by
    intro x hx
    have := mainCase_norm1_le_of_mem_ball hx
    omega
  have hαΩ : ∀ a ∈ α, ∀ x ∈ ball v (K : ℤ), (rE : ℤ) < dist1 x a := by
    intro a ha x hx
    have ha' : a ∉ ball v ((K : ℤ) + rE) := fun h => by
      have hmem : a ∈ α ∩ ball v ((K : ℤ) + rE) := ⟨ha, h⟩
      rw [hα] at hmem
      exact hmem
    rw [mem_ball, not_le] at ha'
    rw [mem_ball] at hx
    have htri := dist1_triangle a x v
    rw [dist1_comm a x] at htri
    linarith
  have hvΩ : v ∈ ball v (K : ℤ) := by
    rw [mem_ball, dist1_self]
    positivity
  obtain ⟨ω', P, hdel⟩ := deletion E0 rE hE L ω α v v K hvΩ hv0 hαΩ hpiv
  -- both ends of `P` lie outside `B_K(v)`
  have hhead : ∀ x ∈ P.head?, x ∉ ball v (K : ℤ) := by
    intro x hx
    rw [hdel.head, Option.mem_some_iff] at hx
    subst hx
    exact hv0
  obtain ⟨z, hz, hzL⟩ := hdel.last
  have hlast : ∀ x ∈ P.getLast?, x ∉ ball v (K : ℤ) := by
    intro x hx hxΩ
    rw [hz, Option.mem_some_iff] at hx
    subst hx
    have := hL _ hxΩ
    rw [mem_sphere, dist1_zero_right] at hzL
    omega
  -- the Corner Lemma gives a ball whose ports do not form a corner pair
  obtain ⟨c, ρ, hρ, hball, h3, a, g, ha, hg', hnc⟩ :=
    hK P v hdel.induced hdel.v_mem hhead hlast
  have hD : ball c (ρ : ℤ) ⊆ ball v (K : ℤ) := (ball_mono (by omega)).trans hball
  have haS : a ∈ sphere c (ρ : ℤ) :=
    mainCase_first_mem_sphere hdel.induced.1.1 ha (fun x hx h => hhead x hx (hD h))
  have hgS : g ∈ sphere c (ρ : ℤ) :=
    mainCase_last_mem_sphere hdel.induced.1.1 hg' (fun x hx h => hlast x hx (hD h))
  have hag : a ≠ g := mainCase_first_ne_last hdel.induced.1.2 ha hg' h3
  have hρ1 : 2 * d + 1 ≤ ρ := le_trans (le_max_left _ _) hρ
  have hρ2 : m + 13 ≤ ρ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hρ
  have hρ3 : 20 ≤ ρ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hρ
  -- an interior design (two-port theorem), and Theorem 2.10
  obtain ⟨Rs, Gs, hRG⟩ := two_port hd (m : ℤ) (ρ : ℤ) (by omega) (by omega) (by omega)
    (by omega) c a g haS hgS hag hnc
  obtain ⟨hsp, hagree, hcΩ⟩ := design_spivotal E0 rE hE m ωg hg L ω α (ball v (K : ℤ)) v hv0 hL
    hαΩ ω' P hdel c (ρ : ℤ) (by omega) hball h3 a g ha hg' Rs Gs hRG
  exact ⟨_, c, hagree, hcΩ, hsp⟩

end BBR
