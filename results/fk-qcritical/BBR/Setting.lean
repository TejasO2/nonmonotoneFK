import BBR.Defs

/-!
# Auxiliary definitions for intermediate statements

These definitions appear only in intermediate statements (not in the main theorems). They package
conclusions of lemmas of the paper that are used in more than one file.
-/

namespace BBR

variable {d : ℕ}

/-! ### §2.5: the conclusions of the deletion step -/

/-- The conclusions of Lemma 2.5 (deletion step) for a region `Ω` and the p-pivotal site `v`:
`ω'` agrees with `ω` outside `Ω`; `P = (p_0, …, p_n)` is an induced path with `p_0 = 0`,
`p_n ∈ S_L` and `|p_j| < L` for `j < n`; (1) `P ⊆ E(ω', α)` and `v ∈ P`;
(2) `E(ω', α) ∩ Ω = ω' ∩ Ω = P ∩ Ω`; (3) every path from `0` to `S_L` in `E(ω', α)` passes through
every site of `P ∩ Ω`. -/
structure DeletionOutput (E0 : Set (Site d) → Set (Site d)) (L : ℕ) (ω α Ω : Set (Site d))
    (v : Site d) (ω' : Set (Site d)) (P : List (Site d)) : Prop where
  agree : ∀ x, x ∉ Ω → (x ∈ ω' ↔ x ∈ ω)
  induced : IsInducedPath P
  head : P.head? = some 0
  last : ∃ z, P.getLast? = some z ∧ z ∈ sphere (0 : Site d) L
  lt_L : ∀ x ∈ P, P.getLast? ≠ some x → norm1 x < L
  sub : ∀ x ∈ P, x ∈ enhanced E0 ω' α
  v_mem : v ∈ P
  inter_enhanced : ∀ x ∈ Ω, (x ∈ enhanced E0 ω' α ↔ x ∈ P)
  inter_omega : ∀ x ∈ Ω, (x ∈ ω' ↔ x ∈ P)
  pivotal : ∀ x ∈ P, x ∈ Ω → ∀ (y : Site d) (Q : List (Site d)), y ∈ sphere (0 : Site d) L →
    IsPath Q → Q.head? = some 0 → Q.getLast? = some y → (∀ z ∈ Q, z ∈ enhanced E0 ω' α) → x ∈ Q

/-! ### §3.2: the escape theorem -/

/-- The common hypotheses of the cases of Theorem 3.2 (centre `0`): `d ≥ 2`, `r ≥ max(2d+1, 20)`,
`a ≠ g` on `S_r`, and `a, g` not separated in `S_r`. -/
structure EscapeSetup (d : ℕ) (r : ℤ) (a g : Site d) : Prop where
  hd : 2 ≤ d
  hr : 2 * (d : ℤ) + 1 ≤ r
  hr20 : 20 ≤ r
  ha : norm1 a = r
  hg : norm1 g = r
  hag : a ≠ g
  hns : ¬ Separated 0 r a g

/-- The conclusion of Theorem 3.2 (centre `0`): there are `k ∈ {0,1,2,3}` and walks `γa` from `a` to
`a'` and `γg` from `g` to `g'` such that
(E1) `a', g' ∈ S_{r-k}`, every site of `γa`, `γg` other than `a`, `g` lies in the layers
`r-k, …, r-1`, and layer `r-k` is met only by `a'` and `g'`;
(E2) no site of `γa` equals or is adjacent to a site of `γg`;
(E3) `a'` and `g'` are separated in `S_{r-k}`. -/
def EscapeConcl (r : ℤ) (a g : Site d) : Prop :=
  ∃ (k : ℤ) (γa γg : List (Site d)) (a' g' : Site d), 0 ≤ k ∧ k ≤ 3 ∧
    IsWalk γa ∧ IsWalk γg ∧ γa.head? = some a ∧ γa.getLast? = some a' ∧
    γg.head? = some g ∧ γg.getLast? = some g' ∧
    -- (E1)
    norm1 a' = r - k ∧ norm1 g' = r - k ∧
    (∀ x ∈ γa, x ≠ a → r - k ≤ norm1 x ∧ norm1 x ≤ r - 1) ∧
    (∀ x ∈ γg, x ≠ g → r - k ≤ norm1 x ∧ norm1 x ≤ r - 1) ∧
    (∀ x ∈ γa, norm1 x = r - k → x = a') ∧ (∀ x ∈ γg, norm1 x = r - k → x = g') ∧
    -- (E2)
    (∀ x ∈ γa, ∀ y ∈ γg, x ≠ y ∧ ¬ Adj x y) ∧
    -- (E3)
    Separated 0 (r - k) a' g'

/-! ### §2.3: ℓ∞ balls (used only in the proof of the gadget lemma) -/

/-- The ℓ∞ ball `B^∞_r(c)`. -/
def ballInf (c : Site d) (r : ℤ) : Set (Site d) := {x | ∀ i, |x i - c i| ≤ r}

/-- The ℓ∞ sphere `S^∞_r(c)`. -/
def sphereInf (c : Site d) (r : ℤ) : Set (Site d) :=
  {x | (∀ i, |x i - c i| ≤ r) ∧ ∃ i, |x i - c i| = r}

/-! ### §4: corner-paired balls for the order of a path -/

/-- `B_r(c)` is corner-paired for the order of `P` (first to last), with pole `π` and partner
offset `δ`: the first and last sites of `P` in `B_r(c)` are the apex `c + rπ` and the partner
`c + (r-1)π + δ`, in some order. -/
def CornerPairedWith (P : List (Site d)) (c : Site d) (r : ℤ) (π δ : Site d) : Prop :=
  IsUnitVec π ∧ IsUnitVec δ ∧ Orth π δ ∧
    ∃ a g : Site d, IsFirstIn P (ball c r) a ∧ IsLastIn P (ball c r) g ∧
      ((a = c + r • π ∧ g = c + (r - 1) • π + δ) ∨ (g = c + r • π ∧ a = c + (r - 1) • π + δ))

end BBR
