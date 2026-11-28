import BBRAG.Final
import BBRAG.PcPos

/-!
# Summary: Theorem 2.1 and Theorem 1.1 without hypotheses
-/

namespace BBR

variable {d : ℕ}

/-- **Theorem 2.1** (the probabilistic step of Aizenman–Grimmett), proved: for `d ≥ 2`, Claim 5
for an essential enhancement implies the conclusion of Conjecture 1. -/
theorem agStep (hd : 2 ≤ d) : AGStep d :=
  agStep_of_pcSite_lt_one (pcSite_lt_one hd)

/-- **Theorem 1.1**, with the non-vacuity of its statement: for `d ≥ 2`,
`0 < p_c^site(ℤ^d) < 1`, and every essential enhancement of site percolation on `ℤ^d` satisfies
the conclusion of Conjecture 1. -/
theorem theorem_1_1_full (hd : 2 ≤ d) :
    0 < pcSite d ∧ pcSite d < 1 ∧
      ∀ E0 : Set (Site d) → Set (Site d), IsEnhancement E0 → IsEssential E0 →
        Conj1Conclusion E0 :=
  ⟨pcSite_pos (by omega), pcSite_lt_one hd, fun E0 hE hess =>
    theorem_1_1_unconditional hd E0 hE hess⟩

end BBR
