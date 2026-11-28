import BBRAG.MainAG
import BBRAG.Peierls

/-!
# Theorem 1.1 without hypotheses
-/

namespace BBR

variable {d : ℕ}

/-- **Theorem 1.1.** Conjecture 1 holds for site percolation on `ℤ^d`, `d ≥ 2`. -/
theorem theorem_1_1_unconditional (hd : 2 ≤ d) (E0 : Set (Site d) → Set (Site d))
    (hE : IsEnhancement E0) (hess : IsEssential E0) : Conj1Conclusion E0 :=
  theorem_1_1_of_pcSite_lt_one hd (pcSite_lt_one hd) E0 hE hess

end BBR
