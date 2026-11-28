import BBR.Reduction
import BBR.CornerCount

/-!
# Main theorems

* `BBR.claim5`: Claim 5 of [BBR] holds for every essential enhancement of site percolation on
  `ℤ^d`, `d ≥ 2` (Theorem 2.13 with Theorem 4.8). This is the deterministic content of the paper.
* `BBR.theorem_1_1`: Theorem 1.1 (Conjecture 1 for site percolation on `ℤ^d`, `d ≥ 2`), under the
  explicit hypothesis `AGStep d`, which states the probabilistic step of Aizenman–Grimmett
  (Theorem 2.1 of the paper). `AGStep d` is proved for `d ≥ 2` in `BBRAG/Summary.lean`
  (`BBR.agStep`), and `BBR.theorem_1_1_unconditional` (`BBRAG/Final.lean`) is Theorem 1.1 without
  hypotheses.
-/

open MeasureTheory ProbabilityTheory unitInterval

namespace BBR

variable {d : ℕ}

/-- **Claim 5 holds** for every essential enhancement of site percolation on `ℤ^d`, `d ≥ 2`
(Theorem 2.13 together with Theorem 4.8). -/
theorem claim5 (hd : 2 ≤ d) (E0 : Set (Site d) → Set (Site d)) (hE : IsEnhancement E0)
    (hess : IsEssential E0) : Claim5 E0 :=
  claim5_of_CL hd (corner_lemma hd) E0 hE hess

/-! ### Conjecture 1 and the cited probabilistic step (Theorem 2.1) -/

/-- Site percolation on `ℤ^d` with parameter `p`: the law of the random set of open sites, each
site open with probability `p` independently. -/
noncomputable def sitePerc (d : ℕ) (p : I) : Measure (Set (Site d)) := setBer(Set.univ, p)

/-- The joint law of `(ω, α)`: independent site percolations with parameters `p` and `s`. -/
noncomputable def jointLaw (d : ℕ) (p s : I) : Measure (Set (Site d) × Set (Site d)) :=
  (sitePerc d p).prod (sitePerc d s)

/-- The origin lies in an infinite cluster of `A`. -/
def OriginInInfiniteCluster (A : Set (Site d)) : Prop := {x | ContainsPath A 0 x}.Infinite

/-- `θ(p, s)`: the probability that the origin lies in an infinite cluster of `E(ω, α)`. -/
noncomputable def theta (E0 : Set (Site d) → Set (Site d)) (p s : I) : ℝ :=
  (jointLaw d p s {ωα | OriginInInfiniteCluster (enhanced E0 ωα.1 ωα.2)}).toReal

/-- `θ(p)` for site percolation on `ℤ^d`. -/
noncomputable def theta0 (d : ℕ) (p : I) : ℝ :=
  (sitePerc d p {ω | OriginInInfiniteCluster ω}).toReal

/-- The critical probability `p_c^site(ℤ^d) = sup {p : θ(p) = 0}`. -/
noncomputable def pcSite (d : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ p : I, (p : ℝ) = x ∧ theta0 d p = 0}

/-- The conclusion of Conjecture 1 for `E0`: for every `s > 0` there is `π(s) < p_c` such that
`θ(p, s) > 0` for all `p` with `π(s) < p < p_c`. -/
def Conj1Conclusion (E0 : Set (Site d) → Set (Site d)) : Prop :=
  ∀ s : I, 0 < (s : ℝ) → ∃ π : ℝ, π < pcSite d ∧
    ∀ p : I, π < (p : ℝ) → (p : ℝ) < pcSite d → 0 < theta E0 p s

/-- **Theorem 2.1** (Aizenman–Grimmett [AG, Theorem 1 and §3], in the form of [BBR]), the cited
probabilistic step: for every essential enhancement `E0` of site percolation on `ℤ^d`, Claim 5 for
`E0` implies the conclusion of Conjecture 1 for `E0`. It enters `theorem_1_1` as the hypothesis
`AGStep d`; it is proved for `d ≥ 2` as `BBR.agStep` in `BBRAG/Summary.lean`. -/
def AGStep (d : ℕ) : Prop :=
  ∀ E0 : Set (Site d) → Set (Site d), IsEnhancement E0 → IsEssential E0 → Claim5 E0 →
    Conj1Conclusion E0

/-- **Theorem 1.1.** Let `d ≥ 2`. Given the probabilistic step of Aizenman–Grimmett
(Theorem 2.1, the hypothesis `AGStep d`), Conjecture 1 holds for site percolation on `ℤ^d`: for every
essential enhancement `E0` and every `s > 0` there is `π(s) < p_c^site(ℤ^d)` with `θ(p, s) > 0` for
all `p ∈ (π(s), p_c^site(ℤ^d))`. -/
theorem theorem_1_1 (hd : 2 ≤ d) (hAG : AGStep d) (E0 : Set (Site d) → Set (Site d))
    (hE : IsEnhancement E0) (hess : IsEssential E0) : Conj1Conclusion E0 :=
  hAG E0 hE hess (claim5 hd E0 hE hess)

end BBR
