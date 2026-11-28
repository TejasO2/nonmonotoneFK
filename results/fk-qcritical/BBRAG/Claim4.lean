import BBRAG.Defs

/-!
# Claim 5 implies Claim 4 ([BBR, pp. 5–6])

Delete the activation sites in `B_R(v)` one at a time; the enhanced configuration is increasing
in `α`, so either the last deleted site is s-pivotal, or `v` stays p-pivotal and Claim 5 applies.
-/

namespace BBR

variable {d : ℕ}

/-- The enhanced configuration `E(ω, α)` is increasing in the set `α` of activation sites. -/
private theorem enhanced_subset_of_act_subset (E0 : Set (Site d) → Set (Site d))
    (ω : Set (Site d)) {α β : Set (Site d)} (h : α ⊆ β) :
    enhanced E0 ω α ⊆ enhanced E0 ω β :=
  Set.union_subset_union_right ω (Set.biUnion_subset_biUnion_left h)

/-- The crossing event `R_L` is increasing. -/
private theorem crosses_of_subset_of_crosses {L : ℕ} {A B : Set (Site d)} (hAB : A ⊆ B)
    (h : Crosses L A) : Crosses L B := by
  obtain ⟨y, hy, hP⟩ := h
  exact ⟨y, hy, hP.mono hAB⟩

/-- If a property of sets holds for `∅` but fails for the finite set `s`, then for some subset
`G ⊆ s` and some `w ∈ s` it holds for `G` and fails for `G ∪ {w}`. -/
private theorem exists_subset_flip_of_finset {X : Type*} [DecidableEq X] (Q : Set X → Prop)
    (s : Finset X) (h0 : Q ∅) (h1 : ¬ Q ↑s) :
    ∃ G : Set X, G ⊆ ↑s ∧ ∃ w ∈ s, Q G ∧ ¬ Q (insert w G) := by
  induction s using Finset.induction_on with
  | empty => exact absurd h0 (by simpa using h1)
  | insert a s ha ih =>
    rw [Finset.coe_insert] at h1
    by_cases hs : Q ↑s
    · refine ⟨↑s, ?_, a, Finset.mem_insert_self a s, hs, h1⟩
      rw [Finset.coe_insert]
      exact Set.subset_insert a _
    · obtain ⟨G, hG, w, hw, hQ, hnQ⟩ := ih hs
      refine ⟨G, ?_, w, Finset.mem_insert_of_mem hw, hQ, hnQ⟩
      rw [Finset.coe_insert]
      exact hG.trans (Set.subset_insert a _)

/-- Claim 5 with constants `L₀, R` implies Claim 4 with the same constants. -/
theorem claim4With_of_claim5 (E0 : Set (Site d) → Set (Site d)) (L₀ R : ℕ)
    (h5 : ∀ L : ℕ, L₀ ≤ L → ∀ (ω α : Set (Site d)) (v : Site d),
      PPivotal E0 L ω α v → α ∩ ball v R = ∅ →
      ∃ ω' α' : Set (Site d),
        (∀ x, x ∉ ball v R → ((x ∈ ω' ↔ x ∈ ω) ∧ (x ∈ α' ↔ x ∈ α))) ∧
        ∃ w ∈ ball v R, SPivotal E0 L ω' α' w) :
    Claim4With E0 L₀ R := by
  intro L hL ω α v hp
  obtain ⟨hcross, hncross⟩ := hp
  have hv : v ∈ ball v (R : ℤ) := by simp
  by_cases hA : Crosses L (enhanced E0 (insert v ω) (α \ ball v R))
  · -- `v` stays p-pivotal after deleting the activation sites in `B_R(v)`: apply Claim 5.
    have hp' : PPivotal E0 L ω (α \ ball v R) v :=
      ⟨hA, fun h => hncross (crosses_of_subset_of_crosses
        (enhanced_subset_of_act_subset E0 _ Set.sdiff_subset) h)⟩
    obtain ⟨ω', α', hagree, w, hw, hs⟩ := h5 L hL ω (α \ ball v R) v hp' Set.sdiff_inter_self
    refine ⟨ω', α', fun x hx => ⟨(hagree x hx).1, ?_⟩, w, hw, hs⟩
    rw [(hagree x hx).2, Set.mem_sdiff]
    exact and_iff_left hx
  · -- Deleting the activation sites in `B_R(v)` one at a time destroys the crossing at some
    -- step; the site deleted at that step is s-pivotal.
    classical
    have hfin := ball_finite v (R : ℤ)
    obtain ⟨G, hG, w, hw, hQ, hnQ⟩ := exists_subset_flip_of_finset
      (fun G => Crosses L (enhanced E0 (insert v ω) (α \ G))) hfin.toFinset
      (by show Crosses L (enhanced E0 (insert v ω) (α \ ∅)); rwa [Set.sdiff_empty])
      (by rwa [hfin.coe_toFinset])
    rw [hfin.coe_toFinset] at hG
    rw [Set.Finite.mem_toFinset] at hw
    refine ⟨insert v ω, α \ G, fun x hx => ⟨?_, ?_⟩, w, hw, ?_, ?_⟩
    · rw [Set.mem_insert_iff]
      exact or_iff_right (fun h => hx (h ▸ hv))
    · rw [Set.mem_sdiff]
      exact and_iff_left (fun h => hx (hG h))
    · exact crosses_of_subset_of_crosses
        (enhanced_subset_of_act_subset E0 _ (Set.subset_insert w _)) hQ
    · intro h
      apply hnQ
      refine crosses_of_subset_of_crosses (enhanced_subset_of_act_subset E0 _ ?_) h
      rintro x ⟨⟨hxα, hxG⟩, hxw⟩
      exact ⟨hxα, fun h' => (Set.mem_insert_iff.mp h').elim hxw hxG⟩

/-- Claim 5 implies Claim 4. -/
theorem claim4_of_claim5 (E0 : Set (Site d) → Set (Site d)) (h : Claim5 E0) : Claim4 E0 := by
  obtain ⟨L₀, R, h5⟩ := h
  exact ⟨L₀, R, claim4With_of_claim5 E0 L₀ R h5⟩

end BBR
