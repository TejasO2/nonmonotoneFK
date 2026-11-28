import BBR.Basic
import BBR.Setting

/-!
# The pair of sites behind the gadget lemma ([BBR, §4], first paragraph)

If `ω` contains no doubly infinite path but `ω ∪ X` does, where `X ⊆ B^∞_r`, then some two sites of
`ω ∩ S^∞_{r+1}` are joined in `(ω ∪ X) ∩ B^∞_{r+1}` but not in `ω ∩ B^∞_{r+1}`. Otherwise every
excursion of a doubly infinite path of `ω ∪ X` into `B^∞_r` (it starts and ends on `S^∞_{r+1}`)
could be rerouted inside `ω ∩ B^∞_{r+1}`; splicing the result with the two tails of the path, which
avoid `B^∞_{r+1}`, gives a doubly infinite path in `ω`.
-/

namespace BBR

variable {d : ℕ}

private lemma ballInf_zero_subset_succ (r : ℤ) : ballInf (0 : Site d) r ⊆ ballInf 0 (r + 1) := by
  intro x hx i
  have := hx i
  linarith

private lemma mem_ballInf_zero_succ_of_adj {x y : Site d} {r : ℤ} (h : Adj x y)
    (hy : y ∈ ballInf 0 r) : x ∈ ballInf 0 (r + 1) := by
  intro i
  have h1 : |x i - y i| ≤ 1 := by
    have := abs_sub_apply_le_dist1 x y i
    rw [Adj] at h
    linarith
  have h2 := hy i
  simp only [Pi.zero_apply, sub_zero] at h2 ⊢
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

private lemma mem_sphereInf_zero_of_not_mem {x : Site d} {r : ℤ} (h1 : x ∈ ballInf 0 (r + 1))
    (h2 : x ∉ ballInf 0 r) : x ∈ sphereInf 0 (r + 1) := by
  refine ⟨h1, ?_⟩
  simp only [ballInf, Set.mem_ofPred_eq, not_forall, not_le] at h2
  obtain ⟨i, hi⟩ := h2
  exact ⟨i, le_antisymm (h1 i) (by omega)⟩

private lemma ballInf_zero_finite (r : ℤ) : (ballInf (0 : Site d) r).Finite := by
  have : ballInf (0 : Site d) r = Set.pi Set.univ (fun _ => Set.Icc (-r) r) := by
    ext x
    simp only [ballInf, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, Pi.zero_apply,
      sub_zero, abs_le, forall_const]
  rw [this]
  exact Set.Finite.pi (fun _ => Set.finite_Icc _ _)

/-- Splicing: replace the segment `f a, …, f b` of a doubly infinite path `f` by a path `Q` from
`f a` to `f b` that avoids the two tails of `f`. -/
private lemma hasBiInfPath_splice (A : Set (Site d)) (f : ℤ → Site d)
    (hinj : Function.Injective f) (hadj : ∀ n, Adj (f n) (f (n + 1))) (a b : ℤ) (hab : a ≤ b)
    (hleft : ∀ n, n < a → f n ∈ A) (hright : ∀ n, b < n → f n ∈ A)
    (Q : List (Site d)) (hQ : IsPath Q) (hQh : Q.head? = some (f a))
    (hQl : Q.getLast? = some (f b)) (hQA : ∀ z ∈ Q, z ∈ A)
    (hdisj : ∀ z ∈ Q, ∀ n, (n < a ∨ b < n) → f n ≠ z) :
    HasBiInfPath A := by
  obtain ⟨⟨hne, hchain⟩, hnodup⟩ := hQ
  set L : ℕ := Q.length
  have hLpos : 0 < L := List.length_pos_iff.2 hne
  have hQ0 : Q[0]'hLpos = f a := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hLpos] at hQh
    exact Option.some_inj.1 hQh
  have hQlast : Q[L - 1]'(by omega) = f b := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hQl
    exact Option.some_inj.1 hQl
  let g : ℤ → Site d := fun n =>
    if n < a then f n else if n < a + L then Q.getD (n - a).toNat (f a)
    else f (n - (a + L) + b + 1)
  have hg1 : ∀ n, n < a → g n = f n := fun n h => by simp only [g, h, ite_true]
  have hg2 : ∀ (n : ℤ) (i : ℕ) (hi : i < L), n = a + i → g n = Q[i] := by
    intro n i hi hn
    have h1 : ¬ n < a := by omega
    have h2 : n < a + L := by omega
    have h3 : (n - a).toNat = i := by omega
    simp only [g, h1, h2, h3, ite_false, ite_true]
    exact List.getD_eq_getElem _ _ hi
  have hg3 : ∀ n, a + L ≤ n → g n = f (n - (a + L) + b + 1) := fun n h => by
    simp only [g, show ¬ n < a by omega, show ¬ n < a + L by omega, ite_false]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro n n' hgn
    rcases (show n < a ∨ (a ≤ n ∧ n < a + L) ∨ a + L ≤ n by omega) with hn | ⟨hn1, hn2⟩ | hn <;>
    rcases (show n' < a ∨ (a ≤ n' ∧ n' < a + L) ∨ a + L ≤ n' by omega) with
      hn' | ⟨hn1', hn2'⟩ | hn'
    · rw [hg1 n hn, hg1 n' hn'] at hgn
      exact hinj hgn
    · rw [hg1 n hn, hg2 n' (n' - a).toNat (by omega) (by omega)] at hgn
      exact absurd hgn (hdisj _ (List.getElem_mem _) n (Or.inl hn))
    · rw [hg1 n hn, hg3 n' hn'] at hgn
      have := hinj hgn
      omega
    · rw [hg2 n (n - a).toNat (by omega) (by omega), hg1 n' hn'] at hgn
      exact absurd hgn.symm (hdisj _ (List.getElem_mem _) n' (Or.inl hn'))
    · rw [hg2 n (n - a).toNat (by omega) (by omega),
        hg2 n' (n' - a).toNat (by omega) (by omega)] at hgn
      have := hnodup.getElem_inj.1 hgn
      omega
    · rw [hg2 n (n - a).toNat (by omega) (by omega), hg3 n' hn'] at hgn
      exact absurd hgn.symm (hdisj _ (List.getElem_mem _) _ (Or.inr (by omega)))
    · rw [hg3 n hn, hg1 n' hn'] at hgn
      have := hinj hgn
      omega
    · rw [hg3 n hn, hg2 n' (n' - a).toNat (by omega) (by omega)] at hgn
      exact absurd hgn (hdisj _ (List.getElem_mem _) _ (Or.inr (by omega)))
    · rw [hg3 n hn, hg3 n' hn'] at hgn
      have := hinj hgn
      omega
  · intro n
    rcases (show n + 1 < a ∨ n + 1 = a ∨ (a ≤ n ∧ n + 1 < a + L) ∨ n + 1 = a + L ∨ a + L ≤ n
      by omega) with h | h | ⟨h1, h2⟩ | h | h
    · rw [hg1 n (by omega), hg1 (n + 1) h]
      exact hadj n
    · rw [hg1 n (by omega), hg2 (n + 1) 0 hLpos (by omega), hQ0]
      have := hadj n
      rwa [h] at this
    · rw [hg2 n (n - a).toNat (by omega) (by omega),
        hg2 (n + 1) ((n - a).toNat + 1) (by omega) (by omega)]
      exact hchain.getElem _ (by omega)
    · rw [hg2 n (L - 1) (by omega) (by omega), hQlast, hg3 (n + 1) (by omega),
        show n + 1 - (a + L) + b + 1 = b + 1 by omega]
      exact hadj b
    · rw [hg3 n h, hg3 (n + 1) (by omega),
        show n + 1 - (a + L) + b + 1 = n - (a + L) + b + 1 + 1 by ring]
      exact hadj _
  · intro n
    rcases (show n < a ∨ (a ≤ n ∧ n < a + L) ∨ a + L ≤ n by omega) with h | ⟨h1, h2⟩ | h
    · rw [hg1 n h]
      exact hleft n h
    · rw [hg2 n (n - a).toNat (by omega) (by omega)]
      exact hQA _ (List.getElem_mem _)
    · rw [hg3 n h]
      exact hright _ (by omega)

/-- If `ω ∪ X` contains a doubly infinite path `f`, where `X ⊆ B^∞_r`, and any two sites of
`ω ∩ S^∞_{r+1}` joined in `(ω ∪ X) ∩ B^∞_{r+1}` are already joined in `ω ∩ B^∞_{r+1}`, then `ω`
contains a doubly infinite path. Outside a finite window `[a, b]` the path `f` avoids
`B^∞_{r+1}`; walking along `f` from `f a`, every excursion of `f` into `B^∞_r` starts and ends on
`S^∞_{r+1}` and can be replaced by a path in `ω ∩ B^∞_{r+1}`. -/
private lemma hasBiInfPath_of_joined (ω X : Set (Site d)) (r : ℤ) (hX : X ⊆ ballInf 0 r)
    (H : ∀ u v, u ∈ ω → v ∈ ω → u ∈ sphereInf 0 (r + 1) → v ∈ sphereInf 0 (r + 1) →
      ContainsPath ((ω ∪ X) ∩ ballInf 0 (r + 1)) u v → ContainsPath (ω ∩ ballInf 0 (r + 1)) u v)
    (hbi : HasBiInfPath (ω ∪ X)) : HasBiInfPath ω := by
  obtain ⟨f, hinj, hadj, hmem⟩ := hbi
  set B := ballInf (0 : Site d) (r + 1)
  set B0 := ballInf (0 : Site d) r
  have hB0B : B0 ⊆ B := ballInf_zero_subset_succ r
  -- the path `f` meets `B` only for indices in a finite window `(a, b)`
  have hfin : (f ⁻¹' B).Finite := (ballInf_zero_finite (r + 1)).preimage hinj.injOn
  obtain ⟨M, hM⟩ := (hfin.image (fun n : ℤ => |n|)).bddAbove
  have hout : ∀ n : ℤ, |M| < |n| → f n ∉ B := by
    intro n hn hfn
    have h1 : |n| ≤ M := hM ⟨n, hfn, rfl⟩
    have h2 := le_abs_self M
    linarith
  set a : ℤ := -(|M| + 1) with ha
  set b : ℤ := |M| + 1 with hb
  have hab : a ≤ b := by
    have := abs_nonneg M
    linarith
  have htail : ∀ n, (n ≤ a ∨ b ≤ n) → f n ∉ B := by
    intro n hn
    apply hout
    rcases hn with hn | hn
    · rw [abs_of_neg (show n < 0 by linarith [abs_nonneg M])]
      linarith
    · rw [abs_of_pos (show 0 < n by linarith [abs_nonneg M])]
      linarith
  have hω : ∀ n, f n ∉ B0 → f n ∈ ω := fun n hn => (hmem n).resolve_right (fun h => hn (hX h))
  -- the sites through which we walk from `f a` to `f b`
  set S : Set (Site d) := ω ∩ (B ∪ f '' Set.Icc a b)
  have hfS : ∀ n, a ≤ n → n ≤ b → f n ∉ B0 → f n ∈ S :=
    fun n h1 h2 h0 => ⟨hω n h0, Or.inr ⟨n, ⟨h1, h2⟩, rfl⟩⟩
  have hfa : f a ∉ B := htail a (Or.inl le_rfl)
  have hfb : f b ∉ B := htail b (Or.inr le_rfl)
  -- Walking along `f` from `f a`: every `f n ∉ B0` is joined to `f a` in `S`; while `f` is inside
  -- `B0` we remember the site `f m ∉ B0` where the current excursion into `B0` started.
  have claim : ∀ n, a ≤ n → n ≤ b →
      (f n ∉ B0 → ContainsPath S (f a) (f n)) ∧
      (f n ∈ B0 → ∃ m, f m ∉ B0 ∧ ContainsPath S (f a) (f m) ∧
        ContainsPath ((ω ∪ X) ∩ B) (f m) (f n)) := by
    intro n han
    induction n, han using Int.leInduction with
    | base =>
      intro _
      exact ⟨fun h => containsPath_refl (hfS a le_rfl hab h), fun h => absurd (hB0B h) hfa⟩
    | succ n han ih =>
      intro hnb
      have ih' := ih (by linarith)
      by_cases hx : f n ∈ B0 <;> by_cases hy : f (n + 1) ∈ B0
      · obtain ⟨m, hm0, hSm, hWm⟩ := ih'.2 hx
        exact ⟨fun h => absurd hy h, fun _ => ⟨m, hm0, hSm,
          hWm.trans (containsPath_of_adj ⟨hmem n, hB0B hx⟩ ⟨hmem (n + 1), hB0B hy⟩ (hadj n))⟩⟩
      · obtain ⟨m, hm0, hSm, hWm⟩ := ih'.2 hx
        have hyB : f (n + 1) ∈ B := mem_ballInf_zero_succ_of_adj (adj_comm.1 (hadj n)) hx
        have hW : ContainsPath ((ω ∪ X) ∩ B) (f m) (f (n + 1)) :=
          hWm.trans (containsPath_of_adj ⟨hmem n, hB0B hx⟩ ⟨hmem (n + 1), hyB⟩ (hadj n))
        have hmB : f m ∈ B := hW.mem_left.2
        have hP := H (f m) (f (n + 1)) (hω m hm0) (hω (n + 1) hy)
          (mem_sphereInf_zero_of_not_mem hmB hm0) (mem_sphereInf_zero_of_not_mem hyB hy) hW
        exact ⟨fun _ => hSm.trans (hP.mono (fun z hz => ⟨hz.1, Or.inl hz.2⟩)),
          fun h => absurd h hy⟩
      · have hSx := ih'.1 hx
        have hxB : f n ∈ B := mem_ballInf_zero_succ_of_adj (hadj n) hy
        exact ⟨fun h => absurd hy h,
          fun _ => ⟨n, hx, hSx, containsPath_of_adj ⟨hmem n, hxB⟩ ⟨hmem (n + 1), hB0B hy⟩ (hadj n)⟩⟩
      · have hSx := ih'.1 hx
        exact ⟨fun _ => hSx.trans (containsPath_of_adj (hfS n han (by linarith) hx)
          (hfS (n + 1) (by linarith) hnb hy) (hadj n)), fun h => absurd h hy⟩
  obtain ⟨Q, hQ, hQh, hQl, hQS⟩ := (claim b hab le_rfl).1 (fun h => hfb (hB0B h))
  refine hasBiInfPath_splice ω f hinj hadj a b hab
    (fun n hn => hω n (fun h => htail n (Or.inl hn.le) (hB0B h)))
    (fun n hn => hω n (fun h => htail n (Or.inr hn.le) (hB0B h))) Q hQ hQh hQl
    (fun z hz => (hQS z hz).1) ?_
  intro z hz n hn hfz
  rcases (hQS z hz).2 with hzB | ⟨m, ⟨hm1, hm2⟩, hmz⟩
  · exact htail n (hn.imp le_of_lt le_of_lt) (hfz ▸ hzB)
  · have := hinj (hfz.trans hmz.symm)
    omega

/-- **[BBR, §4], first step of the proof of Lemma 6.** Let `E0` be essential with
`E0 ω ⊆ B^∞_r` for all `ω`. Then there are a configuration `ω` and sites `u, v ∈ ω ∩ S^∞_{r+1}` that
are joined in `(ω ∪ E0 ω) ∩ B^∞_{r+1}` but not in `ω ∩ B^∞_{r+1}`. -/
theorem essential_pair (E0 : Set (Site d) → Set (Site d)) (r : ℕ)
    (hsub : ∀ ω, E0 ω ⊆ ballInf 0 r) (hess : IsEssential E0) :
    ∃ (ω : Set (Site d)) (u v : Site d), u ∈ ω ∧ v ∈ ω ∧
      u ∈ sphereInf 0 ((r : ℤ) + 1) ∧ v ∈ sphereInf 0 ((r : ℤ) + 1) ∧
      ContainsPath ((ω ∪ E0 ω) ∩ ballInf 0 ((r : ℤ) + 1)) u v ∧
      ¬ ContainsPath (ω ∩ ballInf 0 ((r : ℤ) + 1)) u v := by
  by_contra hcon
  obtain ⟨ω, hno, hyes⟩ := hess
  refine hno (hasBiInfPath_of_joined ω (E0 ω) r (hsub ω) ?_ hyes)
  intro u v hu hv hu' hv' huv
  by_contra hnot
  exact hcon ⟨ω, u, v, hu, hv, hu', hv', huv, hnot⟩

end BBR
