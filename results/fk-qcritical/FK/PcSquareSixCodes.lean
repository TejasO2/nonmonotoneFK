import FK.PcSquareFour

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace FK.PlaneTopology.OrdinaryPrimalSubcritical

open FK.PlaneTopology.GridFrontier
open FK.Configuration FK.InfiniteVolume FK.SourceUniqueness FK.PlaneTopology
open FK.InfiniteVolume.ConventionTransport FK.FinitePlane
open CurvatureVariance.Infra.Percolation
open scoped NNReal unitInterval

/-- All codes of two unit displacements. -/
def allTwoCodes : Finset (List GridV) :=
  (unitSteps ×ˢ unitSteps).image (fun s => [s.1, s.2])

/-- The six new displacements together with the incoming edge have no
backtrack, square closure, or six-edge closure. These are exactly the possible
collisions in a seven-edge square-lattice path. -/
def goodSixCode (s₀ : GridV) (ds : List GridV) : Bool :=
  match ds with
  | [s₁, s₂, s₃, s₄, s₅, s₆] =>
      (s₀ + s₁ != 0) && (s₁ + s₂ != 0) && (s₂ + s₃ != 0) &&
        (s₃ + s₄ != 0) && (s₄ + s₅ != 0) && (s₅ + s₆ != 0) &&
        (s₀ + s₁ + s₂ + s₃ != 0) && (s₁ + s₂ + s₃ + s₄ != 0) &&
        (s₂ + s₃ + s₄ + s₅ != 0) && (s₃ + s₄ + s₅ + s₆ != 0) &&
        (s₀ + s₁ + s₂ + s₃ + s₄ + s₅ != 0) &&
        (s₁ + s₂ + s₃ + s₄ + s₅ + s₆ != 0)
  | _ => false

/-- Accepted suffixes after a fixed two-step prefix. -/
def sixSuffixes (s₀ : GridV) (pre : List GridV) : Finset (List GridV) :=
  (allFourCodes.filter fun suf => goodSixCode s₀ (pre ++ suf) = true).image
    fun suf => pre ++ suf

/-- Prefix-split enumeration; no flat list of all `4^6` codes is formed. -/
def goodSixCodes (s₀ : GridV) : Finset (List GridV) :=
  allTwoCodes.biUnion (sixSuffixes s₀)

/-- The independently checked prefix-count table. The catch-all includes only
malformed codes or immediate reversals, whose count is zero. -/
def sixPrefixCount (s₀ : GridV) (pre : List GridV) : ℕ :=
  match s₀, pre with
  | (1, 0), [(1, 0), (1, 0)] => 69
  | (1, 0), [(1, 0), (-1, 0)] => 0
  | (1, 0), [(1, 0), (0, 1)] => 61
  | (1, 0), [(1, 0), (0, -1)] => 61
  | (1, 0), [(-1, 0), (1, 0)] => 0
  | (1, 0), [(-1, 0), (-1, 0)] => 0
  | (1, 0), [(-1, 0), (0, 1)] => 0
  | (1, 0), [(-1, 0), (0, -1)] => 0
  | (1, 0), [(0, 1), (1, 0)] => 63
  | (1, 0), [(0, 1), (-1, 0)] => 46
  | (1, 0), [(0, 1), (0, 1)] => 67
  | (1, 0), [(0, 1), (0, -1)] => 0
  | (1, 0), [(0, -1), (1, 0)] => 63
  | (1, 0), [(0, -1), (-1, 0)] => 46
  | (1, 0), [(0, -1), (0, 1)] => 0
  | (1, 0), [(0, -1), (0, -1)] => 67
  | (-1, 0), [(1, 0), (1, 0)] => 0
  | (-1, 0), [(1, 0), (-1, 0)] => 0
  | (-1, 0), [(1, 0), (0, 1)] => 0
  | (-1, 0), [(1, 0), (0, -1)] => 0
  | (-1, 0), [(-1, 0), (1, 0)] => 0
  | (-1, 0), [(-1, 0), (-1, 0)] => 69
  | (-1, 0), [(-1, 0), (0, 1)] => 61
  | (-1, 0), [(-1, 0), (0, -1)] => 61
  | (-1, 0), [(0, 1), (1, 0)] => 46
  | (-1, 0), [(0, 1), (-1, 0)] => 63
  | (-1, 0), [(0, 1), (0, 1)] => 67
  | (-1, 0), [(0, 1), (0, -1)] => 0
  | (-1, 0), [(0, -1), (1, 0)] => 46
  | (-1, 0), [(0, -1), (-1, 0)] => 63
  | (-1, 0), [(0, -1), (0, 1)] => 0
  | (-1, 0), [(0, -1), (0, -1)] => 67
  | (0, 1), [(1, 0), (1, 0)] => 67
  | (0, 1), [(1, 0), (-1, 0)] => 0
  | (0, 1), [(1, 0), (0, 1)] => 63
  | (0, 1), [(1, 0), (0, -1)] => 46
  | (0, 1), [(-1, 0), (1, 0)] => 0
  | (0, 1), [(-1, 0), (-1, 0)] => 67
  | (0, 1), [(-1, 0), (0, 1)] => 63
  | (0, 1), [(-1, 0), (0, -1)] => 46
  | (0, 1), [(0, 1), (1, 0)] => 61
  | (0, 1), [(0, 1), (-1, 0)] => 61
  | (0, 1), [(0, 1), (0, 1)] => 69
  | (0, 1), [(0, 1), (0, -1)] => 0
  | (0, 1), [(0, -1), (1, 0)] => 0
  | (0, 1), [(0, -1), (-1, 0)] => 0
  | (0, 1), [(0, -1), (0, 1)] => 0
  | (0, 1), [(0, -1), (0, -1)] => 0
  | (0, -1), [(1, 0), (1, 0)] => 67
  | (0, -1), [(1, 0), (-1, 0)] => 0
  | (0, -1), [(1, 0), (0, 1)] => 46
  | (0, -1), [(1, 0), (0, -1)] => 63
  | (0, -1), [(-1, 0), (1, 0)] => 0
  | (0, -1), [(-1, 0), (-1, 0)] => 67
  | (0, -1), [(-1, 0), (0, 1)] => 46
  | (0, -1), [(-1, 0), (0, -1)] => 63
  | (0, -1), [(0, 1), (1, 0)] => 0
  | (0, -1), [(0, 1), (-1, 0)] => 0
  | (0, -1), [(0, 1), (0, 1)] => 0
  | (0, -1), [(0, 1), (0, -1)] => 0
  | (0, -1), [(0, -1), (1, 0)] => 61
  | (0, -1), [(0, -1), (-1, 0)] => 61
  | (0, -1), [(0, -1), (0, 1)] => 0
  | (0, -1), [(0, -1), (0, -1)] => 69
  | _, _ => 0

lemma length_of_mem_allTwoCodes {ds : List GridV} (h : ds ∈ allTwoCodes) :
    ds.length = 2 := by
  simp only [allTwoCodes, Finset.mem_image, Finset.mem_product] at h
  obtain ⟨s, _, rfl⟩ := h
  rfl

lemma disjoint_sixSuffixes (s₀ : GridV) :
    (↑allTwoCodes : Set (List GridV)).PairwiseDisjoint (sixSuffixes s₀) := by
  intro pre₁ hpre₁ pre₂ hpre₂ hne
  apply Finset.disjoint_left.2
  intro ds hds₁ hds₂
  simp only [sixSuffixes, Finset.mem_image] at hds₁ hds₂
  obtain ⟨suf₁, hsuf₁, rfl⟩ := hds₁
  obtain ⟨suf₂, hsuf₂, heq⟩ := hds₂
  apply hne
  exact (List.append_inj heq (by rw [length_of_mem_allTwoCodes hpre₁,
    length_of_mem_allTwoCodes hpre₂])).1.symm

lemma card_sixSuffixes_EE_E :
    (sixSuffixes (1, 0) [(1, 0), (1, 0)]).card = 69 := by
  decide +kernel

lemma card_sixSuffixes_EE_W :
    (sixSuffixes (-1, 0) [(1, 0), (1, 0)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_EE_N :
    (sixSuffixes (0, 1) [(1, 0), (1, 0)]).card = 67 := by
  decide +kernel

lemma card_sixSuffixes_EE_S :
    (sixSuffixes (0, -1) [(1, 0), (1, 0)]).card = 67 := by
  decide +kernel

lemma card_sixSuffixes_EW_E :
    (sixSuffixes (1, 0) [(1, 0), (-1, 0)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_EW_W :
    (sixSuffixes (-1, 0) [(1, 0), (-1, 0)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_EW_N :
    (sixSuffixes (0, 1) [(1, 0), (-1, 0)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_EW_S :
    (sixSuffixes (0, -1) [(1, 0), (-1, 0)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_EN_E :
    (sixSuffixes (1, 0) [(1, 0), (0, 1)]).card = 61 := by
  decide +kernel

lemma card_sixSuffixes_EN_W :
    (sixSuffixes (-1, 0) [(1, 0), (0, 1)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_EN_N :
    (sixSuffixes (0, 1) [(1, 0), (0, 1)]).card = 63 := by
  decide +kernel

lemma card_sixSuffixes_EN_S :
    (sixSuffixes (0, -1) [(1, 0), (0, 1)]).card = 46 := by
  decide +kernel

lemma card_sixSuffixes_ES_E :
    (sixSuffixes (1, 0) [(1, 0), (0, -1)]).card = 61 := by
  decide +kernel

lemma card_sixSuffixes_ES_W :
    (sixSuffixes (-1, 0) [(1, 0), (0, -1)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_ES_N :
    (sixSuffixes (0, 1) [(1, 0), (0, -1)]).card = 46 := by
  decide +kernel

lemma card_sixSuffixes_ES_S :
    (sixSuffixes (0, -1) [(1, 0), (0, -1)]).card = 63 := by
  decide +kernel

lemma card_sixSuffixes_WE_E :
    (sixSuffixes (1, 0) [(-1, 0), (1, 0)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_WE_W :
    (sixSuffixes (-1, 0) [(-1, 0), (1, 0)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_WE_N :
    (sixSuffixes (0, 1) [(-1, 0), (1, 0)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_WE_S :
    (sixSuffixes (0, -1) [(-1, 0), (1, 0)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_WW_E :
    (sixSuffixes (1, 0) [(-1, 0), (-1, 0)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_WW_W :
    (sixSuffixes (-1, 0) [(-1, 0), (-1, 0)]).card = 69 := by
  decide +kernel

lemma card_sixSuffixes_WW_N :
    (sixSuffixes (0, 1) [(-1, 0), (-1, 0)]).card = 67 := by
  decide +kernel

lemma card_sixSuffixes_WW_S :
    (sixSuffixes (0, -1) [(-1, 0), (-1, 0)]).card = 67 := by
  decide +kernel

lemma card_sixSuffixes_WN_E :
    (sixSuffixes (1, 0) [(-1, 0), (0, 1)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_WN_W :
    (sixSuffixes (-1, 0) [(-1, 0), (0, 1)]).card = 61 := by
  decide +kernel

lemma card_sixSuffixes_WN_N :
    (sixSuffixes (0, 1) [(-1, 0), (0, 1)]).card = 63 := by
  decide +kernel

lemma card_sixSuffixes_WN_S :
    (sixSuffixes (0, -1) [(-1, 0), (0, 1)]).card = 46 := by
  decide +kernel

lemma card_sixSuffixes_WS_E :
    (sixSuffixes (1, 0) [(-1, 0), (0, -1)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_WS_W :
    (sixSuffixes (-1, 0) [(-1, 0), (0, -1)]).card = 61 := by
  decide +kernel

lemma card_sixSuffixes_WS_N :
    (sixSuffixes (0, 1) [(-1, 0), (0, -1)]).card = 46 := by
  decide +kernel

lemma card_sixSuffixes_WS_S :
    (sixSuffixes (0, -1) [(-1, 0), (0, -1)]).card = 63 := by
  decide +kernel

lemma card_sixSuffixes_NE_E :
    (sixSuffixes (1, 0) [(0, 1), (1, 0)]).card = 63 := by
  decide +kernel

lemma card_sixSuffixes_NE_W :
    (sixSuffixes (-1, 0) [(0, 1), (1, 0)]).card = 46 := by
  decide +kernel

lemma card_sixSuffixes_NE_N :
    (sixSuffixes (0, 1) [(0, 1), (1, 0)]).card = 61 := by
  decide +kernel

lemma card_sixSuffixes_NE_S :
    (sixSuffixes (0, -1) [(0, 1), (1, 0)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_NW_E :
    (sixSuffixes (1, 0) [(0, 1), (-1, 0)]).card = 46 := by
  decide +kernel

lemma card_sixSuffixes_NW_W :
    (sixSuffixes (-1, 0) [(0, 1), (-1, 0)]).card = 63 := by
  decide +kernel

lemma card_sixSuffixes_NW_N :
    (sixSuffixes (0, 1) [(0, 1), (-1, 0)]).card = 61 := by
  decide +kernel

lemma card_sixSuffixes_NW_S :
    (sixSuffixes (0, -1) [(0, 1), (-1, 0)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_NN_E :
    (sixSuffixes (1, 0) [(0, 1), (0, 1)]).card = 67 := by
  decide +kernel

lemma card_sixSuffixes_NN_W :
    (sixSuffixes (-1, 0) [(0, 1), (0, 1)]).card = 67 := by
  decide +kernel

lemma card_sixSuffixes_NN_N :
    (sixSuffixes (0, 1) [(0, 1), (0, 1)]).card = 69 := by
  decide +kernel

lemma card_sixSuffixes_NN_S :
    (sixSuffixes (0, -1) [(0, 1), (0, 1)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_NS_E :
    (sixSuffixes (1, 0) [(0, 1), (0, -1)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_NS_W :
    (sixSuffixes (-1, 0) [(0, 1), (0, -1)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_NS_N :
    (sixSuffixes (0, 1) [(0, 1), (0, -1)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_NS_S :
    (sixSuffixes (0, -1) [(0, 1), (0, -1)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_SE_E :
    (sixSuffixes (1, 0) [(0, -1), (1, 0)]).card = 63 := by
  decide +kernel

lemma card_sixSuffixes_SE_W :
    (sixSuffixes (-1, 0) [(0, -1), (1, 0)]).card = 46 := by
  decide +kernel

lemma card_sixSuffixes_SE_N :
    (sixSuffixes (0, 1) [(0, -1), (1, 0)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_SE_S :
    (sixSuffixes (0, -1) [(0, -1), (1, 0)]).card = 61 := by
  decide +kernel

lemma card_sixSuffixes_SW_E :
    (sixSuffixes (1, 0) [(0, -1), (-1, 0)]).card = 46 := by
  decide +kernel

lemma card_sixSuffixes_SW_W :
    (sixSuffixes (-1, 0) [(0, -1), (-1, 0)]).card = 63 := by
  decide +kernel

lemma card_sixSuffixes_SW_N :
    (sixSuffixes (0, 1) [(0, -1), (-1, 0)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_SW_S :
    (sixSuffixes (0, -1) [(0, -1), (-1, 0)]).card = 61 := by
  decide +kernel

lemma card_sixSuffixes_SN_E :
    (sixSuffixes (1, 0) [(0, -1), (0, 1)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_SN_W :
    (sixSuffixes (-1, 0) [(0, -1), (0, 1)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_SN_N :
    (sixSuffixes (0, 1) [(0, -1), (0, 1)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_SN_S :
    (sixSuffixes (0, -1) [(0, -1), (0, 1)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_SS_E :
    (sixSuffixes (1, 0) [(0, -1), (0, -1)]).card = 67 := by
  decide +kernel

lemma card_sixSuffixes_SS_W :
    (sixSuffixes (-1, 0) [(0, -1), (0, -1)]).card = 67 := by
  decide +kernel

lemma card_sixSuffixes_SS_N :
    (sixSuffixes (0, 1) [(0, -1), (0, -1)]).card = 0 := by
  decide +kernel

lemma card_sixSuffixes_SS_S :
    (sixSuffixes (0, -1) [(0, -1), (0, -1)]).card = 69 := by
  decide +kernel

lemma card_sixSuffixes_EE {s₀ : GridV} (hs₀ : s₀ ∈ unitSteps) :
    (sixSuffixes s₀ [(1, 0), (1, 0)]).card = sixPrefixCount s₀ [(1, 0), (1, 0)] := by
  simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hs₀
  rcases hs₀ with rfl | rfl | rfl | rfl
  · exact card_sixSuffixes_EE_E
  · exact card_sixSuffixes_EE_W
  · exact card_sixSuffixes_EE_N
  · exact card_sixSuffixes_EE_S

lemma card_sixSuffixes_EW {s₀ : GridV} (hs₀ : s₀ ∈ unitSteps) :
    (sixSuffixes s₀ [(1, 0), (-1, 0)]).card = sixPrefixCount s₀ [(1, 0), (-1, 0)] := by
  simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hs₀
  rcases hs₀ with rfl | rfl | rfl | rfl
  · exact card_sixSuffixes_EW_E
  · exact card_sixSuffixes_EW_W
  · exact card_sixSuffixes_EW_N
  · exact card_sixSuffixes_EW_S

lemma card_sixSuffixes_EN {s₀ : GridV} (hs₀ : s₀ ∈ unitSteps) :
    (sixSuffixes s₀ [(1, 0), (0, 1)]).card = sixPrefixCount s₀ [(1, 0), (0, 1)] := by
  simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hs₀
  rcases hs₀ with rfl | rfl | rfl | rfl
  · exact card_sixSuffixes_EN_E
  · exact card_sixSuffixes_EN_W
  · exact card_sixSuffixes_EN_N
  · exact card_sixSuffixes_EN_S

lemma card_sixSuffixes_ES {s₀ : GridV} (hs₀ : s₀ ∈ unitSteps) :
    (sixSuffixes s₀ [(1, 0), (0, -1)]).card = sixPrefixCount s₀ [(1, 0), (0, -1)] := by
  simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hs₀
  rcases hs₀ with rfl | rfl | rfl | rfl
  · exact card_sixSuffixes_ES_E
  · exact card_sixSuffixes_ES_W
  · exact card_sixSuffixes_ES_N
  · exact card_sixSuffixes_ES_S

lemma card_sixSuffixes_WE {s₀ : GridV} (hs₀ : s₀ ∈ unitSteps) :
    (sixSuffixes s₀ [(-1, 0), (1, 0)]).card = sixPrefixCount s₀ [(-1, 0), (1, 0)] := by
  simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hs₀
  rcases hs₀ with rfl | rfl | rfl | rfl
  · exact card_sixSuffixes_WE_E
  · exact card_sixSuffixes_WE_W
  · exact card_sixSuffixes_WE_N
  · exact card_sixSuffixes_WE_S

lemma card_sixSuffixes_WW {s₀ : GridV} (hs₀ : s₀ ∈ unitSteps) :
    (sixSuffixes s₀ [(-1, 0), (-1, 0)]).card = sixPrefixCount s₀ [(-1, 0), (-1, 0)] := by
  simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hs₀
  rcases hs₀ with rfl | rfl | rfl | rfl
  · exact card_sixSuffixes_WW_E
  · exact card_sixSuffixes_WW_W
  · exact card_sixSuffixes_WW_N
  · exact card_sixSuffixes_WW_S

lemma card_sixSuffixes_WN {s₀ : GridV} (hs₀ : s₀ ∈ unitSteps) :
    (sixSuffixes s₀ [(-1, 0), (0, 1)]).card = sixPrefixCount s₀ [(-1, 0), (0, 1)] := by
  simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hs₀
  rcases hs₀ with rfl | rfl | rfl | rfl
  · exact card_sixSuffixes_WN_E
  · exact card_sixSuffixes_WN_W
  · exact card_sixSuffixes_WN_N
  · exact card_sixSuffixes_WN_S

lemma card_sixSuffixes_WS {s₀ : GridV} (hs₀ : s₀ ∈ unitSteps) :
    (sixSuffixes s₀ [(-1, 0), (0, -1)]).card = sixPrefixCount s₀ [(-1, 0), (0, -1)] := by
  simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hs₀
  rcases hs₀ with rfl | rfl | rfl | rfl
  · exact card_sixSuffixes_WS_E
  · exact card_sixSuffixes_WS_W
  · exact card_sixSuffixes_WS_N
  · exact card_sixSuffixes_WS_S

lemma card_sixSuffixes_NE {s₀ : GridV} (hs₀ : s₀ ∈ unitSteps) :
    (sixSuffixes s₀ [(0, 1), (1, 0)]).card = sixPrefixCount s₀ [(0, 1), (1, 0)] := by
  simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hs₀
  rcases hs₀ with rfl | rfl | rfl | rfl
  · exact card_sixSuffixes_NE_E
  · exact card_sixSuffixes_NE_W
  · exact card_sixSuffixes_NE_N
  · exact card_sixSuffixes_NE_S

lemma card_sixSuffixes_NW {s₀ : GridV} (hs₀ : s₀ ∈ unitSteps) :
    (sixSuffixes s₀ [(0, 1), (-1, 0)]).card = sixPrefixCount s₀ [(0, 1), (-1, 0)] := by
  simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hs₀
  rcases hs₀ with rfl | rfl | rfl | rfl
  · exact card_sixSuffixes_NW_E
  · exact card_sixSuffixes_NW_W
  · exact card_sixSuffixes_NW_N
  · exact card_sixSuffixes_NW_S

lemma card_sixSuffixes_NN {s₀ : GridV} (hs₀ : s₀ ∈ unitSteps) :
    (sixSuffixes s₀ [(0, 1), (0, 1)]).card = sixPrefixCount s₀ [(0, 1), (0, 1)] := by
  simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hs₀
  rcases hs₀ with rfl | rfl | rfl | rfl
  · exact card_sixSuffixes_NN_E
  · exact card_sixSuffixes_NN_W
  · exact card_sixSuffixes_NN_N
  · exact card_sixSuffixes_NN_S

lemma card_sixSuffixes_NS {s₀ : GridV} (hs₀ : s₀ ∈ unitSteps) :
    (sixSuffixes s₀ [(0, 1), (0, -1)]).card = sixPrefixCount s₀ [(0, 1), (0, -1)] := by
  simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hs₀
  rcases hs₀ with rfl | rfl | rfl | rfl
  · exact card_sixSuffixes_NS_E
  · exact card_sixSuffixes_NS_W
  · exact card_sixSuffixes_NS_N
  · exact card_sixSuffixes_NS_S

lemma card_sixSuffixes_SE {s₀ : GridV} (hs₀ : s₀ ∈ unitSteps) :
    (sixSuffixes s₀ [(0, -1), (1, 0)]).card = sixPrefixCount s₀ [(0, -1), (1, 0)] := by
  simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hs₀
  rcases hs₀ with rfl | rfl | rfl | rfl
  · exact card_sixSuffixes_SE_E
  · exact card_sixSuffixes_SE_W
  · exact card_sixSuffixes_SE_N
  · exact card_sixSuffixes_SE_S

lemma card_sixSuffixes_SW {s₀ : GridV} (hs₀ : s₀ ∈ unitSteps) :
    (sixSuffixes s₀ [(0, -1), (-1, 0)]).card = sixPrefixCount s₀ [(0, -1), (-1, 0)] := by
  simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hs₀
  rcases hs₀ with rfl | rfl | rfl | rfl
  · exact card_sixSuffixes_SW_E
  · exact card_sixSuffixes_SW_W
  · exact card_sixSuffixes_SW_N
  · exact card_sixSuffixes_SW_S

lemma card_sixSuffixes_SN {s₀ : GridV} (hs₀ : s₀ ∈ unitSteps) :
    (sixSuffixes s₀ [(0, -1), (0, 1)]).card = sixPrefixCount s₀ [(0, -1), (0, 1)] := by
  simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hs₀
  rcases hs₀ with rfl | rfl | rfl | rfl
  · exact card_sixSuffixes_SN_E
  · exact card_sixSuffixes_SN_W
  · exact card_sixSuffixes_SN_N
  · exact card_sixSuffixes_SN_S

lemma card_sixSuffixes_SS {s₀ : GridV} (hs₀ : s₀ ∈ unitSteps) :
    (sixSuffixes s₀ [(0, -1), (0, -1)]).card = sixPrefixCount s₀ [(0, -1), (0, -1)] := by
  simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hs₀
  rcases hs₀ with rfl | rfl | rfl | rfl
  · exact card_sixSuffixes_SS_E
  · exact card_sixSuffixes_SS_W
  · exact card_sixSuffixes_SS_N
  · exact card_sixSuffixes_SS_S

lemma card_goodSixCodes {s₀ : GridV} (hs₀ : s₀ ∈ unitSteps) :
    (goodSixCodes s₀).card = 543 := by
  rw [goodSixCodes, Finset.card_biUnion (disjoint_sixSuffixes s₀)]
  calc
    _ = ∑ pre ∈ allTwoCodes, sixPrefixCount s₀ pre := by
      apply Finset.sum_congr rfl
      intro pre hpre
      simp only [allTwoCodes, Finset.mem_image, Finset.mem_product] at hpre
      obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ := hpre
      simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;>
        rcases hv with rfl | rfl | rfl | rfl
      all_goals simp only [
        card_sixSuffixes_EE hs₀,
        card_sixSuffixes_EW hs₀,
        card_sixSuffixes_EN hs₀,
        card_sixSuffixes_ES hs₀,
        card_sixSuffixes_WE hs₀,
        card_sixSuffixes_WW hs₀,
        card_sixSuffixes_WN hs₀,
        card_sixSuffixes_WS hs₀,
        card_sixSuffixes_NE hs₀,
        card_sixSuffixes_NW hs₀,
        card_sixSuffixes_NN hs₀,
        card_sixSuffixes_NS hs₀,
        card_sixSuffixes_SE hs₀,
        card_sixSuffixes_SW hs₀,
        card_sixSuffixes_SN hs₀,
        card_sixSuffixes_SS hs₀]
    _ = 543 := by
      have hs₀' := hs₀
      simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hs₀'
      rcases hs₀' with rfl | rfl | rfl | rfl
      all_goals decide +kernel

end FK.PlaneTopology.OrdinaryPrimalSubcritical

#print axioms FK.PlaneTopology.OrdinaryPrimalSubcritical.card_goodSixCodes
