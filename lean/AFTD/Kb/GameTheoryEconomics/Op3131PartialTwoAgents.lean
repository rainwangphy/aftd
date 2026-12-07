import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.IsAlphaPmmsGoods
import AFTD.Kb.GameTheoryEconomics.IsIdenticallyOrdered
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare

/-!
# op_3131_partial_two_agents

Topic: fair_division   Node: 551f2c72b1b7

Provenance: formalization of a published result. Source: arXiv:2612.06515 Sec. 2

For two agents with nonnegative additive valuations that are identically ordered, there exists an allocation that is simultaneously EFX and 1-PMMS.
-/

open Finset

def op_3131_pair_val {m : ℕ} (u : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  min (additive_valuation u (Sᶜ)) (additive_valuation u S)

lemma op_3131_pair_val_comm {m : ℕ} (u : Fin m → ℝ) (S : Finset (Fin m)) :
    op_3131_pair_val u (Sᶜ) = op_3131_pair_val u S := by
  dsimp [op_3131_pair_val]
  rw [compl_compl, min_comm]

lemma op_3131_compl_union_self {m : ℕ} (S : Finset (Fin m)) : Sᶜ ∪ S = univ := by
  ext x; simp; tauto

lemma op_3131_add_val_compl {m : ℕ} (u : Fin m → ℝ) (S : Finset (Fin m)) :
    additive_valuation u (Sᶜ) + additive_valuation u S = additive_valuation u univ := by
  dsimp [additive_valuation]
  rw [← sum_union disjoint_compl_left, op_3131_compl_union_self]

lemma op_3131_add_val_filter_pos {m : ℕ} (u : Fin m → ℝ) (hu : ∀ g, 0 ≤ u g) (S : Finset (Fin m)) :
    additive_valuation u (S.filter (fun g => 0 < u g)) = additive_valuation u S := by
  dsimp [additive_valuation]
  rw [← sum_filter_add_sum_filter_not S (fun g => 0 < u g)]
  have hzero : ∑ x ∈ S.filter (fun g => ¬(0 < u g)), u x = 0 := by
    apply sum_eq_zero
    intro x hx
    simp only [mem_filter] at hx
    have h1 : 0 ≤ u x := hu x
    have h2 : ¬(0 < u x) := hx.2
    linarith
  rw [hzero, add_zero]

lemma op_3131_add_val_filter_pos_compl {m : ℕ} (u : Fin m → ℝ) (hu : ∀ g, 0 ≤ u g) (S : Finset (Fin m)) :
    additive_valuation u ((S.filter (fun g => 0 < u g))ᶜ) = additive_valuation u (Sᶜ) := by
  have h1 := op_3131_add_val_compl u (S.filter (fun g => 0 < u g))
  have h2 := op_3131_add_val_compl u S
  have h3 := op_3131_add_val_filter_pos u hu S
  linarith

lemma op_3131_add_val_insert {m : ℕ} (u0 : Fin m → ℝ) {S : Finset (Fin m)} {g : Fin m} (hg : g ∉ S) :
    additive_valuation u0 (insert g S) = additive_valuation u0 S + u0 g := by
  dsimp [additive_valuation]
  rw [sum_insert hg, add_comm]

lemma op_3131_add_val_mono_erase {m : ℕ} (u : Fin m → ℝ) (hu : ∀ g, 0 ≤ u g)
    (S : Finset (Fin m)) (g : Fin m) (hg : g ∈ S) :
    additive_valuation u (S.erase g) ≤ additive_valuation u S := by
  dsimp [additive_valuation]
  rw [← sum_erase_add S u hg]
  have : 0 ≤ u g := hu g
  linarith

lemma op_3131_pmms_univ_le {m : ℕ} (u : Fin m → ℝ) (B : Finset (Fin m))
    (h : ∀ T, op_3131_pair_val u T ≤ additive_valuation u B) :
    pairwise_maximin_share (additive_valuation u) univ ≤ additive_valuation u B := by
  dsimp [pairwise_maximin_share]
  have : Nonempty { T : Finset (Fin m) // T ⊆ univ } := ⟨⟨∅, empty_subset _⟩⟩
  apply ciSup_le
  intro ⟨T, _⟩
  have := h T
  dsimp [op_3131_pair_val] at this
  rw [min_comm] at this
  exact this

lemma op_3131_pair_val_le_half_total {m : ℕ} (u : Fin m → ℝ) (T : Finset (Fin m)) :
    op_3131_pair_val u T ≤ additive_valuation u univ / 2 := by
  dsimp [op_3131_pair_val]
  have h := op_3131_add_val_compl u T
  linarith [min_le_left (additive_valuation u Tᶜ) (additive_valuation u T),
            min_le_right (additive_valuation u Tᶜ) (additive_valuation u T)]

lemma op_3131_pair_val_le_of_ge_compl {m : ℕ} (u : Fin m → ℝ) {S : Finset (Fin m)}
    (h : additive_valuation u (Sᶜ) ≤ additive_valuation u S) (T : Finset (Fin m)) :
    op_3131_pair_val u T ≤ additive_valuation u S := by
  have h1 := op_3131_pair_val_le_half_total u T
  have h2 := op_3131_add_val_compl u S
  linarith

lemma op_3131_efx_of_max_pair_val {m : ℕ} (u0 : Fin m → ℝ) {S : Finset (Fin m)}
    (hmax : ∀ T, op_3131_pair_val u0 T ≤ op_3131_pair_val u0 S)
    (hle : additive_valuation u0 (Sᶜ) ≤ additive_valuation u0 S)
    (hpos : ∀ g ∈ S, 0 < u0 g)
    (g : Fin m) (hg : g ∈ S) :
    additive_valuation u0 (S.erase g) ≤ additive_valuation u0 (Sᶜ) := by
  by_contra hlt
  have hlt : additive_valuation u0 (Sᶜ) < additive_valuation u0 (S.erase g) := not_le.mp hlt
  have hposg : 0 < u0 g := hpos g hg
  have hnot : g ∉ Sᶜ := by simp [hg]
  let T := S.erase g
  have hTc : Tᶜ = insert g (Sᶜ) := Finset.compl_erase
  have hT_val : additive_valuation u0 (Tᶜ) = additive_valuation u0 (Sᶜ) + u0 g := by
    rw [hTc, op_3131_add_val_insert u0 hnot]
  have h1 : additive_valuation u0 (Sᶜ) < additive_valuation u0 (Tᶜ) := by linarith
  have h2 : additive_valuation u0 (Sᶜ) < additive_valuation u0 T := hlt
  have hmin : additive_valuation u0 (Sᶜ) < op_3131_pair_val u0 T := lt_min h1 h2
  have hpair : op_3131_pair_val u0 S = additive_valuation u0 (Sᶜ) := min_eq_left hle
  have hleT := hmax T
  linarith

lemma op_3131_bundle_union (m : ℕ) (σ : Fin m → Fin 2) :
    bundle_of σ 0 ∪ bundle_of σ 1 = univ := by
  ext x
  simp only [bundle_of, mem_union, mem_filter, mem_univ, true_and, iff_true]
  omega

def op_3131_alloc {m : ℕ} (S : Finset (Fin m)) (g : Fin m) : Fin 2 :=
  if g ∈ S then 1 else 0

lemma op_3131_bundle_0 {m : ℕ} (S : Finset (Fin m)) :
    bundle_of (op_3131_alloc S) 0 = Sᶜ := by
  ext x; simp [bundle_of, op_3131_alloc]

lemma op_3131_bundle_1 {m : ℕ} (S : Finset (Fin m)) :
    bundle_of (op_3131_alloc S) 1 = S := by
  ext x; simp [bundle_of, op_3131_alloc]

lemma op_3131_fin2_cases (i j : Fin 2) (h : i ≠ j) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  revert i j h; decide

/-- Simultaneous EFX and 1-PMMS allocation existence for two agents under identical rankings. -/
theorem op_3131_partial_two_agents :
    ∀ (m : ℕ) (u : Fin 2 → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g)
      (h_rank : is_identically_ordered u),
      ∃ σ : Fin m → Fin 2, is_efx_goods u σ ∧ is_alpha_pmms_goods 1 u σ := by
  intro m u hu _h_rank
  have : Nonempty (Finset (Fin m)) := ⟨∅⟩
  obtain ⟨T0, hT0⟩ := Finite.exists_max (op_3131_pair_val (u 0))
  have hex : ∃ S0 : Finset (Fin m), (∀ T, op_3131_pair_val (u 0) T ≤ op_3131_pair_val (u 0) S0) ∧
      additive_valuation (u 0) (S0ᶜ) ≤ additive_valuation (u 0) S0 := by
    by_cases h : additive_valuation (u 0) (T0ᶜ) ≤ additive_valuation (u 0) T0
    · exact ⟨T0, hT0, h⟩
    · have h' : additive_valuation (u 0) T0 ≤ additive_valuation (u 0) (T0ᶜ) := le_of_lt (not_le.mp h)
      refine ⟨T0ᶜ, fun T => ?_, by rw [compl_compl]; exact h'⟩
      rw [op_3131_pair_val_comm]
      exact hT0 T
  obtain ⟨S0, hS0_max, hS0_le⟩ := hex
  let S := S0.filter (fun g => 0 < u 0 g)
  have hS_val : additive_valuation (u 0) S = additive_valuation (u 0) S0 :=
    op_3131_add_val_filter_pos (u 0) (hu 0) S0
  have hSc_val : additive_valuation (u 0) (Sᶜ) = additive_valuation (u 0) (S0ᶜ) :=
    op_3131_add_val_filter_pos_compl (u 0) (hu 0) S0
  have hS_le : additive_valuation (u 0) (Sᶜ) ≤ additive_valuation (u 0) S := by
    rw [hSc_val, hS_val]; exact hS0_le
  have hS_pair : op_3131_pair_val (u 0) S = op_3131_pair_val (u 0) S0 := by
    dsimp [op_3131_pair_val]
    rw [hSc_val, hS_val]
  have hS_max : ∀ T, op_3131_pair_val (u 0) T ≤ op_3131_pair_val (u 0) S := by
    intro T
    rw [hS_pair]
    exact hS0_max T
  have hS_pos : ∀ g ∈ S, 0 < u 0 g := by
    intro g hg
    exact (mem_filter.mp hg).2
  have h_u0_Sc_le_S : ∀ g ∈ Sᶜ, additive_valuation (u 0) (Sᶜ.erase g) ≤ additive_valuation (u 0) S := by
    intro g hg
    have := op_3131_add_val_mono_erase (u 0) (hu 0) (Sᶜ) g hg
    linarith
  have h_u0_S_le_Sc : ∀ g ∈ S, additive_valuation (u 0) (S.erase g) ≤ additive_valuation (u 0) (Sᶜ) := by
    intro g hg
    exact op_3131_efx_of_max_pair_val (u 0) hS_max hS_le hS_pos g hg
  have h_u0_pmms_Sc : ∀ T, op_3131_pair_val (u 0) T ≤ additive_valuation (u 0) (Sᶜ) := by
    intro T
    have := hS_max T
    dsimp [op_3131_pair_val] at this
    rw [min_eq_left hS_le] at this
    exact this
  have h_u0_pmms_S : ∀ T, op_3131_pair_val (u 0) T ≤ additive_valuation (u 0) S := by
    intro T
    have := h_u0_pmms_Sc T
    linarith
  by_cases hchoice : additive_valuation (u 1) (Sᶜ) ≤ additive_valuation (u 1) S
  · refine ⟨op_3131_alloc S, ?_, ?_⟩
    · intro i j hij
      rcases op_3131_fin2_cases i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [op_3131_bundle_0, op_3131_bundle_1]
        exact h_u0_S_le_Sc
      · rw [op_3131_bundle_0, op_3131_bundle_1]
        intro g hg
        have := op_3131_add_val_mono_erase (u 1) (hu 1) (Sᶜ) g hg
        linarith
    · intro i j hij
      have hunion : bundle_of (op_3131_alloc S) i ∪ bundle_of (op_3131_alloc S) j = univ := by
        rcases op_3131_fin2_cases i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact op_3131_bundle_union m _
        · rw [union_comm]; exact op_3131_bundle_union m _
      rw [hunion, one_mul]
      rcases op_3131_fin2_cases i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [op_3131_bundle_0]
        exact op_3131_pmms_univ_le (u 0) (Sᶜ) h_u0_pmms_Sc
      · rw [op_3131_bundle_1]
        exact op_3131_pmms_univ_le (u 1) S (op_3131_pair_val_le_of_ge_compl (u 1) hchoice)
  · have hchoice' : additive_valuation (u 1) ((Sᶜ)ᶜ) ≤ additive_valuation (u 1) (Sᶜ) := by
      rw [compl_compl]
      exact le_of_lt (not_le.mp hchoice)
    refine ⟨op_3131_alloc (Sᶜ), ?_, ?_⟩
    · intro i j hij
      rcases op_3131_fin2_cases i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [op_3131_bundle_0, op_3131_bundle_1, compl_compl]
        exact h_u0_Sc_le_S
      · rw [op_3131_bundle_0, op_3131_bundle_1, compl_compl]
        intro g hg
        have := op_3131_add_val_mono_erase (u 1) (hu 1) S g hg
        linarith
    · intro i j hij
      have hunion : bundle_of (op_3131_alloc (Sᶜ)) i ∪ bundle_of (op_3131_alloc (Sᶜ)) j = univ := by
        rcases op_3131_fin2_cases i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact op_3131_bundle_union m _
        · rw [union_comm]; exact op_3131_bundle_union m _
      rw [hunion, one_mul]
      rcases op_3131_fin2_cases i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [op_3131_bundle_0, compl_compl]
        exact op_3131_pmms_univ_le (u 0) S h_u0_pmms_S
      · rw [op_3131_bundle_1]
        exact op_3131_pmms_univ_le (u 1) (Sᶜ) (op_3131_pair_val_le_of_ge_compl (u 1) hchoice')
