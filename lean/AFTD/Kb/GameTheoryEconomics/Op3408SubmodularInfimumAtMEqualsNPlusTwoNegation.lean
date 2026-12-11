import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsAlphaPmms
import AFTD.Kb.GameTheoryEconomics.IsSubmodular
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare

/-!
# op_3408_submodular_infimum_at_m_equals_n_plus_two_negation

Topic: fair_division   Node: a1e162a6311a

Provenance: formalization of a published result. Source: arXiv:2612.14349 Sec. 6, open problem 3

It is not the case that for every integer n at least 2, every normalized monotone submodular valuation profile v on n agents and n+2 goods admits an allocation that is (5/6)-PMMS when n = 2 and (6/7)-PMMS when n at least 3.
-/

private def op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_A0 : Fin 4 → Finset (Fin 4)
  | 0 => {1,3}
  | 1 => {0,2}
  | 2 => {1,2}
  | 3 => {0,3}

private def op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_A1 : Fin 4 → Finset (Fin 4)
  | 0 => {1,3}
  | 1 => {1,2}
  | 2 => {0,2}
  | 3 => {0,3}

private def op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA (S : Finset (Fin 4)) : ℕ :=
  (S.biUnion op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_A0).card
private def op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB (S : Finset (Fin 4)) : ℕ :=
  (S.biUnion op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_A1).card
private def op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0 (S : Finset (Fin 4)) : ℝ :=
  (op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA S : ℝ)
private def op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1 (S : Finset (Fin 4)) : ℝ :=
  (op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB S : ℝ)

private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA_zero :
    op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA ∅ = 0 := by decide
private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB_zero :
    op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB ∅ = 0 := by decide
private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA_mono_nat :
    ∀ S T : Finset (Fin 4),
      S ⊆ T →
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA S ≤
        op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA T := by decide
private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB_mono_nat :
    ∀ S T : Finset (Fin 4),
      S ⊆ T →
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB S ≤
        op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB T := by decide
private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA_sub_nat :
    ∀ (S T : Finset (Fin 4)) (j : Fin 4), S ⊆ T → j ∉ T →
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA (insert j T) -
        op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA T ≤
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA (insert j S) -
        op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA S := by decide
private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB_sub_nat :
    ∀ (S T : Finset (Fin 4)) (j : Fin 4), S ⊆ T → j ∉ T →
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB (insert j T) -
        op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB T ≤
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB (insert j S) -
        op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB S := by decide
private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA_le_four :
    ∀ S : Finset (Fin 4),
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA S ≤ 4 := by decide
private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB_le_four :
    ∀ S : Finset (Fin 4),
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB S ≤ 4 := by decide
private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA_eq_four :
    ∀ S : Finset (Fin 4),
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA S = 4 ↔
        ((0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S) ∨ ((2 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S) := by decide
private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB_eq_four :
    ∀ S : Finset (Fin 4),
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB S = 4 ↔
        ((0 : Fin 4) ∈ S ∧ (2 : Fin 4) ∈ S) ∨ ((1 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S) := by decide
private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_no_both_pairs :
    ∀ S0 S1 : Finset (Fin 4), Disjoint S0 S1 →
    ¬ ((((0 : Fin 4) ∈ S0 ∧ (1 : Fin 4) ∈ S0) ∨
         ((2 : Fin 4) ∈ S0 ∧ (3 : Fin 4) ∈ S0)) ∧
       ((((0 : Fin 4) ∈ S1 ∧ (2 : Fin 4) ∈ S1) ∨
         ((1 : Fin 4) ∈ S1 ∧ (3 : Fin 4) ∈ S1)))) := by decide

private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0_zero :
    op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0 ∅ = 0 := by
  simp [op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0,
    op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA_zero]
private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1_zero :
    op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1 ∅ = 0 := by
  simp [op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1,
    op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB_zero]

private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0_mono :
    Monotone op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0 := by
  intro S T hST
  have h := op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA_mono_nat S T hST
  dsimp [op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0]
  exact_mod_cast h

private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1_mono :
    Monotone op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1 := by
  intro S T hST
  have h := op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB_mono_nat S T hST
  dsimp [op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1]
  exact_mod_cast h

private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0_sub :
    is_submodular op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0 := by
  intro S T j hST hj
  have hnat := op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA_sub_nat S T j hST hj
  have hT : op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA T ≤
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA (insert j T) :=
    op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA_mono_nat T (insert j T) (by simp)
  have hS : op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA S ≤
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA (insert j S) :=
    op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA_mono_nat S (insert j S) (by simp)
  dsimp [op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0]
  rw [← Nat.cast_sub hT, ← Nat.cast_sub hS]
  exact_mod_cast hnat

private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1_sub :
    is_submodular op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1 := by
  intro S T j hST hj
  have hnat := op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB_sub_nat S T j hST hj
  have hT : op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB T ≤
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB (insert j T) :=
    op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB_mono_nat T (insert j T) (by simp)
  have hS : op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB S ≤
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB (insert j S) :=
    op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB_mono_nat S (insert j S) (by simp)
  dsimp [op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1]
  rw [← Nat.cast_sub hT, ← Nat.cast_sub hS]
  exact_mod_cast hnat

private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_pmms_v0 :
    pairwise_maximin_share op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0
      Finset.univ = 4 := by
  let f : {T : Finset (Fin 4) // T ≤ Finset.univ} → ℝ :=
    fun T => min (op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0 T.1)
      (op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0 (Finset.univ \ T.1))
  have hmin_le : ∀ T : {T : Finset (Fin 4) // T ≤ Finset.univ}, f T ≤ 4 := by
    intro T
    have h1 : op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA T.1 ≤ 4 :=
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA_le_four T.1
    have h1' : op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0 T.1 ≤ 4 := by
      dsimp [op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0]
      exact_mod_cast h1
    exact le_trans (min_le_left _ _) h1'
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨4, ?_⟩
    rintro _ ⟨T, rfl⟩
    exact hmin_le T
  have hnonempty : Nonempty {T : Finset (Fin 4) // T ≤ Finset.univ} :=
    ⟨⟨∅, by simp⟩⟩
  haveI := hnonempty
  have hupper : iSup f ≤ 4 := ciSup_le hmin_le
  let T0 : {T : Finset (Fin 4) // T ≤ Finset.univ} := ⟨({0,1} : Finset (Fin 4)), by simp⟩
  have hleft : op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA T0.1 = 4 := by decide
  have hright : op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA
      (Finset.univ \ T0.1) = 4 := by decide
  have hT0 : f T0 = 4 := by
    dsimp [f, op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0, T0]
    rw [hleft, hright]
    norm_num
  have hlower : (4 : ℝ) ≤ iSup f := by
    calc
      (4 : ℝ) = f T0 := hT0.symm
      _ ≤ iSup f := le_ciSup hbdd _
  have : iSup f = 4 := le_antisymm hupper hlower
  simpa [pairwise_maximin_share, f] using this

private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_pmms_v1 :
    pairwise_maximin_share op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1
      Finset.univ = 4 := by
  let f : {T : Finset (Fin 4) // T ≤ Finset.univ} → ℝ :=
    fun T => min (op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1 T.1)
      (op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1 (Finset.univ \ T.1))
  have hmin_le : ∀ T : {T : Finset (Fin 4) // T ≤ Finset.univ}, f T ≤ 4 := by
    intro T
    have h1 : op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB T.1 ≤ 4 :=
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB_le_four T.1
    have h1' : op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1 T.1 ≤ 4 := by
      dsimp [op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1]
      exact_mod_cast h1
    exact le_trans (min_le_left _ _) h1'
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨4, ?_⟩
    rintro _ ⟨T, rfl⟩
    exact hmin_le T
  have hnonempty : Nonempty {T : Finset (Fin 4) // T ≤ Finset.univ} :=
    ⟨⟨∅, by simp⟩⟩
  haveI := hnonempty
  have hupper : iSup f ≤ 4 := ciSup_le hmin_le
  let T0 : {T : Finset (Fin 4) // T ≤ Finset.univ} := ⟨({0,2} : Finset (Fin 4)), by simp⟩
  have hleft : op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB T0.1 = 4 := by decide
  have hright : op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB
      (Finset.univ \ T0.1) = 4 := by decide
  have hT0 : f T0 = 4 := by
    dsimp [f, op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1, T0]
    rw [hleft, hright]
    norm_num
  have hlower : (4 : ℝ) ≤ iSup f := by
    calc
      (4 : ℝ) = f T0 := hT0.symm
      _ ≤ iSup f := le_ciSup hbdd _
  have : iSup f = 4 := le_antisymm hupper hlower
  simpa [pairwise_maximin_share, f] using this

private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_bundle_union {m : ℕ}
    (σ : Fin m → Fin 2) :
    bundle_of σ (0 : Fin 2) ∪ bundle_of σ (1 : Fin 2) = Finset.univ := by
  ext x
  rw [bundle_of, bundle_of]
  rw [Finset.mem_union, Finset.mem_filter_univ, Finset.mem_filter_univ]
  simp only [Finset.mem_univ]
  constructor
  · intro _; trivial
  · intro _
    omega

private lemma op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_bundle_disjoint {m : ℕ}
    (σ : Fin m → Fin 2) :
    Disjoint (bundle_of σ (0 : Fin 2)) (bundle_of σ (1 : Fin 2)) := by
  rw [Finset.disjoint_left]
  intro x hx0 hx1
  rw [bundle_of] at hx0
  rw [Finset.mem_filter_univ] at hx0
  rw [bundle_of] at hx1
  rw [Finset.mem_filter_univ] at hx1
  exact zero_ne_one (hx0.symm.trans hx1)

/-- Refutation of the exact 5/6 and 6/7 PMMS infimum conjecture for submodular valuations at m = n + 2. -/
theorem op_3408_submodular_infimum_at_m_equals_n_plus_two_negation :
    ¬ ∀ (n : ℕ) (hn : 2 ≤ n) (v : Fin n → Finset (Fin (n + 2)) → ℝ),
      (∀ i, v i ∅ = 0 ∧ Monotone (v i) ∧ is_submodular (v i)) →
      ∃ σ : Fin (n + 2) → Fin n, is_alpha_pmms (if n = 2 then (5 : ℝ) / 6 else 6 / 7) v σ := by
  intro h
  let v : Fin 2 → Finset (Fin (2 + 2)) → ℝ := fun i S =>
    if i = 0 then op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0 S
    else op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1 S
  have hv : ∀ i, v i ∅ = 0 ∧ Monotone (v i) ∧ is_submodular (v i) := by
    intro i
    fin_cases i
    · simp [v, op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0_zero,
        op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0_mono,
        op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0_sub]
    · simp [v, op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1_zero,
        op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1_mono,
        op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1_sub]
  obtain ⟨σ, hσ⟩ := h 2 (by norm_num) v hv
  have hσ' : is_alpha_pmms (5 / 6 : ℝ) v σ := by simpa using hσ
  have h0raw := hσ' (0 : Fin 2) (1 : Fin 2) (by decide)
  have h1raw := hσ' (1 : Fin 2) (0 : Fin 2) (by decide)
  have h0 : (10 / 3 : ℝ) ≤
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0 (bundle_of σ (0 : Fin 2)) := by
    rw [op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_bundle_union σ] at h0raw
    have hp : pairwise_maximin_share (v (0 : Fin 2)) Finset.univ = 4 := by
      simpa [v] using op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_pmms_v0
    rw [hp] at h0raw
    have h' : (5 / 6 : ℝ) * 4 ≤
        op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0 (bundle_of σ (0 : Fin 2)) := by
      simpa [v] using h0raw
    norm_num at h' ⊢
    exact h'
  have h1 : (10 / 3 : ℝ) ≤
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1 (bundle_of σ (1 : Fin 2)) := by
    rw [Finset.union_comm (bundle_of σ (1 : Fin 2)) (bundle_of σ (0 : Fin 2)),
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_bundle_union σ] at h1raw
    have hp : pairwise_maximin_share (v (1 : Fin 2)) Finset.univ = 4 := by
      simpa [v] using op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_pmms_v1
    rw [hp] at h1raw
    have h' : (5 / 6 : ℝ) * 4 ≤
        op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1 (bundle_of σ (1 : Fin 2)) := by
      simpa [v] using h1raw
    norm_num at h' ⊢
    exact h'
  have hc0 : op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA
      (bundle_of σ (0 : Fin 2)) = 4 := by
    have hlt : (3 : ℝ) <
        (op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA
          (bundle_of σ (0 : Fin 2)) : ℝ) := by
      dsimp [op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v0] at h0
      linarith
    have hltn : 3 < op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA
        (bundle_of σ (0 : Fin 2)) := by exact_mod_cast hlt
    have hle : op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA
        (bundle_of σ (0 : Fin 2)) ≤ 4 :=
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA_le_four _
    omega
  have hc1 : op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB
      (bundle_of σ (1 : Fin 2)) = 4 := by
    have hlt : (3 : ℝ) <
        (op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB
          (bundle_of σ (1 : Fin 2)) : ℝ) := by
      dsimp [op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_v1] at h1
      linarith
    have hltn : 3 < op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB
        (bundle_of σ (1 : Fin 2)) := by exact_mod_cast hlt
    have hle : op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB
        (bundle_of σ (1 : Fin 2)) ≤ 4 :=
      op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB_le_four _
    omega
  have hp0 := (op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covA_eq_four
    (bundle_of σ (0 : Fin 2))).mp hc0
  have hp1 := (op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_covB_eq_four
    (bundle_of σ (1 : Fin 2))).mp hc1
  exact op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_no_both_pairs
    (bundle_of σ (0 : Fin 2)) (bundle_of σ (1 : Fin 2))
    (op_3408_submodular_infimum_at_m_equals_n_plus_two_negation_bundle_disjoint σ) ⟨hp0, hp1⟩
