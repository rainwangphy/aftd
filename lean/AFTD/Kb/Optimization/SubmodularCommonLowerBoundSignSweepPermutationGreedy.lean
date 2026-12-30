import AFTD.Prelude
import AFTD.Kb.Optimization.SubmodularPermutationGreedyState
import AFTD.Kb.Optimization.SubmodularPermPrefix
import AFTD.Kb.Optimization.SubmodularPermPrefixZero
import AFTD.Kb.Optimization.SubmodularPrefixMarginal
import AFTD.Kb.Optimization.SubmodularPermutationGreedy
import AFTD.Kb.Optimization.SubmodularSignSweep
import AFTD.Kb.GameTheoryEconomics.IsSubmodular

/-!
# submodular_common_lower_bound_sign_sweep_permutation_greedy

Topic: submodular   Node: 8e2de5581e14

Provenance: formalization of a published result. Source: arXiv:2612.43047 Lemma 3.4

For any function f : Finset (Fin n) → ℝ satisfying is_submodular f and any permutation π : Equiv.Perm (Fin n), the SignSweep output satisfies f (submodular_sign_sweep f π) ≥ f ∅ + ∑ i : Fin n, max (submodular_prefix_marginal f π i) 0 and the PermutationGreedy output satisfies f (submodular_permutation_greedy f π) ≥ f ∅ + ∑ i : Fin n, max (submodular_prefix_marginal f π i) 0.
-/

theorem submodular_common_lower_bound_sign_sweep_permutation_greedy_prefix_succ {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    submodular_perm_prefix π (i.val + 1) = insert (π i) (submodular_perm_prefix π i.val) := by
  dsimp [submodular_perm_prefix]
  have hfilt : (Finset.univ.filter (fun (j : Fin n) => (j : ℕ) < i.val + 1)) =
      insert i (Finset.univ.filter (fun (j : Fin n) => (j : ℕ) < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    omega
  rw [hfilt, Finset.map_insert]
  rfl

theorem submodular_common_lower_bound_sign_sweep_permutation_greedy_not_mem_prefix {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    π i ∉ submodular_perm_prefix π i.val := by
  dsimp [submodular_perm_prefix]
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  rintro ⟨j, hj, heq⟩
  have : j = i := π.injective heq
  subst this
  omega

theorem submodular_common_lower_bound_sign_sweep_permutation_greedy_sum_prefix_marginal_eq_sum_range {n : ℕ} (f : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, max (submodular_prefix_marginal f π i) 0) =
      ∑ t ∈ Finset.range n, max (f (submodular_perm_prefix π (t + 1)) - f (submodular_perm_prefix π t)) 0 := by
  have : ∀ i : Fin n, submodular_prefix_marginal f π i =
      f (submodular_perm_prefix π (i.val + 1)) - f (submodular_perm_prefix π i.val) := fun _ => rfl
  simp_rw [this]
  rw [← Finset.sum_range (fun t => max (f (submodular_perm_prefix π (t + 1)) - f (submodular_perm_prefix π t)) 0)]

lemma submodular_common_lower_bound_sign_sweep_permutation_greedy_lower_bound_from_step_bounds {n : ℕ} (f : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n))
    (A : ℕ → Finset (Fin n)) (hA0 : A 0 = ∅)
    (hstep : ∀ t, t < n → f (A (t + 1)) - f (A t) ≥
      max (f (submodular_perm_prefix π (t + 1)) - f (submodular_perm_prefix π t)) 0) :
    f (A n) ≥ f ∅ + ∑ i : Fin n, max (submodular_prefix_marginal f π i) 0 := by
  have h_sum : ∑ t ∈ Finset.range n, (f (A (t + 1)) - f (A t)) = f (A n) - f ∅ := by
    rw [Finset.sum_range_sub (fun t => f (A t)) n, hA0]
  have h_le : ∑ t ∈ Finset.range n, max (f (submodular_perm_prefix π (t + 1)) - f (submodular_perm_prefix π t)) 0 ≤
      ∑ t ∈ Finset.range n, (f (A (t + 1)) - f (A t)) := by
    apply Finset.sum_le_sum
    intro t ht
    exact hstep t (Finset.mem_range.mp ht)
  rw [submodular_common_lower_bound_sign_sweep_permutation_greedy_sum_prefix_marginal_eq_sum_range]
  linarith

noncomputable def submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix {n : ℕ} (f : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) (t : ℕ) :
    Finset (Fin n) :=
  (Finset.univ.filter (fun (i : Fin n) => (i : ℕ) < t ∧ 0 < submodular_prefix_marginal f π i)).map π.toEmbedding

lemma submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix_zero {n : ℕ} (f : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix f π 0 = ∅ := by
  dsimp [submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix]
  have : (Finset.univ.filter (fun (i : Fin n) => (i : ℕ) < 0 ∧ 0 < submodular_prefix_marginal f π i)) = ∅ := by
    ext i
    simp
  rw [this, Finset.map_empty]

lemma submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix_self {n : ℕ} (f : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix f π n = submodular_sign_sweep f π := by
  dsimp [submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix, submodular_sign_sweep]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have : i.val < n := i.is_lt
  simp [this]

lemma submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix_subset_perm_prefix {n : ℕ} (f : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) (t : ℕ) :
    submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix f π t ⊆ submodular_perm_prefix π t := by
  dsimp [submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix, submodular_perm_prefix]
  apply Finset.map_subset_map.mpr
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.1

lemma submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix_succ_pos {n : ℕ} (f : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n))
    (t : ℕ) (ht : t < n) (hpos : 0 < submodular_prefix_marginal f π ⟨t, ht⟩) :
    submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix f π (t + 1) =
      insert (π ⟨t, ht⟩) (submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix f π t) := by
  dsimp [submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix]
  let i : Fin n := ⟨t, ht⟩
  have hfilt : (Finset.univ.filter (fun (j : Fin n) => (j : ℕ) < t + 1 ∧ 0 < submodular_prefix_marginal f π j)) =
      insert i (Finset.univ.filter (fun (j : Fin n) => (j : ℕ) < t ∧ 0 < submodular_prefix_marginal f π j)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hj_lt, hj_pos⟩
      have : j.val ≤ t := Nat.lt_succ_iff.mp hj_lt
      rcases eq_or_lt_of_le this with h_eq | h_lt
      · left; ext; exact h_eq
      · right; exact ⟨h_lt, hj_pos⟩
    · rintro (rfl | ⟨hj_lt, hj_pos⟩)
      · exact ⟨Nat.lt_succ_self t, hpos⟩
      · exact ⟨Nat.lt_trans hj_lt (Nat.lt_succ_self t), hj_pos⟩
  rw [hfilt, Finset.map_insert]
  rfl

lemma submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix_succ_nonpos {n : ℕ} (f : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n))
    (t : ℕ) (ht : t < n) (hnonpos : ¬ (0 < submodular_prefix_marginal f π ⟨t, ht⟩)) :
    submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix f π (t + 1) =
      submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix f π t := by
  dsimp [submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix]
  let i : Fin n := ⟨t, ht⟩
  have hfilt : (Finset.univ.filter (fun (j : Fin n) => (j : ℕ) < t + 1 ∧ 0 < submodular_prefix_marginal f π j)) =
      (Finset.univ.filter (fun (j : Fin n) => (j : ℕ) < t ∧ 0 < submodular_prefix_marginal f π j)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj_lt, hj_pos⟩
      have : j.val ≤ t := Nat.lt_succ_iff.mp hj_lt
      rcases eq_or_lt_of_le this with h_eq | h_lt
      · have : j = i := Fin.ext h_eq
        subst this
        exact False.elim (hnonpos hj_pos)
      · exact ⟨h_lt, hj_pos⟩
    · rintro ⟨hj_lt, hj_pos⟩
      exact ⟨Nat.lt_trans hj_lt (Nat.lt_succ_self t), hj_pos⟩
  rw [hfilt]

lemma submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_step_bound {n : ℕ} (f : Finset (Fin n) → ℝ) (hf : is_submodular f)
    (π : Equiv.Perm (Fin n)) (t : ℕ) (ht : t < n) :
    f (submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix f π (t + 1)) -
      f (submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix f π t) ≥
      max (f (submodular_perm_prefix π (t + 1)) - f (submodular_perm_prefix π t)) 0 := by
  let i : Fin n := ⟨t, ht⟩
  have hprefix : submodular_perm_prefix π (t + 1) = insert (π i) (submodular_perm_prefix π t) := by
    rw [show t + 1 = i.val + 1 from rfl, submodular_common_lower_bound_sign_sweep_permutation_greedy_prefix_succ]
  have hsub_le : submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix f π t ⊆ submodular_perm_prefix π t :=
    submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix_subset_perm_prefix f π t
  have hnotin : π i ∉ submodular_perm_prefix π t :=
    submodular_common_lower_bound_sign_sweep_permutation_greedy_not_mem_prefix π i
  have hsub : f (insert (π i) (submodular_perm_prefix π t)) - f (submodular_perm_prefix π t) ≤
      f (insert (π i) (submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix f π t)) -
        f (submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix f π t) :=
    hf (submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix f π t) (submodular_perm_prefix π t) (π i) hsub_le hnotin
  have hmarg : submodular_prefix_marginal f π i =
      f (submodular_perm_prefix π (t + 1)) - f (submodular_perm_prefix π t) := rfl
  by_cases hpos : 0 < submodular_prefix_marginal f π i
  · rw [submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix_succ_pos f π t ht hpos]
    rw [← hprefix] at hsub
    exact max_le hsub (by linarith [hpos, hmarg, hsub])
  · rw [submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix_succ_nonpos f π t ht hpos]
    rw [← hprefix] at hsub
    have hle0 : f (submodular_perm_prefix π (t + 1)) - f (submodular_perm_prefix π t) ≤ 0 := by
      linarith [hmarg]
    exact max_le (by linarith) (by linarith)

lemma submodular_common_lower_bound_sign_sweep_permutation_greedy_greedy_state_subset_prefix {n : ℕ} (f : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) (t : ℕ) :
    submodular_permutation_greedy_state f π t ⊆ submodular_perm_prefix π t := by
  induction t with
  | zero =>
    rw [submodular_permutation_greedy_state.eq_1, submodular_perm_prefix_zero]
  | succ t ih =>
    rw [submodular_permutation_greedy_state.eq_2]
    by_cases h : t < n
    · rw [dif_pos h]
      dsimp
      split_ifs with h_inc
      · rw [show t + 1 = (⟨t, h⟩ : Fin n).val + 1 from rfl, submodular_common_lower_bound_sign_sweep_permutation_greedy_prefix_succ]
        exact Finset.insert_subset_insert (π ⟨t, h⟩) ih
      · have h_le : submodular_perm_prefix π t ⊆ submodular_perm_prefix π (t + 1) := by
          rw [show t + 1 = (⟨t, h⟩ : Fin n).val + 1 from rfl, submodular_common_lower_bound_sign_sweep_permutation_greedy_prefix_succ]
          exact Finset.subset_insert (π ⟨t, h⟩) (submodular_perm_prefix π t)
        exact ih.trans h_le
    · rw [dif_neg h]
      have h_le : submodular_perm_prefix π t ⊆ submodular_perm_prefix π (t + 1) := by
        dsimp [submodular_perm_prefix]
        apply Finset.map_subset_map.mpr
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        omega
      exact ih.trans h_le

lemma submodular_common_lower_bound_sign_sweep_permutation_greedy_greedy_step_bound {n : ℕ} (f : Finset (Fin n) → ℝ) (hf : is_submodular f)
    (π : Equiv.Perm (Fin n)) (t : ℕ) (ht : t < n) :
    f (submodular_permutation_greedy_state f π (t + 1)) - f (submodular_permutation_greedy_state f π t) ≥
      max (f (submodular_perm_prefix π (t + 1)) - f (submodular_perm_prefix π t)) 0 := by
  let i : Fin n := ⟨t, ht⟩
  have hprefix : submodular_perm_prefix π (t + 1) = insert (π i) (submodular_perm_prefix π t) := by
    rw [show t + 1 = i.val + 1 from rfl, submodular_common_lower_bound_sign_sweep_permutation_greedy_prefix_succ]
  have hsub_le : submodular_permutation_greedy_state f π t ⊆ submodular_perm_prefix π t :=
    submodular_common_lower_bound_sign_sweep_permutation_greedy_greedy_state_subset_prefix f π t
  have hnotin : π i ∉ submodular_perm_prefix π t :=
    submodular_common_lower_bound_sign_sweep_permutation_greedy_not_mem_prefix π i
  have hsub : f (insert (π i) (submodular_perm_prefix π t)) - f (submodular_perm_prefix π t) ≤
      f (insert (π i) (submodular_permutation_greedy_state f π t)) -
        f (submodular_permutation_greedy_state f π t) :=
    hf (submodular_permutation_greedy_state f π t) (submodular_perm_prefix π t) (π i) hsub_le hnotin
  rw [submodular_permutation_greedy_state.eq_2, dif_pos ht]
  dsimp
  rw [hprefix]
  split_ifs with h_inc
  · exact max_le hsub (by linarith)
  · exact max_le (by linarith) (by linarith)

/-- Common lower bound on the output values of SignSweep and PermutationGreedy. -/
theorem submodular_common_lower_bound_sign_sweep_permutation_greedy {n : ℕ} (f : Finset (Fin n) → ℝ)
    (hf : is_submodular f) (π : Equiv.Perm (Fin n)) :
    f (submodular_sign_sweep f π) ≥ f ∅ + ∑ i : Fin n, max (submodular_prefix_marginal f π i) 0 ∧
    f (submodular_permutation_greedy f π) ≥ f ∅ + ∑ i : Fin n, max (submodular_prefix_marginal f π i) 0 := by
  constructor
  · have h_sign := submodular_common_lower_bound_sign_sweep_permutation_greedy_lower_bound_from_step_bounds f π
      (submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix f π)
      (submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix_zero f π)
      (submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_step_bound f hf π)
    rw [submodular_common_lower_bound_sign_sweep_permutation_greedy_sign_sweep_prefix_self] at h_sign
    exact h_sign
  · have h_greedy := submodular_common_lower_bound_sign_sweep_permutation_greedy_lower_bound_from_step_bounds f π
      (submodular_permutation_greedy_state f π)
      (submodular_permutation_greedy_state.eq_1 f π)
      (submodular_common_lower_bound_sign_sweep_permutation_greedy_greedy_step_bound f hf π)
    exact h_greedy
