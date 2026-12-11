import AFTD.Prelude
import AFTD.Kb.Tcs.OptimalBiasedCompetitiveRatio

/-!
# op_3492_optimal_ratio_le_nine

Topic: online_algorithms   Node: 241838cc8126

Provenance: formalization of a published result. Source: arXiv:2612.17040 Sec. 5

For every real p with 0 < p and p < 1, optimalBiasedCompetitiveRatio p ≤ 9.
-/

lemma op_3492_optimal_ratio_le_nine_sInf_le_nine (s : Set ℝ) (h9 : 9 ∈ s) : sInf s ≤ 9 := by
  by_cases h : BddBelow s
  · exact csInf_le h h9
  · rw [Real.sInf_of_not_bddBelow h]
    norm_num

open Classical

def op_3492_optimal_ratio_le_nine_strat : Bool × (ℕ → ℝ) := (true, fun i => (2 : ℝ) ^ i)

lemma op_3492_optimal_ratio_le_nine_strat_pos (i : ℕ) : 0 < op_3492_optimal_ratio_le_nine_strat.2 i := by
  dsimp [op_3492_optimal_ratio_le_nine_strat]
  positivity

lemma op_3492_optimal_ratio_le_nine_strat_lt_add_two (i : ℕ) :
    op_3492_optimal_ratio_le_nine_strat.2 i < op_3492_optimal_ratio_le_nine_strat.2 (i + 2) := by
  dsimp [op_3492_optimal_ratio_le_nine_strat]
  have : (2 : ℝ) ^ i < (2 : ℝ) ^ (i + 2) := by
    apply pow_lt_pow_right₀ (by norm_num) (by omega)
  exact this

lemma op_3492_optimal_ratio_le_nine_strat_unbounded (M : ℝ) :
    ∃ i, M < op_3492_optimal_ratio_le_nine_strat.2 (2 * i) ∧
         M < op_3492_optimal_ratio_le_nine_strat.2 (2 * i + 1) := by
  dsimp [op_3492_optimal_ratio_le_nine_strat]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  use n
  refine ⟨?_, ?_⟩
  · have : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * n) := by
      apply pow_le_pow_right₀ (by norm_num) (by omega)
    exact lt_of_lt_of_le hn this
  · have : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * n + 1) := by
      apply pow_le_pow_right₀ (by norm_num) (by omega)
    exact lt_of_lt_of_le hn this

lemma op_3492_optimal_ratio_le_nine_strat_isValid :
    (∀ i, 0 < op_3492_optimal_ratio_le_nine_strat.2 i) ∧
    (∀ i, op_3492_optimal_ratio_le_nine_strat.2 i < op_3492_optimal_ratio_le_nine_strat.2 (i + 2)) ∧
    (∀ M : ℝ, ∃ i, M < op_3492_optimal_ratio_le_nine_strat.2 (2 * i) ∧
                   M < op_3492_optimal_ratio_le_nine_strat.2 (2 * i + 1)) :=
  ⟨op_3492_optimal_ratio_le_nine_strat_pos,
   op_3492_optimal_ratio_le_nine_strat_lt_add_two,
   op_3492_optimal_ratio_le_nine_strat_unbounded⟩

lemma op_3492_optimal_ratio_le_nine_sum_two_pow (i : ℕ) :
    ∑ j ∈ Finset.range i, (2 : ℝ) ^ j = (2 : ℝ) ^ i - 1 := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

lemma op_3492_optimal_ratio_le_nine_cost_bound (t : ℝ) (ht1 : 1 ≤ |t|) (i : ℕ)
    (h_find :
      |t| ≤ (2 : ℝ) ^ i ∧
      ∀ j < i, (if j % 2 = 0 then true else !true) = (if i % 2 = 0 then true else !true) →
        (2 : ℝ) ^ j < |t|) :
    2 * (∑ j ∈ Finset.range i, (2 : ℝ) ^ j) + |t| ≤ 9 * |t| := by
  rw [op_3492_optimal_ratio_le_nine_sum_two_pow i]
  rcases lt_or_ge i 2 with hi | hi
  · interval_cases i
    · simp; linarith
    · simp; linarith
  · have hj : i - 2 < i := by omega
    have hmod : (i - 2) % 2 = i % 2 := by omega
    have hdir : (if (i - 2) % 2 = 0 then true else !true) = (if i % 2 = 0 then true else !true) := by
      rw [hmod]
    have hlt := h_find.2 (i - 2) hj hdir
    have hpow : (2 : ℝ) ^ i = 4 * (2 : ℝ) ^ (i - 2) := by
      have : i = (i - 2) + 2 := by omega
      nth_rw 1 [this]
      rw [pow_add]
      ring
    rw [hpow]
    linarith

lemma op_3492_optimal_ratio_le_nine_exists_finding (t : ℝ) :
    ∃ i,
      (if i % 2 = 0 then op_3492_optimal_ratio_le_nine_strat.1
       else !op_3492_optimal_ratio_le_nine_strat.1) = decide (0 < t) ∧
      |t| ≤ op_3492_optimal_ratio_le_nine_strat.2 i ∧
      ∀ j < i, (if j % 2 = 0 then op_3492_optimal_ratio_le_nine_strat.1
                else !op_3492_optimal_ratio_le_nine_strat.1) = decide (0 < t) →
        op_3492_optimal_ratio_le_nine_strat.2 j < |t| := by
  let tr : Bool := decide (0 < t)
  let rr (i : ℕ) : Bool :=
    if i % 2 = 0 then op_3492_optimal_ratio_le_nine_strat.1
    else !op_3492_optimal_ratio_le_nine_strat.1
  let P (i : ℕ) : Prop := rr i = tr ∧ |t| ≤ op_3492_optimal_ratio_le_nine_strat.2 i
  have hex : ∃ i, P i := by
    by_cases ht : 0 < t
    · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt |t| (by norm_num : (1 : ℝ) < 4)
      use 2 * k
      dsimp [P, rr, tr, op_3492_optimal_ratio_le_nine_strat]
      have hmod : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
      simp [hmod, ht]
      have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      rw [← h4]
      exact le_of_lt hk
    · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt |t| (by norm_num : (1 : ℝ) < 4)
      use 2 * k + 1
      dsimp [P, rr, tr, op_3492_optimal_ratio_le_nine_strat]
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      simp [hmod, ht]
      have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      have : |t| ≤ (2 : ℝ) ^ (2 * k + 1) := by
        calc |t| ≤ (4 : ℝ) ^ k := le_of_lt hk
        _ = (2 : ℝ) ^ (2 * k) := h4
        _ ≤ (2 : ℝ) ^ (2 * k + 1) := by
          apply pow_le_pow_right₀ (by norm_num) (by omega)
      exact this
  have hdec : ∀ i, Decidable (P i) := fun i => Classical.dec (P i)
  let i_star := Nat.find hex
  use i_star
  have h_spec := Nat.find_spec hex
  refine ⟨h_spec.1, h_spec.2, ?_⟩
  intro j hj hr
  have h_not := Nat.find_min hex hj
  by_contra h_ge
  exact h_not ⟨hr, not_lt.mp h_ge⟩

/-- Deterministic upper bound of 9 for linear search with a biased coin. -/
theorem op_3492_optimal_ratio_le_nine (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    optimalBiasedCompetitiveRatio p ≤ 9 := by
  have _ := hp0
  have _ := hp1
  dsimp only [optimalBiasedCompetitiveRatio]
  apply op_3492_optimal_ratio_le_nine_sInf_le_nine
  refine ⟨op_3492_optimal_ratio_le_nine_strat,
          op_3492_optimal_ratio_le_nine_strat,
          op_3492_optimal_ratio_le_nine_strat_isValid,
          op_3492_optimal_ratio_le_nine_strat_isValid, 0, ?_⟩
  intro t ht
  have hex : ∃ i,
      (if i % 2 = 0 then op_3492_optimal_ratio_le_nine_strat.1
       else !op_3492_optimal_ratio_le_nine_strat.1) = decide (0 < t) ∧
      |t| ≤ op_3492_optimal_ratio_le_nine_strat.2 i ∧
      ∀ j < i, (if j % 2 = 0 then op_3492_optimal_ratio_le_nine_strat.1
                else !op_3492_optimal_ratio_le_nine_strat.1) = decide (0 < t) →
        op_3492_optimal_ratio_le_nine_strat.2 j < |t| :=
    op_3492_optimal_ratio_le_nine_exists_finding t
  rw [dif_pos hex]
  set i := Classical.choose hex
  have hi_spec := Classical.choose_spec hex
  have h_bound : 2 * (∑ j ∈ Finset.range i, op_3492_optimal_ratio_le_nine_strat.2 j) + |t| ≤ 9 * |t| := by
    apply op_3492_optimal_ratio_le_nine_cost_bound t ht i
    refine ⟨hi_spec.2.1, ?_⟩
    intro j hj hdir
    apply hi_spec.2.2 j hj
    dsimp [op_3492_optimal_ratio_le_nine_strat] at hdir ⊢
    rw [hdir]
    exact hi_spec.1
  have h_lin : p * (2 * (∑ j ∈ Finset.range i, op_3492_optimal_ratio_le_nine_strat.2 j) + |t|) +
      (1 - p) * (2 * (∑ j ∈ Finset.range i, op_3492_optimal_ratio_le_nine_strat.2 j) + |t|) =
      2 * (∑ j ∈ Finset.range i, op_3492_optimal_ratio_le_nine_strat.2 j) + |t| := by ring
  rw [h_lin]
  linarith
