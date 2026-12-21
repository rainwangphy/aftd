import AFTD.Prelude
import AFTD.Kb.Physics.CradleDisorderDelay

/-!
# cradle_disorder_delay_variance

Topic: classical_mechanics   Node: 1af3fc1bf31c

Provenance: formalization of a published result. Source: knowledgebase OP-4078; arXiv:2008.01685

For all natural numbers n and h, and every real number a, the average over all boolean assignments σ : Fin n → Bool of (cradle_disorder_delay n h a σ)^2 divided by (2 : ℝ)^n equals a^2 * ∑ i ∈ Finset.univ.filter (fun (i : Fin n) => h ≤ i.val ∧ i.val + 1 + h ≤ n), (n : ℝ) / (((i.val : ℝ) + 1) * ((n : ℝ) - (i.val : ℝ)) * Real.log (n : ℝ)).
-/

def cradle_disorder_delay_variance_flip_at {α : Type*} [DecidableEq α] (i : α) : (α → Bool) ≃ (α → Bool) where
  toFun σ k := if k = i then !σ k else σ k
  invFun σ k := if k = i then !σ k else σ k
  left_inv σ := by ext k; dsimp; split_ifs <;> simp [*]
  right_inv σ := by ext k; dsimp; split_ifs <;> simp [*]

lemma cradle_disorder_delay_variance_flip_at_self {α : Type*} [DecidableEq α] (i : α) (σ : α → Bool) :
    cradle_disorder_delay_variance_flip_at i σ i = !σ i := if_pos rfl

lemma cradle_disorder_delay_variance_flip_at_ne {α : Type*} [DecidableEq α] {i j : α} (h : j ≠ i) (σ : α → Bool) :
    cradle_disorder_delay_variance_flip_at i σ j = σ j := if_neg h

lemma cradle_disorder_delay_variance_sum_signs_mul_ne {α : Type*} [Fintype α] [DecidableEq α] {i j : α} (hij : i ≠ j) :
    ∑ σ : α → Bool, (if σ i then (1:ℝ) else -1) * (if σ j then (1:ℝ) else -1) = 0 := by
  let f : (α → Bool) → ℝ := fun σ => (if σ i then (1:ℝ) else -1) * (if σ j then (1:ℝ) else -1)
  have h_neg : ∀ σ, f (cradle_disorder_delay_variance_flip_at i σ) = - f σ := by
    intro σ
    change (if cradle_disorder_delay_variance_flip_at i σ i then (1:ℝ) else -1) *
        (if cradle_disorder_delay_variance_flip_at i σ j then (1:ℝ) else -1) =
      - ((if σ i then (1:ℝ) else -1) * (if σ j then (1:ℝ) else -1))
    rw [cradle_disorder_delay_variance_flip_at_self, cradle_disorder_delay_variance_flip_at_ne hij.symm]
    cases σ i <;> cases σ j <;> norm_num
  have h_sum := (cradle_disorder_delay_variance_flip_at i).sum_comp f
  have h_sum_neg : ∑ σ, f (cradle_disorder_delay_variance_flip_at i σ) = - ∑ σ, f σ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun σ _ => h_neg σ)
  linarith

lemma cradle_disorder_delay_variance_sum_signs_mul_self {α : Type*} [Fintype α] [DecidableEq α] (i : α) :
    ∑ σ : α → Bool, (if σ i then (1:ℝ) else -1) * (if σ i then (1:ℝ) else -1) = (2 : ℝ) ^ Fintype.card α := by
  have h1 : ∀ σ : α → Bool, (if σ i then (1:ℝ) else -1) * (if σ i then (1:ℝ) else -1) = 1 := by
    intro σ
    cases σ i <;> norm_num
  simp_rw [h1]
  simp

lemma cradle_disorder_delay_variance_sum_signs_mul {α : Type*} [Fintype α] [DecidableEq α] (i j : α) :
    ∑ σ : α → Bool, (if σ i then (1:ℝ) else -1) * (if σ j then (1:ℝ) else -1) =
      if i = j then (2 : ℝ) ^ Fintype.card α else 0 := by
  split_ifs with h
  · subst h
    exact cradle_disorder_delay_variance_sum_signs_mul_self i
  · exact cradle_disorder_delay_variance_sum_signs_mul_ne h

lemma cradle_disorder_delay_variance_sum_sq_rademacher {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (w : α → ℝ) :
    ∑ σ : α → Bool, (∑ i ∈ S, (if σ i then (1:ℝ) else -1) * w i) ^ 2 =
      (2 : ℝ) ^ Fintype.card α * ∑ i ∈ S, (w i) ^ 2 := by
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have h_comm2 : (∑ i ∈ S, ∑ σ : α → Bool, ∑ j ∈ S, ((if σ i then (1:ℝ) else -1) * w i) * ((if σ j then 1 else -1) * w j)) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ σ : α → Bool, ((if σ i then (1:ℝ) else -1) * w i) * ((if σ j then 1 else -1) * w j) := by
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  rw [h_comm2]
  have h_term : ∀ i j, (∑ σ : α → Bool, ((if σ i then (1:ℝ) else -1) * w i) * ((if σ j then 1 else -1) * w j)) =
      (if i = j then (2 : ℝ) ^ Fintype.card α else 0) * (w i * w j) := by
    intro i j
    have : (∑ σ : α → Bool, ((if σ i then (1:ℝ) else -1) * w i) * ((if σ j then 1 else -1) * w j)) =
        ∑ σ : α → Bool, ((if σ i then (1:ℝ) else -1) * (if σ j then (1:ℝ) else -1)) * (w i * w j) := by
      apply Finset.sum_congr rfl
      intro σ _
      ring
    rw [this, ← Finset.sum_mul, cradle_disorder_delay_variance_sum_signs_mul]
  simp_rw [h_term]
  have h_inner : ∀ i ∈ S, (∑ j ∈ S, (if i = j then (2 : ℝ) ^ Fintype.card α else 0) * (w i * w j)) =
      (2 : ℝ) ^ Fintype.card α * (w i) ^ 2 := by
    intro i hi
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [sq]
    · intro j hj hij
      have : ¬ i = j := hij.symm
      simp [this]
  rw [Finset.sum_congr rfl h_inner]
  rw [← Finset.mul_sum]
  simp [sq]

lemma cradle_disorder_delay_variance_term_nonneg (n : ℕ) (i : Fin n) :
    0 ≤ (n : ℝ) / (((i.val : ℝ) + 1) * ((n : ℝ) - (i.val : ℝ)) * Real.log (n : ℝ)) := by
  rcases lt_or_ge n 2 with h2 | h2
  · interval_cases n
    · exact Fin.elim0 i
    · simp
  · have hn : 0 < (n : ℝ) := by positivity
    have hi1 : 0 < (i.val : ℝ) + 1 := by positivity
    have hi2 : 0 < (n : ℝ) - (i.val : ℝ) := by
      have : (i.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.isLt
      linarith
    have hlog : 0 < Real.log (n : ℝ) := by
      apply Real.log_pos
      exact_mod_cast (by omega : 1 < n)
    positivity

open BigOperators in
/-- Exact variance formula for the discrete cumulative delay D_n under fair signs. -/
theorem cradle_disorder_delay_variance (n h : ℕ) (a : ℝ) :
    (∑ σ : Fin n → Bool, (cradle_disorder_delay n h a σ) ^ 2) / (2 : ℝ) ^ n =
      a ^ 2 * ∑ i ∈ Finset.univ.filter (fun (i : Fin n) => h ≤ i.val ∧ i.val + 1 + h ≤ n),
        (n : ℝ) / (((i.val : ℝ) + 1) * ((n : ℝ) - (i.val : ℝ)) * Real.log (n : ℝ)) := by
  unfold cradle_disorder_delay
  simp_rw [mul_pow]
  rw [← Finset.mul_sum]
  rw [cradle_disorder_delay_variance_sum_sq_rademacher]
  simp only [Fintype.card_fin]
  have h2pos : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [mul_left_comm, mul_div_cancel_left₀ _ h2pos]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact Real.sq_sqrt (cradle_disorder_delay_variance_term_nonneg n i)
