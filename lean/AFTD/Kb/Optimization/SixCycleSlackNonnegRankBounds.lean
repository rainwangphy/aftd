import AFTD.Prelude
import AFTD.Kb.Optimization.HasNonnegFactorization
import AFTD.Kb.Optimization.OneProduct
import AFTD.Kb.Optimization.SixCycleSlackMatrix
import AFTD.Kb.Optimization.SixCycleClusterIdentity
import AFTD.Kb.Optimization.SixCycleSlackL
import AFTD.Kb.Optimization.ClusterNodes
import AFTD.Kb.Optimization.IndicatorTypeEven
import AFTD.Kb.Optimization.ClusterGraphIncidenceMatrix
import AFTD.Kb.Optimization.IndicatorTypesConsecutive

/-!
# six_cycle_slack_nonneg_rank_bounds

Topic: integer_programming   Node: 36962ca0a3b2

Provenance: formalization of a published result. Source: arXiv:2611.33631, Lemma 7

The 24 × 39 six-cycle slack block matrix six_cycle_slack_matrix satisfies HasNonnegFactorization six_cycle_slack_matrix 14, and its 1-product with itself satisfies HasNonnegFactorization (oneProduct six_cycle_slack_matrix six_cycle_slack_matrix) 27.
-/

lemma six_cycle_slack_nonneg_rank_bounds_hasNonnegFactorization_equiv {m n : Type*} (M : Matrix m n ℝ) {r : ℕ} {α : Type*}
    [Fintype α] (e : α ≃ Fin r)
    (A : Matrix m α ℝ) (B : Matrix α n ℝ)
    (hA : ∀ i a, 0 ≤ A i a)
    (hB : ∀ a j, 0 ≤ B a j)
    (hM : ∀ i j, (∑ a, A i a * B a j) = M i j) :
    HasNonnegFactorization M r := by
  let A' : Matrix m (Fin r) ℝ := fun i k => A i (e.symm k)
  let B' : Matrix (Fin r) n ℝ := fun k j => B (e.symm k) j
  use A', B'
  refine ⟨fun i k => hA i (e.symm k), fun k j => hB (e.symm k) j, ?_⟩
  ext i j
  rw [Matrix.mul_apply, ← hM i j]
  exact (e.symm.sum_comp (fun a => A i a * B a j)).symm

lemma six_cycle_slack_nonneg_rank_bounds_sum_split (f : Fin 12 → ℝ) (C : Finset (Fin 12)) (rem : ℕ) (hrem : rem < 13) (L : ℝ) :
    (∑ v : Fin 12, f v * ((if v ∈ C then 1 else 0) + (if rem ≠ 0 then (if v = ⟨rem - 1, by omega⟩ then L else 0) else 0))) =
    (∑ v ∈ C, f v) + (if rem ≠ 0 then L * f ⟨rem - 1, by omega⟩ else 0) := by
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  · have h1 : ∀ v, f v * (if v ∈ C then 1 else 0) = if v ∈ C then f v else 0 := by
      intro v; split_ifs <;> ring
    simp_rw [h1]
    rw [← Finset.sum_filter]
    congr 1; ext x; simp
  · split_ifs with h
    · have h2 : ∀ v, f v * (if v = ⟨rem - 1, by omega⟩ then L else 0) =
          if v = ⟨rem - 1, by omega⟩ then L * f ⟨rem - 1, by omega⟩ else 0 := by
        intro v; split_ifs with hv
        · subst hv; ring
        · ring
      simp_rw [h2]
      simp
    · simp

def six_cycle_slack_nonneg_rank_bounds_s_of_t (t : Fin 3) : Fin 2 :=
  if t.val = 0 then 1 else 0

def six_cycle_slack_nonneg_rank_bounds_c_of_t (t : Fin 3) : Fin 6 :=
  if t.val = 0 then 4 else if t.val = 1 then 5 else 2

lemma six_cycle_slack_nonneg_rank_bounds_indicator_types_eq_A_plus_sum (t : Fin 3) (e : Fin 24) :
    indicator_types_consecutive t e =
    indicator_type_even ⟨(six_cycle_slack_nonneg_rank_bounds_s_of_t t).val, by omega⟩ e +
    ∑ v ∈ cluster_nodes (six_cycle_slack_nonneg_rank_bounds_c_of_t t), cluster_graph_incidence_matrix e v := by
  fin_cases t
  · have h := (six_cycle_cluster_identity 0 e).1; exact h
  · have h := (six_cycle_cluster_identity 1 e).2; exact h
  · have h := (six_cycle_cluster_identity 2 e).1; exact h

def six_cycle_slack_nonneg_rank_bounds_A14 : Matrix (Fin 24) (Fin 2 ⊕ Fin 12) ℝ
  | e, Sum.inl s => indicator_type_even ⟨s.val, by omega⟩ e
  | e, Sum.inr v => cluster_graph_incidence_matrix e v

def six_cycle_slack_nonneg_rank_bounds_B14 : Matrix (Fin 2 ⊕ Fin 12) (Fin 39) ℝ
  | Sum.inl s, j =>
    let t : Fin 3 := ⟨j.val / 13, by omega⟩
    if s = six_cycle_slack_nonneg_rank_bounds_s_of_t t then 1 else 0
  | Sum.inr v, j =>
    let t : Fin 3 := ⟨j.val / 13, by omega⟩
    let rem := j.val % 13
    (if v ∈ cluster_nodes (six_cycle_slack_nonneg_rank_bounds_c_of_t t) then 1 else 0) +
    (if rem ≠ 0 then (if v = ⟨rem - 1, by omega⟩ then six_cycle_slack_L else 0) else 0)

lemma six_cycle_slack_nonneg_rank_bounds_A14_nonneg (e : Fin 24) (a : Fin 2 ⊕ Fin 12) :
    0 ≤ six_cycle_slack_nonneg_rank_bounds_A14 e a := by
  cases a with
  | inl s => dsimp [six_cycle_slack_nonneg_rank_bounds_A14, indicator_type_even]; split_ifs <;> norm_num
  | inr v => dsimp [six_cycle_slack_nonneg_rank_bounds_A14, cluster_graph_incidence_matrix]; split_ifs <;> norm_num

lemma six_cycle_slack_nonneg_rank_bounds_B14_nonneg (a : Fin 2 ⊕ Fin 12) (j : Fin 39) :
    0 ≤ six_cycle_slack_nonneg_rank_bounds_B14 a j := by
  cases a with
  | inl s => dsimp [six_cycle_slack_nonneg_rank_bounds_B14]; split_ifs <;> norm_num
  | inr v =>
    dsimp [six_cycle_slack_nonneg_rank_bounds_B14, six_cycle_slack_L]
    have : 0 ≤ (10 : ℝ) ^ 6 := by positivity
    split_ifs <;> linarith

lemma six_cycle_slack_nonneg_rank_bounds_sum_A14_B14 (e : Fin 24) (j : Fin 39) :
    (∑ a, six_cycle_slack_nonneg_rank_bounds_A14 e a * six_cycle_slack_nonneg_rank_bounds_B14 a j) =
    six_cycle_slack_matrix e j := by
  rw [Fintype.sum_sum_type]
  dsimp [six_cycle_slack_nonneg_rank_bounds_A14, six_cycle_slack_nonneg_rank_bounds_B14]
  let t : Fin 3 := ⟨j.val / 13, by omega⟩
  let rem := j.val % 13
  have h1 : (∑ s : Fin 2, indicator_type_even ⟨s.val, by omega⟩ e *
      (if s = six_cycle_slack_nonneg_rank_bounds_s_of_t t then 1 else 0)) =
      indicator_type_even ⟨(six_cycle_slack_nonneg_rank_bounds_s_of_t t).val, by omega⟩ e := by simp
  rw [h1]
  rw [six_cycle_slack_nonneg_rank_bounds_sum_split (cluster_graph_incidence_matrix e)
    (cluster_nodes (six_cycle_slack_nonneg_rank_bounds_c_of_t t)) rem (by omega) six_cycle_slack_L]
  rw [← add_assoc]
  rw [← six_cycle_slack_nonneg_rank_bounds_indicator_types_eq_A_plus_sum t e]
  unfold six_cycle_slack_matrix
  dsimp
  split_ifs with h
  · rw [add_zero]
  · rfl

def six_cycle_slack_nonneg_rank_bounds_shared_s (t1 t2 : Fin 3) : Fin 3 :=
  if t1.val = 0 then (if t2.val = 1 then 2 else 1)
  else if t1.val = 1 then (if t2.val = 2 then 0 else 2)
  else (if t2.val = 0 then 1 else 0)

lemma six_cycle_slack_nonneg_rank_bounds_shared_s_ne_left (t1 t2 : Fin 3) :
    six_cycle_slack_nonneg_rank_bounds_shared_s t1 t2 ≠ t1 := by
  revert t1 t2; decide

lemma six_cycle_slack_nonneg_rank_bounds_shared_s_ne_right (t1 t2 : Fin 3) :
    six_cycle_slack_nonneg_rank_bounds_shared_s t1 t2 ≠ t2 := by
  revert t1 t2; decide

def six_cycle_slack_nonneg_rank_bounds_cluster_of_t_s (t s : Fin 3) : Fin 6 :=
  if t.val = 0 then (if s.val = 1 then 4 else 3)
  else if t.val = 1 then (if s.val = 2 then 0 else 5)
  else (if s.val = 0 then 2 else 1)

lemma six_cycle_slack_nonneg_rank_bounds_indicator_types_eq_A_plus_cluster (t s : Fin 3) (hne : s ≠ t) (e : Fin 24) :
    indicator_types_consecutive t e =
    indicator_type_even s e +
    ∑ v ∈ cluster_nodes (six_cycle_slack_nonneg_rank_bounds_cluster_of_t_s t s), cluster_graph_incidence_matrix e v := by
  revert hne
  fin_cases t <;> fin_cases s <;> intro hne
  · contradiction
  · exact (six_cycle_cluster_identity 0 e).1
  · exact (six_cycle_cluster_identity 0 e).2
  · exact (six_cycle_cluster_identity 1 e).2
  · contradiction
  · exact (six_cycle_cluster_identity 1 e).1
  · exact (six_cycle_cluster_identity 2 e).1
  · exact (six_cycle_cluster_identity 2 e).2
  · contradiction

def six_cycle_slack_nonneg_rank_bounds_A27 : Matrix (Fin 24 ⊕ Fin 24) (Fin 3 ⊕ (Fin 12 ⊕ Fin 12)) ℝ
  | Sum.inl e, Sum.inl s => indicator_type_even s e
  | Sum.inr e, Sum.inl s => indicator_type_even s e
  | Sum.inl e, Sum.inr (Sum.inl v) => cluster_graph_incidence_matrix e v
  | Sum.inr _, Sum.inr (Sum.inl _) => 0
  | Sum.inl _, Sum.inr (Sum.inr _) => 0
  | Sum.inr e, Sum.inr (Sum.inr v) => cluster_graph_incidence_matrix e v

def six_cycle_slack_nonneg_rank_bounds_B27 : Matrix (Fin 3 ⊕ (Fin 12 ⊕ Fin 12)) (Fin 39 × Fin 39) ℝ
  | Sum.inl s', (j1, j2) =>
    let t1 : Fin 3 := ⟨j1.val / 13, by omega⟩
    let t2 : Fin 3 := ⟨j2.val / 13, by omega⟩
    if s' = six_cycle_slack_nonneg_rank_bounds_shared_s t1 t2 then 1 else 0
  | Sum.inr (Sum.inl v1), (j1, j2) =>
    let t1 : Fin 3 := ⟨j1.val / 13, by omega⟩
    let t2 : Fin 3 := ⟨j2.val / 13, by omega⟩
    let rem1 := j1.val % 13
    let s := six_cycle_slack_nonneg_rank_bounds_shared_s t1 t2
    (if v1 ∈ cluster_nodes (six_cycle_slack_nonneg_rank_bounds_cluster_of_t_s t1 s) then 1 else 0) +
    (if rem1 ≠ 0 then (if v1 = ⟨rem1 - 1, by omega⟩ then six_cycle_slack_L else 0) else 0)
  | Sum.inr (Sum.inr v2), (j1, j2) =>
    let t1 : Fin 3 := ⟨j1.val / 13, by omega⟩
    let t2 : Fin 3 := ⟨j2.val / 13, by omega⟩
    let rem2 := j2.val % 13
    let s := six_cycle_slack_nonneg_rank_bounds_shared_s t1 t2
    (if v2 ∈ cluster_nodes (six_cycle_slack_nonneg_rank_bounds_cluster_of_t_s t2 s) then 1 else 0) +
    (if rem2 ≠ 0 then (if v2 = ⟨rem2 - 1, by omega⟩ then six_cycle_slack_L else 0) else 0)

lemma six_cycle_slack_nonneg_rank_bounds_A27_nonneg (row : Fin 24 ⊕ Fin 24) (col : Fin 3 ⊕ (Fin 12 ⊕ Fin 12)) :
    0 ≤ six_cycle_slack_nonneg_rank_bounds_A27 row col := by
  rcases row with e | e <;> rcases col with s | (v | v)
  · dsimp [six_cycle_slack_nonneg_rank_bounds_A27, indicator_type_even]; split_ifs <;> norm_num
  · dsimp [six_cycle_slack_nonneg_rank_bounds_A27, cluster_graph_incidence_matrix]; split_ifs <;> norm_num
  · dsimp [six_cycle_slack_nonneg_rank_bounds_A27]; exact le_rfl
  · dsimp [six_cycle_slack_nonneg_rank_bounds_A27, indicator_type_even]; split_ifs <;> norm_num
  · dsimp [six_cycle_slack_nonneg_rank_bounds_A27]; exact le_rfl
  · dsimp [six_cycle_slack_nonneg_rank_bounds_A27, cluster_graph_incidence_matrix]; split_ifs <;> norm_num

lemma six_cycle_slack_nonneg_rank_bounds_B27_nonneg (a : Fin 3 ⊕ (Fin 12 ⊕ Fin 12)) (c : Fin 39 × Fin 39) :
    0 ≤ six_cycle_slack_nonneg_rank_bounds_B27 a c := by
  rcases a with s | (v | v)
  · dsimp [six_cycle_slack_nonneg_rank_bounds_B27]; split_ifs <;> norm_num
  · dsimp [six_cycle_slack_nonneg_rank_bounds_B27, six_cycle_slack_L]
    have : 0 ≤ (10 : ℝ) ^ 6 := by positivity
    split_ifs <;> linarith
  · dsimp [six_cycle_slack_nonneg_rank_bounds_B27, six_cycle_slack_L]
    have : 0 ≤ (10 : ℝ) ^ 6 := by positivity
    split_ifs <;> linarith

lemma six_cycle_slack_nonneg_rank_bounds_sum_A27_B27 (row : Fin 24 ⊕ Fin 24) (c : Fin 39 × Fin 39) :
    (∑ a, six_cycle_slack_nonneg_rank_bounds_A27 row a * six_cycle_slack_nonneg_rank_bounds_B27 a c) =
    oneProduct six_cycle_slack_matrix six_cycle_slack_matrix row c := by
  let (j1, j2) := c
  let t1 : Fin 3 := ⟨j1.val / 13, by omega⟩
  let t2 : Fin 3 := ⟨j2.val / 13, by omega⟩
  let rem1 := j1.val % 13
  let rem2 := j2.val % 13
  let s := six_cycle_slack_nonneg_rank_bounds_shared_s t1 t2
  rcases row with e1 | e2
  · unfold oneProduct; dsimp
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    dsimp [six_cycle_slack_nonneg_rank_bounds_A27, six_cycle_slack_nonneg_rank_bounds_B27]
    have h1 : (∑ s' : Fin 3, indicator_type_even s' e1 * (if s' = s then 1 else 0)) =
        indicator_type_even s e1 := by simp
    rw [h1]
    have h3 : (∑ v : Fin 12, (0 : ℝ) *
        ((if v ∈ cluster_nodes (six_cycle_slack_nonneg_rank_bounds_cluster_of_t_s t2 s) then 1 else 0) +
         if rem2 ≠ 0 then if v = ⟨rem2 - 1, by omega⟩ then six_cycle_slack_L else 0 else 0)) = 0 := by simp
    rw [h3, add_zero]
    rw [six_cycle_slack_nonneg_rank_bounds_sum_split (cluster_graph_incidence_matrix e1)
      (cluster_nodes (six_cycle_slack_nonneg_rank_bounds_cluster_of_t_s t1 s)) rem1 (by omega) six_cycle_slack_L]
    rw [← add_assoc]
    rw [← six_cycle_slack_nonneg_rank_bounds_indicator_types_eq_A_plus_cluster t1 s
      (six_cycle_slack_nonneg_rank_bounds_shared_s_ne_left t1 t2) e1]
    unfold six_cycle_slack_matrix; dsimp
    split_ifs with h
    · rw [add_zero]
    · rfl
  · unfold oneProduct; dsimp
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    dsimp [six_cycle_slack_nonneg_rank_bounds_A27, six_cycle_slack_nonneg_rank_bounds_B27]
    have h1 : (∑ s' : Fin 3, indicator_type_even s' e2 * (if s' = s then 1 else 0)) =
        indicator_type_even s e2 := by simp
    rw [h1]
    have h2 : (∑ v : Fin 12, (0 : ℝ) *
        ((if v ∈ cluster_nodes (six_cycle_slack_nonneg_rank_bounds_cluster_of_t_s t1 s) then 1 else 0) +
         if rem1 ≠ 0 then if v = ⟨rem1 - 1, by omega⟩ then six_cycle_slack_L else 0 else 0)) = 0 := by simp
    rw [h2, zero_add]
    rw [six_cycle_slack_nonneg_rank_bounds_sum_split (cluster_graph_incidence_matrix e2)
      (cluster_nodes (six_cycle_slack_nonneg_rank_bounds_cluster_of_t_s t2 s)) rem2 (by omega) six_cycle_slack_L]
    rw [← add_assoc]
    rw [← six_cycle_slack_nonneg_rank_bounds_indicator_types_eq_A_plus_cluster t2 s
      (six_cycle_slack_nonneg_rank_bounds_shared_s_ne_right t1 t2) e2]
    unfold six_cycle_slack_matrix; dsimp
    split_ifs with h
    · rw [add_zero]
    · rfl

/-- Nonnegative rank bounds: rank_+(S) ≤ 14 and rank_+(S ⊗₁ S) ≤ 27 for the 6-cycle slack block S. -/
theorem six_cycle_slack_nonneg_rank_bounds :
    HasNonnegFactorization six_cycle_slack_matrix 14 ∧
    HasNonnegFactorization (oneProduct six_cycle_slack_matrix six_cycle_slack_matrix) 27 := by
  constructor
  · exact six_cycle_slack_nonneg_rank_bounds_hasNonnegFactorization_equiv
      six_cycle_slack_matrix finSumFinEquiv
      six_cycle_slack_nonneg_rank_bounds_A14 six_cycle_slack_nonneg_rank_bounds_B14
      six_cycle_slack_nonneg_rank_bounds_A14_nonneg six_cycle_slack_nonneg_rank_bounds_B14_nonneg
      six_cycle_slack_nonneg_rank_bounds_sum_A14_B14
  · have e1 : Fin 12 ⊕ Fin 12 ≃ Fin 24 := finSumFinEquiv
    have e2 : Fin 3 ⊕ Fin 24 ≃ Fin 27 := finSumFinEquiv
    have e27 : Fin 3 ⊕ (Fin 12 ⊕ Fin 12) ≃ Fin 27 := (Equiv.sumCongr (Equiv.refl (Fin 3)) e1).trans e2
    exact six_cycle_slack_nonneg_rank_bounds_hasNonnegFactorization_equiv
      (oneProduct six_cycle_slack_matrix six_cycle_slack_matrix) e27
      six_cycle_slack_nonneg_rank_bounds_A27 six_cycle_slack_nonneg_rank_bounds_B27
      six_cycle_slack_nonneg_rank_bounds_A27_nonneg six_cycle_slack_nonneg_rank_bounds_B27_nonneg
      six_cycle_slack_nonneg_rank_bounds_sum_A27_B27
