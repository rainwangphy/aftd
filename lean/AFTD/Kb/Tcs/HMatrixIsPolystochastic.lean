import AFTD.Prelude
import AFTD.Kb.Tcs.IsPolystochastic
import AFTD.Kb.Tcs.HMatrix

/-!
# h_matrix_is_polystochastic

Topic: combinatorics   Node: 516812a22a14

Provenance: formalization of a published result. Source: arXiv:2612.38702 Section 1

For every dimension d ≥ 2, the real matrix H_3^d is polystochastic.
-/

lemma h_matrix_is_polystochastic_sum_coord (d : ℕ) (k : Fin d) (α : Fin d → Fin 3) (x : Fin 3) :
    (∑ i : Fin d, ((Function.update α k x i : Fin 3) : ℕ)) =
    (∑ i ∈ Finset.univ.erase k, (α i : ℕ)) + (x : ℕ) := by
  have hk : k ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ k
  rw [← Finset.add_sum_erase _ _ hk]
  rw [Function.update_self]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_erase] at hi
  rw [Function.update_of_ne hi.1]

lemma h_matrix_is_polystochastic_eval_sum (S : ℕ) :
    (if S % 3 = 0 ∨ S % 3 = 1 then (1 : ℝ) / 2 else 0) +
    (if (S + 1) % 3 = 0 ∨ (S + 1) % 3 = 1 then (1 : ℝ) / 2 else 0) +
    (if (S + 2) % 3 = 0 ∨ (S + 2) % 3 = 1 then (1 : ℝ) / 2 else 0) = 1 := by
  have h : S % 3 = 0 ∨ S % 3 = 1 ∨ S % 3 = 2 := by omega
  rcases h with h | h | h
  · have c0 : S % 3 = 0 ∨ S % 3 = 1 := by omega
    have c1 : (S + 1) % 3 = 0 ∨ (S + 1) % 3 = 1 := by omega
    have c2 : ¬ ((S + 2) % 3 = 0 ∨ (S + 2) % 3 = 1) := by omega
    simp [c0, c1, c2]
    norm_num
  · have c0 : S % 3 = 0 ∨ S % 3 = 1 := by omega
    have c1 : ¬ ((S + 1) % 3 = 0 ∨ (S + 1) % 3 = 1) := by omega
    have c2 : (S + 2) % 3 = 0 ∨ (S + 2) % 3 = 1 := by omega
    simp [c0, c1, c2]
    norm_num
  · have c0 : ¬ (S % 3 = 0 ∨ S % 3 = 1) := by omega
    have c1 : (S + 1) % 3 = 0 ∨ (S + 1) % 3 = 1 := by omega
    have c2 : (S + 2) % 3 = 0 ∨ (S + 2) % 3 = 1 := by omega
    simp [c0, c1, c2]
    norm_num

lemma h_matrix_is_polystochastic_update_sum (d : ℕ) (k : Fin d) (α : Fin d → Fin 3) :
    ∑ x : Fin 3, h_matrix d (Function.update α k x) = 1 := by
  rw [Fin.sum_univ_three]
  dsimp [h_matrix]
  rw [h_matrix_is_polystochastic_sum_coord d k α 0]
  rw [h_matrix_is_polystochastic_sum_coord d k α 1]
  rw [h_matrix_is_polystochastic_sum_coord d k α 2]
  generalize (∑ i ∈ Finset.univ.erase k, (α i : ℕ)) = S
  exact h_matrix_is_polystochastic_eval_sum S

/-- The matrix H_3^d is polystochastic for every d ≥ 2. -/
theorem h_matrix_is_polystochastic (d : ℕ) (hd : 2 ≤ d) : is_polystochastic (h_matrix d) := by
  have _ := hd
  constructor
  · intro α
    dsimp [h_matrix]
    split_ifs <;> linarith
  · intro k α
    exact h_matrix_is_polystochastic_update_sum d k α
