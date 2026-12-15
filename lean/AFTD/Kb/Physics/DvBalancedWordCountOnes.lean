import AFTD.Prelude
import AFTD.Kb.Physics.DvBalancedWord

/-!
# dv_balanced_word_count_ones

Topic: quantum_mechanics   Node: 0972f9f27c81

Provenance: formalization of a published result. Source: folklore

For positive integers m < n, the balanced binary word b_i = ⌊(i+1)m/n⌋ - ⌊im/n⌋ contains exactly m ones.
-/

lemma dv_balanced_word_count_ones_step (m n k : ℕ) (hm : m < n) :
    (if decide ((k + 1) * m / n - k * m / n = 1) then 1 else 0 : ℕ) =
    (k + 1) * m / n - k * m / n := by
  have heq : (k + 1) * m = k * m + m := by ring
  rw [heq]
  set A := k * m
  have h1 := Nat.add_div_le_div_add_div_add_one A m n
  rw [Nat.div_eq_of_lt hm] at h1
  have h2 : A / n ≤ (A + m) / n := Nat.div_le_div_right (by omega)
  split_ifs with h
  · simp only [decide_eq_true_eq] at h
    exact h.symm
  · simp only [decide_eq_true_eq] at h
    omega

lemma dv_balanced_word_count_ones_range (m n : ℕ) (hm : m < n) (k : ℕ) :
    (List.map (fun i => decide ((i + 1) * m / n - i * m / n = 1)) (List.range k)).count true =
    k * m / n := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.count_append]
    simp only [List.map_cons, List.map_nil]
    rw [List.count_singleton]
    have h_bool : (decide ((k + 1) * m / n - k * m / n = 1) == true) =
      decide ((k + 1) * m / n - k * m / n = 1) := by
      cases decide ((k + 1) * m / n - k * m / n = 1) <;> rfl
    rw [h_bool, ih, dv_balanced_word_count_ones_step m n k hm]
    have hle : k * m / n ≤ (k + 1) * m / n := by
      apply Nat.div_le_div_right
      have : (k + 1) * m = k * m + m := by ring
      omega
    omega

/-- The balanced binary word has exactly m ones. -/
theorem dv_balanced_word_count_ones (n m : ℕ) (hm_pos : 0 < m) (hm_lt : m < n) :
    (dv_balanced_word n m).count true = m := by
  change (List.map (fun i => decide ((i + 1) * m / n - i * m / n = 1)) (List.range n)).count true = m
  rw [dv_balanced_word_count_ones_range m n hm_lt n]
  exact Nat.mul_div_cancel_left m (by omega)
