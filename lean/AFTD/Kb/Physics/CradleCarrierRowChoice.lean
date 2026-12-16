import AFTD.Prelude
import AFTD.Kb.Physics.CradleResonantCarrierSelection

/-!
# cradle_carrier_row_choice

Topic: classical_mechanics   Node: 2118c547974b

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Choose the earliest positive prefix reaching |v|. The overshoot is at most four and the remaining sum is at least 4w.

For a real sequence a whose first i terms are between 1/2 and 4, a positive integer w and a real v with |v|+4(w+1) at most the prefix sum of length i, some positive prefix length h with h+w≤i has sum within four of |v|.
-/

theorem cradle_carrier_row_choice {i w : ℕ} (a : ℕ → ℝ)
    (ha : ∀ j < i, 1/2 ≤ a j ∧ a j ≤ 4)
    (v : ℝ) (pw : 1 ≤ w)
    (hv : |v|+4*((w:ℝ)+1) ≤ ∑ j ∈ Finset.range i, a j) :
    ∃ h : ℕ, 1 ≤ h ∧ h+w ≤ i ∧ |(∑ j ∈ Finset.range h, a j)-(|v|)| ≤ 4 := by
  open Finset in
  have h_sum_le : ∑ j ∈ range i, a j ≤ 4 * (i : ℝ) := by
    calc ∑ j ∈ range i, a j ≤ ∑ _j ∈ range i, (4 : ℝ) :=
          sum_le_sum fun j hj => (ha j (mem_range.mp hj)).2
      _ = 4 * (i : ℝ) := by simp only [sum_const, card_range, nsmul_eq_mul]; ring
  have h_w_le_i : (w : ℝ) + 1 ≤ (i : ℝ) := by
    have : 4 * ((w : ℝ) + 1) ≤ 4 * (i : ℝ) := by
      calc 4 * ((w : ℝ) + 1) ≤ |v| + 4 * ((w : ℝ) + 1) := by linarith [abs_nonneg v]
        _ ≤ ∑ j ∈ range i, a j := hv
        _ ≤ 4 * (i : ℝ) := h_sum_le
    linarith
  have h_wi : w + 1 ≤ i := by exact_mod_cast h_w_le_i
  have hi : 1 ≤ i := by omega
  have h_le_Si : |v| ≤ ∑ j ∈ range i, a j := by
    have : 0 ≤ 4 * ((w : ℝ) + 1) := by linarith
    linarith
  classical
  let p := fun k : ℕ => 1 ≤ k ∧ |v| ≤ ∑ j ∈ range k, a j
  have hex : ∃ k, p k := ⟨i, hi, h_le_Si⟩
  let h := Nat.find hex
  have hp : p h := Nat.find_spec hex
  have h_le_i : h ≤ i := Nat.find_le (by exact ⟨hi, h_le_Si⟩)
  refine ⟨h, hp.1, ?_, ?_⟩
  · by_cases h1 : h = 1
    · omega
    · have h_ge_2 : 2 ≤ h := by omega
      let m := h - 1
      have hm_lt : m < h := by omega
      have hm1 : 1 ≤ m := by omega
      have hnp : ¬ p m := Nat.find_min hex hm_lt
      have hm_v : ∑ j ∈ range m, a j < |v| := by
        have : ¬ (|v| ≤ ∑ j ∈ range m, a j) := fun h_le => hnp ⟨hm1, h_le⟩
        linarith
      have hmi : m ≤ i := by omega
      have h_sum_split : ∑ j ∈ range i, a j ≤ (∑ j ∈ range m, a j) + 4 * ((i - m : ℕ) : ℝ) := by
        have heq : i = m + (i - m) := (Nat.add_sub_of_le hmi).symm
        nth_rw 1 [heq]
        rw [sum_range_add]
        have : ∑ x ∈ range (i - m), a (m + x) ≤ 4 * ((i - m : ℕ) : ℝ) := by
          calc ∑ x ∈ range (i - m), a (m + x) ≤ ∑ _x ∈ range (i - m), (4 : ℝ) := by
                apply sum_le_sum
                intro x hx
                have : m + x < i := by
                  have : x < i - m := mem_range.mp hx
                  omega
                exact (ha (m + x) this).2
            _ = 4 * ((i - m : ℕ) : ℝ) := by simp only [sum_const, card_range, nsmul_eq_mul]; ring
        linarith
      have : 4 * ((w : ℝ) + 1) < 4 * ((i - m : ℕ) : ℝ) := by linarith
      have : (w : ℝ) + 1 < ((i - m : ℕ) : ℝ) := by linarith
      have : w + 1 < i - m := by exact_mod_cast this
      omega
  · by_cases h1 : h = 1
    · rw [h1]
      rw [sum_range_one]
      have : 0 ≤ |v| := abs_nonneg v
      have h0 : 0 < i := by omega
      have ha0 : a 0 ≤ 4 := (ha 0 h0).2
      have hp2 : |v| ≤ a 0 := by
        have := hp.2
        rwa [h1, sum_range_one] at this
      rw [abs_le]
      constructor <;> linarith
    · have h_ge_2 : 2 ≤ h := by omega
      let m := h - 1
      have hm_lt : m < h := by omega
      have hm1 : 1 ≤ m := by omega
      have h_succ : h = m + 1 := by omega
      have hnp : ¬ p m := Nat.find_min hex hm_lt
      have hm_v : ∑ j ∈ range m, a j < |v| := by
        have : ¬ (|v| ≤ ∑ j ∈ range m, a j) := fun h_le => hnp ⟨hm1, h_le⟩
        linarith
      have hm_i : m < i := by omega
      have ha_m : a m ≤ 4 := (ha m hm_i).2
      have h1 : 0 ≤ (∑ j ∈ range (m + 1), a j) - |v| := by
        have : |v| ≤ ∑ j ∈ range (m + 1), a j := by
          rw [← h_succ]
          exact hp.2
        linarith
      have h2 : (∑ j ∈ range (m + 1), a j) - |v| ≤ 4 := by
        calc (∑ j ∈ range (m + 1), a j) - |v|
          _ = (∑ j ∈ range m, a j) + a m - |v| := by rw [sum_range_succ]
          _ ≤ (∑ j ∈ range m, a j) + a m - (∑ j ∈ range m, a j) := by linarith
          _ = a m := by ring
          _ ≤ 4 := ha_m
      rw [h_succ]
      rw [abs_le]
      constructor <;> linarith
