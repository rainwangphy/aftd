import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicFilteredBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicDyadicEdgeEquivalence

/-!
# stern_diatomic_dyadic_grid_reduction

Topic: elementary_number_theory   Node: cf669725b5ba

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Intermediate reduction for the dyadic shift criterion.

For the diatomic sequence, an order of the form h k + 1 at any dyadic shift h at least two has zero rational Hankel determinant exactly when the order 2 k + 1 at shift two has zero determinant. The indices a and k are natural and h = 2^(a+1).
-/

theorem stern_diatomic_dyadic_grid_reduction_filtered_ne_zero (a k : ℕ) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ) + sternDiatomic (j+1) +
      sternDiatomic (j+2)) (2^(a+1)) (2^(a+1)*k)).det ≠ 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [mul_zero, Matrix.det_fin_zero]
    exact one_ne_zero
  · rcases Nat.mod_two_eq_zero_or_one k with hke | hko
    · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
      have hm : 1 ≤ m := by omega
      have hl : 2^(a+1) ≤ 2^(a+1) := le_rfl
      have hn : 2^(a+1)*(2*m) = 4*(2^a*m) := by ring
      have hwin := stern_diatomic_filtered_binary_windows a m (2^(a+1)) (2^(a+1)*(2*m)) hm hl (Or.inr hn)
      exact hwin
    · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
      have hm : 1 ≤ m + 1 := by omega
      have hl : 2^(a+1) ≤ 2^(a+1) := le_rfl
      have hn : 2^(a+1)*(2*m+1) + 2^(a+1) = 4*(2^a*(m+1)) := by ring
      have hwin := stern_diatomic_filtered_binary_windows a (m+1) (2^(a+1)) (2^(a+1)*(2*m+1)) hm hl (Or.inl hn)
      exact hwin

theorem stern_diatomic_dyadic_grid_reduction (a k : ℕ) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^(a+1)) (2^(a+1)*k+1)).det = 0 ↔
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 2 (2*k+1)).det = 0 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have ht := stern_diatomic_dyadic_grid_reduction_filtered_ne_zero a k
    rw [pow_succ' 2 (a+1),
      show 2 * 2^(a+1) * k + 1 = 2 * (2^(a+1) * k) + 1 by ring,
      stern_diatomic_odd_order_factor, mul_eq_zero, or_iff_left ht, mul_eq_zero,
      or_iff_right (pow_ne_zero _ (by decide : (-1:ℚ) ≠ 0))]
    exact ih
