import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor

/-!
# stern_diatomic_dyadic_edge_equivalence

Topic: elementary_number_theory   Node: 18394997aa2b

Provenance: helper lemma. arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). An intermediate step for the dyadic shift problem.

Let H(h,n) be the determinant over the rationals of the n by n matrix with entries s(i+j+h), using zero-based row and column indices for the diatomic sequence s. In LUMoment.hankel s h n the first numerical argument is the shift h and the second is the order n. For all natural numbers b and positive k, H(2^b,4·2^b·k+1) vanishes if and only if H(1,4k+1) vanishes.
-/

theorem stern_diatomic_dyadic_edge_equivalence (b k : ℕ) (hk : 1 ≤ k) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^b) (4*(2^b*k)+1)).det = 0 ↔
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 1 (4*k+1)).det = 0 := by
  induction b with
  | zero => rw [pow_zero,one_mul]
  | succ b ih =>
    have ht := stern_diatomic_filtered_binary_windows b k (2^b) (4*(2^b*k)) hk
      (Nat.pow_le_pow_right (by decide) (by omega)) (.inr rfl)
    rw [pow_succ',show 4*(2*2^b*k)+1 = 2*(4*(2^b*k))+1 by ring,
      stern_diatomic_odd_order_factor,mul_eq_zero,or_iff_left ht,mul_eq_zero,
      or_iff_right (pow_ne_zero _ (by decide : (-1:ℚ) ≠ 0))]
    exact ih
