import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows

/-!
# stern_diatomic_dyadic_nonzero_families

Topic: elementary_number_theory   Node: 82e933b0a01e

Provenance: helper lemma. arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). Auxiliary result for the dyadic vanishing criterion.

Let H(h,n) be the order-n rational Hankel determinant with entries s(h+i+j) starting at i=j=0, where s is the diatomic sequence. For every even dyadic shift h=2^(a+1) and every k≥1, H(h,n) is nonzero if n=(2k−1)h or n=2kh+2.
-/

theorem stern_diatomic_dyadic_nonzero_families (a k n : ℕ) (hk : 1 ≤ k)
    (hn : n = (2*k-1)*2^(a+1) ∨ n = 2*k*2^(a+1)+2) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^(a+1)) n).det ≠ 0 := by
  have hh : n + 2^(a+1) = 4*(2^a*k) ∨ n=4*(2^a*k)+2 := by
    rcases hn with hn|hn
    · left
      rw [hn, Nat.sub_mul,one_mul,Nat.sub_add_cancel
        (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*k)),pow_succ]
      ring
    · right
      rw [hn,pow_succ]
      ring
  exact stern_diatomic_hankel_binary_windows a k _ n hk le_rfl hh
