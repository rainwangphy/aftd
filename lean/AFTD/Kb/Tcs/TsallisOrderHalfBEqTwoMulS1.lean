import AFTD.Prelude
import AFTD.Kb.Tcs.TsallisOrderHalfB
import AFTD.Kb.Tcs.TsallisS1

/-!
# tsallis_order_half_b_eq_two_mul_s1

Topic: information   Node: 1ff68f4eaf64

Provenance: helper lemma. arXiv:2612.11578, Section 3.2, Eq. (28)

For every real number p, the binary order-1/2 Tsallis entropy tsallis_order_half_b p equals 2 * tsallis_s1 p.
-/

/-- The binary order-1/2 Tsallis entropy b(p) equals twice the profile function s_1(p). -/
theorem tsallis_order_half_b_eq_two_mul_s1 (p : ℝ) :
    tsallis_order_half_b p = 2 * tsallis_s1 p := by
  rfl
