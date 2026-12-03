import AFTD.Prelude

/-!
# pinwheel_fold_gap_cutoff

Topic: algorithms   Node: 2a017e596509

Provenance: helper lemma. Rounding bound and exceptional profile reduction for OP-2742, four-period case; experiments 48453 and 48456.

For real numbers satisfying the displayed density and rounding hypotheses, a failed fold implies the displayed strict upper bound involving the rounding-loss gap.
-/

theorem pinwheel_fold_gap_cutoff (T S A B τ base c residual folded : ℝ)
    (hc : 0 < c) (hτ : 0 < τ + 1 / c)
    (hD : T ≤ A + B + residual)
    (hround : residual ≤ (τ + 1 / c) * folded)
    (hfail : base + folded < S) :
    c * (T - A - B - τ * (S - base)) < S - base := by
  have hmul : (τ + 1 / c) * folded < (τ + 1 / c) * (S - base) :=
    mul_lt_mul_of_pos_left (by linarith) hτ
  have hmain : T - A - B < (τ + 1 / c) * (S - base) := by linarith
  have hx := mul_lt_mul_of_pos_left hmain hc
  have hident : c * (1 / c) = 1 := by field_simp
  have heq : c * ((τ + 1 / c) * (S - base)) = (c * τ + 1) * (S - base) := by
    calc
      _ = (c * τ + c * (1 / c)) * (S - base) := by ring
      _ = _ := by rw [hident]
  rw [heq] at hx
  nlinarith
