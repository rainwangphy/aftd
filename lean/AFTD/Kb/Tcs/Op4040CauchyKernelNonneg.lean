import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040PowersOnRadialNullspace

/-!
# op4040_cauchy_kernel_nonneg

Topic: combinatorics   Node: aab7bcf16c05

Provenance: helper lemma. OP-4040. IN-2547. Radial coefficient matrices, retaining the weighted endpoint. Experiments 70870, 70919, 73075 and 73090.

The reciprocal sum kernel on a finite family of strictly positive real numbers has nonnegative quadratic form.
-/

open Finset

theorem op4040_cauchy_kernel_nonneg {N : ℕ} (a u : Fin N → ℝ) (ha : ∀ i, 0 < a i) :
    0 ≤ ∑ i, ∑ j, u i*u j*(a i+a j)⁻¹ := by
  simpa only [Real.rpow_neg_one] using ShellPower.inverse_power a u ha 1 one_pos
