import AFTD.Prelude
import AFTD.Kb.Tcs.QracParityOperator

/-!
# qrac_parity_operator_mul_self

Topic: quantum   Node: 203c7850a75e

Provenance: helper lemma. arXiv:2612.05055, Appendix F.1 (C^2 = I); sanity lemma for qrac_parity_operator, serves OP-2998

For every n, the parity operator squares to the identity: qrac_parity_operator n * qrac_parity_operator n = 1.
-/

theorem qrac_parity_operator_mul_self (n : ℕ) : qrac_parity_operator n * qrac_parity_operator n = 1 := by
  unfold qrac_parity_operator
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  split_ifs <;> norm_num
