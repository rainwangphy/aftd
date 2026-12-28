import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_polynomial_block

Topic: combinatorics   Node: d6a3527dd0dc

Provenance: helper lemma. OP-4489. Polynomial inequalities from arXiv:2612.40327, equations (2) and (3), with a first-parameter insertion condition for concatenation.

A block of n nondecreasing positive real parameters admits r real polynomials of degree below k with coefficientwise sum zero. At every parameter the polynomial of its zero-based index modulo r is positive. At the first parameter every polynomial except possibly the last is positive.
-/

/-- A block of n nondecreasing positive real parameters admits r real polynomials of degree below k with coefficientwise sum zero. At every parameter the polynomial of its zero-based index modulo r is positive. At the first parameter every polynomial except possibly the last is positive. -/
def alternating_tverberg_polynomial_block (r k n : ℕ) : Prop :=
  ∃ (A : Fin r → Fin k → ℝ) (v : Fin n → ℝ),
    Monotone v ∧ (∀ j, 0 < v j) ∧ (∀ a, ∑ i, A i a = 0) ∧
    ∀ (j : Fin n) (i : Fin r), (j.val % r = i.val ∨ (j.val = 0 ∧ i.val+1 < r)) →
      0 < ∑ a : Fin k, A i a * (v j)^a.val
