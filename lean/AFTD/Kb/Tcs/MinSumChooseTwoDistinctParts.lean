import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# min_sum_choose_two_distinct_parts

Topic: graphs   Node: 8f83e7ed8288

Provenance: formalization of a published result. Source: arXiv:2612.16388, Section 1, definition of Q_r(n)

The minimum sum of binomial coefficients Nat.choose a_i 2 over all strictly increasing sequences of r positive integers summing to n.
-/

/-- Minimum sum of binomial coefficients of r distinct positive part sizes summing to n. -/
noncomputable def min_sum_choose_two_distinct_parts (r n : ℕ) : ℕ := open scoped Classical in
  sInf { k : ℕ | ∃ a : Fin r → ℕ, StrictMono a ∧ (∀ i, 1 ≤ a i) ∧ (∑ i, a i = n) ∧ k = ∑ i, Nat.choose (a i) 2 }
