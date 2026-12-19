import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainStiffness

/-!
# is_one_three_gap_bandwidth_excess_chain

Topic: classical_mechanics   Node: e7040ac36bb1

Provenance: formalization of a published result. Source: OP-4046

For natural numbers n and s, masses m : Fin (n + 1) → ℝ and spring constants k : Fin n → ℝ, is_one_three_gap_bandwidth_excess_chain n s m k holds if m and k are positive and reflection-symmetric, and there exist normal frequencies ω : Fin (n + 1) → ℝ starting at ω 0 = 0 with det(spring_chain_stiffness k − (ω j)^2 • Matrix.diagonal m) = 0 for all j, with each successive frequency gap ω(j+1) − ω(j) equal to 1 or 3, and satisfying ω n ≤ n + 2s.
-/

/-- Predicate for a reflection-symmetric spring chain with ordered normal frequencies starting at zero, gaps in {1, 3}, and top frequency at most n + 2s. -/
def is_one_three_gap_bandwidth_excess_chain (n s : ℕ) (m : Fin (n + 1) → ℝ) (k : Fin n → ℝ) : Prop :=
  (∀ i, 0 < m i) ∧ (∀ i, 0 < k i) ∧ (∀ i, m i.rev = m i) ∧ (∀ i, k i.rev = k i) ∧
  ∃ ω : Fin (n + 1) → ℝ,
    ω 0 = 0 ∧
    (∀ j, (spring_chain_stiffness k - (ω j) ^ 2 • Matrix.diagonal m).det = 0) ∧
    (∀ j : Fin n, ω j.succ - ω j.castSucc = 1 ∨ ω j.succ - ω j.castSucc = 3) ∧
    ω (Fin.last n) ≤ (n : ℝ) + 2 * (s : ℝ)
