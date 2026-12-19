import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainStiffness

/-!
# is_bandwidth_excess_symmetric_spring_chain

Topic: classical_mechanics   Node: 676392acb8ea

Provenance: formalization of a published result. Source: OP-4046

For natural numbers n and s, masses m : Fin (n + 1) → ℝ and spring constants k : Fin n → ℝ, is_bandwidth_excess_symmetric_spring_chain n s m k holds if m and k are positive and reflection-symmetric, and there exist normal frequencies ω : Fin (n + 1) → ℝ starting at ω 0 = 0 with det(spring_chain_stiffness k − (ω j)^2 • Matrix.diagonal m) = 0 for all j, with successive frequency gaps ω(j+1) − ω(j) positive odd integers, and satisfying ω n ≤ n + 2s.
-/

/-- Predicate for a reflection-symmetric spring chain with ordered normal frequencies starting at zero, positive odd gaps, and top frequency at most n + 2s. -/
def is_bandwidth_excess_symmetric_spring_chain (n s : ℕ) (m : Fin (n + 1) → ℝ) (k : Fin n → ℝ) : Prop :=
  (∀ i, 0 < m i) ∧ (∀ i, 0 < k i) ∧ (∀ i, m i.rev = m i) ∧ (∀ i, k i.rev = k i) ∧
  ∃ ω : Fin (n + 1) → ℝ,
    ω 0 = 0 ∧
    (∀ j, (spring_chain_stiffness k - (ω j) ^ 2 • Matrix.diagonal m).det = 0) ∧
    (∀ j : Fin n, ∃ t : ℕ, Odd t ∧ ω j.succ - ω j.castSucc = (t : ℝ)) ∧
    ω (Fin.last n) ≤ (n : ℝ) + 2 * (s : ℝ)
