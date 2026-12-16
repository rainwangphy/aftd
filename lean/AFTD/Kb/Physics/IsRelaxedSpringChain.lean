import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainStiffness

/-!
# is_relaxed_spring_chain

Topic: classical_mechanics   Node: 30f10d17764a

Provenance: formalization of a published result. Source: knowledgebase, OP-3735

is_relaxed_spring_chain takes, in this order, n D : ℕ, masses m : Fin (n + 1) → ℝ, and spring constants k : Fin n → ℝ, and is the proposition that is the conjunction of: (1) ∀ i : Fin (n + 1), 0 < m i; (2) ∀ i : Fin n, 0 < k i; (3) there exists ω : Fin (n + 1) → ℝ such that ω 0 = 0, with det(spring_chain_stiffness k − (ω j)^2 • Matrix.diagonal m) = 0 for every j : Fin (n + 1), with 1 ≤ ω j.succ − ω j.castSucc for every j : Fin n, and with ω j ≤ (D : ℝ) * j.val for every j : Fin (n + 1).
-/

/-- Predicate for relaxed positive free spring-mass paths with frequency gaps at least 1 and upper cap Dj. -/
def is_relaxed_spring_chain (n D : ℕ) (m : Fin (n + 1) → ℝ) (k : Fin n → ℝ) : Prop := (∀ i : Fin (n + 1), 0 < m i) ∧
  (∀ i : Fin n, 0 < k i) ∧
  ∃ ω : Fin (n + 1) → ℝ,
    ω 0 = 0 ∧
    (∀ j : Fin (n + 1), (spring_chain_stiffness k - ω j ^ 2 • Matrix.diagonal m).det = 0) ∧
    (∀ j : Fin n, 1 ≤ ω j.succ - ω j.castSucc) ∧
    (∀ j : Fin (n + 1), ω j ≤ (D : ℝ) * j.val)
