import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainStiffness

/-!
# is_pinned_unit_gap_symmetric_spring_chain

Topic: classical_mechanics   Node: 2264c1b879d3

Provenance: formalization of a published result. Source: OP-3949

is_pinned_unit_gap_symmetric_spring_chain takes, in this order, natural numbers n and b, masses m : Fin (n + 1) → ℝ, and spring constants k : Fin n → ℝ, and is the proposition that is the conjunction of: (1) ∀ i, 0 < m i; (2) ∀ i, 0 < k i; (3) ∀ i, m i.rev = m i; (4) ∀ i, k i.rev = k i; and (5) there exists Ω : Fin (n + 1) → ℝ with Ω 0 = (b : ℝ), with det(spring_chain_stiffness k + (b : ℝ)^2 • Matrix.diagonal m − (Ω j)^2 • Matrix.diagonal m) = 0 for every j : Fin (n + 1), and such that for every j : Fin n there is a natural number t with t odd, with t = 1 if j.val = 0, and with Ω j.succ − Ω j.castSucc = (t : ℝ).
-/

/-- A pinned unit-gap symmetric spring chain with n masses and pinning b has symmetric positive masses and springs with frequencies starting at b, unit first gap, and odd subsequent gaps. -/
def is_pinned_unit_gap_symmetric_spring_chain (n b : ℕ) (m : Fin (n + 1) → ℝ) (k : Fin n → ℝ) : Prop :=
  (∀ i, 0 < m i) ∧ (∀ i, 0 < k i) ∧ (∀ i, m i.rev = m i) ∧ (∀ i, k i.rev = k i) ∧
  ∃ Ω : Fin (n + 1) → ℝ,
    Ω 0 = (b : ℝ) ∧
    (∀ j : Fin (n + 1), (spring_chain_stiffness k + (b : ℝ)^2 • Matrix.diagonal m - (Ω j)^2 • Matrix.diagonal m).det = 0) ∧
    (∀ j : Fin n, ∃ t : ℕ, Odd t ∧ (j.val = 0 → t = 1) ∧ Ω j.succ - Ω j.castSucc = (t : ℝ))
