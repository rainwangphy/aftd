import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainStiffness

/-!
# is_odd_gap_symmetric_spring_chain

Topic: classical_mechanics   Node: 5aaae793de95

Provenance: formalization of a published result. Source: arXiv:2008.01685 (Phys. Rev. E 102, 023005 (2020), on mass-spring chains acting as a perfect Newton's cradle), Sections III-V: reflection-symmetric chains whose frequencies 0 = ω_0 < ω_1 < ... have odd-integer gaps (the condition for exact mirror transfer). The bound D on the gaps is added by open problem OP-3551. The frequencies are given as a list ω with ω 0 = 0 and positive gaps, each ω_j^2 being a root of det(L − λ M); since the gaps are positive these are n + 1 distinct roots of a polynomial of degree n + 1, hence all generalized eigenvalues.

is_odd_gap_symmetric_spring_chain takes, in this order, n D : ℕ, masses m : Fin (n + 1) → ℝ and spring constants k : Fin n → ℝ, and is the proposition that is the conjunction of: (1) ∀ i, 0 < m i; (2) ∀ i, 0 < k i; (3) ∀ i, m i.rev = m i (Fin.rev, reflection symmetry of the masses); (4) ∀ i, k i.rev = k i; (5) there exists ω : Fin (n + 1) → ℝ with ω 0 = 0, with det(spring_chain_stiffness k − (ω j)^2 • Matrix.diagonal m) = 0 for every j : Fin (n + 1), and such that for every j : Fin n there is a natural number t with t odd, t ≤ D and ω j.succ − ω j.castSucc = t (as a real number).
-/

def is_odd_gap_symmetric_spring_chain (n D : ℕ) (m : Fin (n + 1) → ℝ) (k : Fin n → ℝ) : Prop :=
  (∀ i, 0 < m i) ∧ (∀ i, 0 < k i) ∧ (∀ i, m i.rev = m i) ∧ (∀ i, k i.rev = k i) ∧ ∃ ω : Fin (n + 1) → ℝ, ω 0 = 0 ∧ (∀ j, (spring_chain_stiffness k - (ω j) ^ 2 • Matrix.diagonal m).det = 0) ∧ ∀ j : Fin n, ∃ t : ℕ, Odd t ∧ t ≤ D ∧ ω j.succ - ω j.castSucc = (t : ℝ)
