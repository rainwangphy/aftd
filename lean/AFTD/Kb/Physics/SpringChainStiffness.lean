import AFTD.Prelude

/-!
# spring_chain_stiffness

Topic: classical_mechanics   Node: 3f31ff4af0cf

Provenance: formalization of a published result. Source: arXiv:2008.01685 (Phys. Rev. E 102, 023005 (2020), on mass-spring chains acting as a perfect Newton's cradle), Section II: the stiffness (spring) matrix of a free chain with nearest-neighbour springs, defined by its quadratic form sum_i k_i (u_{i+1} - u_i)^2. The Lean indexes the n + 1 masses by Fin (n + 1) and the n springs by Fin n.

With n : ℕ implicit, spring_chain_stiffness takes k : Fin n → ℝ (the constants of the n springs of a free chain of n + 1 masses; spring i joins mass i.castSucc and mass i.succ) and returns the real matrix in Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ whose (a, b) entry is ∑ i : Fin n, k i * ((if a = i.succ then 1 else 0) − (if a = i.castSucc then 1 else 0)) * ((if b = i.succ then 1 else 0) − (if b = i.castSucc then 1 else 0)). No positivity of k is assumed in the definition.
-/

noncomputable def spring_chain_stiffness {n : ℕ} (k : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun a b => ∑ i : Fin n, k i * ((if a = i.succ then 1 else 0) - (if a = i.castSucc then 1 else 0)) * ((if b = i.succ then 1 else 0) - (if b = i.castSucc then 1 else 0))
