import AFTD.Prelude

/-!
# wsept_integral_cost

Topic: approximation   Node: ec32927954ce

Provenance: original. Related work: arXiv:2611.30731

For a real variance parameter q, job lengths p : Fin n → ℝ, and assignment M : Fin n → Fin m, wsept_integral_cost q p M is defined as q * (∑ i : Fin n, (p i)^2) + ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ M i = M j then p i * p j else 0.
-/

/-- The quadratic integral assignment cost J_q(M) for WSEPT scheduling. -/
noncomputable def wsept_integral_cost (q : ℝ) {m n : ℕ} (p : Fin n → ℝ) (M : Fin n → Fin m) : ℝ :=
  q * (∑ i : Fin n, (p i)^2) +
    ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ M i = M j then p i * p j else 0
