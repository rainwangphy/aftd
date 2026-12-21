import AFTD.Prelude

/-!
# op3880_compose_dist

Topic: combinatorics   Node: 1ee5cb2f97ba

Provenance: helper lemma. step towards op3880_checkerboard_parallel_swap_optimal_all_depths

Convolution of two distributions on Equiv.Perm (Fin n): the distribution of the product p₁ * p₂ where p₁ has law D₁ and p₂ has law D₂ independently.
-/

/-- Convolution of two distributions on the permutation group S_n. -/
def op3880_compose_dist (n : ℕ) (D1 D2 : Equiv.Perm (Fin n) → ℚ) (σ : Equiv.Perm (Fin n)) : ℚ := ∑ p1 : Equiv.Perm (Fin n), D1 p1 * D2 (p1⁻¹ * σ)
