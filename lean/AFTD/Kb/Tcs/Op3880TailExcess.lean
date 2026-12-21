import AFTD.Prelude

/-!
# op3880_tail_excess

Topic: combinatorics   Node: 317c11d2a510

Provenance: helper lemma. step towards op3880_checkerboard_parallel_swap_optimal_all_depths

Total positive excess of a distribution D on S_n above the threshold t: ∑_σ max (D σ - t) 0.
-/

/-- Total positive excess of a distribution on S_n above threshold t. -/
def op3880_tail_excess (n : ℕ) (D : Equiv.Perm (Fin n) → ℚ) (t : ℚ) : ℚ := ∑ σ : Equiv.Perm (Fin n), max (D σ - t) 0
