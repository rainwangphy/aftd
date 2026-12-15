import AFTD.Prelude

/-!
# erased_bsc_binary_power_sum_antipodal_symm

Topic: information   Node: 0cfb1563e7a7

Provenance: helper lemma. arXiv:2612.13851

For any real order p and bias parameter z, the binary Rényi power sum S(z, -z) equals S(-z, z).
-/

/-- The binary Rényi power sum is symmetric under antipodal inputs. -/
theorem erased_bsc_binary_power_sum_antipodal_symm (p z : ℝ) :
    let S : ℝ → ℝ → ℝ := fun a b => ((1 + a) / 2) ^ p * ((1 + b) / 2) ^ (1 - p) +
      ((1 - a) / 2) ^ p * ((1 - b) / 2) ^ (1 - p)
    S z (-z) = S (-z) z := by
  intro S
  dsimp [S]
  rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
