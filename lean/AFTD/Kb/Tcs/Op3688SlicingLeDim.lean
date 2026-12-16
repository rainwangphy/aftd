import AFTD.Prelude

/-!
# op_3688_slicing_le_dim

Topic: combinatorics   Node: e731edf7657a

Provenance: formalization of a published result. Source: arXiv:2612.20555 Sec. 1

For every natural number n, the minimum number of affine hyperplanes strictly slicing every edge of the n-dimensional hypercube {-1, 1}ⁿ is at most n.
-/

/-- Coordinate hyperplanes strictly slice every edge of the n-dimensional hypercube, so S(n) ≤ n. -/
theorem op_3688_slicing_le_dim (n : ℕ) :
    let S (n : ℕ) : ℕ := sInf {m : ℕ | ∃ L : Fin m → AffineMap ℝ (Fin n → ℝ) ℝ, ∀ x y : Fin n → ℝ, ((∀ j : Fin n, x j = 1 ∨ x j = -1) ∧ ∃ i : Fin n, y = Function.update x i (-x i)) → ∃ j : Fin m, L j x * L j y < 0}
    S n ≤ n := by
  intro S
  change sInf _ ≤ n
  apply Nat.sInf_le
  refine ⟨fun i => (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).toAffineMap, ?_⟩
  intro x y h
  rcases h with ⟨hx, i, rfl⟩
  use i
  have hxi := hx i
  change x i * Function.update x i (-x i) i < 0
  rw [Function.update_self]
  rcases hxi with h1 | h2
  · rw [h1]
    norm_num
  · rw [h2]
    norm_num
