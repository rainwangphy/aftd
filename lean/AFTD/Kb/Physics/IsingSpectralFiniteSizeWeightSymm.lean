import AFTD.Prelude

/-!
# ising_spectral_finite_size_weight_symm

Topic: statistical_mechanics   Node: a075c6204d9e

Provenance: helper lemma. folklore

For any degree d, any real invariant S_G, and any k ≤ n, the finite-size weight at n - k equals the finite-size weight at k.
-/

/-- Spin-flip symmetry of the unnormalized spectral finite-size approximating weights. -/
theorem ising_spectral_finite_size_weight_symm (d n : ℕ) (S_G : ℝ) (k : ℕ) (h : k ≤ n) :
    let b : ℝ := (d : ℝ) - 1
    let a : ℝ := b * ((d : ℝ) - 2) / (12 * (d : ℝ) ^ 2)
    let A : ℝ := ((d : ℝ) - 2) / (d : ℝ)
    let B : ℝ := 1 / 2 + ((d : ℝ) - 2) / (2 * (d : ℝ) ^ 2)
    let D : ℝ := b * ((d : ℝ) - 2) * ((d : ℝ) ^ 2 + 3 * (d : ℝ) - 3) / (30 * (d : ℝ) ^ 4)
    let x_k := fun j : ℕ => (2 * (j : ℝ) - (n : ℝ)) * ((n : ℝ) ^ (-(3 / 4 : ℝ)))
    let w := fun j : ℕ => Real.exp (-a * (x_k j) ^ 4 + ((n : ℝ) ^ (-(1 / 2 : ℝ))) * ((B - A * S_G) * (x_k j) ^ 2 - D * (x_k j) ^ 6))
    w (n - k) = w k := by
  intro b a A B D x_k w
  have h_sub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub h
  have hx : x_k (n - k) = - x_k k := by
    dsimp [x_k]
    rw [h_sub]
    ring
  have hx2 : (x_k (n - k)) ^ 2 = (x_k k) ^ 2 := by rw [hx]; ring
  have hx4 : (x_k (n - k)) ^ 4 = (x_k k) ^ 4 := by rw [hx]; ring
  have hx6 : (x_k (n - k)) ^ 6 = (x_k k) ^ 6 := by rw [hx]; ring
  dsimp [w]
  rw [hx2, hx4, hx6]
