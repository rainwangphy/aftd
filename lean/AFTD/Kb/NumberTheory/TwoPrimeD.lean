import AFTD.Prelude

/-!
# twoPrimeD

Topic: elementary_number_theory   Node: 6e8d16c27ec6

Provenance: formalization of a published result. Source: arXiv:2612.28014 Theorem 3.2 (15)-(16)

For primes p, q and integers α, β, the polynomials D_{ij} in variables P_1, ..., P_α and Q_1, ..., Q_β for 0 ≤ i ≤ α and 0 ≤ j ≤ β are defined by boundary conditions D_{α,β} = 1, D_{i,β} = P_i D_{i+1,β}^p, D_{α,j} = Q_j D_{\alpha,j+1}^q, and recurrence D_{ij} = P_i D_{i+1,j}^p + Q_j D_{i,j+1}^q - P_i Q_j D_{i+1,j+1}^{pq} for i < α, j < β.
-/

/-- Multivariate polynomial recurrence D_{ij} for canonical tiling counts with two primes -/
noncomputable def twoPrimeD (p q : ℕ) (α β : ℕ) : ℕ → ℕ → MvPolynomial (Fin α ⊕ Fin β) ℤ
  | i, j =>
  if hi : α ≤ i ∧ β ≤ j then
    1
  else if hj : β ≤ j then
    if hi2 : i < α then
      MvPolynomial.X (Sum.inl ⟨i, hi2⟩) * (twoPrimeD p q α β (i + 1) j) ^ p
    else
      1
  else if hi : α ≤ i then
    if hj2 : j < β then
      MvPolynomial.X (Sum.inr ⟨j, hj2⟩) * (twoPrimeD p q α β i (j + 1)) ^ q
    else
      1
  else
    have hi2 : i < α := not_le.mp hi
    have hj2 : j < β := not_le.mp hj
    MvPolynomial.X (Sum.inl ⟨i, hi2⟩) * (twoPrimeD p q α β (i + 1) j) ^ p +
    MvPolynomial.X (Sum.inr ⟨j, hj2⟩) * (twoPrimeD p q α β i (j + 1)) ^ q -
    MvPolynomial.X (Sum.inl ⟨i, hi2⟩) * MvPolynomial.X (Sum.inr ⟨j, hj2⟩) * (twoPrimeD p q α β (i + 1) (j + 1)) ^ (p * q)
termination_by i j => (α - i) + (β - j)
