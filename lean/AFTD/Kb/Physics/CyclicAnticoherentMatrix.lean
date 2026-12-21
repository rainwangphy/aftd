import AFTD.Prelude

/-!
# cyclic_anticoherent_matrix

Topic: quantum_mechanics   Node: 2e63cdf518d2

Provenance: original. Related work: Rudziński, Burchardt and Życzkowski, Quantum 8, 1234 (2024); arXiv:2612.19024

For natural numbers t and N and a complex sequence z : Fin (N + 1) → ℂ, cyclic_anticoherent_matrix t N z is the (t + 1) by (N - t + 1) matrix whose (a, b) entry is z_{a+b} * Real.sqrt( (choose t a * choose (N - t) b : ℝ) / ((N + 1) * choose N (a + b)) ) when a + b < N + 1, and 0 otherwise.
-/

/-- Matrix of Dicke-basis amplitudes for t-body reductions of a cyclic spin state. -/
noncomputable def cyclic_anticoherent_matrix (t N : ℕ) (z : Fin (N + 1) → ℂ) :
    Matrix (Fin (t + 1)) (Fin (N - t + 1)) ℂ := fun a b =>
  if h : a.val + b.val < N + 1 then
    (z ⟨a.val + b.val, h⟩) * (Real.sqrt (((Nat.choose t a.val * Nat.choose (N - t) b.val : ℝ)) / ((N + 1 : ℝ) * (Nat.choose N (a.val + b.val) : ℝ))) : ℂ)
  else 0
