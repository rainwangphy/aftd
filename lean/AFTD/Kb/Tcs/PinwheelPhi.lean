import AFTD.Prelude

/-!
# pinwheel_phi

Topic: combinatorics   Node: c4e260d83bc6

Provenance: formalization of a published result. Source: arXiv:2612.45509 Sec. 2 Table 1

For a natural number N, pinwheel_phi N is the infinite sum over all natural numbers j of 1 / (2^j * N + 1).
-/

/-- The series Phi(N) = sum_{j >= 0} 1 / (2^j * N + 1). -/
noncomputable def pinwheel_phi (N : ℕ) : ℝ := ∑' j : ℕ, (1 : ℝ) / ((2 : ℝ) ^ j * (N : ℝ) + 1)
