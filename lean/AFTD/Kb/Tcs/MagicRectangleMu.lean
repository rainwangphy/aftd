import AFTD.Prelude

/-!
# magic_rectangle_mu

Topic: quantum   Node: 8274ef67f908

Provenance: formalization of a published result. Source: arXiv:2612.01489 eq. (19)

The real weight magic_rectangle_mu n ℓ defined as the product over natural numbers k in Finset.Ico 2 (ℓ + 1) of (2 * (k : ℝ) - 3) / (2 * (n : ℝ) - 2 * (k : ℝ) - 1), which equals 1 when ℓ < 2.
-/

/-- The layer weights mu_ell for the 2 x n magic rectangle sum-of-squares certificate. -/
noncomputable def magic_rectangle_mu (n : ℕ) (ℓ : ℕ) : ℝ := ∏ k ∈ Finset.Ico 2 (ℓ + 1), (2 * (k : ℝ) - 3) / (2 * (n : ℝ) - 2 * (k : ℝ) - 1)
