import AFTD.Prelude

/-!
# gmm_rk

Topic: social_choice   Node: 1cd7b2985572

Provenance: formalization of a published result. Source: arXiv:2612.16854:162

For natural numbers n and k, gmm_rk n k is the real number r chosen via Classical.epsilon satisfying 1 ≤ r and (r - 1) * r ^ (k - 1) = (n - 2 : ℝ).
-/

/-- The factor r_k >= 1 satisfying (r - 1) * r^(k-1) = n - 2 from Mechanism 3.1. -/
noncomputable def gmm_rk (n k : ℕ) : ℝ := Classical.epsilon (fun r : ℝ => 1 ≤ r ∧ (r - 1) * r ^ (k - 1) = (n - 2 : ℝ))
