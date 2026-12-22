import AFTD.Prelude

/-!
# abs_fourier_singleton

Topic: combinatorics   Node: 9be8afb2bbca

Provenance: formalization of a published result. Source: scout/2612-30196-thirty-conjectures-in-boolean-function-analysis.md:323

The absolute singleton Fourier coefficient a_i = |E[X_i g(X)]| of a function g : {-1, 1}^n → ℝ on coordinate i.
-/

/-- The absolute singleton Fourier coefficient a_i = |E[X_i g(X)]| of a Boolean function g. -/
noncomputable def abs_fourier_singleton {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ := |(∑ x : Fin n → Bool, (if x i then (1 : ℝ) else -1) * g x) / (2 : ℝ) ^ n|
