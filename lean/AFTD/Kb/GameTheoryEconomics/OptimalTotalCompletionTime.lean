import AFTD.Prelude

/-!
# optimal_total_completion_time

Topic: equilibria   Node: 81b27792d632

Provenance: formalization of a published result. Source: scout/2612-13182-the-price-of-anarchy-in-scheduling-games-under-mixed-spt-lp.md:335

For natural numbers m and n and a processing time function p : Fin n → ℝ, optimal_total_completion_time m n p is defined as the sum over j : Fin n of (((n - (j : ℕ) + m - 1) / m : ℕ) : ℝ) * p j.
-/

/-- Optimal centralized total completion time on m identical machines for sorted processing times. -/
noncomputable def optimal_total_completion_time (m n : ℕ) (p : Fin n → ℝ) : ℝ := ∑ j : Fin n, (((n - (j : ℕ) + m - 1) / m : ℕ) : ℝ) * p j
