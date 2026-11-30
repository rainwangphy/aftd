import AFTD.Prelude
import AFTD.Kb.Tcs.HasTorusApproximationReal

/-!
# torusApproxDegree

Topic: circuits   Node: 8e13255f9799

Provenance: formalization of a published result. Source: arXiv:2611.32163 Definition 8

For a real-valued Boolean function f : (Fin n → Bool) → ℝ and real error ε, torusApproxDegree f ε is the infimum of all degrees d : ℕ such that HasTorusApproximationReal f d ε holds.
-/

/-- The torus approximation degree of a real-valued Boolean function f with error ε, defined as the infimum of all degrees d admitting an ε-approximation. -/
noncomputable def torusApproxDegree {n : ℕ} (f : (Fin n → Bool) → ℝ) (ε : ℝ) : ℕ := sInf { d : ℕ | HasTorusApproximationReal f d ε }
