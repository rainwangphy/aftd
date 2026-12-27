import AFTD.Prelude
import AFTD.Kb.Tcs.DownwardUVector

/-!
# comparison_marginal_probabilities

Topic: online_algorithms   Node: 3662916e146e

Provenance: formalization of a published result. Source: arXiv:2612.39816, Section 4, equation 4

For an implicit natural number m, a family 𝒢 : Finset (Finset (Fin m)), a constant C : ℝ, and difference vector d : Fin m → ℝ, comparison_marginal_probabilities 𝒢 C d is the vector fun i => (1 + downward_u_vector 𝒢 d i) / C.
-/

/-- Marginal inclusion probabilities p(d) = (1 + u(d)) / C. -/
noncomputable def comparison_marginal_probabilities {m : ℕ} (𝒢 : Finset (Finset (Fin m))) (C : ℝ) (d : Fin m → ℝ) : Fin m → ℝ :=
  fun i => (1 + downward_u_vector 𝒢 d i) / C
