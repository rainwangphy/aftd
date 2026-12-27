import AFTD.Prelude
import AFTD.Kb.Tcs.DownwardSelectionVector

/-!
# downward_u_vector

Topic: online_algorithms   Node: e8d7adc57c56

Provenance: formalization of a published result. Source: arXiv:2612.39816, Section 4, line 215

For an implicit natural number m, a family 𝒢 : Finset (Finset (Fin m)), and a vector d : Fin m → ℝ, downward_u_vector 𝒢 d is the difference vector fun i => downward_selection_vector 𝒢 d i - downward_selection_vector 𝒢 (-d) i.
-/

/-- The vector u(d) = s(d) - s(-d). -/
noncomputable def downward_u_vector {m : ℕ} (𝒢 : Finset (Finset (Fin m))) (d : Fin m → ℝ) : Fin m → ℝ :=
  fun i => downward_selection_vector 𝒢 d i - downward_selection_vector 𝒢 (-d) i
