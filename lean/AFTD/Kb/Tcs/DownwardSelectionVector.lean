import AFTD.Prelude
import AFTD.Kb.Tcs.DownwardSupportFunction
import AFTD.Kb.Tcs.IncidenceVector

/-!
# downward_selection_vector

Topic: online_algorithms   Node: 5c6c3ebe2b3d

Provenance: formalization of a published result. Source: arXiv:2612.39816, Section 4, line 213

For an implicit natural number m, a family 𝒢 : Finset (Finset (Fin m)), and a vector d : Fin m → ℝ, downward_selection_vector 𝒢 d is the incidence vector of a subset in 𝒢 maximizing ∑ i ∈ S, d i chosen via Classical.choose if 𝒢 is nonempty, and 0 otherwise.
-/

/-- Selection vector s(d) for a family 𝒢 maximizing the linear objective d. -/
noncomputable def downward_selection_vector {m : ℕ} (𝒢 : Finset (Finset (Fin m))) (d : Fin m → ℝ) : Fin m → ℝ :=
  if h : 𝒢.Nonempty then incidence_vector (Classical.choose (Finset.exists_mem_eq_sup' h (fun S => ∑ i ∈ S, d i))) else 0
