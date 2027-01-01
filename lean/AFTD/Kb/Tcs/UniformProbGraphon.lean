import AFTD.Prelude

/-!
# uniform_prob_graphon

Topic: combinatorics   Node: d7efc5c35643

Provenance: formalization of a published result. Source: arXiv:2612.51107:267

The uniform q-colour probability graphon is the function of type ℝ → ℝ → Fin q → ℝ assigning the constant value 1 / (q : ℝ) to every pair of vertices in ℝ and colour in Fin q.
-/

/-- The uniform q-colour probability graphon. -/
noncomputable def uniform_prob_graphon (q : ℕ) : ℝ → ℝ → Fin q → ℝ := fun _ _ _ => 1 / (q : ℝ)
