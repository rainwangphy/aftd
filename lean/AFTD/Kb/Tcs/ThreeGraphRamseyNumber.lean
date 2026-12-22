import AFTD.Prelude
import AFTD.Kb.Tcs.ThreeGraphRamseyProperty

/-!
# three_graph_ramsey_number

Topic: combinatorics   Node: 9aec028af850

Provenance: formalization of a published result. Source: arXiv:2612.29928, Section 1

For simple graphs G₁, G₂, G₃ on vertex types V₁, V₂, V₃, three_graph_ramsey_number G₁ G₂ G₃ is the infimum of the set of positive integers N such that three_graph_ramsey_property G₁ G₂ G₃ N holds.
-/

/-- Three-color Ramsey number R(G_1, G_2, G_3) as the smallest positive integer N for which the three-color Ramsey property holds. -/
noncomputable def three_graph_ramsey_number {V₁ V₂ V₃ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃) : ℕ :=
  sInf {N : ℕ | 0 < N ∧ three_graph_ramsey_property G₁ G₂ G₃ N}
