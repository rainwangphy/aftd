import AFTD.Prelude
import AFTD.Kb.Tcs.ColoredClique
import AFTD.Kb.Tcs.ColoredCliqueAppearsIn

/-!
# has_colored_clique_ramsey_threshold

Topic: combinatorics   Node: 280058bfbdd2

Provenance: formalization of a published result. Source: arXiv:2612.04750, Section 2

A family B of forbidden colored cliques has Ramsey threshold b ≥ 2 if every coloring of K_b contains a forbidden pattern from B, while some coloring of K_{b-1} avoids all patterns in B.
-/

/-- Ramsey threshold b of a family of forbidden colored cliques B. -/
def has_colored_clique_ramsey_threshold {C_B : Type*} (B : Set (ColoredClique C_B)) (b : ℕ) : Prop :=
  2 ≤ b ∧
  (∀ χ : SimpleGraph.TopEdgeLabeling (Fin b) C_B, ∃ pat ∈ B, colored_clique_appears_in pat ⊤ χ) ∧
  (∃ χ : SimpleGraph.TopEdgeLabeling (Fin (b - 1)) C_B, ∀ pat ∈ B, ¬ colored_clique_appears_in pat ⊤ χ)
