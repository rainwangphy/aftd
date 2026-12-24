import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsDDegenerate

/-!
# simple_graph_bot_is_d_degenerate

Topic: graphs   Node: 258da642fc5f

Provenance: helper lemma. folklore

For every natural number n and d, the empty graph on n vertices is d-degenerate.
-/

/-- The empty graph on n vertices is d-degenerate for every d. -/
theorem simple_graph_bot_is_d_degenerate (n d : ℕ) :
    simple_graph_is_d_degenerate (⊥ : SimpleGraph (Fin n)) d := by
  intro S hS
  obtain ⟨v, hv⟩ := hS
  use v, hv
  simp
