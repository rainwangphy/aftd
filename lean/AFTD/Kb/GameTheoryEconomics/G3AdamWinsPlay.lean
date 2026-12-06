import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.G3Vertex
import AFTD.Kb.GameTheoryEconomics.G3Target

/-!
# g3_adam_wins_play

Topic: combinatorial_games   Node: 87e6b81c926a

Provenance: formalization of a published result. Source: arXiv:2611.38855 Definition 2.2

Adam wins a play p : ℕ → G3Vertex in the generalized reachability game G3 if there exists some target set j : Fin 5 that p never visits.
-/

/-- Adam wins a play in G3 if some target set is never visited. -/
def g3_adam_wins_play (p : ℕ → G3Vertex) : Prop := ∃ j : Fin 5, ∀ n : ℕ, p n ∉ g3_target j
