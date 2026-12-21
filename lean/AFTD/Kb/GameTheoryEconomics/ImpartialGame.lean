import AFTD.Prelude

/-!
# ImpartialGame

Topic: combinatorial_games   Node: 24c79579ac36

Provenance: formalization of a published result. Source: arXiv:2612.25516 Section 2

An acyclic impartial game with state space α is given by a move relation on α whose converse is well-founded.
-/

/-- Structure of an acyclic impartial game. -/
structure ImpartialGame (α : Type*) where
  moves : α → α → Prop
  wf : WellFounded (fun y x => moves x y)
