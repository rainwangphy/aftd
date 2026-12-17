import AFTD.Prelude

/-!
# is_valid_candidate_action

Topic: equilibria   Node: 2097395c07a4

Provenance: formalization of a published result. Source: arXiv:2612.23214 Section 2

A candidate action is valid if the player stays out (none) or chooses a location in [0, 1].
-/

/-- A candidate action is valid if the player stays out or chooses a location in [0, 1]. -/
def is_valid_candidate_action (a : Option ℝ) : Prop :=
  match a with
  | none => True
  | some x => 0 ≤ x ∧ x ≤ 1
