import AFTD.Prelude

/-!
# nat_subtraction_p_positions

Topic: combinatorial_games   Node: 9ba3575d4f5d

Provenance: formalization of a published result. Source: arXiv:2612.03786

For a subtraction set S of natural numbers, nat_subtraction_p_positions S x indicates that x is a P-position (previous-player-winning position) in the normal-play subtraction game with moves S.
-/

/-- P-positions in a one-pile normal-play subtraction game with move set S. -/
def nat_subtraction_p_positions (S : Set ℕ) (x : ℕ) : Prop := ∀ s ∈ S, s ≠ 0 → ∀ y : ℕ, x = y + s → ¬ nat_subtraction_p_positions S y
termination_by x
decreasing_by
  rename_i _hs hs0 hy
  subst hy
  omega
