import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NatSubtractionPPositions

/-!
# nat_subtraction_game_family

Topic: combinatorial_games   Node: 72a304f284ef

Provenance: formalization of a published result. Source: arXiv:2612.03786

For a subset W of ℕ, nat_subtraction_game_family W is the family of all subtraction move sets S avoiding 0 whose set of P-positions equals W.
-/

/-- Family of subtraction sets realizing a given set of P-positions W. -/
def nat_subtraction_game_family (W : Set ℕ) : Set (Set ℕ) := {S | 0 ∉ S ∧ (∀ x, nat_subtraction_p_positions S x ↔ x ∈ W)}
