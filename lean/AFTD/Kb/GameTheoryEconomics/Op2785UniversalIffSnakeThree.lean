import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsUniversalForCompleteGraph
import AFTD.Kb.GameTheoryEconomics.IsSnakeWord
import AFTD.Kb.GameTheoryEconomics.BordaArcDefect

/-!
# op_2785_universal_iff_snake_three

Topic: fair_division   Node: f148afb9b5e5

Provenance: formalization of a published result. Source: arXiv:2611.41596, Conjecture 4.4

For any picking sequence W : Fin 6 → Fin 3, W is universal for the complete graph K_3 (is_universal_for_complete_graph 3 6 W) if and only if W is snake-like (is_snake_word 3 W).
-/

instance op_2785_universal_iff_snake_three_dec_univ (n m : ℕ) (W : Fin m → Fin n) :
    Decidable (is_universal_for_complete_graph n m W) := by
  unfold is_universal_for_complete_graph
  infer_instance

instance op_2785_universal_iff_snake_three_dec_snake (n : ℕ) (W : Fin (2 * n) → Fin n) :
    Decidable (is_snake_word n W) := by
  unfold is_snake_word
  infer_instance

/-- For n = 3, a picking word of length 6 is universal for K_3 iff it is snake-like. -/
theorem op_2785_universal_iff_snake_three (W : Fin 6 → Fin 3) :
    is_universal_for_complete_graph 3 6 W ↔ is_snake_word 3 W := by
  revert W
  decide
