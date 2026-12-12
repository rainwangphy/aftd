import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BordaTurnSet

/-!
# picking_twice_balanced

Topic: fair_division   Node: 9f6261847e28

Provenance: helper lemma. step towards op_2785_snake_unique_maximal_draft

W is twice-balanced if each agent appears exactly twice, and for each agent the two turns p, q at which she is picked satisfy p + q ≤ 2n.
-/

/-- A picking sequence is twice-balanced if every agent is picked exactly twice and any two turns of the same agent sum to at most the length. -/
def picking_twice_balanced (n : ℕ) (W : Fin (2 * n) → Fin n) : Prop := (∀ a : Fin n, (borda_turn_set W a).card = 2) ∧
    ∀ p q : Fin (2 * n), p ≠ q → W p = W q → p.val + q.val ≤ 2 * n
