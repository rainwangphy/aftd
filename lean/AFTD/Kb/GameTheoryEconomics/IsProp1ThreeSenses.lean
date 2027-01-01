import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsProp1Mixed
import AFTD.Kb.GameTheoryEconomics.IsProp1Goods
import AFTD.Kb.GameTheoryEconomics.IsProp1Chores

/-!
# is_prop1_three_senses

Topic: fair_division   Node: 5a3eecae7443

Provenance: formalization of a published result. Source: arXiv:2612.48210 Section 2

An allocation σ : Fin m → Fin n of items Fin m to n agents with valuations v : Fin n → Fin m → ℝ satisfies simultaneous PROP1 in all three senses if is_prop1_mixed v σ, is_prop1_goods v σ, and is_prop1_chores v σ all hold.
-/

/-- Simultaneous PROP1 in all three senses: mixed manna, goods, and chores. -/
def is_prop1_three_senses {m n : ℕ} (v : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) : Prop := is_prop1_mixed v σ ∧ is_prop1_goods v σ ∧ is_prop1_chores v σ
