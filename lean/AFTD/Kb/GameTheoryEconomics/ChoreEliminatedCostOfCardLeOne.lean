import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ChoreEliminatedCost

/-!
# chore_eliminated_cost_of_card_le_one

Topic: fair_division   Node: f8c18aee9446

Provenance: helper lemma. arXiv:2612.00556, Sec. 4.1

For any natural numbers n and m, cost matrix c : Fin n → Fin m → ℚ, agent i : Fin n, and bundle S : Finset (Fin m) with S.card ≤ 1, chore_eliminated_cost c i S = 0.
-/

/-- If a bundle of chores has cardinality at most one, its eliminated cost d_i^-(S) is zero. -/
theorem chore_eliminated_cost_of_card_le_one {n m : ℕ} (c : Fin n → Fin m → ℚ) (i : Fin n)
    (S : Finset (Fin m)) (hS : S.card ≤ 1) :
    chore_eliminated_cost c i S = 0 := by
  unfold chore_eliminated_cost
  by_cases h : S.Nonempty
  · rw [dif_pos h]
    have hcard : S.card = 1 := le_antisymm hS (Finset.card_pos.mpr h)
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    simp
  · rw [dif_neg h]
