import AFTD.Prelude
import AFTD.Kb.Tcs.IsSteinerGroupTransversal
import AFTD.Kb.Tcs.IsSteinerTripleSystem

/-!
# is_steiner_group_transversal_card_three

Topic: combinatorics   Node: f42b9c626951

Provenance: helper lemma. folklore

Every member B of a Steiner group transversal system H on Fin n has cardinality 3.
-/

/-- Every member of a Steiner group transversal system has cardinality 3. -/
theorem is_steiner_group_transversal_card_three {n : ℕ} {H : Finset (Finset (Fin n))}
    (hH : is_steiner_group_transversal H) : ∀ B ∈ H, B.card = 3 := by
  obtain ⟨G, Bs, hG, hdisj, hunion, hSTS, hHeq⟩ := hH
  intro B hB
  rw [hHeq] at hB
  simp only [Finset.mem_filter, Finset.mem_powerset] at hB
  exact hB.2.1
