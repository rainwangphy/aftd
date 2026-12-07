import AFTD.Prelude
import AFTD.Kb.Tcs.ClosestAbmDecision
import AFTD.Kb.Tcs.IsAbmFunction
import AFTD.Kb.Tcs.BooleanFunctionDist

/-!
# op_2941_closest_abm_decision_mono

Topic: combinatorics   Node: f285acdfdfce

Provenance: helper lemma. arXiv:2612.03877 Sec. 7

The closest ABM decision problem closest_abm_decision is monotone in the distance threshold: if closest_abm_decision f k holds and k ≤ k', then closest_abm_decision f k' holds.
-/

/-- The closest ABM decision problem is monotone in the distance threshold k. -/
theorem op_2941_closest_abm_decision_mono {n : ℕ} (f : (Fin n → Bool) → Bool) {k k' : ℕ}
    (h : closest_abm_decision f k) (hkk' : k ≤ k') : closest_abm_decision f k' := by
  rcases h with ⟨g, hg, hdist⟩
  exact ⟨g, hg, hdist.trans hkk'⟩
