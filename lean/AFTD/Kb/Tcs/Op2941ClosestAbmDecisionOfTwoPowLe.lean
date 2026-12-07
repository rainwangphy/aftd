import AFTD.Prelude
import AFTD.Kb.Tcs.ClosestAbmDecision
import AFTD.Kb.Tcs.IsAbmFunctionConstTrue
import AFTD.Kb.Tcs.BooleanFunctionDist
import AFTD.Kb.Tcs.IsAbmFunction

/-!
# op_2941_closest_abm_decision_of_two_pow_le

Topic: combinatorics   Node: f54a89fb98cb

Provenance: helper lemma. arXiv:2612.03877 Sec. 7

For every Boolean function f on n variables and any threshold k ≥ 2^n, closest_abm_decision f k holds, since the constant true function is ABM and at Hamming distance at most 2^n from f.
-/

/-- Every Boolean function on n variables satisfies the closest ABM decision problem for any threshold k ≥ 2^n. -/
theorem op_2941_closest_abm_decision_of_two_pow_le {n : ℕ} (f : (Fin n → Bool) → Bool) (k : ℕ)
    (hk : 2 ^ n ≤ k) : closest_abm_decision f k := by
  unfold closest_abm_decision
  refine ⟨fun _ => true, is_abm_function_const_true n, ?_⟩
  unfold boolean_function_dist
  refine le_trans ?_ hk
  calc (Finset.univ.filter (fun x => f x ≠ (fun _ => true) x)).card
      ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ n := by simp
