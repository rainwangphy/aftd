import AFTD.Prelude
import AFTD.Kb.Tcs.ClosestAbmDecision
import AFTD.Kb.Tcs.IsAbmFunction
import AFTD.Kb.Tcs.BooleanFunctionDist

/-!
# op_2941_partial_abm_zero_dist

Topic: combinatorics   Node: a81a6666e0cd

Provenance: helper lemma. arXiv:2612.03877 Sec. 7

For every ABM Boolean function f, the closest ABM decision problem with threshold 0 holds, since f is at Hamming distance 0 from itself.
-/

/-- For an ABM function f, closest_abm_decision f 0 holds. -/
theorem op_2941_partial_abm_zero_dist {n : ℕ} (f : (Fin n → Bool) → Bool) (hf : is_abm_function f) :
    closest_abm_decision f 0 := by
  exact ⟨f, hf, by simp [boolean_function_dist]⟩
