import AFTD.Prelude
import AFTD.Kb.Tcs.ClosestAbmDecision
import AFTD.Kb.Tcs.AbmDistToAbm
import AFTD.Kb.Tcs.IsAbmFunction
import AFTD.Kb.Tcs.IsAbmFunctionConstTrue
import AFTD.Kb.Tcs.BooleanFunctionDist

/-!
# op_2941_closest_abm_decision_iff_dist_le

Topic: combinatorics   Node: abd756ad9a07

Provenance: helper lemma. arXiv:2612.03877 Sec. 7

The closest ABM decision problem closest_abm_decision f k holds if and only if the distance abm_dist_to_abm f from f to the class of ABM functions is at most k.
-/

/-- The decision problem closest_abm_decision f k holds if and only if abm_dist_to_abm f ≤ k. -/
theorem op_2941_closest_abm_decision_iff_dist_le {n : ℕ} (f : (Fin n → Bool) → Bool) (k : ℕ) :
    closest_abm_decision f k ↔ abm_dist_to_abm f ≤ k := by
  unfold closest_abm_decision abm_dist_to_abm
  constructor
  · rintro ⟨g, hg, hdist⟩
    have hmem : boolean_function_dist f g ∈ {x | ∃ g', ∃ (_ : is_abm_function g'), boolean_function_dist f g' = x} := by
      exact ⟨g, hg, rfl⟩
    exact le_trans (Nat.sInf_le hmem) hdist
  · intro hle
    have hne : {x | ∃ g, ∃ (_ : is_abm_function g), boolean_function_dist f g = x}.Nonempty := by
      refine ⟨boolean_function_dist f (fun _ => true), fun _ => true, is_abm_function_const_true n, rfl⟩
    have hmem := Nat.sInf_mem hne
    rcases hmem with ⟨g, hg, heq⟩
    exact ⟨g, hg, heq ▸ hle⟩
