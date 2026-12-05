import AFTD.Prelude
import AFTD.Kb.Tcs.ClosestAbmLanguage
import AFTD.Kb.Tcs.IsAbmFunction
import AFTD.Kb.Tcs.BooleanFunctionDist
import AFTD.Kb.Tcs.AbmIsMonotone
import AFTD.Kb.Tcs.ClosestAbmDecision
import AFTD.Kb.Tcs.AbmLabelledBoundaryEncode
import AFTD.Kb.Tcs.AbmBoundary

/-!
# closest_abm_language_mem_of_is_abm

Topic: combinatorics   Node: 07573c528e2b

Provenance: helper lemma. Sanity lemma for closest_abm_language (arXiv:2612.03877 (Monotone Boolean functions with antichain boundary), Sec. 7).

Sanity lemma: if f is an ABM function, every encoding of f (its boundary listed with values, any bound k) lies in closest_abm_language.
-/

theorem closest_abm_language_mem_of_is_abm {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hf : is_abm_function f) (pts : List ((Fin n → Bool) × Bool)) (hnd : pts.Nodup)
    (hpts : ∀ x b, (x, b) ∈ pts ↔ x ∈ abm_boundary f ∧ f x = b) (k : ℕ) :
    abm_labelled_boundary_encode n pts k ∈ closest_abm_language := by
  refine ⟨n, f, pts, k, hf.1, hnd, hpts, rfl, f, hf, ?_⟩
  simp [boolean_function_dist]
