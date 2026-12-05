import AFTD.Prelude
import AFTD.Kb.Tcs.ClosestAbmLanguage
import AFTD.Kb.Tcs.IsAbmFunctionConstTrue
import AFTD.Kb.Tcs.BooleanFunctionDist
import AFTD.Kb.Tcs.AbmIsMonotone
import AFTD.Kb.Tcs.ClosestAbmDecision
import AFTD.Kb.Tcs.IsAbmFunction
import AFTD.Kb.Tcs.AbmLabelledBoundaryEncode
import AFTD.Kb.Tcs.AbmBoundary

/-!
# closest_abm_language_mem_of_two_pow_le

Topic: combinatorics   Node: c1aba0abe771

Provenance: helper lemma. Sanity lemma for closest_abm_language (arXiv:2612.03877 (Monotone Boolean functions with antichain boundary), Sec. 7).

Sanity lemma: for a monotone f, every encoding of f with bound k ≥ 2^n lies in closest_abm_language.
-/

theorem closest_abm_language_mem_of_two_pow_le {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hf : abm_is_monotone f) (pts : List ((Fin n → Bool) × Bool)) (hnd : pts.Nodup)
    (hpts : ∀ x b, (x, b) ∈ pts ↔ x ∈ abm_boundary f ∧ f x = b) (k : ℕ) (hk : 2 ^ n ≤ k) :
    abm_labelled_boundary_encode n pts k ∈ closest_abm_language := by
  refine ⟨n, f, pts, k, hf, hnd, hpts, rfl, fun _ => true, is_abm_function_const_true n, ?_⟩
  refine le_trans ?_ hk
  unfold boolean_function_dist
  calc _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ n := by simp
