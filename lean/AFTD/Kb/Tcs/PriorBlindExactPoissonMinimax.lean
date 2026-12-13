import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindPoissonLosses
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.PriorBlindPoissonSquareOptimum
import AFTD.Kb.Tcs.PriorBlindPoissonSelectorGuarantee
import AFTD.Kb.Tcs.PriorBlindUniformContentionValueBounds
import AFTD.Kb.Tcs.PriorBlindPoissonSubmeanBound
import AFTD.Kb.Tcs.PriorBlindContentionGuarantee

/-!
# prior_blind_exact_poisson_minimax

Topic: online_algorithms   Node: 6e4a3ed773ec

Provenance: original. Related work: OP-3532, proposed here. The finite Poisson certificate for OP-3053 gives the obstruction, while arXiv:2406.15876 studies limited independence and arXiv:2612.01408 studies correlation-blind selection.

For every natural independence order t at least two and every natural capacity k at least one, the least upper bound of the set prior_blind_poisson_losses t k is 1 minus prior_blind_uniform_contention_value t k.
-/

open Finset
set_option maxHeartbeats 2000000

theorem prior_blind_exact_poisson_minimax (t k : ℕ) (ht : 2 ≤ t) (hk : 1 ≤ k) :
    IsLUB (prior_blind_poisson_losses t k) (1 - prior_blind_uniform_contention_value t k) := by
  have tp : 1 ≤ t := by omega
  refine ⟨prior_blind_poisson_le_shortfall t k tp hk, ?_⟩
  intro b hb
  by_cases hi : 1 ≤ b
  · linarith [(prior_blind_uniform_contention_value_bounds t k).1]
  have low := prior_blind_poisson_submean_bound t k tp b hb (fun _ : Unit => 0)
    (fun _ => 1) (by simp) 1 0 zero_lt_one (by positivity) (by
      intro r h
      cases r <;> simp)
  have one : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have bn : 1-b ≤ 1 := by simpa [min_eq_left one] using low
  have h : 1-b ≤ prior_blind_uniform_contention_value t k := by
    apply le_csSup (show BddAbove {c : ℝ | c ∈ Set.Icc 0 1 ∧ prior_blind_contention_guarantee t k c}
        from ⟨1,fun _ h => h.1.2⟩)
    exact ⟨⟨by linarith, bn⟩,prior_blind_poisson_selector_guarantee t k tp b hb⟩
  linarith
