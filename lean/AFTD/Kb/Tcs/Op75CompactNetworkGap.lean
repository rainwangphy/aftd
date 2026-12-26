import AFTD.Prelude
import AFTD.Kb.Tcs.Op75CompactNetworkSubsetSum
import AFTD.Kb.Tcs.Op75CompactSubsetEquivalence
import AFTD.Kb.Tcs.Op75NetworkEval
import AFTD.Kb.Tcs.Op75RunInvariants
import AFTD.Kb.Tcs.Op75CompactNetwork
import AFTD.Kb.Tcs.Op75Subset
import AFTD.Kb.Tcs.Op75CompactDigit
import AFTD.Kb.Tcs.Op75Run
import AFTD.Kb.Tcs.Op75CompactMap
import AFTD.Kb.Tcs.ReluNetworkHasUnitIntervalZero
import AFTD.Kb.Tcs.EvalNetwork

/-!
# op75_compact_network_gap

Topic: np_completeness   Node: 3c5cc4d91c05

Provenance: helper lemma. OP-75, arXiv:2610.06092, Remark 5.15. Helper for the width-three verification problem on the full unit interval.

If the compact width-three network for natural weights and target has no zero on the unit interval, then every output on the unit interval is at least one.
-/

namespace Op75Gap

theorem discrete (as : List ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (h : (op75_run op75_compact_map op75_compact_digit (as.map fun a : ℕ => (a:ℝ)) x).1 < 1) :
    ∃ n : ℕ, (op75_run op75_compact_map op75_compact_digit (as.map fun a : ℕ => (a:ℝ)) x).2 = n ∧
      op75_subset (as.map fun a : ℕ => (a:ℝ)) n := by
  induction as generalizing x with
  | nil => exact ⟨0, by simp [op75_run], by simp [op75_subset]⟩
  | cons a as ih =>
    simp only [List.map_cons, op75_run] at h ⊢
    have hF : op75_compact_map x ≠ 1 := by
      intro he
      rw [he, op75_run_one _ _ op75_compact_one] at h
      exact lt_irrefl _ h
    obtain ⟨n, hn, hs⟩ := ih _ (op75_compact_closed x hx) h
    rw [hn]
    simp only [op75_subset]
    rcases op75_compact_boolean x hx hF with h0|h1
    · exact ⟨n, by rw [h0, mul_zero, zero_add], Or.inl hs⟩
    · exact ⟨a+n, by rw [h1, mul_one, Nat.cast_add],
        Or.inr (by rwa [Nat.cast_add, add_sub_cancel_left])⟩

end Op75Gap

theorem op75_compact_network_gap (as : List ℕ) (t : ℕ)
    (h : ¬ relu_network_has_unit_interval_zero (op75_compact_network as t))
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ evalNetwork (op75_compact_network as t) x := by
  rw [op75_network_eval as t x hx]
  by_contra! hlt
  obtain ⟨n, hn, hs⟩ := Op75Gap.discrete as x hx
    (lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hlt)
  rw [hn] at hlt
  have he := abs_lt.mp (lt_of_le_of_lt
    (le_add_of_nonneg_left (op75_run_invariants as x hx).1.1) hlt)
  have hl : t < n+1 := by exact_mod_cast (show (t:ℝ) < n+1 by linarith [he.1])
  have hr : n < t+1 := by exact_mod_cast (show (n:ℝ) < t+1 by linarith [he.2])
  have heq : n = t := by omega
  subst n
  apply h
  apply (op75_compact_network_subset_sum as t).2
  simpa [← List.map_eq_flatMap, Function.comp_def] using hs
