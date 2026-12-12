import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingThresholdTau

/-!
# matching_threshold_tau_card

Topic: combinatorics   Node: fcf658471e12

Provenance: helper lemma. arXiv:2612.17085 Section 4

Given natural numbers n and r and a hypothesis h : 3 * r ≤ n, the threshold set matching_threshold_tau n r h has cardinality r.
-/

/-- The threshold set tau has cardinality r. -/
theorem matching_threshold_tau_card (n r : ℕ) (h : 3 * r ≤ n) :
    (matching_threshold_tau n r h).card = r := by
  unfold matching_threshold_tau
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    ext
    simp only [Fin.mk.injEq] at hij
    omega
