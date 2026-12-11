import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Op3408CoverageTwoAgentsNotFiveSixths
import AFTD.Kb.GameTheoryEconomics.IsWeightedCoverage
import AFTD.Kb.GameTheoryEconomics.IsAlphaPmms

/-!
# op_3408_coverage_infimum_at_m_equals_n_plus_two_negation

Topic: fair_division   Node: e6c7de947e7b

Provenance: formalization of a published result. Source: arXiv:2612.14349 Sec. 6, open problem 3

It is not the case that for every integer n at least 2, every weighted-coverage valuation profile v on n agents and n+2 goods admits an allocation that is (5/6)-PMMS when n = 2 and (6/7)-PMMS when n at least 3.
-/

/-- Refutation of the open problem conjecture that the PMMS approximation infimum for weighted-coverage valuations at m = n + 2 equals 5/6 for n = 2 and 6/7 for n >= 3. -/
theorem op_3408_coverage_infimum_at_m_equals_n_plus_two_negation :
    ¬ ∀ (n : ℕ) (_ : 2 ≤ n) (v : Fin n → Finset (Fin (n + 2)) → ℝ),
      (∀ i, is_weighted_coverage (v i)) →
      ∃ σ : Fin (n + 2) → Fin n, is_alpha_pmms (if n = 2 then (5 : ℝ) / 6 else 6 / 7) v σ := by
  intro h
  obtain ⟨v, hv, hno⟩ := op_3408_coverage_two_agents_not_five_sixths
  obtain ⟨σ, hσ⟩ := h 2 (le_refl 2) v hv
  exact hno σ (by simpa using hσ)
