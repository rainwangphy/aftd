import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Op3408CoverageTwoAgentsAlphaLeThreeFourths
import AFTD.Kb.GameTheoryEconomics.IsAlphaPmms
import AFTD.Kb.GameTheoryEconomics.IsWeightedCoverage

/-!
# op_3408_coverage_two_agents_not_five_sixths

Topic: fair_division   Node: 3255f6e2b5dc

Provenance: helper lemma. arXiv:2612.14349 Sec. 6, open problem 3

There exists a profile of weighted-coverage valuations for 2 agents over 4 goods for which no allocation is (5/6)-PMMS.
-/

/-- No allocation of four goods between two agents with these coverage valuations achieves (5/6)-PMMS. -/
theorem op_3408_coverage_two_agents_not_five_sixths :
    ∃ v : Fin 2 → Finset (Fin 4) → ℝ,
      (∀ i, is_weighted_coverage (v i)) ∧
      ∀ σ : Fin 4 → Fin 2, ¬ is_alpha_pmms ((5 : ℝ) / 6) v σ := by
  obtain ⟨v, hv, hbound⟩ := op_3408_coverage_two_agents_alpha_le_three_fourths
  refine ⟨v, hv, ?_⟩
  intro σ hσ
  have h := hbound (5 / 6) σ hσ
  norm_num at h
