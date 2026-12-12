import AFTD.Prelude
import AFTD.Kb.Tcs.CanonicalCaterpillarCandidateFormula

/-!
# canonical_caterpillar_inv_connective_eccent_broom_not_optimal_34

Topic: graphs   Node: 822479a2a135

Provenance: formalization of a published result. Source: arXiv:2612.16448 Sec. 5.3, Proposition 5.5

For trees of order 34 and maximum degree 3, the canonical caterpillar candidate value with diameter 31 is strictly greater than the broom candidate value with diameter 32: `canonical_caterpillar_candidate_formula 34 3 32 < canonical_caterpillar_candidate_formula 34 3 31`.
-/

/-- For n = 34 and Δ = 3, diameter 31 strictly beats the broom diameter 32. -/
theorem canonical_caterpillar_inv_connective_eccent_broom_not_optimal_34 :
    canonical_caterpillar_candidate_formula 34 3 32 <
      canonical_caterpillar_candidate_formula 34 3 31 := by
  unfold canonical_caterpillar_candidate_formula
  norm_num
