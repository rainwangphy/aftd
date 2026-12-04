import AFTD.Prelude
import AFTD.Kb.Tcs.SizePriorityNoiseDisagreement
import AFTD.Kb.Tcs.SizePriorityNoiseDisagreementZero

/-!
# size_priority_noise_disagreement_zero_nodes

Topic: graphs   Node: 705540859f66

Provenance: helper lemma. step towards sparse_bipartite_priority_matching_square_root_noise

For n = 0, the expected normalized symmetric difference between optimal matchings before and after noise resampling is zero: size_priority_noise_disagreement 0 c p = 0.
-/

/-- For n = 0 vertices, the expected normalized symmetric difference D_0(c, p) is identically zero. -/
theorem size_priority_noise_disagreement_zero_nodes (c p : ℝ) :
    size_priority_noise_disagreement 0 c p = 0 := by first | exact size_priority_noise_disagreement_zero | (apply size_priority_noise_disagreement_zero <;> assumption) | (apply size_priority_noise_disagreement_zero <;> simp_all) | simpa using size_priority_noise_disagreement_zero | (simp only [size_priority_noise_disagreement] at *; first | exact size_priority_noise_disagreement_zero | (apply size_priority_noise_disagreement_zero <;> assumption) | (apply size_priority_noise_disagreement_zero <;> simp_all) | simpa using size_priority_noise_disagreement_zero)
