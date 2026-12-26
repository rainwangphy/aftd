import AFTD.Prelude
import AFTD.Kb.Tcs.SizePriorityNoiseDisagreement
import AFTD.Kb.Tcs.SizePriorityMatching

/-!
# size_priority_expected_single_edge_influence

Topic: graphs   Node: 77564794d2af

Provenance: helper lemma. step towards size_priority_noise_disagreement_subcritical

Normalized expected total single-edge resampling influence: average over the random edge set E (each pair present independently with probability 1 - exp(-c/n)) and over i.i.d. uniform costs ω.1, ω.2 of the sum over present edges e ∈ E of |M Δ M_e|/(2n), where M = size_priority_matching n E ω.1 and M_e is the size-priority matching obtained by replacing the cost of the single edge e by the fresh cost ω.2 e.
-/

/-- Average over the random edge set and costs of the normalized symmetric difference caused by resampling one present edge's cost. -/
noncomputable def size_priority_expected_single_edge_influence (n : ℕ) (c : ℝ) : ℝ :=
  ∑ E : Finset (Fin n × Fin n),
    (1 - Real.exp (-c / n)) ^ E.card * Real.exp (-c / n) ^ (n * n - E.card) *
      ∑ e ∈ E,
        ∫ ω : (Fin n × Fin n → unitInterval) × (Fin n × Fin n → unitInterval),
          ((symmDiff (size_priority_matching n E (fun f => (ω.1 f : ℝ)))
            (size_priority_matching n E (fun f => if f = e then (ω.2 f : ℝ) else (ω.1 f : ℝ)))).card : ℝ)
            / (2 * n)
