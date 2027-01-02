import AFTD.Prelude

/-!
# graph_singular_value_parity_gap

Topic: graphs   Node: 75fd9de6c22b

Provenance: formalization of a published result. Source: arXiv:2612.43386 Lemma 2.1

For any natural number r, the parity gap $\delta_r$ is the infimum of $|\sqrt{r} - j|$ over all integers $j$ with the same parity as $r$ ($j \equiv r \pmod 2$).
-/

/-- The parity gap delta_r: distance from sqrt(r) to the nearest integer of the same parity as r. -/
noncomputable def graph_singular_value_parity_gap (r : ℕ) : ℝ := sInf { |Real.sqrt (r : ℝ) - (j : ℝ)| | (j : ℤ) (_ : j ≡ (r : ℤ) [ZMOD 2]) }
