import AFTD.Prelude

/-!
# downward_maximiser_family

Topic: online_algorithms   Node: 0c156a0e76e4

Provenance: helper lemma. step towards comparison_rule_expected_profit_exchangeable

For a family 𝒢 of subsets of Fin m and a vector d, downward_maximiser_family 𝒢 d is the finite set of all S ∈ 𝒢 that maximise ∑ i ∈ S, d i.
-/

/-- The set of maximisers of the linear objective S ↦ ∑ i ∈ S, d i over 𝒢. -/
noncomputable def downward_maximiser_family {m : ℕ} (𝒢 : Finset (Finset (Fin m))) (d : Fin m → ℝ) : Finset (Finset (Fin m)) := 𝒢.filter (fun S => ∀ T ∈ 𝒢, ∑ i ∈ T, d i ≤ ∑ i ∈ S, d i)
