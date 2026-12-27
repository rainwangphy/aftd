import AFTD.Prelude
import AFTD.Kb.Tcs.DownwardUVector

/-!
# comparison_profit_functional

Topic: online_algorithms   Node: 032b0145dc83

Provenance: helper lemma. step towards comparison_rule_expected_profit_exchangeable

For a family 𝒢 and a triple T : Fin 3 → Fin m → ℝ, comparison_profit_functional 𝒢 T is the (C-free, permuted-coordinate) trader profit ∑ i, (1 + downward_u_vector 𝒢 (T 0 - T 1) i) * (T 2 i - T 1 i).
-/

/-- The trader profit as a function of the numbered triple of vectors, before dividing by the trading constant. -/
noncomputable def comparison_profit_functional {m : ℕ} (𝒢 : Finset (Finset (Fin m))) (T : Fin 3 → Fin m → ℝ) : ℝ := ∑ i, (1 + downward_u_vector 𝒢 (T 0 - T 1) i) * (T 2 i - T 1 i)
