import AFTD.Prelude
import AFTD.Kb.Tcs.DownwardMaximiserFamily
import AFTD.Kb.Tcs.In715DeficitPrivateTip

/-!
# downward_maximiser_family_mem_iff

Topic: online_algorithms   Node: 99689b3da0cb

Provenance: helper lemma. step towards comparison_rule_expected_profit_exchangeable

S ∈ downward_maximiser_family 𝒢 d iff S ∈ 𝒢 and ∑ i ∈ T, d i ≤ ∑ i ∈ S, d i for every T ∈ 𝒢.
-/

/-- Membership characterisation of the maximiser family. -/
theorem downward_maximiser_family_mem_iff {m : ℕ} (𝒢 : Finset (Finset (Fin m))) (d : Fin m → ℝ) (S : Finset (Fin m)) :
    S ∈ downward_maximiser_family 𝒢 d ↔ S ∈ 𝒢 ∧ ∀ T ∈ 𝒢, ∑ i ∈ T, d i ≤ ∑ i ∈ S, d i := by first | exact in715_deficit_private_tip | (apply in715_deficit_private_tip <;> assumption) | (apply in715_deficit_private_tip <;> simp_all) | simpa using in715_deficit_private_tip | (simp only [downward_maximiser_family] at *; first | exact in715_deficit_private_tip | (apply in715_deficit_private_tip <;> assumption) | (apply in715_deficit_private_tip <;> simp_all) | simpa using in715_deficit_private_tip)
