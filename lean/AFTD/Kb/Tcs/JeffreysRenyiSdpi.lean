import AFTD.Prelude
import AFTD.Kb.Tcs.JeffreysRenyiDiv
import AFTD.Kb.Tcs.QarySymmetricChannelApply
import AFTD.Kb.Tcs.JeffreysRenyiAdmissible

/-!
# jeffreys_renyi_sdpi

Topic: information   Node: e35926e4cf52

Provenance: formalization of a published result. Source: arXiv:2612.13851 Eq. (4)

For a natural number q, real parameters v and u, and order ρ : ℝ, `jeffreys_renyi_sdpi q v u ρ` is defined as the supremum (sSup) over all r : ℝ for which there exist distributions P₀, P₁ : Fin q → ℝ such that jeffreys_renyi_admissible ρ P₀ P₁ and r = (jeffreys_renyi_div ρ (qary_symmetric_channel_apply q v u P₀) (qary_symmetric_channel_apply q v u P₁)) / (jeffreys_renyi_div ρ P₀ P₁).
-/

/-- The strong data processing inequality (SDPI) coefficient for Jeffreys-Rényi divergence of order ρ on a q-ary symmetric channel with parameters v and u. -/
noncomputable def jeffreys_renyi_sdpi (q : ℕ) (v u : ℝ) (ρ : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (P₀ P₁ : Fin q → ℝ), jeffreys_renyi_admissible ρ P₀ P₁ ∧
    r = jeffreys_renyi_div ρ (qary_symmetric_channel_apply q v u P₀)
                           (qary_symmetric_channel_apply q v u P₁) /
        jeffreys_renyi_div ρ P₀ P₁ }
