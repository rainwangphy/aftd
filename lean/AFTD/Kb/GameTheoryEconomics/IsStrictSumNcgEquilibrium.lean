import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumNcgAgentCost
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# is_strict_sum_ncg_equilibrium

Topic: equilibria   Node: 5f6123115761

Provenance: formalization of a published result. Source: arXiv:2612.27395 Section 1.1, with legal profiles required explicitly

For implicit natural n, real α and S : Fin n → Finset (Fin n), is_strict_sum_ncg_equilibrium α S means that every u is absent from S u and for every u : Fin n and every T : Finset (Fin n) with u ∉ T and T ≠ S u, sum_ncg_agent_cost α S u is strictly less than sum_ncg_agent_cost α (Function.update S u T) u.
-/

def is_strict_sum_ncg_equilibrium {n : ℕ} (α : ℝ) (S : Fin n → Finset (Fin n)) : Prop := (∀ u, u ∉ S u) ∧
  ∀ u (T : Finset (Fin n)), u ∉ T → T ≠ S u →
    sum_ncg_agent_cost α S u < sum_ncg_agent_cost α (Function.update S u T) u
