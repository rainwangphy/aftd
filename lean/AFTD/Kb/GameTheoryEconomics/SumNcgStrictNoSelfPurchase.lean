import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsStrictSumNcgEquilibrium
import AFTD.Kb.GameTheoryEconomics.SumNcgAgentCost
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# sum_ncg_strict_no_self_purchase

Topic: equilibria   Node: 6fefc6bd63fc

Provenance: helper lemma. arXiv:2612.27395 Proposition 2.2, helper for Proposition 2.2

A strict equilibrium excludes every self-purchase.
-/

theorem sum_ncg_strict_no_self_purchase {n : ℕ} (α : ℝ) (S : Fin n → Finset (Fin n)) (h : is_strict_sum_ncg_equilibrium α S) (u : Fin n) : u ∉ S u := by
  exact h.1 u
