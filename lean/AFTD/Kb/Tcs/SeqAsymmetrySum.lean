import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# seq_asymmetry_sum

Topic: graphs   Node: 322c6d925585

Provenance: formalization of a published result. Source: arXiv:2612.03860 Section 6

For a sequence t of n real numbers indexed by Fin n, the asymmetry sum is the sum over all i : Fin n and all j > i of t j - t i.
-/

/-- The asymmetry sum of an ordered sequence is the sum of differences t_j - t_i over all i < j. -/
def seq_asymmetry_sum (n : ℕ) (t : Fin n → ℝ) : ℝ := ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (t j - t i)
