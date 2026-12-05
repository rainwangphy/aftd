import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# finite_walk_witness

Topic: combinatorics   Node: dddd659d3dd4

Provenance: formalization of a published result. Source: arXiv:2612.03291, Section 7

Given a walk u : Fin (N + 1) → ℤ, an index s : Fin (N + 1), and a step index t : Fin N, time s witnesses step t if s < t.castSucc, u t.castSucc = u s + 1, and the sum ∑ i ∈ Finset.Ico s t.castSucc, (u i - u s) equals -1.
-/

/-- Time s witnesses step t in a finite walk u on Fin (N + 1). -/
def finite_walk_witness {N : ℕ} (u : Fin (N + 1) → ℤ) (s : Fin (N + 1)) (t : Fin N) : Prop := s < t.castSucc ∧ u t.castSucc = u s + 1 ∧ ∑ i ∈ Finset.Ico s t.castSucc, (u i - u s) = -1
