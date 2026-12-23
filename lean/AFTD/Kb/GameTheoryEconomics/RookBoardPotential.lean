import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RookBoardNu

/-!
# rookBoardPotential

Topic: combinatorial_games   Node: a03a8ceff4ca

Provenance: helper lemma. step towards sum_color_cost_box_prod_complete_graphs

The degree-layer potential Phi(S) = sum over k = 0..m*n of (|S| - nu_k(S)). It equals |S| plus, for each k ≥ 1, the excess of |S| over the largest degree-k sub-board of S.
-/

open Classical in
/-- The degree-layer potential: sum over k ≤ m*n of (|S| - nu_k(S)). -/
noncomputable def rookBoardPotential (m n : ℕ) (S : Finset (Fin m × Fin n)) : ℕ := ∑ k ∈ Finset.range (m * n + 1), (S.card - rookBoardNu m n S k)
