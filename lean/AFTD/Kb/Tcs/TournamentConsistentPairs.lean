import AFTD.Prelude
import AFTD.Kb.Tcs.TournamentInDegree

/-!
# tournament_consistent_pairs

Topic: combinatorics   Node: b0ad0f317ed3

Provenance: helper lemma. step towards tournament_parity_coloured_maximum

The set of pairs (X, b) consisting of a vertex subset X and a common sign b ∈ {1, -1} such that σ(u) * (-1)^(d_X(u)) = b for all u ∈ X.
-/

open scoped Classical in
/-- The set of pairs (X, b) of a vertex subset X and a parity sign b ∈ {1, -1} such that σ(u) * (-1)^(d_X(u)) = b for all u ∈ X. -/
noncomputable def tournament_consistent_pairs {V : Type*} [Fintype V]
    (T : Digraph V) (σ : V → ℝ) : Finset (Finset V × ℝ) := ((Finset.univ.powerset ×ˢ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ)).filter
    (fun p => ∀ u ∈ p.1, σ u * (-1 : ℝ) ^ (tournament_in_degree T p.1 u) = p.2))
