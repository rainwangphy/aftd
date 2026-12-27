import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsConnectedVertexSet

/-!
# BoobyTrapMixedAttack

Topic: combinatorial_games   Node: 8bc572de3fc7

Provenance: formalization of a published result. Source: arXiv:2612.38048 Sec. 2.1 & 2.3

Given a type V and a simple graph G on V, a mixed attack BoobyTrapMixedAttack G is a structure consisting of a finite support of finite vertex sets (support : Finset (Finset V)), a probability function prob : Finset V → ℝ such that prob S ≥ 0 for all S, the sum of prob S over S ∈ support equals 1, prob S = 0 whenever S ∉ support, and every S ∈ support satisfies is_connected_vertex_set G (S : Set V).
-/

/-- A mixed attack in the graph booby trap game on G: a probability distribution over connected vertex sets. -/
structure BoobyTrapMixedAttack {V : Type*} (G : SimpleGraph V) where
  support : Finset (Finset V)
  prob : Finset V → ℝ
  prob_nonneg : ∀ S, 0 ≤ prob S
  prob_sum : ∑ S ∈ support, prob S = 1
  prob_zero_of_not_mem : ∀ S, S ∉ support → prob S = 0
  connected : ∀ S ∈ support, is_connected_vertex_set G (S : Set V)
