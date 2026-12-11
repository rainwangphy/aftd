import AFTD.Prelude
import AFTD.Kb.Tcs.TournamentInDegree

/-!
# tournament_is_parity_coloured

Topic: combinatorics   Node: ca70bd60311f

Provenance: formalization of a published result. Source: arXiv:2612.14000 Section 1.1

A subset X of vertices of a directed graph T is parity-coloured with respect to a sign assignment σ : V → ℝ if the value σ(u) * (-1)^(d_X(u)) is identical for all vertices u and v in X, where d_X(u) is the in-degree of u in X in T.
-/

open Classical in
/-- A vertex subset X is parity-coloured if σ_u (-1)^{d_X(u)} is identical for all u in X. -/
def tournament_is_parity_coloured {V : Type*} (T : Digraph V) (σ : V → ℝ) (X : Finset V) : Prop := ∀ u ∈ X, ∀ v ∈ X, σ u * (-1 : ℝ) ^ (tournament_in_degree T X u) = σ v * (-1 : ℝ) ^ (tournament_in_degree T X v)
