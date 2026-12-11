import AFTD.Prelude
import AFTD.Kb.Tcs.TournamentInDegree

/-!
# tournament_y

Topic: combinatorics   Node: eb8a840c6d89

Provenance: formalization of a published result. Source: arXiv:2612.14000 Section 1.1

For a directed graph T on V, a sign assignment σ : V → ℝ, a subset W of V, and a vertex u in V, y_u(W) is defined as σ(u) * (-1)^(d_{W ∪ {u}}(u)), where d_{W ∪ {u}}(u) is the in-degree of u in W ∪ {u} in T.
-/

open Classical in
/-- The sign y_u(W) = σ_u (-1)^{d_{W ∪ {u}}(u)} for a tournament, sign assignment, subset W, and vertex u. -/
noncomputable def tournament_y {V : Type*} (T : Digraph V) (σ : V → ℝ) (W : Finset V) (u : V) : ℝ := σ u * (-1 : ℝ) ^ (tournament_in_degree T (insert u W) u)
