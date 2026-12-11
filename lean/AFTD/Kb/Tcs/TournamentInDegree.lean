import AFTD.Prelude

/-!
# tournament_in_degree

Topic: combinatorics   Node: 0cc370c4c709

Provenance: formalization of a published result. Source: arXiv:2612.14000 Section 1

The in-degree of a vertex u in a vertex subset X of a directed graph T is the cardinality of the set of vertices w in X such that T has an arc from w to u.
-/

open Classical in
/-- The in-degree of a vertex u in a vertex subset X of a directed graph T. -/
noncomputable def tournament_in_degree {V : Type*} (T : Digraph V) (X : Finset V) (u : V) : ℕ := (X.filter (fun w => T.Adj w u)).card
