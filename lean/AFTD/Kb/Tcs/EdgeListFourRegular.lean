import AFTD.Prelude

/-!
# edge_list_four_regular

Topic: algorithms   Node: 4574786571b9

Provenance: formalization of a published result. Source: arXiv:2612.42422 Section 1

A loopless multigraph given by an edge list on vertices 0 through n - 1 is 4-regular if every edge has distinct endpoints strictly less than n, and every vertex v < n is incident to exactly 4 edges.
-/

/-- A loopless multigraph represented by an edge list is 4-regular if every vertex v < n has degree 4. -/
def edge_list_four_regular (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  (∀ i : Fin es.length, es[i].1 < n ∧ es[i].2 < n ∧ es[i].1 ≠ es[i].2) ∧
  ∀ v : ℕ, v < n → (Finset.univ.filter (fun i : Fin es.length => es[i].1 = v ∨ es[i].2 = v)).card = 4
