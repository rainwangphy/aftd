import AFTD.Prelude

/-!
# edge_list_four_edge_connected

Topic: algorithms   Node: 48d07aff7109

Provenance: formalization of a published result. Source: arXiv:2612.42422 Section 1

A 4-regular loopless multigraph on vertices 0 through n - 1 is 4-edge-connected if for every non-empty proper subset S of vertices, at least 4 edges cross the cut between S and its complement.
-/

/-- A 4-regular multigraph is 4-edge-connected if every non-empty proper subset of vertices has cut size at least 4. -/
def edge_list_four_edge_connected (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  (∀ i : Fin es.length, es[i].1 < n ∧ es[i].2 < n ∧ es[i].1 ≠ es[i].2) ∧
  (∀ v : ℕ, v < n → (Finset.univ.filter (fun i : Fin es.length => es[i].1 = v ∨ es[i].2 = v)).card = 4) ∧
  ∀ S : Finset ℕ, S.Nonempty → S ⊂ Finset.range n →
    4 ≤ (Finset.univ.filter (fun i : Fin es.length =>
      (es[i].1 ∈ S ∧ es[i].2 ∉ S) ∨ (es[i].2 ∈ S ∧ es[i].1 ∉ S))).card
