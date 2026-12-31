import AFTD.Prelude

/-!
# graph_degenerate

Topic: graphs   Node: 20d8434e0047

Provenance: helper lemma. step towards op_4765_k4_minor_free_odd_r_hued_mixing_number

A finite simple graph G is d-degenerate if every nonempty finite set S of vertices contains a vertex v with at most d neighbours inside S.
-/

open Classical in
/-- d-degeneracy via the recursive minimal-degree characterisation: every nonempty vertex set has a vertex of degree at most d inside it. -/
noncomputable def graph_degenerate {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop := ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter (fun u => G.Adj v u)).card ≤ d
