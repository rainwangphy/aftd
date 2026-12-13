import AFTD.Prelude

/-!
# simple_graph_degree_eccentricity_histogram

Topic: graphs   Node: 3372d3365151

Provenance: original. Related work: OP-3543, a question posed here: arXiv:2612.16448 (Extremal Trees for Degree-Eccentricity Indices), Lemma 3.1, Proposition 4.6 and Theorem 4.9 solve the maximum of the inverse connective eccentricity index over trees of given order and maximum degree by changing the diameter; Remark 4.8 leaves the prescribed-diameter comparison outside the argument. The conjecture characterizes extremal trees by this multiset.

For a simple graph G on a finite vertex type V (in any universe, `V : Type*`, with `[Fintype V]`), the multiset of pairs of natural numbers (Finset.univ : Finset V).val.map fun v => ((G.neighborSet v).ncard, (G.eccent v).toNat): one pair (degree of v, eccentricity of v) for each vertex v, with multiplicity; the degree is the `Set.ncard` of the neighbour set and the eccentricity is `(G.eccent v).toNat`.
-/

/-- The multiset of (degree, eccentricity) pairs of the vertices of a finite graph. -/
noncomputable def simple_graph_degree_eccentricity_histogram {V : Type*} [Fintype V] (G : SimpleGraph V) : Multiset (ℕ × ℕ) := (Finset.univ : Finset V).val.map fun v => ((G.neighborSet v).ncard, (G.eccent v).toNat)
