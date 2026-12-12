import AFTD.Prelude

/-!
# inverse_connective_eccentricity_index

Topic: graphs   Node: 7b70cbf0a727

Provenance: formalization of a published result. Source: arXiv:2612.16448 Sec. 1, Eq. 128

For a finite simple graph G on vertex type V with decidable equality and decidable adjacency, its inverse connective eccentricity index `inverse_connective_eccentricity_index G : ℚ` is the sum over all vertices v of the eccentricity `(G.eccent v).toNat : ℚ` divided by the degree `(G.degree v : ℚ)`.
-/

/-- The inverse connective eccentricity index of a finite simple graph. -/
noncomputable def inverse_connective_eccentricity_index {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ := ∑ v : V, ((G.eccent v).toNat : ℚ) / (G.degree v : ℚ)
