import AFTD.Prelude

/-!
# graphNbrhd

Topic: combinatorics   Node: 47d9ffc15874

Provenance: helper lemma. step towards strong_path_prod_five_five_cooling_lt_isoperimetric_time

For a finite simple graph G, the closed-neighbourhood thickening of a vertex set X: X together with all vertices outside X having a neighbour in X. This is exactly the set N_C used in the definition of IsCoolingSequence.
-/

/-- Closed-neighbourhood thickening of a vertex set: X ∪ external boundary of X. -/
def graphNbrhd {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset V := X ∪ X.biUnion (fun u => Finset.univ.filter (fun v => G.Adj u v))
