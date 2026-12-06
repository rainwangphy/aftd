import AFTD.Prelude

/-!
# word_graph

Topic: information   Node: 620591d0ff35

Provenance: formalization of a published result. Source: scout/2612-06173-asymptotically-tight-bound-for-traceability-codes-of-genera.md:176

For a word v : Fin n → Fin q, the word graph of v is the finite set of pairs (i, v i) for all i : Fin n.
-/

/-- The graph of a word in a q-ary code of length n, viewed as a finite set of coordinate-symbol pairs. -/
def word_graph {n q : ℕ} (v : Fin n → Fin q) : Finset (Fin n × Fin q) := Finset.univ.image (fun i => (i, v i))
