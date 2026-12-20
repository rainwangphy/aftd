import AFTD.Prelude

/-!
# clique_aggregation_output

Topic: algorithms   Node: f489729cc097

Provenance: helper lemma. OP-3915, arXiv:2612.27179, Open Question 10 and Definition 1. Explicit output encoding for Open Question 10.

Encode a list of vertex subsets by concatenating one true bit followed by the n membership bits for each member, in list order. Each record has length n+1, even on the empty graph.
-/

/-- Encode a list of vertex subsets by concatenating one true bit followed by the n membership bits for each member, in list order. Each record has length n+1, even on the empty graph. -/
def clique_aggregation_output {n : ℕ} (L : List (Finset (Fin n))) : List Bool :=
  L.flatMap fun S => true :: List.ofFn fun i : Fin n => decide (i ∈ S)
