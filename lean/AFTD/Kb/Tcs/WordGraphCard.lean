import AFTD.Prelude
import AFTD.Kb.Tcs.WordGraph

/-!
# word_graph_card

Topic: information   Node: de5d39d572ec

Provenance: helper lemma. scout/2612-06173-asymptotically-tight-bound-for-traceability-codes-of-genera.md:176

For any word v : Fin n → Fin q, the cardinality of the word graph of v equals n.
-/

/-- The graph of any word of length n has cardinality n. -/
theorem word_graph_card {n q : ℕ} (v : Fin n → Fin q) : (word_graph v).card = n := by
  rw [word_graph, Finset.card_image_of_injective]
  · simp
  · intro i j h
    simpa using congrArg Prod.fst h
