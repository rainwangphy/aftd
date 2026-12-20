import AFTD.Prelude
import AFTD.Kb.Tcs.CliqueAggregationInput
import AFTD.Kb.Tcs.CliqueAggregationOutput

/-!
# clique_aggregation_run

Topic: algorithms   Node: a55693ba5089

Provenance: helper lemma. OP-3915, arXiv:2612.27179, Open Question 10 and Definition 1. Operational running time using Mathlib finite stack machines.

For a machine M with Boolean input and output alphabets, require a TM2OutputsInTime witness from the encoded graph G, contraction sequence C and precision q to the encoded list L in at most T steps. Transport bits by the inverse alphabet equivalences of M.
-/

/-- For a machine M with Boolean input and output alphabets, require a TM2OutputsInTime witness from the encoded graph G, contraction sequence C and precision q to the encoded list L in at most T steps. Transport bits by the inverse alphabet equivalences of M. -/
def clique_aggregation_run {n : ℕ} (M : Turing.TM2ComputableAux Bool Bool)
    (G : SimpleGraph (Fin n)) (C : Fin n → Fin n → Fin n) (q : ℕ)
    (L : List (Finset (Fin n))) (T : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime M.tm
    ((clique_aggregation_input G C q).map M.inputAlphabet.symm)
    (some ((clique_aggregation_output L).map M.outputAlphabet.symm)) T)
