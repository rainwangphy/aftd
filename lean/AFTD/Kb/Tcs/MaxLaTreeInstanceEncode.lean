import AFTD.Prelude
import AFTD.Kb.Tcs.EdgeListBoolEncode

/-!
# max_la_tree_instance_encode

Topic: np_completeness   Node: 37b86ad21d81

Provenance: original. Related work: arXiv:2612.51032, Section XI

Encodes an instance of the maximum linear arrangement problem given by n : ℕ, an edge list es : List (Fin n × Fin n), and a threshold K : ℕ as a word over Bool, consisting of n copies of true, false, K copies of true, false, followed by edge_list_bool_encode applied to the pairs (e.1.val, e.2.val) for e in es.
-/

/-- Encodes an instance of the maximum linear arrangement problem as a word over Bool. -/
def max_la_tree_instance_encode (n : ℕ) (es : List (Fin n × Fin n)) (K : ℕ) : List Bool := List.replicate n true ++ false :: (List.replicate K true ++ false ::
    edge_list_bool_encode (es.map fun e => (e.1.val, e.2.val)))
