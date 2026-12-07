import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphHasGoodEdgeLabelling

/-!
# simple_graph_bot_has_good_edge_labelling

Topic: combinatorics   Node: 95191b3a54cf

Provenance: helper lemma. arXiv:2612.04841, Definition 2.6

The empty simple graph on any vertex type admits a good edge labelling.
-/

/-- The empty simple graph on any vertex type admits a good edge labelling. -/
theorem simple_graph_bot_has_good_edge_labelling (V : Type*) :
    simple_graph_has_good_edge_labelling (⊥ : SimpleGraph V) := by
  use fun _ => 0
  intro a b hab p q hp hq hp_sorted hq_sorted
  cases p with
  | nil => exact (hab rfl).elim
  | cons h _ => exact False.elim h
