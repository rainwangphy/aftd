import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsAnchorFree

/-!
# simple_graph_is_anchor_free_of_card_le_one

Topic: graphs   Node: 3b7f35c164ab

Provenance: helper lemma. arXiv:2611.32711

Every simple graph on a finite vertex set with at most one vertex is anchor-free.
-/

/-- Every finite simple graph on at most one vertex is anchor-free. -/
theorem simple_graph_is_anchor_free_of_card_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h : Fintype.card V ≤ 1) :
    simple_graph_is_anchor_free G := by
  intro s h0 hcard
  omega
