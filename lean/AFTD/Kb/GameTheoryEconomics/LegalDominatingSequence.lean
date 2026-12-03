import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GraphDominatedVertices

/-!
# legal_dominating_sequence

Topic: combinatorial_games   Node: 12dbc1c408bf

Provenance: helper lemma. Helper for grundy_domination_num, arXiv:2611.38026 (The Heawood graph and the indicated domination game), Section 1.

A list l : List V of vertices of a finite graph G is a legal dominating sequence when, for every position i : Fin l.length of the list, there is a vertex x in the closed neighbourhood graph_dominated_vertices G {l.get i} of the i-th term that is not in the set graph_dominated_vertices G (l.take i).toFinset dominated by the earlier terms (the term dominates at least one new vertex; this forces the terms to be distinct), and the whole list dominates every vertex: every x : V lies in graph_dominated_vertices G l.toFinset.
-/

def legal_dominating_sequence {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V) : Prop := (∀ i : Fin l.length, ∃ x, x ∈ graph_dominated_vertices G {l.get i} ∧ x ∉ graph_dominated_vertices G (l.take i).toFinset) ∧ ∀ x : V, x ∈ graph_dominated_vertices G l.toFinset
