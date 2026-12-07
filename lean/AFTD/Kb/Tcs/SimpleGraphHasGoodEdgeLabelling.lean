import AFTD.Prelude

/-!
# simple_graph_has_good_edge_labelling

Topic: combinatorics   Node: c67ca8945799

Provenance: formalization of a published result. Source: arXiv:2612.04841, Definition 2.6

A simple graph G admits a good edge labelling if there exists an assignment of real numbers to its edges such that for any pair of distinct vertices a and b, there is at most one path from a to b with nondecreasing edge labels.
-/

/-- A simple graph G admits a good edge labelling if there exists a labelling of its edges by real numbers such that between any pair of distinct vertices there is at most one path with nondecreasing edge labels. -/
def simple_graph_has_good_edge_labelling {V : Type*} (G : SimpleGraph V) : Prop := ∃ label : Sym2 V → ℝ, ∀ (a b : V), a ≠ b →
    ∀ (p q : G.Walk a b), p.IsPath → q.IsPath →
      (p.edges.map label).SortedLE → (q.edges.map label).SortedLE → p = q
