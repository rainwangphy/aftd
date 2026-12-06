import AFTD.Prelude

/-!
# is_price_eight_base

Topic: graphs   Node: b762b05ae19c

Provenance: formalization of a published result. Source: arXiv:2611.26556: 'Edge cuts of bounded degree in sparse graphs'

A simple graph on eight vertices with nonadjacent roots a, b is the base obstruction if its six nonroot vertices can be partitioned into a pair C of size two and a four-element set D such that either a is adjacent to C, b to D, each vertex of C to a and D, and each vertex of D to b and C, or the same with a and b swapped.
-/

open scoped Classical in
/-- The eight-vertex base obstruction graph with distinct nonadjacent roots a and b. -/
def is_price_eight_base {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b : V) : Prop := ∃ (C D : Finset V),
    Disjoint C D ∧ a ∉ C ∧ a ∉ D ∧ b ∉ C ∧ b ∉ D ∧ a ≠ b ∧
    C.card = 2 ∧ D.card = 4 ∧ (Finset.univ : Finset V) = insert a (insert b (C ∪ D)) ∧
    ((G.neighborFinset a = C ∧ G.neighborFinset b = D ∧
      (∀ c ∈ C, G.neighborFinset c = insert a D) ∧
      (∀ d ∈ D, G.neighborFinset d = insert b C)) ∨
     (G.neighborFinset b = C ∧ G.neighborFinset a = D ∧
      (∀ c ∈ C, G.neighborFinset c = insert b D) ∧
      (∀ d ∈ D, G.neighborFinset d = insert a C)))
