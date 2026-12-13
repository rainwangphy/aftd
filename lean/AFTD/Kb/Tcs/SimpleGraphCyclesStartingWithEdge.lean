import AFTD.Prelude

/-!
# simple_graph_cycles_starting_with_edge

Topic: graphs   Node: 1b664f463a91

Provenance: original. Related work: Yang, Cai, Zhang and Sun, Counting Girth Cycles in the Graphs D(4,q), Problem 1, https://doi.org/10.3390/axioms15080626. Adapted to an arbitrary specified length.

For a type V in any universe, simple graph G on V, vertices x and y and natural number m, return the natural cardinality (Nat.card, hence zero if infinite) of the subtype of walks in G from x to x that are cycles, have length m, and have second vertex w.snd equal to y. On a finite graph this counts simple length m cycles through the edge with prescribed first step x to y, once each.
-/

noncomputable def simple_graph_cycles_starting_with_edge {V : Type*} (G : SimpleGraph V) (x y : V) (m : ℕ) : ℕ := Nat.card {w : G.Walk x x // w.IsCycle ∧ w.length = m ∧ w.snd = y}
